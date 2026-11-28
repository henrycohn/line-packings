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
private def box27686_23_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram152_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_23_gram246_run0 : Option (Grid 12) := box27686_23_gram246_run0Rows.map Grid.ofRows
private theorem box27686_23_gram246_run0_eq : (box27686_23_gram152_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_23_gram246_run0 := by decide +kernel

private theorem box27686_23_gram246_run : box27686_23_gram152_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_23_gram246_run0 :=
  box27686_23_gram246_run0_eq

private def box27686_23_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram246_run0 0 0 1 7 (-161982111987531) false).map Grid.toRows)
private def box27686_23_gram246_left : Option (Grid 12) := box27686_23_gram246_leftRows.map Grid.ofRows
private theorem box27686_23_gram246_left_eq : splitChild? row27686Orientation.signs box27686_23_gram246_run0 0 0 1 7 (-161982111987531) false = box27686_23_gram246_left := by decide +kernel

private def box27686_23_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram246_run0 0 0 1 7 (-161982111987531) true).map Grid.toRows)
private def box27686_23_gram246_right : Option (Grid 12) := box27686_23_gram246_rightRows.map Grid.ofRows
private theorem box27686_23_gram246_right_eq : splitChild? row27686Orientation.signs box27686_23_gram246_run0 0 0 1 7 (-161982111987531) true = box27686_23_gram246_right := by decide +kernel

private def box27686_23_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram246_left.bind (run row27686Orientation.signs 14 0x73a8a37575a38793a3519870974053a787a380a3a073735170517531))).map Grid.toRows)
private def box27686_23_gram247_run0 : Option (Grid 12) := box27686_23_gram247_run0Rows.map Grid.ofRows
private theorem box27686_23_gram247_run0_eq : (box27686_23_gram246_left.bind (run row27686Orientation.signs 14 0x73a8a37575a38793a3519870974053a787a380a3a073735170517531)) = box27686_23_gram247_run0 := by decide +kernel

private theorem box27686_23_gram247_run : box27686_23_gram246_left.bind (run row27686Orientation.signs 14 0x73a8a37575a38793a3519870974053a787a380a3a073735170517531) = box27686_23_gram247_run0 :=
  box27686_23_gram247_run0_eq

def box27686_23_gram247 : Tree 12 := .close 14 0x73a8a37575a38793a3519870974053a787a380a3a073735170517531
private theorem box27686_23_gram247_checked : box27686_23_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram246_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram247_run (by decide +kernel)

private def box27686_23_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram246_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_23_gram248_run0 : Option (Grid 12) := box27686_23_gram248_run0Rows.map Grid.ofRows
private theorem box27686_23_gram248_run0_eq : (box27686_23_gram246_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_23_gram248_run0 := by decide +kernel

private theorem box27686_23_gram248_run : box27686_23_gram246_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_23_gram248_run0 :=
  box27686_23_gram248_run0_eq

private def box27686_23_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram248_run0 0 0 3 7 (-4830060132401) false).map Grid.toRows)
private def box27686_23_gram248_left : Option (Grid 12) := box27686_23_gram248_leftRows.map Grid.ofRows
private theorem box27686_23_gram248_left_eq : splitChild? row27686Orientation.signs box27686_23_gram248_run0 0 0 3 7 (-4830060132401) false = box27686_23_gram248_left := by decide +kernel

private def box27686_23_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram248_run0 0 0 3 7 (-4830060132401) true).map Grid.toRows)
private def box27686_23_gram248_right : Option (Grid 12) := box27686_23_gram248_rightRows.map Grid.ofRows
private theorem box27686_23_gram248_right_eq : splitChild? row27686Orientation.signs box27686_23_gram248_run0 0 0 3 7 (-4830060132401) true = box27686_23_gram248_right := by decide +kernel

private theorem box27686_23_gram249_run : box27686_23_gram248_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram248_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram248_left

private def box27686_23_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram248_left 0 0 1 10 (185448702706801) false).map Grid.toRows)
private def box27686_23_gram249_left : Option (Grid 12) := box27686_23_gram249_leftRows.map Grid.ofRows
private theorem box27686_23_gram249_left_eq : splitChild? row27686Orientation.signs box27686_23_gram248_left 0 0 1 10 (185448702706801) false = box27686_23_gram249_left := by decide +kernel

private def box27686_23_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram248_left 0 0 1 10 (185448702706801) true).map Grid.toRows)
private def box27686_23_gram249_right : Option (Grid 12) := box27686_23_gram249_rightRows.map Grid.ofRows
private theorem box27686_23_gram249_right_eq : splitChild? row27686Orientation.signs box27686_23_gram248_left 0 0 1 10 (185448702706801) true = box27686_23_gram249_right := by decide +kernel

private def box27686_23_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram249_left.bind (run row27686Orientation.signs 2 0xa03187a3))).map Grid.toRows)
private def box27686_23_gram250_run0 : Option (Grid 12) := box27686_23_gram250_run0Rows.map Grid.ofRows
private theorem box27686_23_gram250_run0_eq : (box27686_23_gram249_left.bind (run row27686Orientation.signs 2 0xa03187a3)) = box27686_23_gram250_run0 := by decide +kernel

private theorem box27686_23_gram250_run : box27686_23_gram249_left.bind (run row27686Orientation.signs 2 0xa03187a3) = box27686_23_gram250_run0 :=
  box27686_23_gram250_run0_eq

private def box27686_23_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram250_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram250_left : Option (Grid 12) := box27686_23_gram250_leftRows.map Grid.ofRows
private theorem box27686_23_gram250_left_eq : splitChild? row27686Orientation.signs box27686_23_gram250_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram250_left := by decide +kernel

private def box27686_23_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram250_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram250_right : Option (Grid 12) := box27686_23_gram250_rightRows.map Grid.ofRows
private theorem box27686_23_gram250_right_eq : splitChild? row27686Orientation.signs box27686_23_gram250_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram250_right := by decide +kernel

private def box27686_23_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram250_left.bind (run row27686Orientation.signs 19 0x8793a3519870974080a3907380a15371a051a0414031a9409740507375a1a471437197417031))).map Grid.toRows)
private def box27686_23_gram251_run0 : Option (Grid 12) := box27686_23_gram251_run0Rows.map Grid.ofRows
private theorem box27686_23_gram251_run0_eq : (box27686_23_gram250_left.bind (run row27686Orientation.signs 19 0x8793a3519870974080a3907380a15371a051a0414031a9409740507375a1a471437197417031)) = box27686_23_gram251_run0 := by decide +kernel

private theorem box27686_23_gram251_run : box27686_23_gram250_left.bind (run row27686Orientation.signs 19 0x8793a3519870974080a3907380a15371a051a0414031a9409740507375a1a471437197417031) = box27686_23_gram251_run0 :=
  box27686_23_gram251_run0_eq

private def box27686_23_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram251_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram251_left : Option (Grid 12) := box27686_23_gram251_leftRows.map Grid.ofRows
private theorem box27686_23_gram251_left_eq : splitChild? row27686Orientation.signs box27686_23_gram251_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram251_left := by decide +kernel

private def box27686_23_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram251_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram251_right : Option (Grid 12) := box27686_23_gram251_rightRows.map Grid.ofRows
private theorem box27686_23_gram251_right_eq : splitChild? row27686Orientation.signs box27686_23_gram251_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram251_right := by decide +kernel

private def box27686_23_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram251_left.bind (run row27686Orientation.signs 32 0xa175719475b397a375a391a3b783a973b7535371a341a490b3a973a9a9b8b7a88793a97398739073ba819740b198b193978398739173a0414031b39887a3987343717031))).map Grid.toRows)
private def box27686_23_gram252_run0 : Option (Grid 12) := box27686_23_gram252_run0Rows.map Grid.ofRows
private theorem box27686_23_gram252_run0_eq : (box27686_23_gram251_left.bind (run row27686Orientation.signs 32 0xa175719475b397a375a391a3b783a973b7535371a341a490b3a973a9a9b8b7a88793a97398739073ba819740b198b193978398739173a0414031b39887a3987343717031)) = box27686_23_gram252_run0 := by decide +kernel

private def box27686_23_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram252_run0.bind (run row27686Orientation.signs 2 0xa1757194))).map Grid.toRows)
private def box27686_23_gram252_run32 : Option (Grid 12) := box27686_23_gram252_run32Rows.map Grid.ofRows
private theorem box27686_23_gram252_run32_eq : (box27686_23_gram252_run0.bind (run row27686Orientation.signs 2 0xa1757194)) = box27686_23_gram252_run32 := by decide +kernel

private theorem box27686_23_gram252_run : box27686_23_gram251_left.bind (run row27686Orientation.signs 34 0xa175719475b397a375a391a3b783a973b7535371a341a490b3a973a9a9b8b7a88793a97398739073ba819740b198b193978398739173a0414031b39887a3987343717031) = box27686_23_gram252_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa175719475b397a375a391a3b783a973b7535371a341a490b3a973a9a9b8b7a88793a97398739073ba819740b198b193978398739173a0414031b39887a3987343717031 box27686_23_gram252_run0_eq (box27686_23_gram252_run32_eq)

def box27686_23_gram252 : Tree 12 := .close 34 0xa175719475b397a375a391a3b783a973b7535371a341a490b3a973a9a9b8b7a88793a97398739073ba819740b198b193978398739173a0414031b39887a3987343717031
private theorem box27686_23_gram252_checked : box27686_23_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram251_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram252_run (by decide +kernel)

private def box27686_23_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram251_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b37575a3b783ba81a351b3a9b7a8b398b1988793b193ba83a983a97398735371a3519740b39887a375a3987391739073537175317031))).map Grid.toRows)
private def box27686_23_gram253_run0 : Option (Grid 12) := box27686_23_gram253_run0Rows.map Grid.ofRows
private theorem box27686_23_gram253_run0_eq : (box27686_23_gram251_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b37575a3b783ba81a351b3a9b7a8b398b1988793b193ba83a983a97398735371a3519740b39887a375a3987391739073537175317031)) = box27686_23_gram253_run0 := by decide +kernel

private theorem box27686_23_gram253_run : box27686_23_gram251_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b37575a3b783ba81a351b3a9b7a8b398b1988793b193ba83a983a97398735371a3519740b39887a375a3987391739073537175317031) = box27686_23_gram253_run0 :=
  box27686_23_gram253_run0_eq

def box27686_23_gram253 : Tree 12 := .close 32 0xb793b753b3a9a9b8b7a8b37575a3b783ba81a351b3a9b7a8b398b1988793b193ba83a983a97398735371a3519740b39887a375a3987391739073537175317031
private theorem box27686_23_gram253_checked : box27686_23_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram251_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram253_run (by decide +kernel)

def box27686_23_gram251 : Tree 12 := .split 19 0x8793a3519870974080a3907380a15371a051a0414031a9409740507375a1a471437197417031 3 7 (-16666236474296) box27686_23_gram252 box27686_23_gram253
private theorem box27686_23_gram251_checked : box27686_23_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram250_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram251_run box27686_23_gram251_left_eq box27686_23_gram251_right_eq box27686_23_gram252_checked box27686_23_gram253_checked

private def box27686_23_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram250_right.bind (run row27686Orientation.signs 13 0x98408493981080a384719741403184a7914387a175a1a4714371))).map Grid.toRows)
private def box27686_23_gram254_run0 : Option (Grid 12) := box27686_23_gram254_run0Rows.map Grid.ofRows
private theorem box27686_23_gram254_run0_eq : (box27686_23_gram250_right.bind (run row27686Orientation.signs 13 0x98408493981080a384719741403184a7914387a175a1a4714371)) = box27686_23_gram254_run0 := by decide +kernel

private theorem box27686_23_gram254_run : box27686_23_gram250_right.bind (run row27686Orientation.signs 13 0x98408493981080a384719741403184a7914387a175a1a4714371) = box27686_23_gram254_run0 :=
  box27686_23_gram254_run0_eq

private def box27686_23_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram254_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram254_left : Option (Grid 12) := box27686_23_gram254_leftRows.map Grid.ofRows
private theorem box27686_23_gram254_left_eq : splitChild? row27686Orientation.signs box27686_23_gram254_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram254_left := by decide +kernel

private def box27686_23_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram254_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram254_right : Option (Grid 12) := box27686_23_gram254_rightRows.map Grid.ofRows
private theorem box27686_23_gram254_right_eq : splitChild? row27686Orientation.signs box27686_23_gram254_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram254_right := by decide +kernel

private def box27686_23_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram254_left.bind (run row27686Orientation.signs 32 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a3879390839873b573a2735273a0738091b781a341a931a031a49032709740b3a9a9b8b19852b67094917497a387a391a381a390a380a38793a9739873b573a341a4909740a9b8b7a898739073ba819740b1988793b1939783b39887a381a3987391739073a341a0314031974087a3a073a37143717031))).map Grid.toRows)
private def box27686_23_gram255_run0 : Option (Grid 12) := box27686_23_gram255_run0Rows.map Grid.ofRows
private theorem box27686_23_gram255_run0_eq : (box27686_23_gram254_left.bind (run row27686Orientation.signs 32 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a3879390839873b573a2735273a0738091b781a341a931a031a49032709740b3a9a9b8b19852b67094917497a387a391a381a390a380a38793a9739873b573a341a4909740a9b8b7a898739073ba819740b1988793b1939783b39887a381a3987391739073a341a0314031974087a3a073a37143717031)) = box27686_23_gram255_run0 := by decide +kernel

private def box27686_23_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram255_run0.bind (run row27686Orientation.signs 32 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a3879390839873b573a2735273a0738091b781a341a931a031a49032709740b3a9a9b8b19852b67094917497a387a391a381a390a380a3))).map Grid.toRows)
private def box27686_23_gram255_run32 : Option (Grid 12) := box27686_23_gram255_run32Rows.map Grid.ofRows
private theorem box27686_23_gram255_run32_eq : (box27686_23_gram255_run0.bind (run row27686Orientation.signs 32 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a3879390839873b573a2735273a0738091b781a341a931a031a49032709740b3a9a9b8b19852b67094917497a387a391a381a390a380a3)) = box27686_23_gram255_run32 := by decide +kernel

private def box27686_23_gram255_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram255_run32.bind (run row27686Orientation.signs 32 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375))).map Grid.toRows)
private def box27686_23_gram255_run64 : Option (Grid 12) := box27686_23_gram255_run64Rows.map Grid.ofRows
private theorem box27686_23_gram255_run64_eq : (box27686_23_gram255_run32.bind (run row27686Orientation.signs 32 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375)) = box27686_23_gram255_run64 := by decide +kernel

private def box27686_23_gram255_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram255_run64.bind (run row27686Orientation.signs 6 0xa08181b9b1a5917497a391a3))).map Grid.toRows)
private def box27686_23_gram255_run96 : Option (Grid 12) := box27686_23_gram255_run96Rows.map Grid.ofRows
private theorem box27686_23_gram255_run96_eq : (box27686_23_gram255_run64.bind (run row27686Orientation.signs 6 0xa08181b9b1a5917497a391a3)) = box27686_23_gram255_run96 := by decide +kernel

private theorem box27686_23_gram255_run : box27686_23_gram254_left.bind (run row27686Orientation.signs 102 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a3879390839873b573a2735273a0738091b781a341a931a031a49032709740b3a9a9b8b19852b67094917497a387a391a381a390a380a38793a9739873b573a341a4909740a9b8b7a898739073ba819740b1988793b1939783b39887a381a3987391739073a341a0314031974087a3a073a37143717031) = box27686_23_gram255_run96 :=
  run_from_eq row27686Orientation.signs 32 70 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a3879390839873b573a2735273a0738091b781a341a931a031a49032709740b3a9a9b8b19852b67094917497a387a391a381a390a380a38793a9739873b573a341a4909740a9b8b7a898739073ba819740b1988793b1939783b39887a381a3987391739073a341a0314031974087a3a073a37143717031 box27686_23_gram255_run0_eq (run_from_eq row27686Orientation.signs 32 38 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a3879390839873b573a2735273a0738091b781a341a931a031a49032709740b3a9a9b8b19852b67094917497a387a391a381a390a380a3 box27686_23_gram255_run32_eq (run_from_eq row27686Orientation.signs 32 6 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375 box27686_23_gram255_run64_eq (box27686_23_gram255_run96_eq)))

def box27686_23_gram255 : Tree 12 := .close 102 0xa08181b9b1a5917497a391a39873b573b732a341a49032709740b3a9a9b8b7a8b375b265709497a387a39873b5735273a073a341a931a03132a0a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a3879390839873b573a2735273a0738091b781a341a931a031a49032709740b3a9a9b8b19852b67094917497a387a391a381a390a380a38793a9739873b573a341a4909740a9b8b7a898739073ba819740b1988793b1939783b39887a381a3987391739073a341a0314031974087a3a073a37143717031
private theorem box27686_23_gram255_checked : box27686_23_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram254_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram255_run (by decide +kernel)

private def box27686_23_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram254_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_23_gram256_run0 : Option (Grid 12) := box27686_23_gram256_run0Rows.map Grid.ofRows
private theorem box27686_23_gram256_run0_eq : (box27686_23_gram254_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_23_gram256_run0 := by decide +kernel

private theorem box27686_23_gram256_run : box27686_23_gram254_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_23_gram256_run0 :=
  box27686_23_gram256_run0_eq

private def box27686_23_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram256_run0 0 0 1 10 (174062497049348) false).map Grid.toRows)
private def box27686_23_gram256_left : Option (Grid 12) := box27686_23_gram256_leftRows.map Grid.ofRows
private theorem box27686_23_gram256_left_eq : splitChild? row27686Orientation.signs box27686_23_gram256_run0 0 0 1 10 (174062497049348) false = box27686_23_gram256_left := by decide +kernel

private def box27686_23_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram256_run0 0 0 1 10 (174062497049348) true).map Grid.toRows)
private def box27686_23_gram256_right : Option (Grid 12) := box27686_23_gram256_rightRows.map Grid.ofRows
private theorem box27686_23_gram256_right_eq : splitChild? row27686Orientation.signs box27686_23_gram256_run0 0 0 1 10 (174062497049348) true = box27686_23_gram256_right := by decide +kernel

private def box27686_23_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram256_left.bind (run row27686Orientation.signs 24 0xba8195b8b398b193b7839873b573857391739740b7a89073ba818793b193b783b3989873974087a381a385a1a051a341))).map Grid.toRows)
private def box27686_23_gram257_run0 : Option (Grid 12) := box27686_23_gram257_run0Rows.map Grid.ofRows
private theorem box27686_23_gram257_run0_eq : (box27686_23_gram256_left.bind (run row27686Orientation.signs 24 0xba8195b8b398b193b7839873b573857391739740b7a89073ba818793b193b783b3989873974087a381a385a1a051a341)) = box27686_23_gram257_run0 := by decide +kernel

private theorem box27686_23_gram257_run : box27686_23_gram256_left.bind (run row27686Orientation.signs 24 0xba8195b8b398b193b7839873b573857391739740b7a89073ba818793b193b783b3989873974087a381a385a1a051a341) = box27686_23_gram257_run0 :=
  box27686_23_gram257_run0_eq

private def box27686_23_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram257_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram257_left : Option (Grid 12) := box27686_23_gram257_leftRows.map Grid.ofRows
private theorem box27686_23_gram257_left_eq : splitChild? row27686Orientation.signs box27686_23_gram257_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram257_left := by decide +kernel

private def box27686_23_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram257_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram257_right : Option (Grid 12) := box27686_23_gram257_rightRows.map Grid.ofRows
private theorem box27686_23_gram257_right_eq : splitChild? row27686Orientation.signs box27686_23_gram257_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram257_right := by decide +kernel

private def box27686_23_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram257_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a895738573ba81a940974085b995b8b19875a387939873b573957385739173907385a15371a04140319740b7a887a375a381a3907375a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram258_run0 : Option (Grid 12) := box27686_23_gram258_run0Rows.map Grid.ofRows
private theorem box27686_23_gram258_run0_eq : (box27686_23_gram257_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a895738573ba81a940974085b995b8b19875a387939873b573957385739173907385a15371a04140319740b7a887a375a381a3907375a1a471a371537143717031)) = box27686_23_gram258_run0 := by decide +kernel

private def box27686_23_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram258_run0.bind (run row27686Orientation.signs 8 0xb783b753875385b9b3a9a9b895b8b7a8))).map Grid.toRows)
private def box27686_23_gram258_run32 : Option (Grid 12) := box27686_23_gram258_run32Rows.map Grid.ofRows
private theorem box27686_23_gram258_run32_eq : (box27686_23_gram258_run0.bind (run row27686Orientation.signs 8 0xb783b753875385b9b3a9a9b895b8b7a8)) = box27686_23_gram258_run32 := by decide +kernel

private theorem box27686_23_gram258_run : box27686_23_gram257_left.bind (run row27686Orientation.signs 40 0xb783b753875385b9b3a9a9b895b8b7a895738573ba81a940974085b995b8b19875a387939873b573957385739173907385a15371a04140319740b7a887a375a381a3907375a1a471a371537143717031) = box27686_23_gram258_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb783b753875385b9b3a9a9b895b8b7a895738573ba81a940974085b995b8b19875a387939873b573957385739173907385a15371a04140319740b7a887a375a381a3907375a1a471a371537143717031 box27686_23_gram258_run0_eq (box27686_23_gram258_run32_eq)

def box27686_23_gram258 : Tree 12 := .close 40 0xb783b753875385b9b3a9a9b895b8b7a895738573ba81a940974085b995b8b19875a387939873b573957385739173907385a15371a04140319740b7a887a375a381a3907375a1a471a371537143717031
private theorem box27686_23_gram258_checked : box27686_23_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram258_run (by decide +kernel)

private def box27686_23_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram257_right.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba98ba81a940b398b19875a381a38793b193a983987391735371a341a0314031327097409140a47143717031))).map Grid.toRows)
private def box27686_23_gram259_run0 : Option (Grid 12) := box27686_23_gram259_run0Rows.map Grid.ofRows
private theorem box27686_23_gram259_run0_eq : (box27686_23_gram257_right.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba98ba81a940b398b19875a381a38793b193a983987391735371a341a0314031327097409140a47143717031)) = box27686_23_gram259_run0 := by decide +kernel

private theorem box27686_23_gram259_run : box27686_23_gram257_right.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba98ba81a940b398b19875a381a38793b193a983987391735371a341a0314031327097409140a47143717031) = box27686_23_gram259_run0 :=
  box27686_23_gram259_run0_eq

def box27686_23_gram259 : Tree 12 := .close 31 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba98ba81a940b398b19875a381a38793b193a983987391735371a341a0314031327097409140a47143717031
private theorem box27686_23_gram259_checked : box27686_23_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram257_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram259_run (by decide +kernel)

def box27686_23_gram257 : Tree 12 := .split 24 0xba8195b8b398b193b7839873b573857391739740b7a89073ba818793b193b783b3989873974087a381a385a1a051a341 1 7 (-128344129568447) box27686_23_gram258 box27686_23_gram259
private theorem box27686_23_gram257_checked : box27686_23_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram256_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram257_run box27686_23_gram257_left_eq box27686_23_gram257_right_eq box27686_23_gram258_checked box27686_23_gram259_checked

private def box27686_23_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram256_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram260_run0 : Option (Grid 12) := box27686_23_gram260_run0Rows.map Grid.ofRows
private theorem box27686_23_gram260_run0_eq : (box27686_23_gram256_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram260_run0 := by decide +kernel

private theorem box27686_23_gram260_run : box27686_23_gram256_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram260_run0 :=
  box27686_23_gram260_run0_eq

def box27686_23_gram260 : Tree 12 := .close 1 0xa031
private theorem box27686_23_gram260_checked : box27686_23_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram256_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram260_run (by decide +kernel)

def box27686_23_gram256 : Tree 12 := .split 2 0x50737031 1 10 (174062497049348) box27686_23_gram257 box27686_23_gram260
private theorem box27686_23_gram256_checked : box27686_23_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram254_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram256_run box27686_23_gram256_left_eq box27686_23_gram256_right_eq box27686_23_gram257_checked box27686_23_gram260_checked

def box27686_23_gram254 : Tree 12 := .split 13 0x98408493981080a384719741403184a7914387a175a1a4714371 3 7 (-16666236474296) box27686_23_gram255 box27686_23_gram256
private theorem box27686_23_gram254_checked : box27686_23_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram250_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram254_run box27686_23_gram254_left_eq box27686_23_gram254_right_eq box27686_23_gram255_checked box27686_23_gram256_checked

def box27686_23_gram250 : Tree 12 := .split 2 0xa03187a3 1 7 (-139556790374808) box27686_23_gram251 box27686_23_gram254
private theorem box27686_23_gram250_checked : box27686_23_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram249_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram250_run box27686_23_gram250_left_eq box27686_23_gram250_right_eq box27686_23_gram251_checked box27686_23_gram254_checked

private def box27686_23_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram249_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram261_run0 : Option (Grid 12) := box27686_23_gram261_run0Rows.map Grid.ofRows
private theorem box27686_23_gram261_run0_eq : (box27686_23_gram249_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram261_run0 := by decide +kernel

private theorem box27686_23_gram261_run : box27686_23_gram249_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram261_run0 :=
  box27686_23_gram261_run0_eq

def box27686_23_gram261 : Tree 12 := .close 1 0xa031
private theorem box27686_23_gram261_checked : box27686_23_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram249_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram261_run (by decide +kernel)

def box27686_23_gram249 : Tree 12 := .split 0 0x0 1 10 (185448702706801) box27686_23_gram250 box27686_23_gram261
private theorem box27686_23_gram249_checked : box27686_23_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram248_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram249_run box27686_23_gram249_left_eq box27686_23_gram249_right_eq box27686_23_gram250_checked box27686_23_gram261_checked

private def box27686_23_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram248_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_23_gram262_run0 : Option (Grid 12) := box27686_23_gram262_run0Rows.map Grid.ofRows
private theorem box27686_23_gram262_run0_eq : (box27686_23_gram248_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_23_gram262_run0 := by decide +kernel

private theorem box27686_23_gram262_run : box27686_23_gram248_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_23_gram262_run0 :=
  box27686_23_gram262_run0_eq

private def box27686_23_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram262_run0 0 0 1 10 (185448702706801) false).map Grid.toRows)
private def box27686_23_gram262_left : Option (Grid 12) := box27686_23_gram262_leftRows.map Grid.ofRows
private theorem box27686_23_gram262_left_eq : splitChild? row27686Orientation.signs box27686_23_gram262_run0 0 0 1 10 (185448702706801) false = box27686_23_gram262_left := by decide +kernel

private def box27686_23_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram262_run0 0 0 1 10 (185448702706801) true).map Grid.toRows)
private def box27686_23_gram262_right : Option (Grid 12) := box27686_23_gram262_rightRows.map Grid.ofRows
private theorem box27686_23_gram262_right_eq : splitChild? row27686Orientation.signs box27686_23_gram262_run0 0 0 1 10 (185448702706801) true = box27686_23_gram262_right := by decide +kernel

private def box27686_23_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram262_left.bind (run row27686Orientation.signs 3 0xa03175a381a3))).map Grid.toRows)
private def box27686_23_gram263_run0 : Option (Grid 12) := box27686_23_gram263_run0Rows.map Grid.ofRows
private theorem box27686_23_gram263_run0_eq : (box27686_23_gram262_left.bind (run row27686Orientation.signs 3 0xa03175a381a3)) = box27686_23_gram263_run0 := by decide +kernel

private theorem box27686_23_gram263_run : box27686_23_gram262_left.bind (run row27686Orientation.signs 3 0xa03175a381a3) = box27686_23_gram263_run0 :=
  box27686_23_gram263_run0_eq

private def box27686_23_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram263_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram263_left : Option (Grid 12) := box27686_23_gram263_leftRows.map Grid.ofRows
private theorem box27686_23_gram263_left_eq : splitChild? row27686Orientation.signs box27686_23_gram263_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram263_left := by decide +kernel

private def box27686_23_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram263_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram263_right : Option (Grid 12) := box27686_23_gram263_rightRows.map Grid.ofRows
private theorem box27686_23_gram263_right_eq : splitChild? row27686Orientation.signs box27686_23_gram263_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram263_right := by decide +kernel

private def box27686_23_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram263_left.bind (run row27686Orientation.signs 11 0x31a773a571a5a375a17575a3a351753171a553717531))).map Grid.toRows)
private def box27686_23_gram264_run0 : Option (Grid 12) := box27686_23_gram264_run0Rows.map Grid.ofRows
private theorem box27686_23_gram264_run0_eq : (box27686_23_gram263_left.bind (run row27686Orientation.signs 11 0x31a773a571a5a375a17575a3a351753171a553717531)) = box27686_23_gram264_run0 := by decide +kernel

private theorem box27686_23_gram264_run : box27686_23_gram263_left.bind (run row27686Orientation.signs 11 0x31a773a571a5a375a17575a3a351753171a553717531) = box27686_23_gram264_run0 :=
  box27686_23_gram264_run0_eq

def box27686_23_gram264 : Tree 12 := .close 11 0x31a773a571a5a375a17575a3a351753171a553717531
private theorem box27686_23_gram264_checked : box27686_23_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram264_run (by decide +kernel)

private def box27686_23_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram263_right.bind (run row27686Orientation.signs 17 0x984084938471974084a798a387a381a380a3a3414031a94087a1a471437197417031))).map Grid.toRows)
private def box27686_23_gram265_run0 : Option (Grid 12) := box27686_23_gram265_run0Rows.map Grid.ofRows
private theorem box27686_23_gram265_run0_eq : (box27686_23_gram263_right.bind (run row27686Orientation.signs 17 0x984084938471974084a798a387a381a380a3a3414031a94087a1a471437197417031)) = box27686_23_gram265_run0 := by decide +kernel

private theorem box27686_23_gram265_run : box27686_23_gram263_right.bind (run row27686Orientation.signs 17 0x984084938471974084a798a387a381a380a3a3414031a94087a1a471437197417031) = box27686_23_gram265_run0 :=
  box27686_23_gram265_run0_eq

private def box27686_23_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram265_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram265_left : Option (Grid 12) := box27686_23_gram265_leftRows.map Grid.ofRows
private theorem box27686_23_gram265_left_eq : splitChild? row27686Orientation.signs box27686_23_gram265_run0 0 0 3 7 (7006116209494) false = box27686_23_gram265_left := by decide +kernel

private def box27686_23_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram265_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram265_right : Option (Grid 12) := box27686_23_gram265_rightRows.map Grid.ofRows
private theorem box27686_23_gram265_right_eq : splitChild? row27686Orientation.signs box27686_23_gram265_run0 0 0 3 7 (7006116209494) true = box27686_23_gram265_right := by decide +kernel

private def box27686_23_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram265_left.bind (run row27686Orientation.signs 7 0x4031984084939073507343717031))).map Grid.toRows)
private def box27686_23_gram266_run0 : Option (Grid 12) := box27686_23_gram266_run0Rows.map Grid.ofRows
private theorem box27686_23_gram266_run0_eq : (box27686_23_gram265_left.bind (run row27686Orientation.signs 7 0x4031984084939073507343717031)) = box27686_23_gram266_run0 := by decide +kernel

private theorem box27686_23_gram266_run : box27686_23_gram265_left.bind (run row27686Orientation.signs 7 0x4031984084939073507343717031) = box27686_23_gram266_run0 :=
  box27686_23_gram266_run0_eq

private def box27686_23_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram266_run0 0 0 1 10 (174062497049348) false).map Grid.toRows)
private def box27686_23_gram266_left : Option (Grid 12) := box27686_23_gram266_leftRows.map Grid.ofRows
private theorem box27686_23_gram266_left_eq : splitChild? row27686Orientation.signs box27686_23_gram266_run0 0 0 1 10 (174062497049348) false = box27686_23_gram266_left := by decide +kernel

private def box27686_23_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram266_run0 0 0 1 10 (174062497049348) true).map Grid.toRows)
private def box27686_23_gram266_right : Option (Grid 12) := box27686_23_gram266_rightRows.map Grid.ofRows
private theorem box27686_23_gram266_right_eq : splitChild? row27686Orientation.signs box27686_23_gram266_run0 0 0 1 10 (174062497049348) true = box27686_23_gram266_right := by decide +kernel

private def box27686_23_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram266_left.bind (run row27686Orientation.signs 8 0xb39898738793974087a3a341a471a051))).map Grid.toRows)
private def box27686_23_gram267_run0 : Option (Grid 12) := box27686_23_gram267_run0Rows.map Grid.ofRows
private theorem box27686_23_gram267_run0_eq : (box27686_23_gram266_left.bind (run row27686Orientation.signs 8 0xb39898738793974087a3a341a471a051)) = box27686_23_gram267_run0 := by decide +kernel

private theorem box27686_23_gram267_run : box27686_23_gram266_left.bind (run row27686Orientation.signs 8 0xb39898738793974087a3a341a471a051) = box27686_23_gram267_run0 :=
  box27686_23_gram267_run0_eq

private def box27686_23_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram267_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram267_left : Option (Grid 12) := box27686_23_gram267_leftRows.map Grid.ofRows
private theorem box27686_23_gram267_left_eq : splitChild? row27686Orientation.signs box27686_23_gram267_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram267_left := by decide +kernel

private def box27686_23_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram267_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram267_right : Option (Grid 12) := box27686_23_gram267_rightRows.map Grid.ofRows
private theorem box27686_23_gram267_right_eq : splitChild? row27686Orientation.signs box27686_23_gram267_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram267_right := by decide +kernel

private def box27686_23_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram267_left.bind (run row27686Orientation.signs 32 0xb79597a3b7939573b753b3a9a9b895b8b7a8b37587a375a38793ba83b7839873b5738573a351a9409740b7a8b3988793b7839873907385a1ba8153718741a0414031974087a38493b1939073914375a1a471a371437175317031))).map Grid.toRows)
private def box27686_23_gram268_run0 : Option (Grid 12) := box27686_23_gram268_run0Rows.map Grid.ofRows
private theorem box27686_23_gram268_run0_eq : (box27686_23_gram267_left.bind (run row27686Orientation.signs 32 0xb79597a3b7939573b753b3a9a9b895b8b7a8b37587a375a38793ba83b7839873b5738573a351a9409740b7a8b3988793b7839873907385a1ba8153718741a0414031974087a38493b1939073914375a1a471a371437175317031)) = box27686_23_gram268_run0 := by decide +kernel

private def box27686_23_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram268_run0.bind (run row27686Orientation.signs 13 0xb79597a3b7939573b753b3a9a9b895b8b7a8b37587a375a38793))).map Grid.toRows)
private def box27686_23_gram268_run32 : Option (Grid 12) := box27686_23_gram268_run32Rows.map Grid.ofRows
private theorem box27686_23_gram268_run32_eq : (box27686_23_gram268_run0.bind (run row27686Orientation.signs 13 0xb79597a3b7939573b753b3a9a9b895b8b7a8b37587a375a38793)) = box27686_23_gram268_run32 := by decide +kernel

private theorem box27686_23_gram268_run : box27686_23_gram267_left.bind (run row27686Orientation.signs 45 0xb79597a3b7939573b753b3a9a9b895b8b7a8b37587a375a38793ba83b7839873b5738573a351a9409740b7a8b3988793b7839873907385a1ba8153718741a0414031974087a38493b1939073914375a1a471a371437175317031) = box27686_23_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb79597a3b7939573b753b3a9a9b895b8b7a8b37587a375a38793ba83b7839873b5738573a351a9409740b7a8b3988793b7839873907385a1ba8153718741a0414031974087a38493b1939073914375a1a471a371437175317031 box27686_23_gram268_run0_eq (box27686_23_gram268_run32_eq)

def box27686_23_gram268 : Tree 12 := .close 45 0xb79597a3b7939573b753b3a9a9b895b8b7a8b37587a375a38793ba83b7839873b5738573a351a9409740b7a8b3988793b7839873907385a1ba8153718741a0414031974087a38493b1939073914375a1a471a371437175317031
private theorem box27686_23_gram268_checked : box27686_23_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram267_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram268_run (by decide +kernel)

private def box27686_23_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram267_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b5735273ba81b781a940b7a8b398b1988793b193987391739073ba81a05150319740b3a887a375a381a3b193917390735371a34140313270974075a1a47143717031))).map Grid.toRows)
private def box27686_23_gram269_run0 : Option (Grid 12) := box27686_23_gram269_run0Rows.map Grid.ofRows
private theorem box27686_23_gram269_run0_eq : (box27686_23_gram267_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b5735273ba81b781a940b7a8b398b1988793b193987391739073ba81a05150319740b3a887a375a381a3b193917390735371a34140313270974075a1a47143717031)) = box27686_23_gram269_run0 := by decide +kernel

private def box27686_23_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram269_run0.bind (run row27686Orientation.signs 11 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b573))).map Grid.toRows)
private def box27686_23_gram269_run32 : Option (Grid 12) := box27686_23_gram269_run32Rows.map Grid.ofRows
private theorem box27686_23_gram269_run32_eq : (box27686_23_gram269_run0.bind (run row27686Orientation.signs 11 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b573)) = box27686_23_gram269_run32 := by decide +kernel

private theorem box27686_23_gram269_run : box27686_23_gram267_right.bind (run row27686Orientation.signs 43 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b5735273ba81b781a940b7a8b398b1988793b193987391739073ba81a05150319740b3a887a375a381a3b193917390735371a34140313270974075a1a47143717031) = box27686_23_gram269_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b5735273ba81b781a940b7a8b398b1988793b193987391739073ba81a05150319740b3a887a375a381a3b193917390735371a34140313270974075a1a47143717031 box27686_23_gram269_run0_eq (box27686_23_gram269_run32_eq)

def box27686_23_gram269 : Tree 12 := .close 43 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b5735273ba81b781a940b7a8b398b1988793b193987391739073ba81a05150319740b3a887a375a381a3b193917390735371a34140313270974075a1a47143717031
private theorem box27686_23_gram269_checked : box27686_23_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram267_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram269_run (by decide +kernel)

def box27686_23_gram267 : Tree 12 := .split 8 0xb39898738793974087a3a341a471a051 1 7 (-128344129568447) box27686_23_gram268 box27686_23_gram269
private theorem box27686_23_gram267_checked : box27686_23_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram266_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram267_run box27686_23_gram267_left_eq box27686_23_gram267_right_eq box27686_23_gram268_checked box27686_23_gram269_checked

private def box27686_23_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram266_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram270_run0 : Option (Grid 12) := box27686_23_gram270_run0Rows.map Grid.ofRows
private theorem box27686_23_gram270_run0_eq : (box27686_23_gram266_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram270_run0 := by decide +kernel

private theorem box27686_23_gram270_run : box27686_23_gram266_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram270_run0 :=
  box27686_23_gram270_run0_eq

def box27686_23_gram270 : Tree 12 := .close 1 0xa031
private theorem box27686_23_gram270_checked : box27686_23_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram266_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram270_run (by decide +kernel)

def box27686_23_gram266 : Tree 12 := .split 7 0x4031984084939073507343717031 1 10 (174062497049348) box27686_23_gram267 box27686_23_gram270
private theorem box27686_23_gram266_checked : box27686_23_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram265_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram266_run box27686_23_gram266_left_eq box27686_23_gram266_right_eq box27686_23_gram267_checked box27686_23_gram270_checked

private def box27686_23_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram265_right.bind (run row27686Orientation.signs 3 0x984084934371))).map Grid.toRows)
private def box27686_23_gram271_run0 : Option (Grid 12) := box27686_23_gram271_run0Rows.map Grid.ofRows
private theorem box27686_23_gram271_run0_eq : (box27686_23_gram265_right.bind (run row27686Orientation.signs 3 0x984084934371)) = box27686_23_gram271_run0 := by decide +kernel

private theorem box27686_23_gram271_run : box27686_23_gram265_right.bind (run row27686Orientation.signs 3 0x984084934371) = box27686_23_gram271_run0 :=
  box27686_23_gram271_run0_eq

private def box27686_23_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram271_run0 0 0 1 10 (174062497049348) false).map Grid.toRows)
private def box27686_23_gram271_left : Option (Grid 12) := box27686_23_gram271_leftRows.map Grid.ofRows
private theorem box27686_23_gram271_left_eq : splitChild? row27686Orientation.signs box27686_23_gram271_run0 0 0 1 10 (174062497049348) false = box27686_23_gram271_left := by decide +kernel

private def box27686_23_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram271_run0 0 0 1 10 (174062497049348) true).map Grid.toRows)
private def box27686_23_gram271_right : Option (Grid 12) := box27686_23_gram271_rightRows.map Grid.ofRows
private theorem box27686_23_gram271_right_eq : splitChild? row27686Orientation.signs box27686_23_gram271_run0 0 0 1 10 (174062497049348) true = box27686_23_gram271_right := by decide +kernel

private def box27686_23_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram271_left.bind (run row27686Orientation.signs 5 0x75a35371a35175a35371))).map Grid.toRows)
private def box27686_23_gram272_run0 : Option (Grid 12) := box27686_23_gram272_run0Rows.map Grid.ofRows
private theorem box27686_23_gram272_run0_eq : (box27686_23_gram271_left.bind (run row27686Orientation.signs 5 0x75a35371a35175a35371)) = box27686_23_gram272_run0 := by decide +kernel

private theorem box27686_23_gram272_run : box27686_23_gram271_left.bind (run row27686Orientation.signs 5 0x75a35371a35175a35371) = box27686_23_gram272_run0 :=
  box27686_23_gram272_run0_eq

private def box27686_23_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram272_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram272_left : Option (Grid 12) := box27686_23_gram272_leftRows.map Grid.ofRows
private theorem box27686_23_gram272_left_eq : splitChild? row27686Orientation.signs box27686_23_gram272_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram272_left := by decide +kernel

private def box27686_23_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram272_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram272_right : Option (Grid 12) := box27686_23_gram272_rightRows.map Grid.ofRows
private theorem box27686_23_gram272_right_eq : splitChild? row27686Orientation.signs box27686_23_gram272_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram272_right := by decide +kernel

private def box27686_23_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram272_left.bind (run row27686Orientation.signs 10 0x75a35371a351753171a5a17575a35371a3517531))).map Grid.toRows)
private def box27686_23_gram273_run0 : Option (Grid 12) := box27686_23_gram273_run0Rows.map Grid.ofRows
private theorem box27686_23_gram273_run0_eq : (box27686_23_gram272_left.bind (run row27686Orientation.signs 10 0x75a35371a351753171a5a17575a35371a3517531)) = box27686_23_gram273_run0 := by decide +kernel

private theorem box27686_23_gram273_run : box27686_23_gram272_left.bind (run row27686Orientation.signs 10 0x75a35371a351753171a5a17575a35371a3517531) = box27686_23_gram273_run0 :=
  box27686_23_gram273_run0_eq

def box27686_23_gram273 : Tree 12 := .close 10 0x75a35371a351753171a5a17575a35371a3517531
private theorem box27686_23_gram273_checked : box27686_23_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram272_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram273_run (by decide +kernel)

private def box27686_23_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram272_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573a27352732173ba81b78132a0b7a8b398b19875a38793b193ba839873a273917332a09740b3a8b39887a39873a273a0739073a051a34140313270974087a381a35073a4714371a35170314031))).map Grid.toRows)
private def box27686_23_gram274_run0 : Option (Grid 12) := box27686_23_gram274_run0Rows.map Grid.ofRows
private theorem box27686_23_gram274_run0_eq : (box27686_23_gram272_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573a27352732173ba81b78132a0b7a8b398b19875a38793b193ba839873a273917332a09740b3a8b39887a39873a273a0739073a051a34140313270974087a381a35073a4714371a35170314031)) = box27686_23_gram274_run0 := by decide +kernel

private def box27686_23_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram274_run0.bind (run row27686Orientation.signs 11 0xa15252b6b265b2a3b573a27352732173ba81b78132a0))).map Grid.toRows)
private def box27686_23_gram274_run32 : Option (Grid 12) := box27686_23_gram274_run32Rows.map Grid.ofRows
private theorem box27686_23_gram274_run32_eq : (box27686_23_gram274_run0.bind (run row27686Orientation.signs 11 0xa15252b6b265b2a3b573a27352732173ba81b78132a0)) = box27686_23_gram274_run32 := by decide +kernel

private theorem box27686_23_gram274_run : box27686_23_gram272_right.bind (run row27686Orientation.signs 43 0xa15252b6b265b2a3b573a27352732173ba81b78132a0b7a8b398b19875a38793b193ba839873a273917332a09740b3a8b39887a39873a273a0739073a051a34140313270974087a381a35073a4714371a35170314031) = box27686_23_gram274_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa15252b6b265b2a3b573a27352732173ba81b78132a0b7a8b398b19875a38793b193ba839873a273917332a09740b3a8b39887a39873a273a0739073a051a34140313270974087a381a35073a4714371a35170314031 box27686_23_gram274_run0_eq (box27686_23_gram274_run32_eq)

def box27686_23_gram274 : Tree 12 := .close 43 0xa15252b6b265b2a3b573a27352732173ba81b78132a0b7a8b398b19875a38793b193ba839873a273917332a09740b3a8b39887a39873a273a0739073a051a34140313270974087a381a35073a4714371a35170314031
private theorem box27686_23_gram274_checked : box27686_23_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram272_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram274_run (by decide +kernel)

def box27686_23_gram272 : Tree 12 := .split 5 0x75a35371a35175a35371 1 7 (-128344129568447) box27686_23_gram273 box27686_23_gram274
private theorem box27686_23_gram272_checked : box27686_23_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram271_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram272_run box27686_23_gram272_left_eq box27686_23_gram272_right_eq box27686_23_gram273_checked box27686_23_gram274_checked

private def box27686_23_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram271_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram275_run0 : Option (Grid 12) := box27686_23_gram275_run0Rows.map Grid.ofRows
private theorem box27686_23_gram275_run0_eq : (box27686_23_gram271_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram275_run0 := by decide +kernel

private theorem box27686_23_gram275_run : box27686_23_gram271_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram275_run0 :=
  box27686_23_gram275_run0_eq

def box27686_23_gram275 : Tree 12 := .close 1 0xa031
private theorem box27686_23_gram275_checked : box27686_23_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram271_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram275_run (by decide +kernel)

def box27686_23_gram271 : Tree 12 := .split 3 0x984084934371 1 10 (174062497049348) box27686_23_gram272 box27686_23_gram275
private theorem box27686_23_gram271_checked : box27686_23_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram265_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram271_run box27686_23_gram271_left_eq box27686_23_gram271_right_eq box27686_23_gram272_checked box27686_23_gram275_checked

def box27686_23_gram265 : Tree 12 := .split 17 0x984084938471974084a798a387a381a380a3a3414031a94087a1a471437197417031 3 7 (7006116209494) box27686_23_gram266 box27686_23_gram271
private theorem box27686_23_gram265_checked : box27686_23_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram263_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram265_run box27686_23_gram265_left_eq box27686_23_gram265_right_eq box27686_23_gram266_checked box27686_23_gram271_checked

def box27686_23_gram263 : Tree 12 := .split 3 0xa03175a381a3 1 7 (-139556790374808) box27686_23_gram264 box27686_23_gram265
private theorem box27686_23_gram263_checked : box27686_23_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram262_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram263_run box27686_23_gram263_left_eq box27686_23_gram263_right_eq box27686_23_gram264_checked box27686_23_gram265_checked

private def box27686_23_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram262_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram276_run0 : Option (Grid 12) := box27686_23_gram276_run0Rows.map Grid.ofRows
private theorem box27686_23_gram276_run0_eq : (box27686_23_gram262_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram276_run0 := by decide +kernel

private theorem box27686_23_gram276_run : box27686_23_gram262_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram276_run0 :=
  box27686_23_gram276_run0_eq

def box27686_23_gram276 : Tree 12 := .close 1 0xa031
private theorem box27686_23_gram276_checked : box27686_23_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram262_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram276_run (by decide +kernel)

def box27686_23_gram262 : Tree 12 := .split 1 0x9173 1 10 (185448702706801) box27686_23_gram263 box27686_23_gram276
private theorem box27686_23_gram262_checked : box27686_23_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram248_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram262_run box27686_23_gram262_left_eq box27686_23_gram262_right_eq box27686_23_gram263_checked box27686_23_gram276_checked

def box27686_23_gram248 : Tree 12 := .split 2 0x43755471 3 7 (-4830060132401) box27686_23_gram249 box27686_23_gram262
private theorem box27686_23_gram248_checked : box27686_23_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram246_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram248_run box27686_23_gram248_left_eq box27686_23_gram248_right_eq box27686_23_gram249_checked box27686_23_gram262_checked

def box27686_23_gram246 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-161982111987531) box27686_23_gram247 box27686_23_gram248
theorem box27686_23_gram246_checked : box27686_23_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram152_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram246_run box27686_23_gram246_left_eq box27686_23_gram246_right_eq box27686_23_gram247_checked box27686_23_gram248_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
