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
private def box27686_16_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram136_right.bind (run row27686Orientation.signs 8 0x437580a35471a03175a1a451a351a931))).map Grid.toRows)
private def box27686_16_gram198_run0 : Option (Grid 12) := box27686_16_gram198_run0Rows.map Grid.ofRows
private theorem box27686_16_gram198_run0_eq : (box27686_16_gram136_right.bind (run row27686Orientation.signs 8 0x437580a35471a03175a1a451a351a931)) = box27686_16_gram198_run0 := by decide +kernel

private theorem box27686_16_gram198_run : box27686_16_gram136_right.bind (run row27686Orientation.signs 8 0x437580a35471a03175a1a451a351a931) = box27686_16_gram198_run0 :=
  box27686_16_gram198_run0_eq

private def box27686_16_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram198_run0 0 0 3 7 (-7946248382199) false).map Grid.toRows)
private def box27686_16_gram198_left : Option (Grid 12) := box27686_16_gram198_leftRows.map Grid.ofRows
private theorem box27686_16_gram198_left_eq : splitChild? row27686Orientation.signs box27686_16_gram198_run0 0 0 3 7 (-7946248382199) false = box27686_16_gram198_left := by decide +kernel

private def box27686_16_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram198_run0 0 0 3 7 (-7946248382199) true).map Grid.toRows)
private def box27686_16_gram198_right : Option (Grid 12) := box27686_16_gram198_rightRows.map Grid.ofRows
private theorem box27686_16_gram198_right_eq : splitChild? row27686Orientation.signs box27686_16_gram198_run0 0 0 3 7 (-7946248382199) true = box27686_16_gram198_right := by decide +kernel

private def box27686_16_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram198_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_16_gram199_run0 : Option (Grid 12) := box27686_16_gram199_run0Rows.map Grid.ofRows
private theorem box27686_16_gram199_run0_eq : (box27686_16_gram198_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_16_gram199_run0 := by decide +kernel

private theorem box27686_16_gram199_run : box27686_16_gram198_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_16_gram199_run0 :=
  box27686_16_gram199_run0_eq

private def box27686_16_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram199_run0 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram199_left : Option (Grid 12) := box27686_16_gram199_leftRows.map Grid.ofRows
private theorem box27686_16_gram199_left_eq : splitChild? row27686Orientation.signs box27686_16_gram199_run0 0 0 1 7 (-137666693116436) false = box27686_16_gram199_left := by decide +kernel

private def box27686_16_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram199_run0 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram199_right : Option (Grid 12) := box27686_16_gram199_rightRows.map Grid.ofRows
private theorem box27686_16_gram199_right_eq : splitChild? row27686Orientation.signs box27686_16_gram199_run0 0 0 1 7 (-137666693116436) true = box27686_16_gram199_right := by decide +kernel

private def box27686_16_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram199_left.bind (run row27686Orientation.signs 25 0x80738793849398409740849391739073809184719870974084a780a3879391739073a041403198709740a471437197417031))).map Grid.toRows)
private def box27686_16_gram200_run0 : Option (Grid 12) := box27686_16_gram200_run0Rows.map Grid.ofRows
private theorem box27686_16_gram200_run0_eq : (box27686_16_gram199_left.bind (run row27686Orientation.signs 25 0x80738793849398409740849391739073809184719870974084a780a3879391739073a041403198709740a471437197417031)) = box27686_16_gram200_run0 := by decide +kernel

private theorem box27686_16_gram200_run : box27686_16_gram199_left.bind (run row27686Orientation.signs 25 0x80738793849398409740849391739073809184719870974084a780a3879391739073a041403198709740a471437197417031) = box27686_16_gram200_run0 :=
  box27686_16_gram200_run0_eq

private def box27686_16_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram200_run0 0 0 1 10 (183840956603773) false).map Grid.toRows)
private def box27686_16_gram200_left : Option (Grid 12) := box27686_16_gram200_leftRows.map Grid.ofRows
private theorem box27686_16_gram200_left_eq : splitChild? row27686Orientation.signs box27686_16_gram200_run0 0 0 1 10 (183840956603773) false = box27686_16_gram200_left := by decide +kernel

private def box27686_16_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram200_run0 0 0 1 10 (183840956603773) true).map Grid.toRows)
private def box27686_16_gram200_right : Option (Grid 12) := box27686_16_gram200_rightRows.map Grid.ofRows
private theorem box27686_16_gram200_right_eq : splitChild? row27686Orientation.signs box27686_16_gram200_run0 0 0 1 10 (183840956603773) true = box27686_16_gram200_right := by decide +kernel

private def box27686_16_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram200_left.bind (run row27686Orientation.signs 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031))).map Grid.toRows)
private def box27686_16_gram201_run0 : Option (Grid 12) := box27686_16_gram201_run0Rows.map Grid.ofRows
private theorem box27686_16_gram201_run0_eq : (box27686_16_gram200_left.bind (run row27686Orientation.signs 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031)) = box27686_16_gram201_run0 := by decide +kernel

private theorem box27686_16_gram201_run : box27686_16_gram200_left.bind (run row27686Orientation.signs 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031) = box27686_16_gram201_run0 :=
  box27686_16_gram201_run0_eq

private def box27686_16_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram201_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram201_left : Option (Grid 12) := box27686_16_gram201_leftRows.map Grid.ofRows
private theorem box27686_16_gram201_left_eq : splitChild? row27686Orientation.signs box27686_16_gram201_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram201_left := by decide +kernel

private def box27686_16_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram201_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram201_right : Option (Grid 12) := box27686_16_gram201_rightRows.map Grid.ofRows
private theorem box27686_16_gram201_right_eq : splitChild? row27686Orientation.signs box27686_16_gram201_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram201_right := by decide +kernel

private def box27686_16_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram201_left.bind (run row27686Orientation.signs 12 0x73a9a9b8a973ba81b198a983978398739173974087a37031))).map Grid.toRows)
private def box27686_16_gram202_run0 : Option (Grid 12) := box27686_16_gram202_run0Rows.map Grid.ofRows
private theorem box27686_16_gram202_run0_eq : (box27686_16_gram201_left.bind (run row27686Orientation.signs 12 0x73a9a9b8a973ba81b198a983978398739173974087a37031)) = box27686_16_gram202_run0 := by decide +kernel

private theorem box27686_16_gram202_run : box27686_16_gram201_left.bind (run row27686Orientation.signs 12 0x73a9a9b8a973ba81b198a983978398739173974087a37031) = box27686_16_gram202_run0 :=
  box27686_16_gram202_run0_eq

def box27686_16_gram202 : Tree 12 := .close 12 0x73a9a9b8a973ba81b198a983978398739173974087a37031
private theorem box27686_16_gram202_checked : box27686_16_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram201_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram202_run (by decide +kernel)

private def box27686_16_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram201_right.bind (run row27686Orientation.signs 32 0xb397b375b7a375a3b793ba81a351b7a8b398b198b37575a38793b193ba83b7839873b573917381735371a3519740b7a8b39887a375a38793b7839873537175317031))).map Grid.toRows)
private def box27686_16_gram203_run0 : Option (Grid 12) := box27686_16_gram203_run0Rows.map Grid.ofRows
private theorem box27686_16_gram203_run0_eq : (box27686_16_gram201_right.bind (run row27686Orientation.signs 32 0xb397b375b7a375a3b793ba81a351b7a8b398b198b37575a38793b193ba83b7839873b573917381735371a3519740b7a8b39887a375a38793b7839873537175317031)) = box27686_16_gram203_run0 := by decide +kernel

private def box27686_16_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram203_run0.bind (run row27686Orientation.signs 1 0xb397))).map Grid.toRows)
private def box27686_16_gram203_run32 : Option (Grid 12) := box27686_16_gram203_run32Rows.map Grid.ofRows
private theorem box27686_16_gram203_run32_eq : (box27686_16_gram203_run0.bind (run row27686Orientation.signs 1 0xb397)) = box27686_16_gram203_run32 := by decide +kernel

private theorem box27686_16_gram203_run : box27686_16_gram201_right.bind (run row27686Orientation.signs 33 0xb397b375b7a375a3b793ba81a351b7a8b398b198b37575a38793b193ba83b7839873b573917381735371a3519740b7a8b39887a375a38793b7839873537175317031) = box27686_16_gram203_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb397b375b7a375a3b793ba81a351b7a8b398b198b37575a38793b193ba83b7839873b573917381735371a3519740b7a8b39887a375a38793b7839873537175317031 box27686_16_gram203_run0_eq (box27686_16_gram203_run32_eq)

def box27686_16_gram203 : Tree 12 := .close 33 0xb397b375b7a375a3b793ba81a351b7a8b398b198b37575a38793b193ba83b7839873b573917381735371a3519740b7a8b39887a375a38793b7839873537175317031
private theorem box27686_16_gram203_checked : box27686_16_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram203_run (by decide +kernel)

def box27686_16_gram201 : Tree 12 := .split 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031 3 7 (-19883711533846) box27686_16_gram202 box27686_16_gram203
private theorem box27686_16_gram201_checked : box27686_16_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram200_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram201_run box27686_16_gram201_left_eq box27686_16_gram201_right_eq box27686_16_gram202_checked box27686_16_gram203_checked

private def box27686_16_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram200_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_16_gram204_run0 : Option (Grid 12) := box27686_16_gram204_run0Rows.map Grid.ofRows
private theorem box27686_16_gram204_run0_eq : (box27686_16_gram200_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_16_gram204_run0 := by decide +kernel

private theorem box27686_16_gram204_run : box27686_16_gram200_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_16_gram204_run0 :=
  box27686_16_gram204_run0_eq

def box27686_16_gram204 : Tree 12 := .close 1 0xa031
private theorem box27686_16_gram204_checked : box27686_16_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram200_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram204_run (by decide +kernel)

def box27686_16_gram200 : Tree 12 := .split 25 0x80738793849398409740849391739073809184719870974084a780a3879391739073a041403198709740a471437197417031 1 10 (183840956603773) box27686_16_gram201 box27686_16_gram204
private theorem box27686_16_gram200_checked : box27686_16_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram200_run box27686_16_gram200_left_eq box27686_16_gram200_right_eq box27686_16_gram201_checked box27686_16_gram204_checked

private def box27686_16_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram199_right.bind (run row27686Orientation.signs 14 0x87939871504191735471a940974075a1a4714031a073437197417031))).map Grid.toRows)
private def box27686_16_gram205_run0 : Option (Grid 12) := box27686_16_gram205_run0Rows.map Grid.ofRows
private theorem box27686_16_gram205_run0_eq : (box27686_16_gram199_right.bind (run row27686Orientation.signs 14 0x87939871504191735471a940974075a1a4714031a073437197417031)) = box27686_16_gram205_run0 := by decide +kernel

private theorem box27686_16_gram205_run : box27686_16_gram199_right.bind (run row27686Orientation.signs 14 0x87939871504191735471a940974075a1a4714031a073437197417031) = box27686_16_gram205_run0 :=
  box27686_16_gram205_run0_eq

private def box27686_16_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram205_run0 0 0 1 10 (180209288233961) false).map Grid.toRows)
private def box27686_16_gram205_left : Option (Grid 12) := box27686_16_gram205_leftRows.map Grid.ofRows
private theorem box27686_16_gram205_left_eq : splitChild? row27686Orientation.signs box27686_16_gram205_run0 0 0 1 10 (180209288233961) false = box27686_16_gram205_left := by decide +kernel

private def box27686_16_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram205_run0 0 0 1 10 (180209288233961) true).map Grid.toRows)
private def box27686_16_gram205_right : Option (Grid 12) := box27686_16_gram205_rightRows.map Grid.ofRows
private theorem box27686_16_gram205_right_eq : splitChild? row27686Orientation.signs box27686_16_gram205_run0 0 0 1 10 (180209288233961) true = box27686_16_gram205_right := by decide +kernel

private def box27686_16_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram205_left.bind (run row27686Orientation.signs 10 0x984080a384938471a341a04184a775a1a471a051))).map Grid.toRows)
private def box27686_16_gram206_run0 : Option (Grid 12) := box27686_16_gram206_run0Rows.map Grid.ofRows
private theorem box27686_16_gram206_run0_eq : (box27686_16_gram205_left.bind (run row27686Orientation.signs 10 0x984080a384938471a341a04184a775a1a471a051)) = box27686_16_gram206_run0 := by decide +kernel

private theorem box27686_16_gram206_run : box27686_16_gram205_left.bind (run row27686Orientation.signs 10 0x984080a384938471a341a04184a775a1a471a051) = box27686_16_gram206_run0 :=
  box27686_16_gram206_run0_eq

private def box27686_16_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram206_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram206_left : Option (Grid 12) := box27686_16_gram206_leftRows.map Grid.ofRows
private theorem box27686_16_gram206_left_eq : splitChild? row27686Orientation.signs box27686_16_gram206_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram206_left := by decide +kernel

private def box27686_16_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram206_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram206_right : Option (Grid 12) := box27686_16_gram206_rightRows.map Grid.ofRows
private theorem box27686_16_gram206_right_eq : splitChild? row27686Orientation.signs box27686_16_gram206_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram206_right := by decide +kernel

private def box27686_16_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram206_left.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a380a3b573a341a4909140b3a9a9b8b7a8b375b7839083b57381738091ba81b781b7a8b1988793b193ba83a973b39898739173a341a0414031974087a375a3a37143717031))).map Grid.toRows)
private def box27686_16_gram207_run0 : Option (Grid 12) := box27686_16_gram207_run0Rows.map Grid.ofRows
private theorem box27686_16_gram207_run0_eq : (box27686_16_gram206_left.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a380a3b573a341a4909140b3a9a9b8b7a8b375b7839083b57381738091ba81b781b7a8b1988793b193ba83a973b39898739173a341a0414031974087a375a3a37143717031)) = box27686_16_gram207_run0 := by decide +kernel

private def box27686_16_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram207_run0.bind (run row27686Orientation.signs 7 0x803181b9b1a5917497a380a3b573))).map Grid.toRows)
private def box27686_16_gram207_run32 : Option (Grid 12) := box27686_16_gram207_run32Rows.map Grid.ofRows
private theorem box27686_16_gram207_run32_eq : (box27686_16_gram207_run0.bind (run row27686Orientation.signs 7 0x803181b9b1a5917497a380a3b573)) = box27686_16_gram207_run32 := by decide +kernel

private theorem box27686_16_gram207_run : box27686_16_gram206_left.bind (run row27686Orientation.signs 39 0x803181b9b1a5917497a380a3b573a341a4909140b3a9a9b8b7a8b375b7839083b57381738091ba81b781b7a8b1988793b193ba83a973b39898739173a341a0414031974087a375a3a37143717031) = box27686_16_gram207_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x803181b9b1a5917497a380a3b573a341a4909140b3a9a9b8b7a8b375b7839083b57381738091ba81b781b7a8b1988793b193ba83a973b39898739173a341a0414031974087a375a3a37143717031 box27686_16_gram207_run0_eq (box27686_16_gram207_run32_eq)

def box27686_16_gram207 : Tree 12 := .close 39 0x803181b9b1a5917497a380a3b573a341a4909140b3a9a9b8b7a8b375b7839083b57381738091ba81b781b7a8b1988793b193ba83a973b39898739173a341a0414031974087a375a3a37143717031
private theorem box27686_16_gram207_checked : box27686_16_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram206_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram207_run (by decide +kernel)

private def box27686_16_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram206_right.bind (run row27686Orientation.signs 32 0xa15353a25372a152a251a341a4903270a9b852b6b265709497a390839873b573b273a273527321738091ba81b781a341a4903270a9b8b7a8b198b39752b6b3757094917497a387a390a3b783b5738173ba81b781a341a490b3a9a9b8b7a8b398b1988793a9739873ba819740b198b193987391738173907397409140b3988793978398739073974087a390737031))).map Grid.toRows)
private def box27686_16_gram208_run0 : Option (Grid 12) := box27686_16_gram208_run0Rows.map Grid.ofRows
private theorem box27686_16_gram208_run0_eq : (box27686_16_gram206_right.bind (run row27686Orientation.signs 32 0xa15353a25372a152a251a341a4903270a9b852b6b265709497a390839873b573b273a273527321738091ba81b781a341a4903270a9b8b7a8b198b39752b6b3757094917497a387a390a3b783b5738173ba81b781a341a490b3a9a9b8b7a8b398b1988793a9739873ba819740b198b193987391738173907397409140b3988793978398739073974087a390737031)) = box27686_16_gram208_run0 := by decide +kernel

private def box27686_16_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram208_run0.bind (run row27686Orientation.signs 32 0xa15353a25372a152a251a341a4903270a9b852b6b265709497a390839873b573b273a273527321738091ba81b781a341a4903270a9b8b7a8b198b39752b6b3757094917497a387a390a3b783b573))).map Grid.toRows)
private def box27686_16_gram208_run32 : Option (Grid 12) := box27686_16_gram208_run32Rows.map Grid.ofRows
private theorem box27686_16_gram208_run32_eq : (box27686_16_gram208_run0.bind (run row27686Orientation.signs 32 0xa15353a25372a152a251a341a4903270a9b852b6b265709497a390839873b573b273a273527321738091ba81b781a341a4903270a9b8b7a8b198b39752b6b3757094917497a387a390a3b783b573)) = box27686_16_gram208_run32 := by decide +kernel

private def box27686_16_gram208_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram208_run32.bind (run row27686Orientation.signs 7 0xa15353a25372a152a251a341a490))).map Grid.toRows)
private def box27686_16_gram208_run64 : Option (Grid 12) := box27686_16_gram208_run64Rows.map Grid.ofRows
private theorem box27686_16_gram208_run64_eq : (box27686_16_gram208_run32.bind (run row27686Orientation.signs 7 0xa15353a25372a152a251a341a490)) = box27686_16_gram208_run64 := by decide +kernel

private theorem box27686_16_gram208_run : box27686_16_gram206_right.bind (run row27686Orientation.signs 71 0xa15353a25372a152a251a341a4903270a9b852b6b265709497a390839873b573b273a273527321738091ba81b781a341a4903270a9b8b7a8b198b39752b6b3757094917497a387a390a3b783b5738173ba81b781a341a490b3a9a9b8b7a8b398b1988793a9739873ba819740b198b193987391738173907397409140b3988793978398739073974087a390737031) = box27686_16_gram208_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xa15353a25372a152a251a341a4903270a9b852b6b265709497a390839873b573b273a273527321738091ba81b781a341a4903270a9b8b7a8b198b39752b6b3757094917497a387a390a3b783b5738173ba81b781a341a490b3a9a9b8b7a8b398b1988793a9739873ba819740b198b193987391738173907397409140b3988793978398739073974087a390737031 box27686_16_gram208_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xa15353a25372a152a251a341a4903270a9b852b6b265709497a390839873b573b273a273527321738091ba81b781a341a4903270a9b8b7a8b198b39752b6b3757094917497a387a390a3b783b573 box27686_16_gram208_run32_eq (box27686_16_gram208_run64_eq))

def box27686_16_gram208 : Tree 12 := .close 71 0xa15353a25372a152a251a341a4903270a9b852b6b265709497a390839873b573b273a273527321738091ba81b781a341a4903270a9b8b7a8b198b39752b6b3757094917497a387a390a3b783b5738173ba81b781a341a490b3a9a9b8b7a8b398b1988793a9739873ba819740b198b193987391738173907397409140b3988793978398739073974087a390737031
private theorem box27686_16_gram208_checked : box27686_16_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram206_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram208_run (by decide +kernel)

def box27686_16_gram206 : Tree 12 := .split 10 0x984080a384938471a341a04184a775a1a471a051 3 7 (-19883711533846) box27686_16_gram207 box27686_16_gram208
private theorem box27686_16_gram206_checked : box27686_16_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram205_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram206_run box27686_16_gram206_left_eq box27686_16_gram206_right_eq box27686_16_gram207_checked box27686_16_gram208_checked

private def box27686_16_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram205_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_16_gram209_run0 : Option (Grid 12) := box27686_16_gram209_run0Rows.map Grid.ofRows
private theorem box27686_16_gram209_run0_eq : (box27686_16_gram205_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_16_gram209_run0 := by decide +kernel

private theorem box27686_16_gram209_run : box27686_16_gram205_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_16_gram209_run0 :=
  box27686_16_gram209_run0_eq

def box27686_16_gram209 : Tree 12 := .close 1 0xa031
private theorem box27686_16_gram209_checked : box27686_16_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram205_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram209_run (by decide +kernel)

def box27686_16_gram205 : Tree 12 := .split 14 0x87939871504191735471a940974075a1a4714031a073437197417031 1 10 (180209288233961) box27686_16_gram206 box27686_16_gram209
private theorem box27686_16_gram205_checked : box27686_16_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram205_run box27686_16_gram205_left_eq box27686_16_gram205_right_eq box27686_16_gram206_checked box27686_16_gram209_checked

def box27686_16_gram199 : Tree 12 := .split 1 0x87a3 1 7 (-137666693116436) box27686_16_gram200 box27686_16_gram205
private theorem box27686_16_gram199_checked : box27686_16_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram199_run box27686_16_gram199_left_eq box27686_16_gram199_right_eq box27686_16_gram200_checked box27686_16_gram205_checked

private def box27686_16_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram198_right.bind (run row27686Orientation.signs 3 0x954187a375a3))).map Grid.toRows)
private def box27686_16_gram210_run0 : Option (Grid 12) := box27686_16_gram210_run0Rows.map Grid.ofRows
private theorem box27686_16_gram210_run0_eq : (box27686_16_gram198_right.bind (run row27686Orientation.signs 3 0x954187a375a3)) = box27686_16_gram210_run0 := by decide +kernel

private theorem box27686_16_gram210_run : box27686_16_gram198_right.bind (run row27686Orientation.signs 3 0x954187a375a3) = box27686_16_gram210_run0 :=
  box27686_16_gram210_run0_eq

private def box27686_16_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram210_run0 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram210_left : Option (Grid 12) := box27686_16_gram210_leftRows.map Grid.ofRows
private theorem box27686_16_gram210_left_eq : splitChild? row27686Orientation.signs box27686_16_gram210_run0 0 0 1 7 (-137666693116436) false = box27686_16_gram210_left := by decide +kernel

private def box27686_16_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram210_run0 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram210_right : Option (Grid 12) := box27686_16_gram210_rightRows.map Grid.ofRows
private theorem box27686_16_gram210_right_eq : splitChild? row27686Orientation.signs box27686_16_gram210_run0 0 0 1 7 (-137666693116436) true = box27686_16_gram210_right := by decide +kernel

private def box27686_16_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram210_left.bind (run row27686Orientation.signs 32 0x8573875385b995b885a787a387939873b5739573857373519740b7a8b398a37587a375a38793b78398739073a3517031537173514031984084a7a475437587a375a380a387938493a073a351987097408073547153714371974175317031))).map Grid.toRows)
private def box27686_16_gram211_run0 : Option (Grid 12) := box27686_16_gram211_run0Rows.map Grid.ofRows
private theorem box27686_16_gram211_run0_eq : (box27686_16_gram210_left.bind (run row27686Orientation.signs 32 0x8573875385b995b885a787a387939873b5739573857373519740b7a8b398a37587a375a38793b78398739073a3517031537173514031984084a7a475437587a375a380a387938493a073a351987097408073547153714371974175317031)) = box27686_16_gram211_run0 := by decide +kernel

private def box27686_16_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram211_run0.bind (run row27686Orientation.signs 15 0x8573875385b995b885a787a387939873b5739573857373519740b7a8b398))).map Grid.toRows)
private def box27686_16_gram211_run32 : Option (Grid 12) := box27686_16_gram211_run32Rows.map Grid.ofRows
private theorem box27686_16_gram211_run32_eq : (box27686_16_gram211_run0.bind (run row27686Orientation.signs 15 0x8573875385b995b885a787a387939873b5739573857373519740b7a8b398)) = box27686_16_gram211_run32 := by decide +kernel

private theorem box27686_16_gram211_run : box27686_16_gram210_left.bind (run row27686Orientation.signs 47 0x8573875385b995b885a787a387939873b5739573857373519740b7a8b398a37587a375a38793b78398739073a3517031537173514031984084a7a475437587a375a380a387938493a073a351987097408073547153714371974175317031) = box27686_16_gram211_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x8573875385b995b885a787a387939873b5739573857373519740b7a8b398a37587a375a38793b78398739073a3517031537173514031984084a7a475437587a375a380a387938493a073a351987097408073547153714371974175317031 box27686_16_gram211_run0_eq (box27686_16_gram211_run32_eq)

def box27686_16_gram211 : Tree 12 := .close 47 0x8573875385b995b885a787a387939873b5739573857373519740b7a8b398a37587a375a38793b78398739073a3517031537173514031984084a7a475437587a375a380a387938493a073a351987097408073547153714371974175317031
private theorem box27686_16_gram211_checked : box27686_16_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram210_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram211_run (by decide +kernel)

private def box27686_16_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram210_right.bind (run row27686Orientation.signs 5 0x40315073437197417031))).map Grid.toRows)
private def box27686_16_gram212_run0 : Option (Grid 12) := box27686_16_gram212_run0Rows.map Grid.ofRows
private theorem box27686_16_gram212_run0_eq : (box27686_16_gram210_right.bind (run row27686Orientation.signs 5 0x40315073437197417031)) = box27686_16_gram212_run0 := by decide +kernel

private theorem box27686_16_gram212_run : box27686_16_gram210_right.bind (run row27686Orientation.signs 5 0x40315073437197417031) = box27686_16_gram212_run0 :=
  box27686_16_gram212_run0_eq

private def box27686_16_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram212_run0 0 0 1 10 (181204432938726) false).map Grid.toRows)
private def box27686_16_gram212_left : Option (Grid 12) := box27686_16_gram212_leftRows.map Grid.ofRows
private theorem box27686_16_gram212_left_eq : splitChild? row27686Orientation.signs box27686_16_gram212_run0 0 0 1 10 (181204432938726) false = box27686_16_gram212_left := by decide +kernel

private def box27686_16_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram212_run0 0 0 1 10 (181204432938726) true).map Grid.toRows)
private def box27686_16_gram212_right : Option (Grid 12) := box27686_16_gram212_rightRows.map Grid.ofRows
private theorem box27686_16_gram212_right_eq : splitChild? row27686Orientation.signs box27686_16_gram212_run0 0 0 1 10 (181204432938726) true = box27686_16_gram212_right := by decide +kernel

private def box27686_16_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram212_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram213_run0 : Option (Grid 12) := box27686_16_gram213_run0Rows.map Grid.ofRows
private theorem box27686_16_gram213_run0_eq : (box27686_16_gram212_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a341)) = box27686_16_gram213_run0 := by decide +kernel

private theorem box27686_16_gram213_run : box27686_16_gram212_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a341) = box27686_16_gram213_run0 :=
  box27686_16_gram213_run0_eq

private def box27686_16_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram213_run0 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram213_left : Option (Grid 12) := box27686_16_gram213_leftRows.map Grid.ofRows
private theorem box27686_16_gram213_left_eq : splitChild? row27686Orientation.signs box27686_16_gram213_run0 0 0 3 7 (3991214769448) false = box27686_16_gram213_left := by decide +kernel

private def box27686_16_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram213_run0 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram213_right : Option (Grid 12) := box27686_16_gram213_rightRows.map Grid.ofRows
private theorem box27686_16_gram213_right_eq : splitChild? row27686Orientation.signs box27686_16_gram213_run0 0 0 3 7 (3991214769448) true = box27686_16_gram213_right := by decide +kernel

private def box27686_16_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram213_left.bind (run row27686Orientation.signs 21 0xb783b3988793987398409740847184a787a387938073a34140319840974084a787a38493807343717031))).map Grid.toRows)
private def box27686_16_gram214_run0 : Option (Grid 12) := box27686_16_gram214_run0Rows.map Grid.ofRows
private theorem box27686_16_gram214_run0_eq : (box27686_16_gram213_left.bind (run row27686Orientation.signs 21 0xb783b3988793987398409740847184a787a387938073a34140319840974084a787a38493807343717031)) = box27686_16_gram214_run0 := by decide +kernel

private theorem box27686_16_gram214_run : box27686_16_gram213_left.bind (run row27686Orientation.signs 21 0xb783b3988793987398409740847184a787a387938073a34140319840974084a787a38493807343717031) = box27686_16_gram214_run0 :=
  box27686_16_gram214_run0_eq

private def box27686_16_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram214_run0 0 0 1 7 (-126123127244602) false).map Grid.toRows)
private def box27686_16_gram214_left : Option (Grid 12) := box27686_16_gram214_leftRows.map Grid.ofRows
private theorem box27686_16_gram214_left_eq : splitChild? row27686Orientation.signs box27686_16_gram214_run0 0 0 1 7 (-126123127244602) false = box27686_16_gram214_left := by decide +kernel

private def box27686_16_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram214_run0 0 0 1 7 (-126123127244602) true).map Grid.toRows)
private def box27686_16_gram214_right : Option (Grid 12) := box27686_16_gram214_rightRows.map Grid.ofRows
private theorem box27686_16_gram214_right_eq : splitChild? row27686Orientation.signs box27686_16_gram214_run0 0 0 1 7 (-126123127244602) true = box27686_16_gram214_right := by decide +kernel

private def box27686_16_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram214_left.bind (run row27686Orientation.signs 32 0xb873b753875385b975b9b3a9a9b895b8b7a8b5a8ba9875a38793a983a973987395738573ba818571a3519740b19881a78793b193978398739173907353714031974087a375a3a371537143717031))).map Grid.toRows)
private def box27686_16_gram215_run0 : Option (Grid 12) := box27686_16_gram215_run0Rows.map Grid.ofRows
private theorem box27686_16_gram215_run0_eq : (box27686_16_gram214_left.bind (run row27686Orientation.signs 32 0xb873b753875385b975b9b3a9a9b895b8b7a8b5a8ba9875a38793a983a973987395738573ba818571a3519740b19881a78793b193978398739173907353714031974087a375a3a371537143717031)) = box27686_16_gram215_run0 := by decide +kernel

private def box27686_16_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram215_run0.bind (run row27686Orientation.signs 7 0xb873b753875385b975b9b3a9a9b8))).map Grid.toRows)
private def box27686_16_gram215_run32 : Option (Grid 12) := box27686_16_gram215_run32Rows.map Grid.ofRows
private theorem box27686_16_gram215_run32_eq : (box27686_16_gram215_run0.bind (run row27686Orientation.signs 7 0xb873b753875385b975b9b3a9a9b8)) = box27686_16_gram215_run32 := by decide +kernel

private theorem box27686_16_gram215_run : box27686_16_gram214_left.bind (run row27686Orientation.signs 39 0xb873b753875385b975b9b3a9a9b895b8b7a8b5a8ba9875a38793a983a973987395738573ba818571a3519740b19881a78793b193978398739173907353714031974087a375a3a371537143717031) = box27686_16_gram215_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb873b753875385b975b9b3a9a9b895b8b7a8b5a8ba9875a38793a983a973987395738573ba818571a3519740b19881a78793b193978398739173907353714031974087a375a3a371537143717031 box27686_16_gram215_run0_eq (box27686_16_gram215_run32_eq)

def box27686_16_gram215 : Tree 12 := .close 39 0xb873b753875385b975b9b3a9a9b895b8b7a8b5a8ba9875a38793a983a973987395738573ba818571a3519740b19881a78793b193978398739173907353714031974087a375a3a371537143717031
private theorem box27686_16_gram215_checked : box27686_16_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram214_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram215_run (by decide +kernel)

private def box27686_16_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram214_right.bind (run row27686Orientation.signs 32 0xb793b753b562b3a9a9b8b7a8b2a852b6b375b265b2a3b5738273b732ba81b781b7a8b398b198b375b2658793b193ba83b783a9739873b5735273917381739740b7a8b39875a387939873a2739073ba81537140313270974087a375a3b19391738173a37143717031))).map Grid.toRows)
private def box27686_16_gram216_run0 : Option (Grid 12) := box27686_16_gram216_run0Rows.map Grid.ofRows
private theorem box27686_16_gram216_run0_eq : (box27686_16_gram214_right.bind (run row27686Orientation.signs 32 0xb793b753b562b3a9a9b8b7a8b2a852b6b375b265b2a3b5738273b732ba81b781b7a8b398b198b375b2658793b193ba83b783a9739873b5735273917381739740b7a8b39875a387939873a2739073ba81537140313270974087a375a3b19391738173a37143717031)) = box27686_16_gram216_run0 := by decide +kernel

private def box27686_16_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram216_run0.bind (run row27686Orientation.signs 20 0xb793b753b562b3a9a9b8b7a8b2a852b6b375b265b2a3b5738273b732ba81b781b7a8b398b198b375))).map Grid.toRows)
private def box27686_16_gram216_run32 : Option (Grid 12) := box27686_16_gram216_run32Rows.map Grid.ofRows
private theorem box27686_16_gram216_run32_eq : (box27686_16_gram216_run0.bind (run row27686Orientation.signs 20 0xb793b753b562b3a9a9b8b7a8b2a852b6b375b265b2a3b5738273b732ba81b781b7a8b398b198b375)) = box27686_16_gram216_run32 := by decide +kernel

private theorem box27686_16_gram216_run : box27686_16_gram214_right.bind (run row27686Orientation.signs 52 0xb793b753b562b3a9a9b8b7a8b2a852b6b375b265b2a3b5738273b732ba81b781b7a8b398b198b375b2658793b193ba83b783a9739873b5735273917381739740b7a8b39875a387939873a2739073ba81537140313270974087a375a3b19391738173a37143717031) = box27686_16_gram216_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb793b753b562b3a9a9b8b7a8b2a852b6b375b265b2a3b5738273b732ba81b781b7a8b398b198b375b2658793b193ba83b783a9739873b5735273917381739740b7a8b39875a387939873a2739073ba81537140313270974087a375a3b19391738173a37143717031 box27686_16_gram216_run0_eq (box27686_16_gram216_run32_eq)

def box27686_16_gram216 : Tree 12 := .close 52 0xb793b753b562b3a9a9b8b7a8b2a852b6b375b265b2a3b5738273b732ba81b781b7a8b398b198b375b2658793b193ba83b783a9739873b5735273917381739740b7a8b39875a387939873a2739073ba81537140313270974087a375a3b19391738173a37143717031
private theorem box27686_16_gram216_checked : box27686_16_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram214_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram216_run (by decide +kernel)

def box27686_16_gram214 : Tree 12 := .split 21 0xb783b3988793987398409740847184a787a387938073a34140319840974084a787a38493807343717031 1 7 (-126123127244602) box27686_16_gram215 box27686_16_gram216
private theorem box27686_16_gram214_checked : box27686_16_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram213_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram214_run box27686_16_gram214_left_eq box27686_16_gram214_right_eq box27686_16_gram215_checked box27686_16_gram216_checked

private def box27686_16_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram213_right.bind (run row27686Orientation.signs 12 0x9840847184a7879384939840974084a787a3849380737031))).map Grid.toRows)
private def box27686_16_gram217_run0 : Option (Grid 12) := box27686_16_gram217_run0Rows.map Grid.ofRows
private theorem box27686_16_gram217_run0_eq : (box27686_16_gram213_right.bind (run row27686Orientation.signs 12 0x9840847184a7879384939840974084a787a3849380737031)) = box27686_16_gram217_run0 := by decide +kernel

private theorem box27686_16_gram217_run : box27686_16_gram213_right.bind (run row27686Orientation.signs 12 0x9840847184a7879384939840974084a787a3849380737031) = box27686_16_gram217_run0 :=
  box27686_16_gram217_run0_eq

private def box27686_16_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram217_run0 0 0 1 7 (-126123127244602) false).map Grid.toRows)
private def box27686_16_gram217_left : Option (Grid 12) := box27686_16_gram217_leftRows.map Grid.ofRows
private theorem box27686_16_gram217_left_eq : splitChild? row27686Orientation.signs box27686_16_gram217_run0 0 0 1 7 (-126123127244602) false = box27686_16_gram217_left := by decide +kernel

private def box27686_16_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram217_run0 0 0 1 7 (-126123127244602) true).map Grid.toRows)
private def box27686_16_gram217_right : Option (Grid 12) := box27686_16_gram217_rightRows.map Grid.ofRows
private theorem box27686_16_gram217_right_eq : splitChild? row27686Orientation.signs box27686_16_gram217_run0 0 0 1 7 (-126123127244602) true = box27686_16_gram217_right := by decide +kernel

private def box27686_16_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram217_left.bind (run row27686Orientation.signs 24 0x85b995b885a775a387939873b5739573857353719740b7a8b39887a375a38793b7839873a34140319740437175317031))).map Grid.toRows)
private def box27686_16_gram218_run0 : Option (Grid 12) := box27686_16_gram218_run0Rows.map Grid.ofRows
private theorem box27686_16_gram218_run0_eq : (box27686_16_gram217_left.bind (run row27686Orientation.signs 24 0x85b995b885a775a387939873b5739573857353719740b7a8b39887a375a38793b7839873a34140319740437175317031)) = box27686_16_gram218_run0 := by decide +kernel

private theorem box27686_16_gram218_run : box27686_16_gram217_left.bind (run row27686Orientation.signs 24 0x85b995b885a775a387939873b5739573857353719740b7a8b39887a375a38793b7839873a34140319740437175317031) = box27686_16_gram218_run0 :=
  box27686_16_gram218_run0_eq

def box27686_16_gram218 : Tree 12 := .close 24 0x85b995b885a775a387939873b5739573857353719740b7a8b39887a375a38793b7839873a34140319740437175317031
private theorem box27686_16_gram218_checked : box27686_16_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram217_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram218_run (by decide +kernel)

private def box27686_16_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram217_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93a973b573b732ba81b7a8b198b375b265b193ba83b783b5735273b7a8b3988793ba83b78398739740b39887a375a38793a9839873a273917390735371a34140313270974087a375a3a471a37143717031))).map Grid.toRows)
private def box27686_16_gram219_run0 : Option (Grid 12) := box27686_16_gram219_run0Rows.map Grid.ofRows
private theorem box27686_16_gram219_run0_eq : (box27686_16_gram217_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93a973b573b732ba81b7a8b198b375b265b193ba83b783b5735273b7a8b3988793ba83b78398739740b39887a375a38793a9839873a273917390735371a34140313270974087a375a3a471a37143717031)) = box27686_16_gram219_run0 := by decide +kernel

private def box27686_16_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram219_run0.bind (run row27686Orientation.signs 11 0x52b6b2a3ba93a973b573b732ba81b7a8b198b375b265))).map Grid.toRows)
private def box27686_16_gram219_run32 : Option (Grid 12) := box27686_16_gram219_run32Rows.map Grid.ofRows
private theorem box27686_16_gram219_run32_eq : (box27686_16_gram219_run0.bind (run row27686Orientation.signs 11 0x52b6b2a3ba93a973b573b732ba81b7a8b198b375b265)) = box27686_16_gram219_run32 := by decide +kernel

private theorem box27686_16_gram219_run : box27686_16_gram217_right.bind (run row27686Orientation.signs 43 0x52b6b2a3ba93a973b573b732ba81b7a8b198b375b265b193ba83b783b5735273b7a8b3988793ba83b78398739740b39887a375a38793a9839873a273917390735371a34140313270974087a375a3a471a37143717031) = box27686_16_gram219_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b2a3ba93a973b573b732ba81b7a8b198b375b265b193ba83b783b5735273b7a8b3988793ba83b78398739740b39887a375a38793a9839873a273917390735371a34140313270974087a375a3a471a37143717031 box27686_16_gram219_run0_eq (box27686_16_gram219_run32_eq)

def box27686_16_gram219 : Tree 12 := .close 43 0x52b6b2a3ba93a973b573b732ba81b7a8b198b375b265b193ba83b783b5735273b7a8b3988793ba83b78398739740b39887a375a38793a9839873a273917390735371a34140313270974087a375a3a471a37143717031
private theorem box27686_16_gram219_checked : box27686_16_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram217_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram219_run (by decide +kernel)

def box27686_16_gram217 : Tree 12 := .split 12 0x9840847184a7879384939840974084a787a3849380737031 1 7 (-126123127244602) box27686_16_gram218 box27686_16_gram219
private theorem box27686_16_gram217_checked : box27686_16_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram213_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram217_run box27686_16_gram217_left_eq box27686_16_gram217_right_eq box27686_16_gram218_checked box27686_16_gram219_checked

def box27686_16_gram213 : Tree 12 := .split 6 0x98a3a94087a1a471a051a341 3 7 (3991214769448) box27686_16_gram214 box27686_16_gram217
private theorem box27686_16_gram213_checked : box27686_16_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram212_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram213_run box27686_16_gram213_left_eq box27686_16_gram213_right_eq box27686_16_gram214_checked box27686_16_gram217_checked

private def box27686_16_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram212_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_16_gram220_run0 : Option (Grid 12) := box27686_16_gram220_run0Rows.map Grid.ofRows
private theorem box27686_16_gram220_run0_eq : (box27686_16_gram212_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_16_gram220_run0 := by decide +kernel

private theorem box27686_16_gram220_run : box27686_16_gram212_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_16_gram220_run0 :=
  box27686_16_gram220_run0_eq

def box27686_16_gram220 : Tree 12 := .close 1 0xa031
private theorem box27686_16_gram220_checked : box27686_16_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram212_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram220_run (by decide +kernel)

def box27686_16_gram212 : Tree 12 := .split 5 0x40315073437197417031 1 10 (181204432938726) box27686_16_gram213 box27686_16_gram220
private theorem box27686_16_gram212_checked : box27686_16_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram210_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram212_run box27686_16_gram212_left_eq box27686_16_gram212_right_eq box27686_16_gram213_checked box27686_16_gram220_checked

def box27686_16_gram210 : Tree 12 := .split 3 0x954187a375a3 1 7 (-137666693116436) box27686_16_gram211 box27686_16_gram212
private theorem box27686_16_gram210_checked : box27686_16_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram198_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram210_run box27686_16_gram210_left_eq box27686_16_gram210_right_eq box27686_16_gram211_checked box27686_16_gram212_checked

def box27686_16_gram198 : Tree 12 := .split 8 0x437580a35471a03175a1a451a351a931 3 7 (-7946248382199) box27686_16_gram199 box27686_16_gram210
theorem box27686_16_gram198_checked : box27686_16_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram198_run box27686_16_gram198_left_eq box27686_16_gram198_right_eq box27686_16_gram199_checked box27686_16_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
