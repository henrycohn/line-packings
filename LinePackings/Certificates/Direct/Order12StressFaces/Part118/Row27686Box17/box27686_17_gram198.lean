module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram136_right.bind (run row27686Orientation.signs 7 0x437580a35471a03175a1a351a931))).map Grid.toRows)
private def box27686_17_gram198_run0 : Option (Grid 12) := box27686_17_gram198_run0Rows.map Grid.ofRows
private theorem box27686_17_gram198_run0_eq : (box27686_17_gram136_right.bind (run row27686Orientation.signs 7 0x437580a35471a03175a1a351a931)) = box27686_17_gram198_run0 := by decide +kernel

private theorem box27686_17_gram198_run : box27686_17_gram136_right.bind (run row27686Orientation.signs 7 0x437580a35471a03175a1a351a931) = box27686_17_gram198_run0 :=
  box27686_17_gram198_run0_eq

private def box27686_17_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram198_run0 0 0 3 7 (-7504690975634) false).map Grid.toRows)
private def box27686_17_gram198_left : Option (Grid 12) := box27686_17_gram198_leftRows.map Grid.ofRows
private theorem box27686_17_gram198_left_eq : splitChild? row27686Orientation.signs box27686_17_gram198_run0 0 0 3 7 (-7504690975634) false = box27686_17_gram198_left := by decide +kernel

private def box27686_17_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram198_run0 0 0 3 7 (-7504690975634) true).map Grid.toRows)
private def box27686_17_gram198_right : Option (Grid 12) := box27686_17_gram198_rightRows.map Grid.ofRows
private theorem box27686_17_gram198_right_eq : splitChild? row27686Orientation.signs box27686_17_gram198_run0 0 0 3 7 (-7504690975634) true = box27686_17_gram198_right := by decide +kernel

private def box27686_17_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram198_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_17_gram199_run0 : Option (Grid 12) := box27686_17_gram199_run0Rows.map Grid.ofRows
private theorem box27686_17_gram199_run0_eq : (box27686_17_gram198_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_17_gram199_run0 := by decide +kernel

private theorem box27686_17_gram199_run : box27686_17_gram198_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_17_gram199_run0 :=
  box27686_17_gram199_run0_eq

private def box27686_17_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram199_run0 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram199_left : Option (Grid 12) := box27686_17_gram199_leftRows.map Grid.ofRows
private theorem box27686_17_gram199_left_eq : splitChild? row27686Orientation.signs box27686_17_gram199_run0 0 0 1 7 (-137985745758452) false = box27686_17_gram199_left := by decide +kernel

private def box27686_17_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram199_run0 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram199_right : Option (Grid 12) := box27686_17_gram199_rightRows.map Grid.ofRows
private theorem box27686_17_gram199_right_eq : splitChild? row27686Orientation.signs box27686_17_gram199_run0 0 0 1 7 (-137985745758452) true = box27686_17_gram199_right := by decide +kernel

private def box27686_17_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram199_left.bind (run row27686Orientation.signs 24 0x807387938493984097409173907380738471974084a780a3879384939073a451a041403198709740a471437197417031))).map Grid.toRows)
private def box27686_17_gram200_run0 : Option (Grid 12) := box27686_17_gram200_run0Rows.map Grid.ofRows
private theorem box27686_17_gram200_run0_eq : (box27686_17_gram199_left.bind (run row27686Orientation.signs 24 0x807387938493984097409173907380738471974084a780a3879384939073a451a041403198709740a471437197417031)) = box27686_17_gram200_run0 := by decide +kernel

private theorem box27686_17_gram200_run : box27686_17_gram199_left.bind (run row27686Orientation.signs 24 0x807387938493984097409173907380738471974084a780a3879384939073a451a041403198709740a471437197417031) = box27686_17_gram200_run0 :=
  box27686_17_gram200_run0_eq

private def box27686_17_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram200_run0 0 0 1 10 (183922015331758) false).map Grid.toRows)
private def box27686_17_gram200_left : Option (Grid 12) := box27686_17_gram200_leftRows.map Grid.ofRows
private theorem box27686_17_gram200_left_eq : splitChild? row27686Orientation.signs box27686_17_gram200_run0 0 0 1 10 (183922015331758) false = box27686_17_gram200_left := by decide +kernel

private def box27686_17_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram200_run0 0 0 1 10 (183922015331758) true).map Grid.toRows)
private def box27686_17_gram200_right : Option (Grid 12) := box27686_17_gram200_rightRows.map Grid.ofRows
private theorem box27686_17_gram200_right_eq : splitChild? row27686Orientation.signs box27686_17_gram200_run0 0 0 1 10 (183922015331758) true = box27686_17_gram200_right := by decide +kernel

private def box27686_17_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram200_left.bind (run row27686Orientation.signs 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031))).map Grid.toRows)
private def box27686_17_gram201_run0 : Option (Grid 12) := box27686_17_gram201_run0Rows.map Grid.ofRows
private theorem box27686_17_gram201_run0_eq : (box27686_17_gram200_left.bind (run row27686Orientation.signs 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031)) = box27686_17_gram201_run0 := by decide +kernel

private theorem box27686_17_gram201_run : box27686_17_gram200_left.bind (run row27686Orientation.signs 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031) = box27686_17_gram201_run0 :=
  box27686_17_gram201_run0_eq

private def box27686_17_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram201_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram201_left : Option (Grid 12) := box27686_17_gram201_leftRows.map Grid.ofRows
private theorem box27686_17_gram201_left_eq : splitChild? row27686Orientation.signs box27686_17_gram201_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram201_left := by decide +kernel

private def box27686_17_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram201_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram201_right : Option (Grid 12) := box27686_17_gram201_rightRows.map Grid.ofRows
private theorem box27686_17_gram201_right_eq : splitChild? row27686Orientation.signs box27686_17_gram201_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram201_right := by decide +kernel

private def box27686_17_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram201_left.bind (run row27686Orientation.signs 12 0x73a9a9b8a973ba81b198a983978398739173974087a37031))).map Grid.toRows)
private def box27686_17_gram202_run0 : Option (Grid 12) := box27686_17_gram202_run0Rows.map Grid.ofRows
private theorem box27686_17_gram202_run0_eq : (box27686_17_gram201_left.bind (run row27686Orientation.signs 12 0x73a9a9b8a973ba81b198a983978398739173974087a37031)) = box27686_17_gram202_run0 := by decide +kernel

private theorem box27686_17_gram202_run : box27686_17_gram201_left.bind (run row27686Orientation.signs 12 0x73a9a9b8a973ba81b198a983978398739173974087a37031) = box27686_17_gram202_run0 :=
  box27686_17_gram202_run0_eq

def box27686_17_gram202 : Tree 12 := .close 12 0x73a9a9b8a973ba81b198a983978398739173974087a37031
private theorem box27686_17_gram202_checked : box27686_17_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram201_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram202_run (by decide +kernel)

private def box27686_17_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram201_right.bind (run row27686Orientation.signs 27 0x73b9b7a8b375b793b573ba81b7a8b198b37575a38793b193ba83b7839873b573a3519740b7a8b39887a38793b7839873537175317031))).map Grid.toRows)
private def box27686_17_gram203_run0 : Option (Grid 12) := box27686_17_gram203_run0Rows.map Grid.ofRows
private theorem box27686_17_gram203_run0_eq : (box27686_17_gram201_right.bind (run row27686Orientation.signs 27 0x73b9b7a8b375b793b573ba81b7a8b198b37575a38793b193ba83b7839873b573a3519740b7a8b39887a38793b7839873537175317031)) = box27686_17_gram203_run0 := by decide +kernel

private theorem box27686_17_gram203_run : box27686_17_gram201_right.bind (run row27686Orientation.signs 27 0x73b9b7a8b375b793b573ba81b7a8b198b37575a38793b193ba83b7839873b573a3519740b7a8b39887a38793b7839873537175317031) = box27686_17_gram203_run0 :=
  box27686_17_gram203_run0_eq

def box27686_17_gram203 : Tree 12 := .close 27 0x73b9b7a8b375b793b573ba81b7a8b198b37575a38793b193ba83b7839873b573a3519740b7a8b39887a38793b7839873537175317031
private theorem box27686_17_gram203_checked : box27686_17_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram203_run (by decide +kernel)

def box27686_17_gram201 : Tree 12 := .split 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031 3 7 (-19427885268775) box27686_17_gram202 box27686_17_gram203
private theorem box27686_17_gram201_checked : box27686_17_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram200_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram201_run box27686_17_gram201_left_eq box27686_17_gram201_right_eq box27686_17_gram202_checked box27686_17_gram203_checked

private def box27686_17_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram200_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_17_gram204_run0 : Option (Grid 12) := box27686_17_gram204_run0Rows.map Grid.ofRows
private theorem box27686_17_gram204_run0_eq : (box27686_17_gram200_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_17_gram204_run0 := by decide +kernel

private theorem box27686_17_gram204_run : box27686_17_gram200_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_17_gram204_run0 :=
  box27686_17_gram204_run0_eq

def box27686_17_gram204 : Tree 12 := .close 1 0xa031
private theorem box27686_17_gram204_checked : box27686_17_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram200_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram204_run (by decide +kernel)

def box27686_17_gram200 : Tree 12 := .split 24 0x807387938493984097409173907380738471974084a780a3879384939073a451a041403198709740a471437197417031 1 10 (183922015331758) box27686_17_gram201 box27686_17_gram204
private theorem box27686_17_gram200_checked : box27686_17_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram200_run box27686_17_gram200_left_eq box27686_17_gram200_right_eq box27686_17_gram201_checked box27686_17_gram204_checked

private def box27686_17_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram199_right.bind (run row27686Orientation.signs 7 0x4031a940a0739143a47143719741))).map Grid.toRows)
private def box27686_17_gram205_run0 : Option (Grid 12) := box27686_17_gram205_run0Rows.map Grid.ofRows
private theorem box27686_17_gram205_run0_eq : (box27686_17_gram199_right.bind (run row27686Orientation.signs 7 0x4031a940a0739143a47143719741)) = box27686_17_gram205_run0 := by decide +kernel

private theorem box27686_17_gram205_run : box27686_17_gram199_right.bind (run row27686Orientation.signs 7 0x4031a940a0739143a47143719741) = box27686_17_gram205_run0 :=
  box27686_17_gram205_run0_eq

private def box27686_17_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram205_run0 0 0 1 10 (180074809485295) false).map Grid.toRows)
private def box27686_17_gram205_left : Option (Grid 12) := box27686_17_gram205_leftRows.map Grid.ofRows
private theorem box27686_17_gram205_left_eq : splitChild? row27686Orientation.signs box27686_17_gram205_run0 0 0 1 10 (180074809485295) false = box27686_17_gram205_left := by decide +kernel

private def box27686_17_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram205_run0 0 0 1 10 (180074809485295) true).map Grid.toRows)
private def box27686_17_gram205_right : Option (Grid 12) := box27686_17_gram205_rightRows.map Grid.ofRows
private theorem box27686_17_gram205_right_eq : splitChild? row27686Orientation.signs box27686_17_gram205_run0 0 0 1 10 (180074809485295) true = box27686_17_gram205_right := by decide +kernel

private def box27686_17_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram205_left.bind (run row27686Orientation.signs 12 0x984084938471981084a787a380a387a175a1a471a341a031))).map Grid.toRows)
private def box27686_17_gram206_run0 : Option (Grid 12) := box27686_17_gram206_run0Rows.map Grid.ofRows
private theorem box27686_17_gram206_run0_eq : (box27686_17_gram205_left.bind (run row27686Orientation.signs 12 0x984084938471981084a787a380a387a175a1a471a341a031)) = box27686_17_gram206_run0 := by decide +kernel

private theorem box27686_17_gram206_run : box27686_17_gram205_left.bind (run row27686Orientation.signs 12 0x984084938471981084a787a380a387a175a1a471a341a031) = box27686_17_gram206_run0 :=
  box27686_17_gram206_run0_eq

private def box27686_17_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram206_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram206_left : Option (Grid 12) := box27686_17_gram206_leftRows.map Grid.ofRows
private theorem box27686_17_gram206_left_eq : splitChild? row27686Orientation.signs box27686_17_gram206_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram206_left := by decide +kernel

private def box27686_17_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram206_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram206_right : Option (Grid 12) := box27686_17_gram206_rightRows.map Grid.ofRows
private theorem box27686_17_gram206_right_eq : splitChild? row27686Orientation.signs box27686_17_gram206_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram206_right := by decide +kernel

private def box27686_17_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram206_left.bind (run row27686Orientation.signs 32 0xa08181b9b1a5917497a3b573a341a4909140b3a9a9b8b7a8b375b78390838091ba81b7a8b398b1988793b193ba83a97398739740b39887a380a3987391739073a341a0414031974087a375a3a07343717031))).map Grid.toRows)
private def box27686_17_gram207_run0 : Option (Grid 12) := box27686_17_gram207_run0Rows.map Grid.ofRows
private theorem box27686_17_gram207_run0_eq : (box27686_17_gram206_left.bind (run row27686Orientation.signs 32 0xa08181b9b1a5917497a3b573a341a4909140b3a9a9b8b7a8b375b78390838091ba81b7a8b398b1988793b193ba83a97398739740b39887a380a3987391739073a341a0414031974087a375a3a07343717031)) = box27686_17_gram207_run0 := by decide +kernel

private def box27686_17_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram207_run0.bind (run row27686Orientation.signs 9 0xa08181b9b1a5917497a3b573a341a4909140))).map Grid.toRows)
private def box27686_17_gram207_run32 : Option (Grid 12) := box27686_17_gram207_run32Rows.map Grid.ofRows
private theorem box27686_17_gram207_run32_eq : (box27686_17_gram207_run0.bind (run row27686Orientation.signs 9 0xa08181b9b1a5917497a3b573a341a4909140)) = box27686_17_gram207_run32 := by decide +kernel

private theorem box27686_17_gram207_run : box27686_17_gram206_left.bind (run row27686Orientation.signs 41 0xa08181b9b1a5917497a3b573a341a4909140b3a9a9b8b7a8b375b78390838091ba81b7a8b398b1988793b193ba83a97398739740b39887a380a3987391739073a341a0414031974087a375a3a07343717031) = box27686_17_gram207_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa08181b9b1a5917497a3b573a341a4909140b3a9a9b8b7a8b375b78390838091ba81b7a8b398b1988793b193ba83a97398739740b39887a380a3987391739073a341a0414031974087a375a3a07343717031 box27686_17_gram207_run0_eq (box27686_17_gram207_run32_eq)

def box27686_17_gram207 : Tree 12 := .close 41 0xa08181b9b1a5917497a3b573a341a4909140b3a9a9b8b7a8b375b78390838091ba81b7a8b398b1988793b193ba83a97398739740b39887a380a3987391739073a341a0414031974087a375a3a07343717031
private theorem box27686_17_gram207_checked : box27686_17_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram206_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram207_run (by decide +kernel)

private def box27686_17_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram206_right.bind (run row27686Orientation.signs 24 0xb7a8b3988793b7839873ba819740b3988793b19398739173817390739740b3988793978398739073974087a397837031))).map Grid.toRows)
private def box27686_17_gram208_run0 : Option (Grid 12) := box27686_17_gram208_run0Rows.map Grid.ofRows
private theorem box27686_17_gram208_run0_eq : (box27686_17_gram206_right.bind (run row27686Orientation.signs 24 0xb7a8b3988793b7839873ba819740b3988793b19398739173817390739740b3988793978398739073974087a397837031)) = box27686_17_gram208_run0 := by decide +kernel

private theorem box27686_17_gram208_run : box27686_17_gram206_right.bind (run row27686Orientation.signs 24 0xb7a8b3988793b7839873ba819740b3988793b19398739173817390739740b3988793978398739073974087a397837031) = box27686_17_gram208_run0 :=
  box27686_17_gram208_run0_eq

private def box27686_17_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram208_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram208_left : Option (Grid 12) := box27686_17_gram208_leftRows.map Grid.ofRows
private theorem box27686_17_gram208_left_eq : splitChild? row27686Orientation.signs box27686_17_gram208_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram208_left := by decide +kernel

private def box27686_17_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram208_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram208_right : Option (Grid 12) := box27686_17_gram208_rightRows.map Grid.ofRows
private theorem box27686_17_gram208_right_eq : splitChild? row27686Orientation.signs box27686_17_gram208_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram208_right := by decide +kernel

private def box27686_17_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram208_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573ba81b781b3a9a9b8b7a8b398b19881a752b68793ba73a9739873b573a27352739173537132709740b7a887a3ba73907375a1a3717031))).map Grid.toRows)
private def box27686_17_gram209_run0 : Option (Grid 12) := box27686_17_gram209_run0Rows.map Grid.ofRows
private theorem box27686_17_gram209_run0_eq : (box27686_17_gram208_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573ba81b781b3a9a9b8b7a8b398b19881a752b68793ba73a9739873b573a27352739173537132709740b7a887a3ba73907375a1a3717031)) = box27686_17_gram209_run0 := by decide +kernel

private theorem box27686_17_gram209_run : box27686_17_gram208_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573ba81b781b3a9a9b8b7a8b398b19881a752b68793ba73a9739873b573a27352739173537132709740b7a887a3ba73907375a1a3717031) = box27686_17_gram209_run0 :=
  box27686_17_gram209_run0_eq

def box27686_17_gram209 : Tree 12 := .close 31 0x52b6b265b2a3b573ba81b781b3a9a9b8b7a8b398b19881a752b68793ba73a9739873b573a27352739173537132709740b7a887a3ba73907375a1a3717031
private theorem box27686_17_gram209_checked : box27686_17_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram208_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram209_run (by decide +kernel)

private def box27686_17_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram208_right.bind (run row27686Orientation.signs 22 0xb265b573b2735273b753b781b3a9a9b8b7a8a9739873ba8132709740b19887a375a3b193917375a1a3717031))).map Grid.toRows)
private def box27686_17_gram210_run0 : Option (Grid 12) := box27686_17_gram210_run0Rows.map Grid.ofRows
private theorem box27686_17_gram210_run0_eq : (box27686_17_gram208_right.bind (run row27686Orientation.signs 22 0xb265b573b2735273b753b781b3a9a9b8b7a8a9739873ba8132709740b19887a375a3b193917375a1a3717031)) = box27686_17_gram210_run0 := by decide +kernel

private theorem box27686_17_gram210_run : box27686_17_gram208_right.bind (run row27686Orientation.signs 22 0xb265b573b2735273b753b781b3a9a9b8b7a8a9739873ba8132709740b19887a375a3b193917375a1a3717031) = box27686_17_gram210_run0 :=
  box27686_17_gram210_run0_eq

def box27686_17_gram210 : Tree 12 := .close 22 0xb265b573b2735273b753b781b3a9a9b8b7a8a9739873ba8132709740b19887a375a3b193917375a1a3717031
private theorem box27686_17_gram210_checked : box27686_17_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram208_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram210_run (by decide +kernel)

def box27686_17_gram208 : Tree 12 := .split 24 0xb7a8b3988793b7839873ba819740b3988793b19398739173817390739740b3988793978398739073974087a397837031 1 7 (-126464569001376) box27686_17_gram209 box27686_17_gram210
private theorem box27686_17_gram208_checked : box27686_17_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram206_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram208_run box27686_17_gram208_left_eq box27686_17_gram208_right_eq box27686_17_gram209_checked box27686_17_gram210_checked

def box27686_17_gram206 : Tree 12 := .split 12 0x984084938471981084a787a380a387a175a1a471a341a031 3 7 (-19427885268775) box27686_17_gram207 box27686_17_gram208
private theorem box27686_17_gram206_checked : box27686_17_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram205_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram206_run box27686_17_gram206_left_eq box27686_17_gram206_right_eq box27686_17_gram207_checked box27686_17_gram208_checked

private def box27686_17_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram205_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_17_gram211_run0 : Option (Grid 12) := box27686_17_gram211_run0Rows.map Grid.ofRows
private theorem box27686_17_gram211_run0_eq : (box27686_17_gram205_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_17_gram211_run0 := by decide +kernel

private theorem box27686_17_gram211_run : box27686_17_gram205_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_17_gram211_run0 :=
  box27686_17_gram211_run0_eq

def box27686_17_gram211 : Tree 12 := .close 1 0xa031
private theorem box27686_17_gram211_checked : box27686_17_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram205_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram211_run (by decide +kernel)

def box27686_17_gram205 : Tree 12 := .split 7 0x4031a940a0739143a47143719741 1 10 (180074809485295) box27686_17_gram206 box27686_17_gram211
private theorem box27686_17_gram205_checked : box27686_17_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram205_run box27686_17_gram205_left_eq box27686_17_gram205_right_eq box27686_17_gram206_checked box27686_17_gram211_checked

def box27686_17_gram199 : Tree 12 := .split 1 0x87a3 1 7 (-137985745758452) box27686_17_gram200 box27686_17_gram205
private theorem box27686_17_gram199_checked : box27686_17_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram199_run box27686_17_gram199_left_eq box27686_17_gram199_right_eq box27686_17_gram200_checked box27686_17_gram205_checked

private def box27686_17_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram198_right.bind (run row27686Orientation.signs 3 0x954187a375a3))).map Grid.toRows)
private def box27686_17_gram212_run0 : Option (Grid 12) := box27686_17_gram212_run0Rows.map Grid.ofRows
private theorem box27686_17_gram212_run0_eq : (box27686_17_gram198_right.bind (run row27686Orientation.signs 3 0x954187a375a3)) = box27686_17_gram212_run0 := by decide +kernel

private theorem box27686_17_gram212_run : box27686_17_gram198_right.bind (run row27686Orientation.signs 3 0x954187a375a3) = box27686_17_gram212_run0 :=
  box27686_17_gram212_run0_eq

private def box27686_17_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram212_run0 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram212_left : Option (Grid 12) := box27686_17_gram212_leftRows.map Grid.ofRows
private theorem box27686_17_gram212_left_eq : splitChild? row27686Orientation.signs box27686_17_gram212_run0 0 0 1 7 (-137985745758452) false = box27686_17_gram212_left := by decide +kernel

private def box27686_17_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram212_run0 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram212_right : Option (Grid 12) := box27686_17_gram212_rightRows.map Grid.ofRows
private theorem box27686_17_gram212_right_eq : splitChild? row27686Orientation.signs box27686_17_gram212_run0 0 0 1 7 (-137985745758452) true = box27686_17_gram212_right := by decide +kernel

private def box27686_17_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram212_left.bind (run row27686Orientation.signs 32 0x917497a3a98391739853735185b995b885a7a37597a375a38793a9839873b57395738573a351a9409740b7a8b398a37587a38793b78398735371735140319840974084a7a475a375437587a375a380a387938493a0739073a451a351987097408073547153714371974175317031))).map Grid.toRows)
private def box27686_17_gram213_run0 : Option (Grid 12) := box27686_17_gram213_run0Rows.map Grid.ofRows
private theorem box27686_17_gram213_run0_eq : (box27686_17_gram212_left.bind (run row27686Orientation.signs 32 0x917497a3a98391739853735185b995b885a7a37597a375a38793a9839873b57395738573a351a9409740b7a8b398a37587a38793b78398735371735140319840974084a7a475a375437587a375a380a387938493a0739073a451a351987097408073547153714371974175317031)) = box27686_17_gram213_run0 := by decide +kernel

private def box27686_17_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram213_run0.bind (run row27686Orientation.signs 23 0x917497a3a98391739853735185b995b885a7a37597a375a38793a9839873b57395738573a351a9409740b7a8b398))).map Grid.toRows)
private def box27686_17_gram213_run32 : Option (Grid 12) := box27686_17_gram213_run32Rows.map Grid.ofRows
private theorem box27686_17_gram213_run32_eq : (box27686_17_gram213_run0.bind (run row27686Orientation.signs 23 0x917497a3a98391739853735185b995b885a7a37597a375a38793a9839873b57395738573a351a9409740b7a8b398)) = box27686_17_gram213_run32 := by decide +kernel

private theorem box27686_17_gram213_run : box27686_17_gram212_left.bind (run row27686Orientation.signs 55 0x917497a3a98391739853735185b995b885a7a37597a375a38793a9839873b57395738573a351a9409740b7a8b398a37587a38793b78398735371735140319840974084a7a475a375437587a375a380a387938493a0739073a451a351987097408073547153714371974175317031) = box27686_17_gram213_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x917497a3a98391739853735185b995b885a7a37597a375a38793a9839873b57395738573a351a9409740b7a8b398a37587a38793b78398735371735140319840974084a7a475a375437587a375a380a387938493a0739073a451a351987097408073547153714371974175317031 box27686_17_gram213_run0_eq (box27686_17_gram213_run32_eq)

def box27686_17_gram213 : Tree 12 := .close 55 0x917497a3a98391739853735185b995b885a7a37597a375a38793a9839873b57395738573a351a9409740b7a8b398a37587a38793b78398735371735140319840974084a7a475a375437587a375a380a387938493a0739073a451a351987097408073547153714371974175317031
private theorem box27686_17_gram213_checked : box27686_17_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram212_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram213_run (by decide +kernel)

private def box27686_17_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram212_right.bind (run row27686Orientation.signs 5 0x40315073437197417031))).map Grid.toRows)
private def box27686_17_gram214_run0 : Option (Grid 12) := box27686_17_gram214_run0Rows.map Grid.ofRows
private theorem box27686_17_gram214_run0_eq : (box27686_17_gram212_right.bind (run row27686Orientation.signs 5 0x40315073437197417031)) = box27686_17_gram214_run0 := by decide +kernel

private theorem box27686_17_gram214_run : box27686_17_gram212_right.bind (run row27686Orientation.signs 5 0x40315073437197417031) = box27686_17_gram214_run0 :=
  box27686_17_gram214_run0_eq

private def box27686_17_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram214_run0 0 0 1 10 (181097429568567) false).map Grid.toRows)
private def box27686_17_gram214_left : Option (Grid 12) := box27686_17_gram214_leftRows.map Grid.ofRows
private theorem box27686_17_gram214_left_eq : splitChild? row27686Orientation.signs box27686_17_gram214_run0 0 0 1 10 (181097429568567) false = box27686_17_gram214_left := by decide +kernel

private def box27686_17_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram214_run0 0 0 1 10 (181097429568567) true).map Grid.toRows)
private def box27686_17_gram214_right : Option (Grid 12) := box27686_17_gram214_rightRows.map Grid.ofRows
private theorem box27686_17_gram214_right_eq : splitChild? row27686Orientation.signs box27686_17_gram214_run0 0 0 1 10 (181097429568567) true = box27686_17_gram214_right := by decide +kernel

private def box27686_17_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram214_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a031))).map Grid.toRows)
private def box27686_17_gram215_run0 : Option (Grid 12) := box27686_17_gram215_run0Rows.map Grid.ofRows
private theorem box27686_17_gram215_run0_eq : (box27686_17_gram214_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a031)) = box27686_17_gram215_run0 := by decide +kernel

private theorem box27686_17_gram215_run : box27686_17_gram214_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a031) = box27686_17_gram215_run0 :=
  box27686_17_gram215_run0_eq

private def box27686_17_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram215_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram215_left : Option (Grid 12) := box27686_17_gram215_leftRows.map Grid.ofRows
private theorem box27686_17_gram215_left_eq : splitChild? row27686Orientation.signs box27686_17_gram215_run0 0 0 3 7 (4418503317507) false = box27686_17_gram215_left := by decide +kernel

private def box27686_17_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram215_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram215_right : Option (Grid 12) := box27686_17_gram215_rightRows.map Grid.ofRows
private theorem box27686_17_gram215_right_eq : splitChild? row27686Orientation.signs box27686_17_gram215_run0 0 0 3 7 (4418503317507) true = box27686_17_gram215_right := by decide +kernel

private def box27686_17_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram215_left.bind (run row27686Orientation.signs 20 0xb398987398409740847184a787a3879390738073a34140319840974084a787a38493807343717031))).map Grid.toRows)
private def box27686_17_gram216_run0 : Option (Grid 12) := box27686_17_gram216_run0Rows.map Grid.ofRows
private theorem box27686_17_gram216_run0_eq : (box27686_17_gram215_left.bind (run row27686Orientation.signs 20 0xb398987398409740847184a787a3879390738073a34140319840974084a787a38493807343717031)) = box27686_17_gram216_run0 := by decide +kernel

private theorem box27686_17_gram216_run : box27686_17_gram215_left.bind (run row27686Orientation.signs 20 0xb398987398409740847184a787a3879390738073a34140319840974084a787a38493807343717031) = box27686_17_gram216_run0 :=
  box27686_17_gram216_run0_eq

private def box27686_17_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram216_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram216_left : Option (Grid 12) := box27686_17_gram216_leftRows.map Grid.ofRows
private theorem box27686_17_gram216_left_eq : splitChild? row27686Orientation.signs box27686_17_gram216_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram216_left := by decide +kernel

private def box27686_17_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram216_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram216_right : Option (Grid 12) := box27686_17_gram216_rightRows.map Grid.ofRows
private theorem box27686_17_gram216_right_eq : splitChild? row27686Orientation.signs box27686_17_gram216_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram216_right := by decide +kernel

private def box27686_17_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram216_left.bind (run row27686Orientation.signs 32 0xb873b753875385b975b9b3a9a9b895b8b7a8b5a8ba9875a38793a9839783a973987395738573ba818571a3519740b19881a78793b1939873917353714031974087a375a39073a371437175317031))).map Grid.toRows)
private def box27686_17_gram217_run0 : Option (Grid 12) := box27686_17_gram217_run0Rows.map Grid.ofRows
private theorem box27686_17_gram217_run0_eq : (box27686_17_gram216_left.bind (run row27686Orientation.signs 32 0xb873b753875385b975b9b3a9a9b895b8b7a8b5a8ba9875a38793a9839783a973987395738573ba818571a3519740b19881a78793b1939873917353714031974087a375a39073a371437175317031)) = box27686_17_gram217_run0 := by decide +kernel

private def box27686_17_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram217_run0.bind (run row27686Orientation.signs 7 0xb873b753875385b975b9b3a9a9b8))).map Grid.toRows)
private def box27686_17_gram217_run32 : Option (Grid 12) := box27686_17_gram217_run32Rows.map Grid.ofRows
private theorem box27686_17_gram217_run32_eq : (box27686_17_gram217_run0.bind (run row27686Orientation.signs 7 0xb873b753875385b975b9b3a9a9b8)) = box27686_17_gram217_run32 := by decide +kernel

private theorem box27686_17_gram217_run : box27686_17_gram216_left.bind (run row27686Orientation.signs 39 0xb873b753875385b975b9b3a9a9b895b8b7a8b5a8ba9875a38793a9839783a973987395738573ba818571a3519740b19881a78793b1939873917353714031974087a375a39073a371437175317031) = box27686_17_gram217_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb873b753875385b975b9b3a9a9b895b8b7a8b5a8ba9875a38793a9839783a973987395738573ba818571a3519740b19881a78793b1939873917353714031974087a375a39073a371437175317031 box27686_17_gram217_run0_eq (box27686_17_gram217_run32_eq)

def box27686_17_gram217 : Tree 12 := .close 39 0xb873b753875385b975b9b3a9a9b895b8b7a8b5a8ba9875a38793a9839783a973987395738573ba818571a3519740b19881a78793b1939873917353714031974087a375a39073a371437175317031
private theorem box27686_17_gram217_checked : box27686_17_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram216_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram217_run (by decide +kernel)

private def box27686_17_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram216_right.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b193a97398735273917381739740b39887939873403132709740a37143717031))).map Grid.toRows)
private def box27686_17_gram218_run0 : Option (Grid 12) := box27686_17_gram218_run0Rows.map Grid.ofRows
private theorem box27686_17_gram218_run0_eq : (box27686_17_gram216_right.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b193a97398735273917381739740b39887939873403132709740a37143717031)) = box27686_17_gram218_run0 := by decide +kernel

private theorem box27686_17_gram218_run : box27686_17_gram216_right.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b193a97398735273917381739740b39887939873403132709740a37143717031) = box27686_17_gram218_run0 :=
  box27686_17_gram218_run0_eq

def box27686_17_gram218 : Tree 12 := .close 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b193a97398735273917381739740b39887939873403132709740a37143717031
private theorem box27686_17_gram218_checked : box27686_17_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram216_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram218_run (by decide +kernel)

def box27686_17_gram216 : Tree 12 := .split 20 0xb398987398409740847184a787a3879390738073a34140319840974084a787a38493807343717031 1 7 (-126464569001376) box27686_17_gram217 box27686_17_gram218
private theorem box27686_17_gram216_checked : box27686_17_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram215_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram216_run box27686_17_gram216_left_eq box27686_17_gram216_right_eq box27686_17_gram217_checked box27686_17_gram218_checked

private def box27686_17_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram215_right.bind (run row27686Orientation.signs 12 0x9840847184a7879384939840974084a787a3849380737031))).map Grid.toRows)
private def box27686_17_gram219_run0 : Option (Grid 12) := box27686_17_gram219_run0Rows.map Grid.ofRows
private theorem box27686_17_gram219_run0_eq : (box27686_17_gram215_right.bind (run row27686Orientation.signs 12 0x9840847184a7879384939840974084a787a3849380737031)) = box27686_17_gram219_run0 := by decide +kernel

private theorem box27686_17_gram219_run : box27686_17_gram215_right.bind (run row27686Orientation.signs 12 0x9840847184a7879384939840974084a787a3849380737031) = box27686_17_gram219_run0 :=
  box27686_17_gram219_run0_eq

private def box27686_17_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram219_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram219_left : Option (Grid 12) := box27686_17_gram219_leftRows.map Grid.ofRows
private theorem box27686_17_gram219_left_eq : splitChild? row27686Orientation.signs box27686_17_gram219_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram219_left := by decide +kernel

private def box27686_17_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram219_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram219_right : Option (Grid 12) := box27686_17_gram219_rightRows.map Grid.ofRows
private theorem box27686_17_gram219_right_eq : splitChild? row27686Orientation.signs box27686_17_gram219_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram219_right := by decide +kernel

private def box27686_17_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram219_left.bind (run row27686Orientation.signs 23 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b78398739073a34140319740437175317031))).map Grid.toRows)
private def box27686_17_gram220_run0 : Option (Grid 12) := box27686_17_gram220_run0Rows.map Grid.ofRows
private theorem box27686_17_gram220_run0_eq : (box27686_17_gram219_left.bind (run row27686Orientation.signs 23 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b78398739073a34140319740437175317031)) = box27686_17_gram220_run0 := by decide +kernel

private theorem box27686_17_gram220_run : box27686_17_gram219_left.bind (run row27686Orientation.signs 23 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b78398739073a34140319740437175317031) = box27686_17_gram220_run0 :=
  box27686_17_gram220_run0_eq

def box27686_17_gram220 : Tree 12 := .close 23 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b78398739073a34140319740437175317031
private theorem box27686_17_gram220_checked : box27686_17_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram219_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram220_run (by decide +kernel)

private def box27686_17_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram219_right.bind (run row27686Orientation.signs 32 0xa031a3b9a9b8b375b7a3b793a973ba819740b7a8b198b375b193ba83b783b573b7a8b39875a38793ba8398739173907353719740b39898739073a3414031974087a375a3a471a37143717031))).map Grid.toRows)
private def box27686_17_gram221_run0 : Option (Grid 12) := box27686_17_gram221_run0Rows.map Grid.ofRows
private theorem box27686_17_gram221_run0_eq : (box27686_17_gram219_right.bind (run row27686Orientation.signs 32 0xa031a3b9a9b8b375b7a3b793a973ba819740b7a8b198b375b193ba83b783b573b7a8b39875a38793ba8398739173907353719740b39898739073a3414031974087a375a3a471a37143717031)) = box27686_17_gram221_run0 := by decide +kernel

private def box27686_17_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram221_run0.bind (run row27686Orientation.signs 6 0xa031a3b9a9b8b375b7a3b793))).map Grid.toRows)
private def box27686_17_gram221_run32 : Option (Grid 12) := box27686_17_gram221_run32Rows.map Grid.ofRows
private theorem box27686_17_gram221_run32_eq : (box27686_17_gram221_run0.bind (run row27686Orientation.signs 6 0xa031a3b9a9b8b375b7a3b793)) = box27686_17_gram221_run32 := by decide +kernel

private theorem box27686_17_gram221_run : box27686_17_gram219_right.bind (run row27686Orientation.signs 38 0xa031a3b9a9b8b375b7a3b793a973ba819740b7a8b198b375b193ba83b783b573b7a8b39875a38793ba8398739173907353719740b39898739073a3414031974087a375a3a471a37143717031) = box27686_17_gram221_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa031a3b9a9b8b375b7a3b793a973ba819740b7a8b198b375b193ba83b783b573b7a8b39875a38793ba8398739173907353719740b39898739073a3414031974087a375a3a471a37143717031 box27686_17_gram221_run0_eq (box27686_17_gram221_run32_eq)

def box27686_17_gram221 : Tree 12 := .close 38 0xa031a3b9a9b8b375b7a3b793a973ba819740b7a8b198b375b193ba83b783b573b7a8b39875a38793ba8398739173907353719740b39898739073a3414031974087a375a3a471a37143717031
private theorem box27686_17_gram221_checked : box27686_17_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram219_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram221_run (by decide +kernel)

def box27686_17_gram219 : Tree 12 := .split 12 0x9840847184a7879384939840974084a787a3849380737031 1 7 (-126464569001376) box27686_17_gram220 box27686_17_gram221
private theorem box27686_17_gram219_checked : box27686_17_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram215_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram219_run box27686_17_gram219_left_eq box27686_17_gram219_right_eq box27686_17_gram220_checked box27686_17_gram221_checked

def box27686_17_gram215 : Tree 12 := .split 6 0x98a3a94087a1a471a051a031 3 7 (4418503317507) box27686_17_gram216 box27686_17_gram219
private theorem box27686_17_gram215_checked : box27686_17_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram215_run box27686_17_gram215_left_eq box27686_17_gram215_right_eq box27686_17_gram216_checked box27686_17_gram219_checked

private def box27686_17_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram214_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_17_gram222_run0 : Option (Grid 12) := box27686_17_gram222_run0Rows.map Grid.ofRows
private theorem box27686_17_gram222_run0_eq : (box27686_17_gram214_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_17_gram222_run0 := by decide +kernel

private theorem box27686_17_gram222_run : box27686_17_gram214_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_17_gram222_run0 :=
  box27686_17_gram222_run0_eq

def box27686_17_gram222 : Tree 12 := .close 1 0xa031
private theorem box27686_17_gram222_checked : box27686_17_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram214_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram222_run (by decide +kernel)

def box27686_17_gram214 : Tree 12 := .split 5 0x40315073437197417031 1 10 (181097429568567) box27686_17_gram215 box27686_17_gram222
private theorem box27686_17_gram214_checked : box27686_17_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram212_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram214_run box27686_17_gram214_left_eq box27686_17_gram214_right_eq box27686_17_gram215_checked box27686_17_gram222_checked

def box27686_17_gram212 : Tree 12 := .split 3 0x954187a375a3 1 7 (-137985745758452) box27686_17_gram213 box27686_17_gram214
private theorem box27686_17_gram212_checked : box27686_17_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram198_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram212_run box27686_17_gram212_left_eq box27686_17_gram212_right_eq box27686_17_gram213_checked box27686_17_gram214_checked

def box27686_17_gram198 : Tree 12 := .split 7 0x437580a35471a03175a1a351a931 3 7 (-7504690975634) box27686_17_gram199 box27686_17_gram212
theorem box27686_17_gram198_checked : box27686_17_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram198_run box27686_17_gram198_left_eq box27686_17_gram198_right_eq box27686_17_gram199_checked box27686_17_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
