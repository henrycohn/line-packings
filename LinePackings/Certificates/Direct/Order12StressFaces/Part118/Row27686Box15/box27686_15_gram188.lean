module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram128_right.bind (run row27686Orientation.signs 9 0x437580a3a03175a154a1a471a451a351a931))).map Grid.toRows)
private def box27686_15_gram188_run0 : Option (Grid 12) := box27686_15_gram188_run0Rows.map Grid.ofRows
private theorem box27686_15_gram188_run0_eq : (box27686_15_gram128_right.bind (run row27686Orientation.signs 9 0x437580a3a03175a154a1a471a451a351a931)) = box27686_15_gram188_run0 := by decide +kernel

private theorem box27686_15_gram188_run : box27686_15_gram128_right.bind (run row27686Orientation.signs 9 0x437580a3a03175a154a1a471a451a351a931) = box27686_15_gram188_run0 :=
  box27686_15_gram188_run0_eq

private def box27686_15_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram188_run0 0 0 3 7 (-8386604537509) false).map Grid.toRows)
private def box27686_15_gram188_left : Option (Grid 12) := box27686_15_gram188_leftRows.map Grid.ofRows
private theorem box27686_15_gram188_left_eq : splitChild? row27686Orientation.signs box27686_15_gram188_run0 0 0 3 7 (-8386604537509) false = box27686_15_gram188_left := by decide +kernel

private def box27686_15_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram188_run0 0 0 3 7 (-8386604537509) true).map Grid.toRows)
private def box27686_15_gram188_right : Option (Grid 12) := box27686_15_gram188_rightRows.map Grid.ofRows
private theorem box27686_15_gram188_right_eq : splitChild? row27686Orientation.signs box27686_15_gram188_run0 0 0 3 7 (-8386604537509) true = box27686_15_gram188_right := by decide +kernel

private def box27686_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram188_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_15_gram189_run0 : Option (Grid 12) := box27686_15_gram189_run0Rows.map Grid.ofRows
private theorem box27686_15_gram189_run0_eq : (box27686_15_gram188_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_15_gram189_run0 := by decide +kernel

private theorem box27686_15_gram189_run : box27686_15_gram188_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_15_gram189_run0 :=
  box27686_15_gram189_run0_eq

private def box27686_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram189_run0 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram189_left : Option (Grid 12) := box27686_15_gram189_leftRows.map Grid.ofRows
private theorem box27686_15_gram189_left_eq : splitChild? row27686Orientation.signs box27686_15_gram189_run0 0 0 1 7 (-137347822306155) false = box27686_15_gram189_left := by decide +kernel

private def box27686_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram189_run0 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram189_right : Option (Grid 12) := box27686_15_gram189_rightRows.map Grid.ofRows
private theorem box27686_15_gram189_right_eq : splitChild? row27686Orientation.signs box27686_15_gram189_run0 0 0 1 7 (-137347822306155) true = box27686_15_gram189_right := by decide +kernel

private def box27686_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram189_left.bind (run row27686Orientation.signs 21 0x807387938493984097408493907384719870974084a780a38793a041403198709740a471437197417031))).map Grid.toRows)
private def box27686_15_gram190_run0 : Option (Grid 12) := box27686_15_gram190_run0Rows.map Grid.ofRows
private theorem box27686_15_gram190_run0_eq : (box27686_15_gram189_left.bind (run row27686Orientation.signs 21 0x807387938493984097408493907384719870974084a780a38793a041403198709740a471437197417031)) = box27686_15_gram190_run0 := by decide +kernel

private theorem box27686_15_gram190_run : box27686_15_gram189_left.bind (run row27686Orientation.signs 21 0x807387938493984097408493907384719870974084a780a38793a041403198709740a471437197417031) = box27686_15_gram190_run0 :=
  box27686_15_gram190_run0_eq

private def box27686_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram190_run0 0 0 1 10 (183611521031369) false).map Grid.toRows)
private def box27686_15_gram190_left : Option (Grid 12) := box27686_15_gram190_leftRows.map Grid.ofRows
private theorem box27686_15_gram190_left_eq : splitChild? row27686Orientation.signs box27686_15_gram190_run0 0 0 1 10 (183611521031369) false = box27686_15_gram190_left := by decide +kernel

private def box27686_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram190_run0 0 0 1 10 (183611521031369) true).map Grid.toRows)
private def box27686_15_gram190_right : Option (Grid 12) := box27686_15_gram190_rightRows.map Grid.ofRows
private theorem box27686_15_gram190_right_eq : splitChild? row27686Orientation.signs box27686_15_gram190_run0 0 0 1 10 (183611521031369) true = box27686_15_gram190_right := by decide +kernel

private def box27686_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram190_left.bind (run row27686Orientation.signs 9 0xb398987387a3a341984084a775a1a471a451))).map Grid.toRows)
private def box27686_15_gram191_run0 : Option (Grid 12) := box27686_15_gram191_run0Rows.map Grid.ofRows
private theorem box27686_15_gram191_run0_eq : (box27686_15_gram190_left.bind (run row27686Orientation.signs 9 0xb398987387a3a341984084a775a1a471a451)) = box27686_15_gram191_run0 := by decide +kernel

private theorem box27686_15_gram191_run : box27686_15_gram190_left.bind (run row27686Orientation.signs 9 0xb398987387a3a341984084a775a1a471a451) = box27686_15_gram191_run0 :=
  box27686_15_gram191_run0_eq

private def box27686_15_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram191_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram191_left : Option (Grid 12) := box27686_15_gram191_leftRows.map Grid.ofRows
private theorem box27686_15_gram191_left_eq : splitChild? row27686Orientation.signs box27686_15_gram191_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram191_left := by decide +kernel

private def box27686_15_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram191_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram191_right : Option (Grid 12) := box27686_15_gram191_rightRows.map Grid.ofRows
private theorem box27686_15_gram191_right_eq : splitChild? row27686Orientation.signs box27686_15_gram191_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram191_right := by decide +kernel

private def box27686_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram191_left.bind (run row27686Orientation.signs 15 0x73a9a9b8a973ba81b198b193a983978398739173a341974087a343717031))).map Grid.toRows)
private def box27686_15_gram192_run0 : Option (Grid 12) := box27686_15_gram192_run0Rows.map Grid.ofRows
private theorem box27686_15_gram192_run0_eq : (box27686_15_gram191_left.bind (run row27686Orientation.signs 15 0x73a9a9b8a973ba81b198b193a983978398739173a341974087a343717031)) = box27686_15_gram192_run0 := by decide +kernel

private theorem box27686_15_gram192_run : box27686_15_gram191_left.bind (run row27686Orientation.signs 15 0x73a9a9b8a973ba81b198b193a983978398739173a341974087a343717031) = box27686_15_gram192_run0 :=
  box27686_15_gram192_run0_eq

def box27686_15_gram192 : Tree 12 := .close 15 0x73a9a9b8a973ba81b198b193a983978398739173a341974087a343717031
private theorem box27686_15_gram192_checked : box27686_15_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram191_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram192_run (by decide +kernel)

private def box27686_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram191_right.bind (run row27686Orientation.signs 31 0x73b9b7a8b375b793b573ba81b781b7a8b398b198b37587a375a38793b193ba83b7839873b5739173a3519740b7a8b39887a38793b7839873537175317031))).map Grid.toRows)
private def box27686_15_gram193_run0 : Option (Grid 12) := box27686_15_gram193_run0Rows.map Grid.ofRows
private theorem box27686_15_gram193_run0_eq : (box27686_15_gram191_right.bind (run row27686Orientation.signs 31 0x73b9b7a8b375b793b573ba81b781b7a8b398b198b37587a375a38793b193ba83b7839873b5739173a3519740b7a8b39887a38793b7839873537175317031)) = box27686_15_gram193_run0 := by decide +kernel

private theorem box27686_15_gram193_run : box27686_15_gram191_right.bind (run row27686Orientation.signs 31 0x73b9b7a8b375b793b573ba81b781b7a8b398b198b37587a375a38793b193ba83b7839873b5739173a3519740b7a8b39887a38793b7839873537175317031) = box27686_15_gram193_run0 :=
  box27686_15_gram193_run0_eq

def box27686_15_gram193 : Tree 12 := .close 31 0x73b9b7a8b375b793b573ba81b781b7a8b398b198b37587a375a38793b193ba83b7839873b5739173a3519740b7a8b39887a38793b7839873537175317031
private theorem box27686_15_gram193_checked : box27686_15_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram191_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram193_run (by decide +kernel)

def box27686_15_gram191 : Tree 12 := .split 9 0xb398987387a3a341984084a775a1a471a451 3 7 (-20338269811481) box27686_15_gram192 box27686_15_gram193
private theorem box27686_15_gram191_checked : box27686_15_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram190_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram191_run box27686_15_gram191_left_eq box27686_15_gram191_right_eq box27686_15_gram192_checked box27686_15_gram193_checked

private def box27686_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram190_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram194_run0 : Option (Grid 12) := box27686_15_gram194_run0Rows.map Grid.ofRows
private theorem box27686_15_gram194_run0_eq : (box27686_15_gram190_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram194_run0 := by decide +kernel

private theorem box27686_15_gram194_run : box27686_15_gram190_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram194_run0 :=
  box27686_15_gram194_run0_eq

def box27686_15_gram194 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram194_checked : box27686_15_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram194_run (by decide +kernel)

def box27686_15_gram190 : Tree 12 := .split 21 0x807387938493984097408493907384719870974084a780a38793a041403198709740a471437197417031 1 10 (183611521031369) box27686_15_gram191 box27686_15_gram194
private theorem box27686_15_gram190_checked : box27686_15_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram189_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram190_run box27686_15_gram190_left_eq box27686_15_gram190_right_eq box27686_15_gram191_checked box27686_15_gram194_checked

private def box27686_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram189_right.bind (run row27686Orientation.signs 13 0x879398715041a94097404031a0739143a4715471437197417031))).map Grid.toRows)
private def box27686_15_gram195_run0 : Option (Grid 12) := box27686_15_gram195_run0Rows.map Grid.ofRows
private theorem box27686_15_gram195_run0_eq : (box27686_15_gram189_right.bind (run row27686Orientation.signs 13 0x879398715041a94097404031a0739143a4715471437197417031)) = box27686_15_gram195_run0 := by decide +kernel

private theorem box27686_15_gram195_run : box27686_15_gram189_right.bind (run row27686Orientation.signs 13 0x879398715041a94097404031a0739143a4715471437197417031) = box27686_15_gram195_run0 :=
  box27686_15_gram195_run0_eq

private def box27686_15_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram195_run0 0 0 1 10 (180333093025585) false).map Grid.toRows)
private def box27686_15_gram195_left : Option (Grid 12) := box27686_15_gram195_leftRows.map Grid.ofRows
private theorem box27686_15_gram195_left_eq : splitChild? row27686Orientation.signs box27686_15_gram195_run0 0 0 1 10 (180333093025585) false = box27686_15_gram195_left := by decide +kernel

private def box27686_15_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram195_run0 0 0 1 10 (180333093025585) true).map Grid.toRows)
private def box27686_15_gram195_right : Option (Grid 12) := box27686_15_gram195_rightRows.map Grid.ofRows
private theorem box27686_15_gram195_right_eq : splitChild? row27686Orientation.signs box27686_15_gram195_run0 0 0 1 10 (180333093025585) true = box27686_15_gram195_right := by decide +kernel

private def box27686_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram195_left.bind (run row27686Orientation.signs 10 0x984080a384938471a34184a775a1a471a051a031))).map Grid.toRows)
private def box27686_15_gram196_run0 : Option (Grid 12) := box27686_15_gram196_run0Rows.map Grid.ofRows
private theorem box27686_15_gram196_run0_eq : (box27686_15_gram195_left.bind (run row27686Orientation.signs 10 0x984080a384938471a34184a775a1a471a051a031)) = box27686_15_gram196_run0 := by decide +kernel

private theorem box27686_15_gram196_run : box27686_15_gram195_left.bind (run row27686Orientation.signs 10 0x984080a384938471a34184a775a1a471a051a031) = box27686_15_gram196_run0 :=
  box27686_15_gram196_run0_eq

private def box27686_15_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram196_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram196_left : Option (Grid 12) := box27686_15_gram196_leftRows.map Grid.ofRows
private theorem box27686_15_gram196_left_eq : splitChild? row27686Orientation.signs box27686_15_gram196_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram196_left := by decide +kernel

private def box27686_15_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram196_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram196_right : Option (Grid 12) := box27686_15_gram196_rightRows.map Grid.ofRows
private theorem box27686_15_gram196_right_eq : splitChild? row27686Orientation.signs box27686_15_gram196_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram196_right := by decide +kernel

private def box27686_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram196_left.bind (run row27686Orientation.signs 29 0x52b6b265b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83a9739740b39898735273917340313270974087a375a3a37143717031))).map Grid.toRows)
private def box27686_15_gram197_run0 : Option (Grid 12) := box27686_15_gram197_run0Rows.map Grid.ofRows
private theorem box27686_15_gram197_run0_eq : (box27686_15_gram196_left.bind (run row27686Orientation.signs 29 0x52b6b265b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83a9739740b39898735273917340313270974087a375a3a37143717031)) = box27686_15_gram197_run0 := by decide +kernel

private theorem box27686_15_gram197_run : box27686_15_gram196_left.bind (run row27686Orientation.signs 29 0x52b6b265b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83a9739740b39898735273917340313270974087a375a3a37143717031) = box27686_15_gram197_run0 :=
  box27686_15_gram197_run0_eq

def box27686_15_gram197 : Tree 12 := .close 29 0x52b6b265b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83a9739740b39898735273917340313270974087a375a3a37143717031
private theorem box27686_15_gram197_checked : box27686_15_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram197_run (by decide +kernel)

private def box27686_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram196_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a390a3b7839873b5738173b781a341a490b3a9a9b8b7a88793ba819740b198b193a97398739173817390739740b398879397839873527390733270974087a390737031))).map Grid.toRows)
private def box27686_15_gram198_run0 : Option (Grid 12) := box27686_15_gram198_run0Rows.map Grid.ofRows
private theorem box27686_15_gram198_run0_eq : (box27686_15_gram196_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a390a3b7839873b5738173b781a341a490b3a9a9b8b7a88793ba819740b198b193a97398739173817390739740b398879397839873527390733270974087a390737031)) = box27686_15_gram198_run0 := by decide +kernel

private def box27686_15_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram198_run0.bind (run row27686Orientation.signs 18 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a390a3))).map Grid.toRows)
private def box27686_15_gram198_run32 : Option (Grid 12) := box27686_15_gram198_run32Rows.map Grid.ofRows
private theorem box27686_15_gram198_run32_eq : (box27686_15_gram198_run0.bind (run row27686Orientation.signs 18 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a390a3)) = box27686_15_gram198_run32 := by decide +kernel

private theorem box27686_15_gram198_run : box27686_15_gram196_right.bind (run row27686Orientation.signs 50 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a390a3b7839873b5738173b781a341a490b3a9a9b8b7a88793ba819740b198b193a97398739173817390739740b398879397839873527390733270974087a390737031) = box27686_15_gram198_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a390a3b7839873b5738173b781a341a490b3a9a9b8b7a88793ba819740b198b193a97398739173817390739740b398879397839873527390733270974087a390737031 box27686_15_gram198_run0_eq (box27686_15_gram198_run32_eq)

def box27686_15_gram198 : Tree 12 := .close 50 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a390a3b7839873b5738173b781a341a490b3a9a9b8b7a88793ba819740b198b193a97398739173817390739740b398879397839873527390733270974087a390737031
private theorem box27686_15_gram198_checked : box27686_15_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram198_run (by decide +kernel)

def box27686_15_gram196 : Tree 12 := .split 10 0x984080a384938471a34184a775a1a471a051a031 3 7 (-20338269811481) box27686_15_gram197 box27686_15_gram198
private theorem box27686_15_gram196_checked : box27686_15_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram195_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram196_run box27686_15_gram196_left_eq box27686_15_gram196_right_eq box27686_15_gram197_checked box27686_15_gram198_checked

private def box27686_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram195_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram199_run0 : Option (Grid 12) := box27686_15_gram199_run0Rows.map Grid.ofRows
private theorem box27686_15_gram199_run0_eq : (box27686_15_gram195_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram199_run0 := by decide +kernel

private theorem box27686_15_gram199_run : box27686_15_gram195_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram199_run0 :=
  box27686_15_gram199_run0_eq

def box27686_15_gram199 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram199_checked : box27686_15_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram195_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram199_run (by decide +kernel)

def box27686_15_gram195 : Tree 12 := .split 13 0x879398715041a94097404031a0739143a4715471437197417031 1 10 (180333093025585) box27686_15_gram196 box27686_15_gram199
private theorem box27686_15_gram195_checked : box27686_15_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram189_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram195_run box27686_15_gram195_left_eq box27686_15_gram195_right_eq box27686_15_gram196_checked box27686_15_gram199_checked

def box27686_15_gram189 : Tree 12 := .split 1 0x87a3 1 7 (-137347822306155) box27686_15_gram190 box27686_15_gram195
private theorem box27686_15_gram189_checked : box27686_15_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram188_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram189_run box27686_15_gram189_left_eq box27686_15_gram189_right_eq box27686_15_gram190_checked box27686_15_gram195_checked

private def box27686_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram188_right.bind (run row27686Orientation.signs 3 0x954187a375a3))).map Grid.toRows)
private def box27686_15_gram200_run0 : Option (Grid 12) := box27686_15_gram200_run0Rows.map Grid.ofRows
private theorem box27686_15_gram200_run0_eq : (box27686_15_gram188_right.bind (run row27686Orientation.signs 3 0x954187a375a3)) = box27686_15_gram200_run0 := by decide +kernel

private theorem box27686_15_gram200_run : box27686_15_gram188_right.bind (run row27686Orientation.signs 3 0x954187a375a3) = box27686_15_gram200_run0 :=
  box27686_15_gram200_run0_eq

private def box27686_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram200_run0 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram200_left : Option (Grid 12) := box27686_15_gram200_leftRows.map Grid.ofRows
private theorem box27686_15_gram200_left_eq : splitChild? row27686Orientation.signs box27686_15_gram200_run0 0 0 1 7 (-137347822306155) false = box27686_15_gram200_left := by decide +kernel

private def box27686_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram200_run0 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram200_right : Option (Grid 12) := box27686_15_gram200_rightRows.map Grid.ofRows
private theorem box27686_15_gram200_right_eq : splitChild? row27686Orientation.signs box27686_15_gram200_run0 0 0 1 7 (-137347822306155) true = box27686_15_gram200_right := by decide +kernel

private def box27686_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram200_left.bind (run row27686Orientation.signs 32 0xb385b375b7838573875385b9b3a995b8b7a885a787a38793a983ba73a9739873b57395738573537173519740b7a8b398a37587a375a3ba83a983b7839873a35170314031b398437587a387939873537173519840974084a7a47587a375a3879384939073a3514031987097404375807354715371974175317031))).map Grid.toRows)
private def box27686_15_gram201_run0 : Option (Grid 12) := box27686_15_gram201_run0Rows.map Grid.ofRows
private theorem box27686_15_gram201_run0_eq : (box27686_15_gram200_left.bind (run row27686Orientation.signs 32 0xb385b375b7838573875385b9b3a995b8b7a885a787a38793a983ba73a9739873b57395738573537173519740b7a8b398a37587a375a3ba83a983b7839873a35170314031b398437587a387939873537173519840974084a7a47587a375a3879384939073a3514031987097404375807354715371974175317031)) = box27686_15_gram201_run0 := by decide +kernel

private def box27686_15_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram201_run0.bind (run row27686Orientation.signs 29 0xb385b375b7838573875385b9b3a995b8b7a885a787a38793a983ba73a9739873b57395738573537173519740b7a8b398a37587a375a3ba83a983))).map Grid.toRows)
private def box27686_15_gram201_run32 : Option (Grid 12) := box27686_15_gram201_run32Rows.map Grid.ofRows
private theorem box27686_15_gram201_run32_eq : (box27686_15_gram201_run0.bind (run row27686Orientation.signs 29 0xb385b375b7838573875385b9b3a995b8b7a885a787a38793a983ba73a9739873b57395738573537173519740b7a8b398a37587a375a3ba83a983)) = box27686_15_gram201_run32 := by decide +kernel

private theorem box27686_15_gram201_run : box27686_15_gram200_left.bind (run row27686Orientation.signs 61 0xb385b375b7838573875385b9b3a995b8b7a885a787a38793a983ba73a9739873b57395738573537173519740b7a8b398a37587a375a3ba83a983b7839873a35170314031b398437587a387939873537173519840974084a7a47587a375a3879384939073a3514031987097404375807354715371974175317031) = box27686_15_gram201_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb385b375b7838573875385b9b3a995b8b7a885a787a38793a983ba73a9739873b57395738573537173519740b7a8b398a37587a375a3ba83a983b7839873a35170314031b398437587a387939873537173519840974084a7a47587a375a3879384939073a3514031987097404375807354715371974175317031 box27686_15_gram201_run0_eq (box27686_15_gram201_run32_eq)

def box27686_15_gram201 : Tree 12 := .close 61 0xb385b375b7838573875385b9b3a995b8b7a885a787a38793a983ba73a9739873b57395738573537173519740b7a8b398a37587a375a3ba83a983b7839873a35170314031b398437587a387939873537173519840974084a7a47587a375a3879384939073a3514031987097404375807354715371974175317031
private theorem box27686_15_gram201_checked : box27686_15_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram200_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram201_run (by decide +kernel)

private def box27686_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram200_right.bind (run row27686Orientation.signs 5 0x40315073437197417031))).map Grid.toRows)
private def box27686_15_gram202_run0 : Option (Grid 12) := box27686_15_gram202_run0Rows.map Grid.ofRows
private theorem box27686_15_gram202_run0_eq : (box27686_15_gram200_right.bind (run row27686Orientation.signs 5 0x40315073437197417031)) = box27686_15_gram202_run0 := by decide +kernel

private theorem box27686_15_gram202_run : box27686_15_gram200_right.bind (run row27686Orientation.signs 5 0x40315073437197417031) = box27686_15_gram202_run0 :=
  box27686_15_gram202_run0_eq

private def box27686_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram202_run0 0 0 1 10 (181307497095590) false).map Grid.toRows)
private def box27686_15_gram202_left : Option (Grid 12) := box27686_15_gram202_leftRows.map Grid.ofRows
private theorem box27686_15_gram202_left_eq : splitChild? row27686Orientation.signs box27686_15_gram202_run0 0 0 1 10 (181307497095590) false = box27686_15_gram202_left := by decide +kernel

private def box27686_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram202_run0 0 0 1 10 (181307497095590) true).map Grid.toRows)
private def box27686_15_gram202_right : Option (Grid 12) := box27686_15_gram202_rightRows.map Grid.ofRows
private theorem box27686_15_gram202_right_eq : splitChild? row27686Orientation.signs box27686_15_gram202_run0 0 0 1 10 (181307497095590) true = box27686_15_gram202_right := by decide +kernel

private def box27686_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram202_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram203_run0 : Option (Grid 12) := box27686_15_gram203_run0Rows.map Grid.ofRows
private theorem box27686_15_gram203_run0_eq : (box27686_15_gram202_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a341)) = box27686_15_gram203_run0 := by decide +kernel

private theorem box27686_15_gram203_run : box27686_15_gram202_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a341) = box27686_15_gram203_run0 :=
  box27686_15_gram203_run0_eq

private def box27686_15_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram203_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram203_left : Option (Grid 12) := box27686_15_gram203_leftRows.map Grid.ofRows
private theorem box27686_15_gram203_left_eq : splitChild? row27686Orientation.signs box27686_15_gram203_run0 0 0 3 7 (3565060736462) false = box27686_15_gram203_left := by decide +kernel

private def box27686_15_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram203_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram203_right : Option (Grid 12) := box27686_15_gram203_rightRows.map Grid.ofRows
private theorem box27686_15_gram203_right_eq : splitChild? row27686Orientation.signs box27686_15_gram203_run0 0 0 3 7 (3565060736462) true = box27686_15_gram203_right := by decide +kernel

private def box27686_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram203_left.bind (run row27686Orientation.signs 19 0xb783b398879398739840847184a787a387938073a3419840974084a787a38493807343717031))).map Grid.toRows)
private def box27686_15_gram204_run0 : Option (Grid 12) := box27686_15_gram204_run0Rows.map Grid.ofRows
private theorem box27686_15_gram204_run0_eq : (box27686_15_gram203_left.bind (run row27686Orientation.signs 19 0xb783b398879398739840847184a787a387938073a3419840974084a787a38493807343717031)) = box27686_15_gram204_run0 := by decide +kernel

private theorem box27686_15_gram204_run : box27686_15_gram203_left.bind (run row27686Orientation.signs 19 0xb783b398879398739840847184a787a387938073a3419840974084a787a38493807343717031) = box27686_15_gram204_run0 :=
  box27686_15_gram204_run0_eq

private def box27686_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram204_run0 0 0 1 7 (-125781897624852) false).map Grid.toRows)
private def box27686_15_gram204_left : Option (Grid 12) := box27686_15_gram204_leftRows.map Grid.ofRows
private theorem box27686_15_gram204_left_eq : splitChild? row27686Orientation.signs box27686_15_gram204_run0 0 0 1 7 (-125781897624852) false = box27686_15_gram204_left := by decide +kernel

private def box27686_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram204_run0 0 0 1 7 (-125781897624852) true).map Grid.toRows)
private def box27686_15_gram204_right : Option (Grid 12) := box27686_15_gram204_rightRows.map Grid.ofRows
private theorem box27686_15_gram204_right_eq : splitChild? row27686Orientation.signs box27686_15_gram204_run0 0 0 1 7 (-125781897624852) true = box27686_15_gram204_right := by decide +kernel

private def box27686_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram204_left.bind (run row27686Orientation.signs 32 0xb873b7538753537185b975b9b3a9a9b895b8b7a8b5a8ba988793a983a973987395738573ba8185719740b1988793b193978398739173817390734031974087a375a3a371537143717031))).map Grid.toRows)
private def box27686_15_gram205_run0 : Option (Grid 12) := box27686_15_gram205_run0Rows.map Grid.ofRows
private theorem box27686_15_gram205_run0_eq : (box27686_15_gram204_left.bind (run row27686Orientation.signs 32 0xb873b7538753537185b975b9b3a9a9b895b8b7a8b5a8ba988793a983a973987395738573ba8185719740b1988793b193978398739173817390734031974087a375a3a371537143717031)) = box27686_15_gram205_run0 := by decide +kernel

private def box27686_15_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram205_run0.bind (run row27686Orientation.signs 5 0xb873b7538753537185b9))).map Grid.toRows)
private def box27686_15_gram205_run32 : Option (Grid 12) := box27686_15_gram205_run32Rows.map Grid.ofRows
private theorem box27686_15_gram205_run32_eq : (box27686_15_gram205_run0.bind (run row27686Orientation.signs 5 0xb873b7538753537185b9)) = box27686_15_gram205_run32 := by decide +kernel

private theorem box27686_15_gram205_run : box27686_15_gram204_left.bind (run row27686Orientation.signs 37 0xb873b7538753537185b975b9b3a9a9b895b8b7a8b5a8ba988793a983a973987395738573ba8185719740b1988793b193978398739173817390734031974087a375a3a371537143717031) = box27686_15_gram205_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb873b7538753537185b975b9b3a9a9b895b8b7a8b5a8ba988793a983a973987395738573ba8185719740b1988793b193978398739173817390734031974087a375a3a371537143717031 box27686_15_gram205_run0_eq (box27686_15_gram205_run32_eq)

def box27686_15_gram205 : Tree 12 := .close 37 0xb873b7538753537185b975b9b3a9a9b895b8b7a8b5a8ba988793a983a973987395738573ba8185719740b1988793b193978398739173817390734031974087a375a3a371537143717031
private theorem box27686_15_gram205_checked : box27686_15_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram204_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram205_run (by decide +kernel)

private def box27686_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram204_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b375b2658793b193b783ba739873b5735273917381739740b7a8b39875a387939873a27321739073ba81537140313270974087a375a3b19391738173a37143717031))).map Grid.toRows)
private def box27686_15_gram206_run0 : Option (Grid 12) := box27686_15_gram206_run0Rows.map Grid.ofRows
private theorem box27686_15_gram206_run0_eq : (box27686_15_gram204_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b375b2658793b193b783ba739873b5735273917381739740b7a8b39875a387939873a27321739073ba81537140313270974087a375a3b19391738173a37143717031)) = box27686_15_gram206_run0 := by decide +kernel

private def box27686_15_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram206_run0.bind (run row27686Orientation.signs 11 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b375))).map Grid.toRows)
private def box27686_15_gram206_run32 : Option (Grid 12) := box27686_15_gram206_run32Rows.map Grid.ofRows
private theorem box27686_15_gram206_run32_eq : (box27686_15_gram206_run0.bind (run row27686Orientation.signs 11 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b375)) = box27686_15_gram206_run32 := by decide +kernel

private theorem box27686_15_gram206_run : box27686_15_gram204_right.bind (run row27686Orientation.signs 43 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b375b2658793b193b783ba739873b5735273917381739740b7a8b39875a387939873a27321739073ba81537140313270974087a375a3b19391738173a37143717031) = box27686_15_gram206_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b375b2658793b193b783ba739873b5735273917381739740b7a8b39875a387939873a27321739073ba81537140313270974087a375a3b19391738173a37143717031 box27686_15_gram206_run0_eq (box27686_15_gram206_run32_eq)

def box27686_15_gram206 : Tree 12 := .close 43 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b375b2658793b193b783ba739873b5735273917381739740b7a8b39875a387939873a27321739073ba81537140313270974087a375a3b19391738173a37143717031
private theorem box27686_15_gram206_checked : box27686_15_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram204_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram206_run (by decide +kernel)

def box27686_15_gram204 : Tree 12 := .split 19 0xb783b398879398739840847184a787a387938073a3419840974084a787a38493807343717031 1 7 (-125781897624852) box27686_15_gram205 box27686_15_gram206
private theorem box27686_15_gram204_checked : box27686_15_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram203_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram204_run box27686_15_gram204_left_eq box27686_15_gram204_right_eq box27686_15_gram205_checked box27686_15_gram206_checked

private def box27686_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram203_right.bind (run row27686Orientation.signs 12 0x9840847184a787a3879384939840974084a7849380737031))).map Grid.toRows)
private def box27686_15_gram207_run0 : Option (Grid 12) := box27686_15_gram207_run0Rows.map Grid.ofRows
private theorem box27686_15_gram207_run0_eq : (box27686_15_gram203_right.bind (run row27686Orientation.signs 12 0x9840847184a787a3879384939840974084a7849380737031)) = box27686_15_gram207_run0 := by decide +kernel

private theorem box27686_15_gram207_run : box27686_15_gram203_right.bind (run row27686Orientation.signs 12 0x9840847184a787a3879384939840974084a7849380737031) = box27686_15_gram207_run0 :=
  box27686_15_gram207_run0_eq

private def box27686_15_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram207_run0 0 0 1 7 (-125781897624852) false).map Grid.toRows)
private def box27686_15_gram207_left : Option (Grid 12) := box27686_15_gram207_leftRows.map Grid.ofRows
private theorem box27686_15_gram207_left_eq : splitChild? row27686Orientation.signs box27686_15_gram207_run0 0 0 1 7 (-125781897624852) false = box27686_15_gram207_left := by decide +kernel

private def box27686_15_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram207_run0 0 0 1 7 (-125781897624852) true).map Grid.toRows)
private def box27686_15_gram207_right : Option (Grid 12) := box27686_15_gram207_rightRows.map Grid.ofRows
private theorem box27686_15_gram207_right_eq : splitChild? row27686Orientation.signs box27686_15_gram207_run0 0 0 1 7 (-125781897624852) true = box27686_15_gram207_right := by decide +kernel

private def box27686_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram207_left.bind (run row27686Orientation.signs 22 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b7839873a34140319740437175317031))).map Grid.toRows)
private def box27686_15_gram208_run0 : Option (Grid 12) := box27686_15_gram208_run0Rows.map Grid.ofRows
private theorem box27686_15_gram208_run0_eq : (box27686_15_gram207_left.bind (run row27686Orientation.signs 22 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b7839873a34140319740437175317031)) = box27686_15_gram208_run0 := by decide +kernel

private theorem box27686_15_gram208_run : box27686_15_gram207_left.bind (run row27686Orientation.signs 22 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b7839873a34140319740437175317031) = box27686_15_gram208_run0 :=
  box27686_15_gram208_run0_eq

def box27686_15_gram208 : Tree 12 := .close 22 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b7839873a34140319740437175317031
private theorem box27686_15_gram208_checked : box27686_15_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram208_run (by decide +kernel)

private def box27686_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram207_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b5735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a375a387939873a27321739073a34140313270974087a39073a471a37143717031))).map Grid.toRows)
private def box27686_15_gram209_run0 : Option (Grid 12) := box27686_15_gram209_run0Rows.map Grid.ofRows
private theorem box27686_15_gram209_run0_eq : (box27686_15_gram207_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b5735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a375a387939873a27321739073a34140313270974087a39073a471a37143717031)) = box27686_15_gram209_run0 := by decide +kernel

private def box27686_15_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram209_run0.bind (run row27686Orientation.signs 4 0xa15252b6b2a3b573))).map Grid.toRows)
private def box27686_15_gram209_run32 : Option (Grid 12) := box27686_15_gram209_run32Rows.map Grid.ofRows
private theorem box27686_15_gram209_run32_eq : (box27686_15_gram209_run0.bind (run row27686Orientation.signs 4 0xa15252b6b2a3b573)) = box27686_15_gram209_run32 := by decide +kernel

private theorem box27686_15_gram209_run : box27686_15_gram207_right.bind (run row27686Orientation.signs 36 0xa15252b6b2a3b5735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a375a387939873a27321739073a34140313270974087a39073a471a37143717031) = box27686_15_gram209_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa15252b6b2a3b5735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a375a387939873a27321739073a34140313270974087a39073a471a37143717031 box27686_15_gram209_run0_eq (box27686_15_gram209_run32_eq)

def box27686_15_gram209 : Tree 12 := .close 36 0xa15252b6b2a3b5735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a375a387939873a27321739073a34140313270974087a39073a471a37143717031
private theorem box27686_15_gram209_checked : box27686_15_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram209_run (by decide +kernel)

def box27686_15_gram207 : Tree 12 := .split 12 0x9840847184a787a3879384939840974084a7849380737031 1 7 (-125781897624852) box27686_15_gram208 box27686_15_gram209
private theorem box27686_15_gram207_checked : box27686_15_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram203_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram207_run box27686_15_gram207_left_eq box27686_15_gram207_right_eq box27686_15_gram208_checked box27686_15_gram209_checked

def box27686_15_gram203 : Tree 12 := .split 6 0x98a3a94087a1a471a051a341 3 7 (3565060736462) box27686_15_gram204 box27686_15_gram207
private theorem box27686_15_gram203_checked : box27686_15_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram202_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram203_run box27686_15_gram203_left_eq box27686_15_gram203_right_eq box27686_15_gram204_checked box27686_15_gram207_checked

private def box27686_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram202_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram210_run0 : Option (Grid 12) := box27686_15_gram210_run0Rows.map Grid.ofRows
private theorem box27686_15_gram210_run0_eq : (box27686_15_gram202_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram210_run0 := by decide +kernel

private theorem box27686_15_gram210_run : box27686_15_gram202_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram210_run0 :=
  box27686_15_gram210_run0_eq

def box27686_15_gram210 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram210_checked : box27686_15_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram202_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram210_run (by decide +kernel)

def box27686_15_gram202 : Tree 12 := .split 5 0x40315073437197417031 1 10 (181307497095590) box27686_15_gram203 box27686_15_gram210
private theorem box27686_15_gram202_checked : box27686_15_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram200_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram202_run box27686_15_gram202_left_eq box27686_15_gram202_right_eq box27686_15_gram203_checked box27686_15_gram210_checked

def box27686_15_gram200 : Tree 12 := .split 3 0x954187a375a3 1 7 (-137347822306155) box27686_15_gram201 box27686_15_gram202
private theorem box27686_15_gram200_checked : box27686_15_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram188_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram200_run box27686_15_gram200_left_eq box27686_15_gram200_right_eq box27686_15_gram201_checked box27686_15_gram202_checked

def box27686_15_gram188 : Tree 12 := .split 9 0x437580a3a03175a154a1a471a451a351a931 3 7 (-8386604537509) box27686_15_gram189 box27686_15_gram200
theorem box27686_15_gram188_checked : box27686_15_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram188_run box27686_15_gram188_left_eq box27686_15_gram188_right_eq box27686_15_gram189_checked box27686_15_gram200_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
