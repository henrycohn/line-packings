module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram170_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_28_gram198_run0 : Option (Grid 12) := box27686_28_gram198_run0Rows.map Grid.ofRows
private theorem box27686_28_gram198_run0_eq : (box27686_28_gram170_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_28_gram198_run0 := by decide +kernel

private theorem box27686_28_gram198_run : box27686_28_gram170_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_28_gram198_run0 :=
  box27686_28_gram198_run0_eq

private def box27686_28_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram198_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram198_left : Option (Grid 12) := box27686_28_gram198_leftRows.map Grid.ofRows
private theorem box27686_28_gram198_left_eq : splitChild? row27686Orientation.signs box27686_28_gram198_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram198_left := by decide +kernel

private def box27686_28_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram198_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram198_right : Option (Grid 12) := box27686_28_gram198_rightRows.map Grid.ofRows
private theorem box27686_28_gram198_right_eq : splitChild? row27686Orientation.signs box27686_28_gram198_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram198_right := by decide +kernel

private def box27686_28_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram198_left.bind (run row27686Orientation.signs 10 0x80a3a341a041403197409574a471437197417031))).map Grid.toRows)
private def box27686_28_gram199_run0 : Option (Grid 12) := box27686_28_gram199_run0Rows.map Grid.ofRows
private theorem box27686_28_gram199_run0_eq : (box27686_28_gram198_left.bind (run row27686Orientation.signs 10 0x80a3a341a041403197409574a471437197417031)) = box27686_28_gram199_run0 := by decide +kernel

private theorem box27686_28_gram199_run : box27686_28_gram198_left.bind (run row27686Orientation.signs 10 0x80a3a341a041403197409574a471437197417031) = box27686_28_gram199_run0 :=
  box27686_28_gram199_run0_eq

private def box27686_28_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram199_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram199_left : Option (Grid 12) := box27686_28_gram199_leftRows.map Grid.ofRows
private theorem box27686_28_gram199_left_eq : splitChild? row27686Orientation.signs box27686_28_gram199_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram199_left := by decide +kernel

private def box27686_28_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram199_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram199_right : Option (Grid 12) := box27686_28_gram199_rightRows.map Grid.ofRows
private theorem box27686_28_gram199_right_eq : splitChild? row27686Orientation.signs box27686_28_gram199_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram199_right := by decide +kernel

private def box27686_28_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram199_left.bind (run row27686Orientation.signs 18 0x807387939870974080a387939173907380735073a04140319870974087a3907343717031))).map Grid.toRows)
private def box27686_28_gram200_run0 : Option (Grid 12) := box27686_28_gram200_run0Rows.map Grid.ofRows
private theorem box27686_28_gram200_run0_eq : (box27686_28_gram199_left.bind (run row27686Orientation.signs 18 0x807387939870974080a387939173907380735073a04140319870974087a3907343717031)) = box27686_28_gram200_run0 := by decide +kernel

private theorem box27686_28_gram200_run : box27686_28_gram199_left.bind (run row27686Orientation.signs 18 0x807387939870974080a387939173907380735073a04140319870974087a3907343717031) = box27686_28_gram200_run0 :=
  box27686_28_gram200_run0_eq

private def box27686_28_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram200_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram200_left : Option (Grid 12) := box27686_28_gram200_leftRows.map Grid.ofRows
private theorem box27686_28_gram200_left_eq : splitChild? row27686Orientation.signs box27686_28_gram200_run0 0 0 1 10 (152780222060810) false = box27686_28_gram200_left := by decide +kernel

private def box27686_28_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram200_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram200_right : Option (Grid 12) := box27686_28_gram200_rightRows.map Grid.ofRows
private theorem box27686_28_gram200_right_eq : splitChild? row27686Orientation.signs box27686_28_gram200_run0 0 0 1 10 (152780222060810) true = box27686_28_gram200_right := by decide +kernel

private def box27686_28_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram200_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051))).map Grid.toRows)
private def box27686_28_gram201_run0 : Option (Grid 12) := box27686_28_gram201_run0Rows.map Grid.ofRows
private theorem box27686_28_gram201_run0_eq : (box27686_28_gram200_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051)) = box27686_28_gram201_run0 := by decide +kernel

private theorem box27686_28_gram201_run : box27686_28_gram200_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051) = box27686_28_gram201_run0 :=
  box27686_28_gram201_run0_eq

private def box27686_28_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram201_run0 0 0 1 7 (-149811930228766) false).map Grid.toRows)
private def box27686_28_gram201_left : Option (Grid 12) := box27686_28_gram201_leftRows.map Grid.ofRows
private theorem box27686_28_gram201_left_eq : splitChild? row27686Orientation.signs box27686_28_gram201_run0 0 0 1 7 (-149811930228766) false = box27686_28_gram201_left := by decide +kernel

private def box27686_28_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram201_run0 0 0 1 7 (-149811930228766) true).map Grid.toRows)
private def box27686_28_gram201_right : Option (Grid 12) := box27686_28_gram201_rightRows.map Grid.ofRows
private theorem box27686_28_gram201_right_eq : splitChild? row27686Orientation.signs box27686_28_gram201_run0 0 0 1 7 (-149811930228766) true = box27686_28_gram201_right := by decide +kernel

private def box27686_28_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram201_left.bind (run row27686Orientation.signs 15 0xa9b8ba81a940b198b1939873917381739073a041974087a3a471a3717031))).map Grid.toRows)
private def box27686_28_gram202_run0 : Option (Grid 12) := box27686_28_gram202_run0Rows.map Grid.ofRows
private theorem box27686_28_gram202_run0_eq : (box27686_28_gram201_left.bind (run row27686Orientation.signs 15 0xa9b8ba81a940b198b1939873917381739073a041974087a3a471a3717031)) = box27686_28_gram202_run0 := by decide +kernel

private theorem box27686_28_gram202_run : box27686_28_gram201_left.bind (run row27686Orientation.signs 15 0xa9b8ba81a940b198b1939873917381739073a041974087a3a471a3717031) = box27686_28_gram202_run0 :=
  box27686_28_gram202_run0_eq

def box27686_28_gram202 : Tree 12 := .close 15 0xa9b8ba81a940b198b1939873917381739073a041974087a3a471a3717031
private theorem box27686_28_gram202_checked : box27686_28_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram201_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram202_run (by decide +kernel)

private def box27686_28_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram201_right.bind (run row27686Orientation.signs 19 0xa09790a4a0949740a9b89873ba81a04140319740b19887a3b19391738173a471a37143717031))).map Grid.toRows)
private def box27686_28_gram203_run0 : Option (Grid 12) := box27686_28_gram203_run0Rows.map Grid.ofRows
private theorem box27686_28_gram203_run0_eq : (box27686_28_gram201_right.bind (run row27686Orientation.signs 19 0xa09790a4a0949740a9b89873ba81a04140319740b19887a3b19391738173a471a37143717031)) = box27686_28_gram203_run0 := by decide +kernel

private theorem box27686_28_gram203_run : box27686_28_gram201_right.bind (run row27686Orientation.signs 19 0xa09790a4a0949740a9b89873ba81a04140319740b19887a3b19391738173a471a37143717031) = box27686_28_gram203_run0 :=
  box27686_28_gram203_run0_eq

def box27686_28_gram203 : Tree 12 := .close 19 0xa09790a4a0949740a9b89873ba81a04140319740b19887a3b19391738173a471a37143717031
private theorem box27686_28_gram203_checked : box27686_28_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram203_run (by decide +kernel)

def box27686_28_gram201 : Tree 12 := .split 6 0xb398987387a3a341a471a051 1 7 (-149811930228766) box27686_28_gram202 box27686_28_gram203
private theorem box27686_28_gram201_checked : box27686_28_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram200_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram201_run box27686_28_gram201_left_eq box27686_28_gram201_right_eq box27686_28_gram202_checked box27686_28_gram203_checked

private def box27686_28_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram200_right.bind (run row27686Orientation.signs 29 0x803181b9b1a5917497a380a3b5739173a34197a0a490b3a9a9b8b7a8b783ba81b198b1938173a940b3989873a341a04187a375a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram204_run0 : Option (Grid 12) := box27686_28_gram204_run0Rows.map Grid.ofRows
private theorem box27686_28_gram204_run0_eq : (box27686_28_gram200_right.bind (run row27686Orientation.signs 29 0x803181b9b1a5917497a380a3b5739173a34197a0a490b3a9a9b8b7a8b783ba81b198b1938173a940b3989873a341a04187a375a1a471a051a341)) = box27686_28_gram204_run0 := by decide +kernel

private theorem box27686_28_gram204_run : box27686_28_gram200_right.bind (run row27686Orientation.signs 29 0x803181b9b1a5917497a380a3b5739173a34197a0a490b3a9a9b8b7a8b783ba81b198b1938173a940b3989873a341a04187a375a1a471a051a341) = box27686_28_gram204_run0 :=
  box27686_28_gram204_run0_eq

def box27686_28_gram204 : Tree 12 := .close 29 0x803181b9b1a5917497a380a3b5739173a34197a0a490b3a9a9b8b7a8b783ba81b198b1938173a940b3989873a341a04187a375a1a471a051a341
private theorem box27686_28_gram204_checked : box27686_28_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram200_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram204_run (by decide +kernel)

def box27686_28_gram200 : Tree 12 := .split 18 0x807387939870974080a387939173907380735073a04140319870974087a3907343717031 1 10 (152780222060810) box27686_28_gram201 box27686_28_gram204
private theorem box27686_28_gram200_checked : box27686_28_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram200_run box27686_28_gram200_left_eq box27686_28_gram200_right_eq box27686_28_gram201_checked box27686_28_gram204_checked

private def box27686_28_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram199_right.bind (run row27686Orientation.signs 12 0x8793987087939173907380739870974087a3907350737031))).map Grid.toRows)
private def box27686_28_gram205_run0 : Option (Grid 12) := box27686_28_gram205_run0Rows.map Grid.ofRows
private theorem box27686_28_gram205_run0_eq : (box27686_28_gram199_right.bind (run row27686Orientation.signs 12 0x8793987087939173907380739870974087a3907350737031)) = box27686_28_gram205_run0 := by decide +kernel

private theorem box27686_28_gram205_run : box27686_28_gram199_right.bind (run row27686Orientation.signs 12 0x8793987087939173907380739870974087a3907350737031) = box27686_28_gram205_run0 :=
  box27686_28_gram205_run0_eq

private def box27686_28_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram205_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram205_left : Option (Grid 12) := box27686_28_gram205_leftRows.map Grid.ofRows
private theorem box27686_28_gram205_left_eq : splitChild? row27686Orientation.signs box27686_28_gram205_run0 0 0 1 10 (152780222060810) false = box27686_28_gram205_left := by decide +kernel

private def box27686_28_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram205_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram205_right : Option (Grid 12) := box27686_28_gram205_rightRows.map Grid.ofRows
private theorem box27686_28_gram205_right_eq : splitChild? row27686Orientation.signs box27686_28_gram205_run0 0 0 1 10 (152780222060810) true = box27686_28_gram205_right := by decide +kernel

private def box27686_28_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram205_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341))).map Grid.toRows)
private def box27686_28_gram206_run0 : Option (Grid 12) := box27686_28_gram206_run0Rows.map Grid.ofRows
private theorem box27686_28_gram206_run0_eq : (box27686_28_gram205_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341)) = box27686_28_gram206_run0 := by decide +kernel

private theorem box27686_28_gram206_run : box27686_28_gram205_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341) = box27686_28_gram206_run0 :=
  box27686_28_gram206_run0_eq

private def box27686_28_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram206_run0 0 0 1 7 (-149811930228766) false).map Grid.toRows)
private def box27686_28_gram206_left : Option (Grid 12) := box27686_28_gram206_leftRows.map Grid.ofRows
private theorem box27686_28_gram206_left_eq : splitChild? row27686Orientation.signs box27686_28_gram206_run0 0 0 1 7 (-149811930228766) false = box27686_28_gram206_left := by decide +kernel

private def box27686_28_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram206_run0 0 0 1 7 (-149811930228766) true).map Grid.toRows)
private def box27686_28_gram206_right : Option (Grid 12) := box27686_28_gram206_rightRows.map Grid.ofRows
private theorem box27686_28_gram206_right_eq : splitChild? row27686Orientation.signs box27686_28_gram206_run0 0 0 1 7 (-149811930228766) true = box27686_28_gram206_right := by decide +kernel

private def box27686_28_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram206_left.bind (run row27686Orientation.signs 16 0xa9b8ba81a940b198b193819398739173a0414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_28_gram207_run0 : Option (Grid 12) := box27686_28_gram207_run0Rows.map Grid.ofRows
private theorem box27686_28_gram207_run0_eq : (box27686_28_gram206_left.bind (run row27686Orientation.signs 16 0xa9b8ba81a940b198b193819398739173a0414031974087a3a471a37143717031)) = box27686_28_gram207_run0 := by decide +kernel

private theorem box27686_28_gram207_run : box27686_28_gram206_left.bind (run row27686Orientation.signs 16 0xa9b8ba81a940b198b193819398739173a0414031974087a3a471a37143717031) = box27686_28_gram207_run0 :=
  box27686_28_gram207_run0_eq

def box27686_28_gram207 : Tree 12 := .close 16 0xa9b8ba81a940b198b193819398739173a0414031974087a3a471a37143717031
private theorem box27686_28_gram207_checked : box27686_28_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram206_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram207_run (by decide +kernel)

private def box27686_28_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram206_right.bind (run row27686Orientation.signs 16 0x40a9a9b8ba81a940b198b1939873917381739740a041403187a3a471a3714371))).map Grid.toRows)
private def box27686_28_gram208_run0 : Option (Grid 12) := box27686_28_gram208_run0Rows.map Grid.ofRows
private theorem box27686_28_gram208_run0_eq : (box27686_28_gram206_right.bind (run row27686Orientation.signs 16 0x40a9a9b8ba81a940b198b1939873917381739740a041403187a3a471a3714371)) = box27686_28_gram208_run0 := by decide +kernel

private theorem box27686_28_gram208_run : box27686_28_gram206_right.bind (run row27686Orientation.signs 16 0x40a9a9b8ba81a940b198b1939873917381739740a041403187a3a471a3714371) = box27686_28_gram208_run0 :=
  box27686_28_gram208_run0_eq

def box27686_28_gram208 : Tree 12 := .close 16 0x40a9a9b8ba81a940b198b1939873917381739740a041403187a3a471a3714371
private theorem box27686_28_gram208_checked : box27686_28_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram206_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram208_run (by decide +kernel)

def box27686_28_gram206 : Tree 12 := .split 5 0xb398987387a3a051a341 1 7 (-149811930228766) box27686_28_gram207 box27686_28_gram208
private theorem box27686_28_gram206_checked : box27686_28_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram205_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram206_run box27686_28_gram206_left_eq box27686_28_gram206_right_eq box27686_28_gram207_checked box27686_28_gram208_checked

private def box27686_28_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram205_right.bind (run row27686Orientation.signs 32 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a39873a351a94087a35371a341a0419510957375a1a471a051))).map Grid.toRows)
private def box27686_28_gram209_run0 : Option (Grid 12) := box27686_28_gram209_run0Rows.map Grid.ofRows
private theorem box27686_28_gram209_run0_eq : (box27686_28_gram205_right.bind (run row27686Orientation.signs 32 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a39873a351a94087a35371a341a0419510957375a1a471a051)) = box27686_28_gram209_run0 := by decide +kernel

private def box27686_28_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram209_run0.bind (run row27686Orientation.signs 7 0x987398b19731b197b1a5917497a3))).map Grid.toRows)
private def box27686_28_gram209_run32 : Option (Grid 12) := box27686_28_gram209_run32Rows.map Grid.ofRows
private theorem box27686_28_gram209_run32_eq : (box27686_28_gram209_run0.bind (run row27686Orientation.signs 7 0x987398b19731b197b1a5917497a3)) = box27686_28_gram209_run32 := by decide +kernel

private theorem box27686_28_gram209_run : box27686_28_gram205_right.bind (run row27686Orientation.signs 39 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a39873a351a94087a35371a341a0419510957375a1a471a051) = box27686_28_gram209_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a39873a351a94087a35371a341a0419510957375a1a471a051 box27686_28_gram209_run0_eq (box27686_28_gram209_run32_eq)

def box27686_28_gram209 : Tree 12 := .close 39 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a39873a351a94087a35371a341a0419510957375a1a471a051
private theorem box27686_28_gram209_checked : box27686_28_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram205_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram209_run (by decide +kernel)

def box27686_28_gram205 : Tree 12 := .split 12 0x8793987087939173907380739870974087a3907350737031 1 10 (152780222060810) box27686_28_gram206 box27686_28_gram209
private theorem box27686_28_gram205_checked : box27686_28_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram205_run box27686_28_gram205_left_eq box27686_28_gram205_right_eq box27686_28_gram206_checked box27686_28_gram209_checked

def box27686_28_gram199 : Tree 12 := .split 10 0x80a3a341a041403197409574a471437197417031 3 7 (-14329785043531) box27686_28_gram200 box27686_28_gram205
private theorem box27686_28_gram199_checked : box27686_28_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram199_run box27686_28_gram199_left_eq box27686_28_gram199_right_eq box27686_28_gram200_checked box27686_28_gram205_checked

private def box27686_28_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram198_right.bind (run row27686Orientation.signs 7 0x9740974140319143a47143717031))).map Grid.toRows)
private def box27686_28_gram210_run0 : Option (Grid 12) := box27686_28_gram210_run0Rows.map Grid.ofRows
private theorem box27686_28_gram210_run0_eq : (box27686_28_gram198_right.bind (run row27686Orientation.signs 7 0x9740974140319143a47143717031)) = box27686_28_gram210_run0 := by decide +kernel

private theorem box27686_28_gram210_run : box27686_28_gram198_right.bind (run row27686Orientation.signs 7 0x9740974140319143a47143717031) = box27686_28_gram210_run0 :=
  box27686_28_gram210_run0_eq

private def box27686_28_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram210_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram210_left : Option (Grid 12) := box27686_28_gram210_leftRows.map Grid.ofRows
private theorem box27686_28_gram210_left_eq : splitChild? row27686Orientation.signs box27686_28_gram210_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram210_left := by decide +kernel

private def box27686_28_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram210_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram210_right : Option (Grid 12) := box27686_28_gram210_rightRows.map Grid.ofRows
private theorem box27686_28_gram210_right_eq : splitChild? row27686Orientation.signs box27686_28_gram210_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram210_right := by decide +kernel

private def box27686_28_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram210_left.bind (run row27686Orientation.signs 16 0x847184a787939870974087a380a3907350738091a341a0414031917343717031))).map Grid.toRows)
private def box27686_28_gram211_run0 : Option (Grid 12) := box27686_28_gram211_run0Rows.map Grid.ofRows
private theorem box27686_28_gram211_run0_eq : (box27686_28_gram210_left.bind (run row27686Orientation.signs 16 0x847184a787939870974087a380a3907350738091a341a0414031917343717031)) = box27686_28_gram211_run0 := by decide +kernel

private theorem box27686_28_gram211_run : box27686_28_gram210_left.bind (run row27686Orientation.signs 16 0x847184a787939870974087a380a3907350738091a341a0414031917343717031) = box27686_28_gram211_run0 :=
  box27686_28_gram211_run0_eq

private def box27686_28_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram211_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram211_left : Option (Grid 12) := box27686_28_gram211_leftRows.map Grid.ofRows
private theorem box27686_28_gram211_left_eq : splitChild? row27686Orientation.signs box27686_28_gram211_run0 0 0 1 10 (152780222060810) false = box27686_28_gram211_left := by decide +kernel

private def box27686_28_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram211_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram211_right : Option (Grid 12) := box27686_28_gram211_rightRows.map Grid.ofRows
private theorem box27686_28_gram211_right_eq : splitChild? row27686Orientation.signs box27686_28_gram211_run0 0 0 1 10 (152780222060810) true = box27686_28_gram211_right := by decide +kernel

private def box27686_28_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram211_left.bind (run row27686Orientation.signs 8 0x984080a38493a04198408493a471a051))).map Grid.toRows)
private def box27686_28_gram212_run0 : Option (Grid 12) := box27686_28_gram212_run0Rows.map Grid.ofRows
private theorem box27686_28_gram212_run0_eq : (box27686_28_gram211_left.bind (run row27686Orientation.signs 8 0x984080a38493a04198408493a471a051)) = box27686_28_gram212_run0 := by decide +kernel

private theorem box27686_28_gram212_run : box27686_28_gram211_left.bind (run row27686Orientation.signs 8 0x984080a38493a04198408493a471a051) = box27686_28_gram212_run0 :=
  box27686_28_gram212_run0_eq

private def box27686_28_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram212_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram212_left : Option (Grid 12) := box27686_28_gram212_leftRows.map Grid.ofRows
private theorem box27686_28_gram212_left_eq : splitChild? row27686Orientation.signs box27686_28_gram212_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram212_left := by decide +kernel

private def box27686_28_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram212_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram212_right : Option (Grid 12) := box27686_28_gram212_rightRows.map Grid.ofRows
private theorem box27686_28_gram212_right_eq : splitChild? row27686Orientation.signs box27686_28_gram212_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram212_right := by decide +kernel

private def box27686_28_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram212_left.bind (run row27686Orientation.signs 32 0xb753b791b197b1a5917497a3b783b573b781a341a4909140b3a9a9b8b7a881739073ba81b1988793b1938173a9409740b39887939873917390735371a0414031974087a3907375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram213_run0 : Option (Grid 12) := box27686_28_gram213_run0Rows.map Grid.ofRows
private theorem box27686_28_gram213_run0_eq : (box27686_28_gram212_left.bind (run row27686Orientation.signs 32 0xb753b791b197b1a5917497a3b783b573b781a341a4909140b3a9a9b8b7a881739073ba81b1988793b1938173a9409740b39887939873917390735371a0414031974087a3907375a1a471a37143717031)) = box27686_28_gram213_run0 := by decide +kernel

private def box27686_28_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram213_run0.bind (run row27686Orientation.signs 8 0xb753b791b197b1a5917497a3b783b573))).map Grid.toRows)
private def box27686_28_gram213_run32 : Option (Grid 12) := box27686_28_gram213_run32Rows.map Grid.ofRows
private theorem box27686_28_gram213_run32_eq : (box27686_28_gram213_run0.bind (run row27686Orientation.signs 8 0xb753b791b197b1a5917497a3b783b573)) = box27686_28_gram213_run32 := by decide +kernel

private theorem box27686_28_gram213_run : box27686_28_gram212_left.bind (run row27686Orientation.signs 40 0xb753b791b197b1a5917497a3b783b573b781a341a4909140b3a9a9b8b7a881739073ba81b1988793b1938173a9409740b39887939873917390735371a0414031974087a3907375a1a471a37143717031) = box27686_28_gram213_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb753b791b197b1a5917497a3b783b573b781a341a4909140b3a9a9b8b7a881739073ba81b1988793b1938173a9409740b39887939873917390735371a0414031974087a3907375a1a471a37143717031 box27686_28_gram213_run0_eq (box27686_28_gram213_run32_eq)

def box27686_28_gram213 : Tree 12 := .close 40 0xb753b791b197b1a5917497a3b783b573b781a341a4909140b3a9a9b8b7a881739073ba81b1988793b1938173a9409740b39887939873917390735371a0414031974087a3907375a1a471a37143717031
private theorem box27686_28_gram213_checked : box27686_28_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram212_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram213_run (by decide +kernel)

private def box27686_28_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram212_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375b7a3ba93b793b375b793b573b375b783b573b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b3988793987390735371a0414031974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram214_run0 : Option (Grid 12) := box27686_28_gram214_run0Rows.map Grid.ofRows
private theorem box27686_28_gram214_run0_eq : (box27686_28_gram212_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375b7a3ba93b793b375b793b573b375b783b573b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b3988793987390735371a0414031974087a375a1a471a37143717031)) = box27686_28_gram214_run0 := by decide +kernel

private def box27686_28_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram214_run0.bind (run row27686Orientation.signs 8 0xa3b9a3b8b375b7a3ba93b793b375b793))).map Grid.toRows)
private def box27686_28_gram214_run32 : Option (Grid 12) := box27686_28_gram214_run32Rows.map Grid.ofRows
private theorem box27686_28_gram214_run32_eq : (box27686_28_gram214_run0.bind (run row27686Orientation.signs 8 0xa3b9a3b8b375b7a3ba93b793b375b793)) = box27686_28_gram214_run32 := by decide +kernel

private theorem box27686_28_gram214_run : box27686_28_gram212_right.bind (run row27686Orientation.signs 40 0xa3b9a3b8b375b7a3ba93b793b375b793b573b375b783b573b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b3988793987390735371a0414031974087a375a1a471a37143717031) = box27686_28_gram214_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa3b9a3b8b375b7a3ba93b793b375b793b573b375b783b573b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b3988793987390735371a0414031974087a375a1a471a37143717031 box27686_28_gram214_run0_eq (box27686_28_gram214_run32_eq)

def box27686_28_gram214 : Tree 12 := .close 40 0xa3b9a3b8b375b7a3ba93b793b375b793b573b375b783b573b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b3988793987390735371a0414031974087a375a1a471a37143717031
private theorem box27686_28_gram214_checked : box27686_28_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram212_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram214_run (by decide +kernel)

def box27686_28_gram212 : Tree 12 := .split 8 0x984080a38493a04198408493a471a051 1 7 (-129244998758839) box27686_28_gram213 box27686_28_gram214
private theorem box27686_28_gram212_checked : box27686_28_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram211_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram212_run box27686_28_gram212_left_eq box27686_28_gram212_right_eq box27686_28_gram213_checked box27686_28_gram214_checked

private def box27686_28_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram211_right.bind (run row27686Orientation.signs 10 0xb39887939873984087a380a38493a051a341a041))).map Grid.toRows)
private def box27686_28_gram215_run0 : Option (Grid 12) := box27686_28_gram215_run0Rows.map Grid.ofRows
private theorem box27686_28_gram215_run0_eq : (box27686_28_gram211_right.bind (run row27686Orientation.signs 10 0xb39887939873984087a380a38493a051a341a041)) = box27686_28_gram215_run0 := by decide +kernel

private theorem box27686_28_gram215_run : box27686_28_gram211_right.bind (run row27686Orientation.signs 10 0xb39887939873984087a380a38493a051a341a041) = box27686_28_gram215_run0 :=
  box27686_28_gram215_run0_eq

private def box27686_28_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram215_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram215_left : Option (Grid 12) := box27686_28_gram215_leftRows.map Grid.ofRows
private theorem box27686_28_gram215_left_eq : splitChild? row27686Orientation.signs box27686_28_gram215_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram215_left := by decide +kernel

private def box27686_28_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram215_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram215_right : Option (Grid 12) := box27686_28_gram215_rightRows.map Grid.ofRows
private theorem box27686_28_gram215_right_eq : splitChild? row27686Orientation.signs box27686_28_gram215_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram215_right := by decide +kernel

private def box27686_28_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram215_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b398b19875a38793b1939873917390735371a04132709740907375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram216_run0 : Option (Grid 12) := box27686_28_gram216_run0Rows.map Grid.ofRows
private theorem box27686_28_gram216_run0_eq : (box27686_28_gram215_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b398b19875a38793b1939873917390735371a04132709740907375a1a471a3717031)) = box27686_28_gram216_run0 := by decide +kernel

private theorem box27686_28_gram216_run : box27686_28_gram215_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b398b19875a38793b1939873917390735371a04132709740907375a1a471a3717031) = box27686_28_gram216_run0 :=
  box27686_28_gram216_run0_eq

def box27686_28_gram216 : Tree 12 := .close 30 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b398b19875a38793b1939873917390735371a04132709740907375a1a471a3717031
private theorem box27686_28_gram216_checked : box27686_28_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram215_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram216_run (by decide +kernel)

private def box27686_28_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram215_right.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5b573b7328091b265917497a3b57352738173b78132a0b3a9a9b8b7a8b398b198879398738173ba815371a9409740b19887a375a390a380a38793b193a9839873a273917381735371a341a04140313270a9409740914087a3a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram217_run0 : Option (Grid 12) := box27686_28_gram217_run0Rows.map Grid.ofRows
private theorem box27686_28_gram217_run0_eq : (box27686_28_gram215_right.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5b573b7328091b265917497a3b57352738173b78132a0b3a9a9b8b7a8b398b198879398738173ba815371a9409740b19887a375a390a380a38793b193a9839873a273917381735371a341a04140313270a9409740914087a3a073907375a1a471a37143717031)) = box27686_28_gram217_run0 := by decide +kernel

private def box27686_28_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram217_run0.bind (run row27686Orientation.signs 23 0x803181b991b8b1a5b573b7328091b265917497a3b57352738173b78132a0b3a9a9b8b7a8b398b198879398738173))).map Grid.toRows)
private def box27686_28_gram217_run32 : Option (Grid 12) := box27686_28_gram217_run32Rows.map Grid.ofRows
private theorem box27686_28_gram217_run32_eq : (box27686_28_gram217_run0.bind (run row27686Orientation.signs 23 0x803181b991b8b1a5b573b7328091b265917497a3b57352738173b78132a0b3a9a9b8b7a8b398b198879398738173)) = box27686_28_gram217_run32 := by decide +kernel

private theorem box27686_28_gram217_run : box27686_28_gram215_right.bind (run row27686Orientation.signs 55 0x803181b991b8b1a5b573b7328091b265917497a3b57352738173b78132a0b3a9a9b8b7a8b398b198879398738173ba815371a9409740b19887a375a390a380a38793b193a9839873a273917381735371a341a04140313270a9409740914087a3a073907375a1a471a37143717031) = box27686_28_gram217_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x803181b991b8b1a5b573b7328091b265917497a3b57352738173b78132a0b3a9a9b8b7a8b398b198879398738173ba815371a9409740b19887a375a390a380a38793b193a9839873a273917381735371a341a04140313270a9409740914087a3a073907375a1a471a37143717031 box27686_28_gram217_run0_eq (box27686_28_gram217_run32_eq)

def box27686_28_gram217 : Tree 12 := .close 55 0x803181b991b8b1a5b573b7328091b265917497a3b57352738173b78132a0b3a9a9b8b7a8b398b198879398738173ba815371a9409740b19887a375a390a380a38793b193a9839873a273917381735371a341a04140313270a9409740914087a3a073907375a1a471a37143717031
private theorem box27686_28_gram217_checked : box27686_28_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram215_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram217_run (by decide +kernel)

def box27686_28_gram215 : Tree 12 := .split 10 0xb39887939873984087a380a38493a051a341a041 1 7 (-129244998758839) box27686_28_gram216 box27686_28_gram217
private theorem box27686_28_gram215_checked : box27686_28_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram211_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram215_run box27686_28_gram215_left_eq box27686_28_gram215_right_eq box27686_28_gram216_checked box27686_28_gram217_checked

def box27686_28_gram211 : Tree 12 := .split 16 0x847184a787939870974087a380a3907350738091a341a0414031917343717031 1 10 (152780222060810) box27686_28_gram212 box27686_28_gram215
private theorem box27686_28_gram211_checked : box27686_28_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram210_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram211_run box27686_28_gram211_left_eq box27686_28_gram211_right_eq box27686_28_gram212_checked box27686_28_gram215_checked

private def box27686_28_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram210_right.bind (run row27686Orientation.signs 4 0x9173974050737031))).map Grid.toRows)
private def box27686_28_gram218_run0 : Option (Grid 12) := box27686_28_gram218_run0Rows.map Grid.ofRows
private theorem box27686_28_gram218_run0_eq : (box27686_28_gram210_right.bind (run row27686Orientation.signs 4 0x9173974050737031)) = box27686_28_gram218_run0 := by decide +kernel

private theorem box27686_28_gram218_run : box27686_28_gram210_right.bind (run row27686Orientation.signs 4 0x9173974050737031) = box27686_28_gram218_run0 :=
  box27686_28_gram218_run0_eq

private def box27686_28_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram218_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram218_left : Option (Grid 12) := box27686_28_gram218_leftRows.map Grid.ofRows
private theorem box27686_28_gram218_left_eq : splitChild? row27686Orientation.signs box27686_28_gram218_run0 0 0 1 10 (152780222060810) false = box27686_28_gram218_left := by decide +kernel

private def box27686_28_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram218_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram218_right : Option (Grid 12) := box27686_28_gram218_rightRows.map Grid.ofRows
private theorem box27686_28_gram218_right_eq : splitChild? row27686Orientation.signs box27686_28_gram218_run0 0 0 1 10 (152780222060810) true = box27686_28_gram218_right := by decide +kernel

private def box27686_28_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram218_left.bind (run row27686Orientation.signs 9 0x84a7879398a3a94087a3a341a041a471a051))).map Grid.toRows)
private def box27686_28_gram219_run0 : Option (Grid 12) := box27686_28_gram219_run0Rows.map Grid.ofRows
private theorem box27686_28_gram219_run0_eq : (box27686_28_gram218_left.bind (run row27686Orientation.signs 9 0x84a7879398a3a94087a3a341a041a471a051)) = box27686_28_gram219_run0 := by decide +kernel

private theorem box27686_28_gram219_run : box27686_28_gram218_left.bind (run row27686Orientation.signs 9 0x84a7879398a3a94087a3a341a041a471a051) = box27686_28_gram219_run0 :=
  box27686_28_gram219_run0_eq

private def box27686_28_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram219_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram219_left : Option (Grid 12) := box27686_28_gram219_leftRows.map Grid.ofRows
private theorem box27686_28_gram219_left_eq : splitChild? row27686Orientation.signs box27686_28_gram219_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram219_left := by decide +kernel

private def box27686_28_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram219_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram219_right : Option (Grid 12) := box27686_28_gram219_rightRows.map Grid.ofRows
private theorem box27686_28_gram219_right_eq : splitChild? row27686Orientation.signs box27686_28_gram219_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram219_right := by decide +kernel

private def box27686_28_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram219_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173817390739740b39887a387939873527390735371a341a041403132709840974087a38493807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_28_gram220_run0 : Option (Grid 12) := box27686_28_gram220_run0Rows.map Grid.ofRows
private theorem box27686_28_gram220_run0_eq : (box27686_28_gram219_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173817390739740b39887a387939873527390735371a341a041403132709840974087a38493807375a1a4718471a37143717031)) = box27686_28_gram220_run0 := by decide +kernel

private def box27686_28_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram220_run0.bind (run row27686Orientation.signs 11 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781))).map Grid.toRows)
private def box27686_28_gram220_run32 : Option (Grid 12) := box27686_28_gram220_run32Rows.map Grid.ofRows
private theorem box27686_28_gram220_run32_eq : (box27686_28_gram220_run0.bind (run row27686Orientation.signs 11 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781)) = box27686_28_gram220_run32 := by decide +kernel

private theorem box27686_28_gram220_run : box27686_28_gram219_left.bind (run row27686Orientation.signs 43 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173817390739740b39887a387939873527390735371a341a041403132709840974087a38493807375a1a4718471a37143717031) = box27686_28_gram220_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173817390739740b39887a387939873527390735371a341a041403132709840974087a38493807375a1a4718471a37143717031 box27686_28_gram220_run0_eq (box27686_28_gram220_run32_eq)

def box27686_28_gram220 : Tree 12 := .close 43 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173817390739740b39887a387939873527390735371a341a041403132709840974087a38493807375a1a4718471a37143717031
private theorem box27686_28_gram220_checked : box27686_28_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram219_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram220_run (by decide +kernel)

private def box27686_28_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram219_right.bind (run row27686Orientation.signs 11 0x9840974087a384939073807375a1a4718471a3717031))).map Grid.toRows)
private def box27686_28_gram221_run0 : Option (Grid 12) := box27686_28_gram221_run0Rows.map Grid.ofRows
private theorem box27686_28_gram221_run0_eq : (box27686_28_gram219_right.bind (run row27686Orientation.signs 11 0x9840974087a384939073807375a1a4718471a3717031)) = box27686_28_gram221_run0 := by decide +kernel

private theorem box27686_28_gram221_run : box27686_28_gram219_right.bind (run row27686Orientation.signs 11 0x9840974087a384939073807375a1a4718471a3717031) = box27686_28_gram221_run0 :=
  box27686_28_gram221_run0_eq

private def box27686_28_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram221_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram221_left : Option (Grid 12) := box27686_28_gram221_leftRows.map Grid.ofRows
private theorem box27686_28_gram221_left_eq : splitChild? row27686Orientation.signs box27686_28_gram221_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram221_left := by decide +kernel

private def box27686_28_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram221_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram221_right : Option (Grid 12) := box27686_28_gram221_rightRows.map Grid.ofRows
private theorem box27686_28_gram221_right_eq : splitChild? row27686Orientation.signs box27686_28_gram221_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram221_right := by decide +kernel

private def box27686_28_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram221_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a887939873ba81a9409740b198b19398735273917381739073403132709740b39887a387939873a0739073a37143717031))).map Grid.toRows)
private def box27686_28_gram222_run0 : Option (Grid 12) := box27686_28_gram222_run0Rows.map Grid.ofRows
private theorem box27686_28_gram222_run0_eq : (box27686_28_gram221_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a887939873ba81a9409740b198b19398735273917381739073403132709740b39887a387939873a0739073a37143717031)) = box27686_28_gram222_run0 := by decide +kernel

private theorem box27686_28_gram222_run : box27686_28_gram221_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a887939873ba81a9409740b198b19398735273917381739073403132709740b39887a387939873a0739073a37143717031) = box27686_28_gram222_run0 :=
  box27686_28_gram222_run0_eq

def box27686_28_gram222 : Tree 12 := .close 32 0x52b6b265b573b273b781b3a9a9b8b7a887939873ba81a9409740b198b19398735273917381739073403132709740b39887a387939873a0739073a37143717031
private theorem box27686_28_gram222_checked : box27686_28_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram221_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram222_run (by decide +kernel)

private def box27686_28_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram221_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8879398738173ba81a9409740b1988793b19398735273917381739073a041403132709740b39887a387939873537143717031))).map Grid.toRows)
private def box27686_28_gram223_run0 : Option (Grid 12) := box27686_28_gram223_run0Rows.map Grid.ofRows
private theorem box27686_28_gram223_run0_eq : (box27686_28_gram221_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8879398738173ba81a9409740b1988793b19398735273917381739073a041403132709740b39887a387939873537143717031)) = box27686_28_gram223_run0 := by decide +kernel

private def box27686_28_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram223_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_28_gram223_run32 : Option (Grid 12) := box27686_28_gram223_run32Rows.map Grid.ofRows
private theorem box27686_28_gram223_run32_eq : (box27686_28_gram223_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_28_gram223_run32 := by decide +kernel

private theorem box27686_28_gram223_run : box27686_28_gram221_right.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b781b3a9a9b8b7a8879398738173ba81a9409740b1988793b19398735273917381739073a041403132709740b39887a387939873537143717031) = box27686_28_gram223_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b781b3a9a9b8b7a8879398738173ba81a9409740b1988793b19398735273917381739073a041403132709740b39887a387939873537143717031 box27686_28_gram223_run0_eq (box27686_28_gram223_run32_eq)

def box27686_28_gram223 : Tree 12 := .close 33 0x52b6b265b573b273b781b3a9a9b8b7a8879398738173ba81a9409740b1988793b19398735273917381739073a041403132709740b39887a387939873537143717031
private theorem box27686_28_gram223_checked : box27686_28_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram221_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram223_run (by decide +kernel)

def box27686_28_gram221 : Tree 12 := .split 11 0x9840974087a384939073807375a1a4718471a3717031 3 7 (-8448877442674) box27686_28_gram222 box27686_28_gram223
private theorem box27686_28_gram221_checked : box27686_28_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram219_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram221_run box27686_28_gram221_left_eq box27686_28_gram221_right_eq box27686_28_gram222_checked box27686_28_gram223_checked

def box27686_28_gram219 : Tree 12 := .split 9 0x84a7879398a3a94087a3a341a041a471a051 1 7 (-129244998758839) box27686_28_gram220 box27686_28_gram221
private theorem box27686_28_gram219_checked : box27686_28_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram218_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram219_run box27686_28_gram219_left_eq box27686_28_gram219_right_eq box27686_28_gram220_checked box27686_28_gram221_checked

private def box27686_28_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram218_right.bind (run row27686Orientation.signs 12 0x984084938471981084a787a380a3807387a1a471a341a041))).map Grid.toRows)
private def box27686_28_gram224_run0 : Option (Grid 12) := box27686_28_gram224_run0Rows.map Grid.ofRows
private theorem box27686_28_gram224_run0_eq : (box27686_28_gram218_right.bind (run row27686Orientation.signs 12 0x984084938471981084a787a380a3807387a1a471a341a041)) = box27686_28_gram224_run0 := by decide +kernel

private theorem box27686_28_gram224_run : box27686_28_gram218_right.bind (run row27686Orientation.signs 12 0x984084938471981084a787a380a3807387a1a471a341a041) = box27686_28_gram224_run0 :=
  box27686_28_gram224_run0_eq

private def box27686_28_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram224_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram224_left : Option (Grid 12) := box27686_28_gram224_leftRows.map Grid.ofRows
private theorem box27686_28_gram224_left_eq : splitChild? row27686Orientation.signs box27686_28_gram224_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram224_left := by decide +kernel

private def box27686_28_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram224_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram224_right : Option (Grid 12) := box27686_28_gram224_rightRows.map Grid.ofRows
private theorem box27686_28_gram224_right_eq : splitChild? row27686Orientation.signs box27686_28_gram224_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram224_right := by decide +kernel

private def box27686_28_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram224_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b1988793b193ba83987391739073a0519740b398987340313270974087a3507375a1a471a371537143717031))).map Grid.toRows)
private def box27686_28_gram225_run0 : Option (Grid 12) := box27686_28_gram225_run0Rows.map Grid.ofRows
private theorem box27686_28_gram225_run0_eq : (box27686_28_gram224_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b1988793b193ba83987391739073a0519740b398987340313270974087a3507375a1a471a371537143717031)) = box27686_28_gram225_run0 := by decide +kernel

private def box27686_28_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram225_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b2735273))).map Grid.toRows)
private def box27686_28_gram225_run32 : Option (Grid 12) := box27686_28_gram225_run32Rows.map Grid.ofRows
private theorem box27686_28_gram225_run32_eq : (box27686_28_gram225_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b2735273)) = box27686_28_gram225_run32 := by decide +kernel

private theorem box27686_28_gram225_run : box27686_28_gram224_left.bind (run row27686Orientation.signs 37 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b1988793b193ba83987391739073a0519740b398987340313270974087a3507375a1a471a371537143717031) = box27686_28_gram225_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b1988793b193ba83987391739073a0519740b398987340313270974087a3507375a1a471a371537143717031 box27686_28_gram225_run0_eq (box27686_28_gram225_run32_eq)

def box27686_28_gram225 : Tree 12 := .close 37 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b1988793b193ba83987391739073a0519740b398987340313270974087a3507375a1a471a371537143717031
private theorem box27686_28_gram225_checked : box27686_28_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram225_run (by decide +kernel)

private def box27686_28_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram224_right.bind (run row27686Orientation.signs 32 0xa152a251213032b752b6b265b7a3b573b273b732b3a9a9b852b6b375b265b7a3b573b273b732ba81a940b19852b6b375b2659174b7a397a390a3b783b573b3a9a9b8b7a8ba81b781a940b198b19381739073b39887939783987352739173a0515031974087a375a3a27390735371a3414031327075a1a47143717031))).map Grid.toRows)
private def box27686_28_gram226_run0 : Option (Grid 12) := box27686_28_gram226_run0Rows.map Grid.ofRows
private theorem box27686_28_gram226_run0_eq : (box27686_28_gram224_right.bind (run row27686Orientation.signs 32 0xa152a251213032b752b6b265b7a3b573b273b732b3a9a9b852b6b375b265b7a3b573b273b732ba81a940b19852b6b375b2659174b7a397a390a3b783b573b3a9a9b8b7a8ba81b781a940b198b19381739073b39887939783987352739173a0515031974087a375a3a27390735371a3414031327075a1a47143717031)) = box27686_28_gram226_run0 := by decide +kernel

private def box27686_28_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram226_run0.bind (run row27686Orientation.signs 30 0xa152a251213032b752b6b265b7a3b573b273b732b3a9a9b852b6b375b265b7a3b573b273b732ba81a940b19852b6b375b2659174b7a397a390a3b783))).map Grid.toRows)
private def box27686_28_gram226_run32 : Option (Grid 12) := box27686_28_gram226_run32Rows.map Grid.ofRows
private theorem box27686_28_gram226_run32_eq : (box27686_28_gram226_run0.bind (run row27686Orientation.signs 30 0xa152a251213032b752b6b265b7a3b573b273b732b3a9a9b852b6b375b265b7a3b573b273b732ba81a940b19852b6b375b2659174b7a397a390a3b783)) = box27686_28_gram226_run32 := by decide +kernel

private theorem box27686_28_gram226_run : box27686_28_gram224_right.bind (run row27686Orientation.signs 62 0xa152a251213032b752b6b265b7a3b573b273b732b3a9a9b852b6b375b265b7a3b573b273b732ba81a940b19852b6b375b2659174b7a397a390a3b783b573b3a9a9b8b7a8ba81b781a940b198b19381739073b39887939783987352739173a0515031974087a375a3a27390735371a3414031327075a1a47143717031) = box27686_28_gram226_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa152a251213032b752b6b265b7a3b573b273b732b3a9a9b852b6b375b265b7a3b573b273b732ba81a940b19852b6b375b2659174b7a397a390a3b783b573b3a9a9b8b7a8ba81b781a940b198b19381739073b39887939783987352739173a0515031974087a375a3a27390735371a3414031327075a1a47143717031 box27686_28_gram226_run0_eq (box27686_28_gram226_run32_eq)

def box27686_28_gram226 : Tree 12 := .close 62 0xa152a251213032b752b6b265b7a3b573b273b732b3a9a9b852b6b375b265b7a3b573b273b732ba81a940b19852b6b375b2659174b7a397a390a3b783b573b3a9a9b8b7a8ba81b781a940b198b19381739073b39887939783987352739173a0515031974087a375a3a27390735371a3414031327075a1a47143717031
private theorem box27686_28_gram226_checked : box27686_28_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram226_run (by decide +kernel)

def box27686_28_gram224 : Tree 12 := .split 12 0x984084938471981084a787a380a3807387a1a471a341a041 1 7 (-129244998758839) box27686_28_gram225 box27686_28_gram226
private theorem box27686_28_gram224_checked : box27686_28_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram218_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram224_run box27686_28_gram224_left_eq box27686_28_gram224_right_eq box27686_28_gram225_checked box27686_28_gram226_checked

def box27686_28_gram218 : Tree 12 := .split 4 0x9173974050737031 1 10 (152780222060810) box27686_28_gram219 box27686_28_gram224
private theorem box27686_28_gram218_checked : box27686_28_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram210_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram218_run box27686_28_gram218_left_eq box27686_28_gram218_right_eq box27686_28_gram219_checked box27686_28_gram224_checked

def box27686_28_gram210 : Tree 12 := .split 7 0x9740974140319143a47143717031 3 7 (-14329785043531) box27686_28_gram211 box27686_28_gram218
private theorem box27686_28_gram210_checked : box27686_28_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram198_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram210_run box27686_28_gram210_left_eq box27686_28_gram210_right_eq box27686_28_gram211_checked box27686_28_gram218_checked

def box27686_28_gram198 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139528464493802) box27686_28_gram199 box27686_28_gram210
theorem box27686_28_gram198_checked : box27686_28_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram198_run box27686_28_gram198_left_eq box27686_28_gram198_right_eq box27686_28_gram199_checked box27686_28_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
