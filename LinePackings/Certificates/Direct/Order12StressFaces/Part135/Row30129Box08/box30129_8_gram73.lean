module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds

/-! # Gram checks for row 30129 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_8_gram73_run0 : Option (Grid 12) := box30129_8_gram73_run0Rows.map Grid.ofRows
private theorem box30129_8_gram73_run0_eq : (box30129_8_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_8_gram73_run0 := by decide +kernel

private theorem box30129_8_gram73_run : box30129_8_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_8_gram73_run0 :=
  box30129_8_gram73_run0_eq

private def box30129_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram73_run0 0 0 2 8 (-134123476592726) false).map Grid.toRows)
private def box30129_8_gram73_left : Option (Grid 12) := box30129_8_gram73_leftRows.map Grid.ofRows
private theorem box30129_8_gram73_left_eq : splitChild? row30129Orientation.signs box30129_8_gram73_run0 0 0 2 8 (-134123476592726) false = box30129_8_gram73_left := by decide +kernel

private def box30129_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram73_run0 0 0 2 8 (-134123476592726) true).map Grid.toRows)
private def box30129_8_gram73_right : Option (Grid 12) := box30129_8_gram73_rightRows.map Grid.ofRows
private theorem box30129_8_gram73_right_eq : splitChild? row30129Orientation.signs box30129_8_gram73_run0 0 0 2 8 (-134123476592726) true = box30129_8_gram73_right := by decide +kernel

private theorem box30129_8_gram74_run : box30129_8_gram73_left.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram73_left :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram73_left

private def box30129_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram73_left 0 0 5 8 (-83567690755010) false).map Grid.toRows)
private def box30129_8_gram74_left : Option (Grid 12) := box30129_8_gram74_leftRows.map Grid.ofRows
private theorem box30129_8_gram74_left_eq : splitChild? row30129Orientation.signs box30129_8_gram73_left 0 0 5 8 (-83567690755010) false = box30129_8_gram74_left := by decide +kernel

private def box30129_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram73_left 0 0 5 8 (-83567690755010) true).map Grid.toRows)
private def box30129_8_gram74_right : Option (Grid 12) := box30129_8_gram74_rightRows.map Grid.ofRows
private theorem box30129_8_gram74_right_eq : splitChild? row30129Orientation.signs box30129_8_gram73_left 0 0 5 8 (-83567690755010) true = box30129_8_gram74_right := by decide +kernel

private def box30129_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram74_left.bind (run row30129Orientation.signs 2 0x98b4b485))).map Grid.toRows)
private def box30129_8_gram75_run0 : Option (Grid 12) := box30129_8_gram75_run0Rows.map Grid.ofRows
private theorem box30129_8_gram75_run0_eq : (box30129_8_gram74_left.bind (run row30129Orientation.signs 2 0x98b4b485)) = box30129_8_gram75_run0 := by decide +kernel

private theorem box30129_8_gram75_run : box30129_8_gram74_left.bind (run row30129Orientation.signs 2 0x98b4b485) = box30129_8_gram75_run0 :=
  box30129_8_gram75_run0_eq

private def box30129_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram75_run0 0 0 2 8 (-170618141446817) false).map Grid.toRows)
private def box30129_8_gram75_left : Option (Grid 12) := box30129_8_gram75_leftRows.map Grid.ofRows
private theorem box30129_8_gram75_left_eq : splitChild? row30129Orientation.signs box30129_8_gram75_run0 0 0 2 8 (-170618141446817) false = box30129_8_gram75_left := by decide +kernel

private def box30129_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram75_run0 0 0 2 8 (-170618141446817) true).map Grid.toRows)
private def box30129_8_gram75_right : Option (Grid 12) := box30129_8_gram75_rightRows.map Grid.ofRows
private theorem box30129_8_gram75_right_eq : splitChild? row30129Orientation.signs box30129_8_gram75_run0 0 0 2 8 (-170618141446817) true = box30129_8_gram75_right := by decide +kernel

private theorem box30129_8_gram76_run : box30129_8_gram75_left.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram75_left :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram75_left

private def box30129_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram75_left 0 0 5 8 (-111292458142525) false).map Grid.toRows)
private def box30129_8_gram76_left : Option (Grid 12) := box30129_8_gram76_leftRows.map Grid.ofRows
private theorem box30129_8_gram76_left_eq : splitChild? row30129Orientation.signs box30129_8_gram75_left 0 0 5 8 (-111292458142525) false = box30129_8_gram76_left := by decide +kernel

private def box30129_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram75_left 0 0 5 8 (-111292458142525) true).map Grid.toRows)
private def box30129_8_gram76_right : Option (Grid 12) := box30129_8_gram76_rightRows.map Grid.ofRows
private theorem box30129_8_gram76_right_eq : splitChild? row30129Orientation.signs box30129_8_gram75_left 0 0 5 8 (-111292458142525) true = box30129_8_gram76_right := by decide +kernel

private def box30129_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram76_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram77_run0 : Option (Grid 12) := box30129_8_gram77_run0Rows.map Grid.ofRows
private theorem box30129_8_gram77_run0_eq : (box30129_8_gram76_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram77_run0 := by decide +kernel

private theorem box30129_8_gram77_run : box30129_8_gram76_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram77_run0 :=
  box30129_8_gram77_run0_eq

def box30129_8_gram77 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram77_checked : box30129_8_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram76_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram77_run (by decide +kernel)

private def box30129_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram76_right.bind (run row30129Orientation.signs 6 0x65828652615264b865828652))).map Grid.toRows)
private def box30129_8_gram78_run0 : Option (Grid 12) := box30129_8_gram78_run0Rows.map Grid.ofRows
private theorem box30129_8_gram78_run0_eq : (box30129_8_gram76_right.bind (run row30129Orientation.signs 6 0x65828652615264b865828652)) = box30129_8_gram78_run0 := by decide +kernel

private theorem box30129_8_gram78_run : box30129_8_gram76_right.bind (run row30129Orientation.signs 6 0x65828652615264b865828652) = box30129_8_gram78_run0 :=
  box30129_8_gram78_run0_eq

private def box30129_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram78_run0 0 0 4 5 (138892650844391) false).map Grid.toRows)
private def box30129_8_gram78_left : Option (Grid 12) := box30129_8_gram78_leftRows.map Grid.ofRows
private theorem box30129_8_gram78_left_eq : splitChild? row30129Orientation.signs box30129_8_gram78_run0 0 0 4 5 (138892650844391) false = box30129_8_gram78_left := by decide +kernel

private def box30129_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram78_run0 0 0 4 5 (138892650844391) true).map Grid.toRows)
private def box30129_8_gram78_right : Option (Grid 12) := box30129_8_gram78_rightRows.map Grid.ofRows
private theorem box30129_8_gram78_right_eq : splitChild? row30129Orientation.signs box30129_8_gram78_run0 0 0 4 5 (138892650844391) true = box30129_8_gram78_right := by decide +kernel

private def box30129_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram78_left.bind (run row30129Orientation.signs 15 0x21b5b265b16521656584658286b164b861b886b581b561b4b594b1949154))).map Grid.toRows)
private def box30129_8_gram79_run0 : Option (Grid 12) := box30129_8_gram79_run0Rows.map Grid.ofRows
private theorem box30129_8_gram79_run0_eq : (box30129_8_gram78_left.bind (run row30129Orientation.signs 15 0x21b5b265b16521656584658286b164b861b886b581b561b4b594b1949154)) = box30129_8_gram79_run0 := by decide +kernel

private theorem box30129_8_gram79_run : box30129_8_gram78_left.bind (run row30129Orientation.signs 15 0x21b5b265b16521656584658286b164b861b886b581b561b4b594b1949154) = box30129_8_gram79_run0 :=
  box30129_8_gram79_run0_eq

def box30129_8_gram79 : Tree 12 := .close 15 0x21b5b265b16521656584658286b164b861b886b581b561b4b594b1949154
private theorem box30129_8_gram79_checked : box30129_8_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram78_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram79_run (by decide +kernel)

private def box30129_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram78_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram80_run0 : Option (Grid 12) := box30129_8_gram80_run0Rows.map Grid.ofRows
private theorem box30129_8_gram80_run0_eq : (box30129_8_gram78_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram80_run0 := by decide +kernel

private theorem box30129_8_gram80_run : box30129_8_gram78_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram80_run0 :=
  box30129_8_gram80_run0_eq

def box30129_8_gram80 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram80_checked : box30129_8_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram78_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram80_run (by decide +kernel)

def box30129_8_gram78 : Tree 12 := .split 6 0x65828652615264b865828652 4 5 (138892650844391) box30129_8_gram79 box30129_8_gram80
private theorem box30129_8_gram78_checked : box30129_8_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram76_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram78_run box30129_8_gram78_left_eq box30129_8_gram78_right_eq box30129_8_gram79_checked box30129_8_gram80_checked

def box30129_8_gram76 : Tree 12 := .split 0 0x0 5 8 (-111292458142525) box30129_8_gram77 box30129_8_gram78
private theorem box30129_8_gram76_checked : box30129_8_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram76_run box30129_8_gram76_left_eq box30129_8_gram76_right_eq box30129_8_gram77_checked box30129_8_gram78_checked

private theorem box30129_8_gram81_run : box30129_8_gram75_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram75_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram75_right

private def box30129_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram75_right 0 0 5 8 (-111292458142525) false).map Grid.toRows)
private def box30129_8_gram81_left : Option (Grid 12) := box30129_8_gram81_leftRows.map Grid.ofRows
private theorem box30129_8_gram81_left_eq : splitChild? row30129Orientation.signs box30129_8_gram75_right 0 0 5 8 (-111292458142525) false = box30129_8_gram81_left := by decide +kernel

private def box30129_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram75_right 0 0 5 8 (-111292458142525) true).map Grid.toRows)
private def box30129_8_gram81_right : Option (Grid 12) := box30129_8_gram81_rightRows.map Grid.ofRows
private theorem box30129_8_gram81_right_eq : splitChild? row30129Orientation.signs box30129_8_gram75_right 0 0 5 8 (-111292458142525) true = box30129_8_gram81_right := by decide +kernel

private def box30129_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram81_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram82_run0 : Option (Grid 12) := box30129_8_gram82_run0Rows.map Grid.ofRows
private theorem box30129_8_gram82_run0_eq : (box30129_8_gram81_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram82_run0 := by decide +kernel

private theorem box30129_8_gram82_run : box30129_8_gram81_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram82_run0 :=
  box30129_8_gram82_run0_eq

def box30129_8_gram82 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram82_checked : box30129_8_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram81_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram82_run (by decide +kernel)

private def box30129_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram81_right.bind (run row30129Orientation.signs 19 0x21ba64b842b886b5658286b5b265658286b5b1949154658254b886b5ba85a285918565828652))).map Grid.toRows)
private def box30129_8_gram83_run0 : Option (Grid 12) := box30129_8_gram83_run0Rows.map Grid.ofRows
private theorem box30129_8_gram83_run0_eq : (box30129_8_gram81_right.bind (run row30129Orientation.signs 19 0x21ba64b842b886b5658286b5b265658286b5b1949154658254b886b5ba85a285918565828652)) = box30129_8_gram83_run0 := by decide +kernel

private theorem box30129_8_gram83_run : box30129_8_gram81_right.bind (run row30129Orientation.signs 19 0x21ba64b842b886b5658286b5b265658286b5b1949154658254b886b5ba85a285918565828652) = box30129_8_gram83_run0 :=
  box30129_8_gram83_run0_eq

private def box30129_8_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram83_run0 0 0 4 5 (138892650844391) false).map Grid.toRows)
private def box30129_8_gram83_left : Option (Grid 12) := box30129_8_gram83_leftRows.map Grid.ofRows
private theorem box30129_8_gram83_left_eq : splitChild? row30129Orientation.signs box30129_8_gram83_run0 0 0 4 5 (138892650844391) false = box30129_8_gram83_left := by decide +kernel

private def box30129_8_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram83_run0 0 0 4 5 (138892650844391) true).map Grid.toRows)
private def box30129_8_gram83_right : Option (Grid 12) := box30129_8_gram83_rightRows.map Grid.ofRows
private theorem box30129_8_gram83_right_eq : splitChild? row30129Orientation.signs box30129_8_gram83_run0 0 0 4 5 (138892650844391) true = box30129_8_gram83_right := by decide +kernel

private def box30129_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram83_left.bind (run row30129Orientation.signs 23 0x8054856286b161b8619886b561b465826152964242b886b564b581b5b265b594b294b19481949854915465824251))).map Grid.toRows)
private def box30129_8_gram84_run0 : Option (Grid 12) := box30129_8_gram84_run0Rows.map Grid.ofRows
private theorem box30129_8_gram84_run0_eq : (box30129_8_gram83_left.bind (run row30129Orientation.signs 23 0x8054856286b161b8619886b561b465826152964242b886b564b581b5b265b594b294b19481949854915465824251)) = box30129_8_gram84_run0 := by decide +kernel

private theorem box30129_8_gram84_run : box30129_8_gram83_left.bind (run row30129Orientation.signs 23 0x8054856286b161b8619886b561b465826152964242b886b564b581b5b265b594b294b19481949854915465824251) = box30129_8_gram84_run0 :=
  box30129_8_gram84_run0_eq

def box30129_8_gram84 : Tree 12 := .close 23 0x8054856286b161b8619886b561b465826152964242b886b564b581b5b265b594b294b19481949854915465824251
private theorem box30129_8_gram84_checked : box30129_8_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram83_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram84_run (by decide +kernel)

private def box30129_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram83_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram85_run0 : Option (Grid 12) := box30129_8_gram85_run0Rows.map Grid.ofRows
private theorem box30129_8_gram85_run0_eq : (box30129_8_gram83_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram85_run0 := by decide +kernel

private theorem box30129_8_gram85_run : box30129_8_gram83_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram85_run0 :=
  box30129_8_gram85_run0_eq

def box30129_8_gram85 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram85_checked : box30129_8_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram83_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram85_run (by decide +kernel)

def box30129_8_gram83 : Tree 12 := .split 19 0x21ba64b842b886b5658286b5b265658286b5b1949154658254b886b5ba85a285918565828652 4 5 (138892650844391) box30129_8_gram84 box30129_8_gram85
private theorem box30129_8_gram83_checked : box30129_8_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram81_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram83_run box30129_8_gram83_left_eq box30129_8_gram83_right_eq box30129_8_gram84_checked box30129_8_gram85_checked

def box30129_8_gram81 : Tree 12 := .split 0 0x0 5 8 (-111292458142525) box30129_8_gram82 box30129_8_gram83
private theorem box30129_8_gram81_checked : box30129_8_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram81_run box30129_8_gram81_left_eq box30129_8_gram81_right_eq box30129_8_gram82_checked box30129_8_gram83_checked

def box30129_8_gram75 : Tree 12 := .split 2 0x98b4b485 2 8 (-170618141446817) box30129_8_gram76 box30129_8_gram81
private theorem box30129_8_gram75_checked : box30129_8_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram74_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram75_run box30129_8_gram75_left_eq box30129_8_gram75_right_eq box30129_8_gram76_checked box30129_8_gram81_checked

private theorem box30129_8_gram86_run : box30129_8_gram74_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram74_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram74_right

private def box30129_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram74_right 0 0 4 5 (161973164625161) false).map Grid.toRows)
private def box30129_8_gram86_left : Option (Grid 12) := box30129_8_gram86_leftRows.map Grid.ofRows
private theorem box30129_8_gram86_left_eq : splitChild? row30129Orientation.signs box30129_8_gram74_right 0 0 4 5 (161973164625161) false = box30129_8_gram86_left := by decide +kernel

private def box30129_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram74_right 0 0 4 5 (161973164625161) true).map Grid.toRows)
private def box30129_8_gram86_right : Option (Grid 12) := box30129_8_gram86_rightRows.map Grid.ofRows
private theorem box30129_8_gram86_right_eq : splitChild? row30129Orientation.signs box30129_8_gram74_right 0 0 4 5 (161973164625161) true = box30129_8_gram86_right := by decide +kernel

private theorem box30129_8_gram87_run : box30129_8_gram86_left.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram86_left :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram86_left

private def box30129_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram86_left 0 0 2 8 (-170618141446817) false).map Grid.toRows)
private def box30129_8_gram87_left : Option (Grid 12) := box30129_8_gram87_leftRows.map Grid.ofRows
private theorem box30129_8_gram87_left_eq : splitChild? row30129Orientation.signs box30129_8_gram86_left 0 0 2 8 (-170618141446817) false = box30129_8_gram87_left := by decide +kernel

private def box30129_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram86_left 0 0 2 8 (-170618141446817) true).map Grid.toRows)
private def box30129_8_gram87_right : Option (Grid 12) := box30129_8_gram87_rightRows.map Grid.ofRows
private theorem box30129_8_gram87_right_eq : splitChild? row30129Orientation.signs box30129_8_gram86_left 0 0 2 8 (-170618141446817) true = box30129_8_gram87_right := by decide +kernel

private def box30129_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram87_left.bind (run row30129Orientation.signs 13 0x856265b88562865265b88562865265b865828652658285628652))).map Grid.toRows)
private def box30129_8_gram88_run0 : Option (Grid 12) := box30129_8_gram88_run0Rows.map Grid.ofRows
private theorem box30129_8_gram88_run0_eq : (box30129_8_gram87_left.bind (run row30129Orientation.signs 13 0x856265b88562865265b88562865265b865828652658285628652)) = box30129_8_gram88_run0 := by decide +kernel

private theorem box30129_8_gram88_run : box30129_8_gram87_left.bind (run row30129Orientation.signs 13 0x856265b88562865265b88562865265b865828652658285628652) = box30129_8_gram88_run0 :=
  box30129_8_gram88_run0_eq

def box30129_8_gram88 : Tree 12 := .close 13 0x856265b88562865265b88562865265b865828652658285628652
private theorem box30129_8_gram88_checked : box30129_8_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram87_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram88_run (by decide +kernel)

private def box30129_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram87_right.bind (run row30129Orientation.signs 3 0x86b565828652))).map Grid.toRows)
private def box30129_8_gram89_run0 : Option (Grid 12) := box30129_8_gram89_run0Rows.map Grid.ofRows
private theorem box30129_8_gram89_run0_eq : (box30129_8_gram87_right.bind (run row30129Orientation.signs 3 0x86b565828652)) = box30129_8_gram89_run0 := by decide +kernel

private theorem box30129_8_gram89_run : box30129_8_gram87_right.bind (run row30129Orientation.signs 3 0x86b565828652) = box30129_8_gram89_run0 :=
  box30129_8_gram89_run0_eq

private def box30129_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram89_run0 0 0 5 8 (-56225258668982) false).map Grid.toRows)
private def box30129_8_gram89_left : Option (Grid 12) := box30129_8_gram89_leftRows.map Grid.ofRows
private theorem box30129_8_gram89_left_eq : splitChild? row30129Orientation.signs box30129_8_gram89_run0 0 0 5 8 (-56225258668982) false = box30129_8_gram89_left := by decide +kernel

private def box30129_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram89_run0 0 0 5 8 (-56225258668982) true).map Grid.toRows)
private def box30129_8_gram89_right : Option (Grid 12) := box30129_8_gram89_rightRows.map Grid.ofRows
private theorem box30129_8_gram89_right_eq : splitChild? row30129Orientation.signs box30129_8_gram89_run0 0 0 5 8 (-56225258668982) true = box30129_8_gram89_right := by decide +kernel

private def box30129_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram89_left.bind (run row30129Orientation.signs 22 0x6085a68564b842b8b28686b565828062865286b5a6826582a652865286b5ba85b485b285a285b18565828052))).map Grid.toRows)
private def box30129_8_gram90_run0 : Option (Grid 12) := box30129_8_gram90_run0Rows.map Grid.ofRows
private theorem box30129_8_gram90_run0_eq : (box30129_8_gram89_left.bind (run row30129Orientation.signs 22 0x6085a68564b842b8b28686b565828062865286b5a6826582a652865286b5ba85b485b285a285b18565828052)) = box30129_8_gram90_run0 := by decide +kernel

private theorem box30129_8_gram90_run : box30129_8_gram89_left.bind (run row30129Orientation.signs 22 0x6085a68564b842b8b28686b565828062865286b5a6826582a652865286b5ba85b485b285a285b18565828052) = box30129_8_gram90_run0 :=
  box30129_8_gram90_run0_eq

private def box30129_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram90_run0 0 0 4 5 (139403343787288) false).map Grid.toRows)
private def box30129_8_gram90_left : Option (Grid 12) := box30129_8_gram90_leftRows.map Grid.ofRows
private theorem box30129_8_gram90_left_eq : splitChild? row30129Orientation.signs box30129_8_gram90_run0 0 0 4 5 (139403343787288) false = box30129_8_gram90_left := by decide +kernel

private def box30129_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram90_run0 0 0 4 5 (139403343787288) true).map Grid.toRows)
private def box30129_8_gram90_right : Option (Grid 12) := box30129_8_gram90_rightRows.map Grid.ofRows
private theorem box30129_8_gram90_right_eq : splitChild? row30129Orientation.signs box30129_8_gram90_run0 0 0 4 5 (139403343787288) true = box30129_8_gram90_right := by decide +kernel

private def box30129_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram90_left.bind (run row30129Orientation.signs 14 0x654161bab1a6a6b16120605461424051215450424251b19421949154))).map Grid.toRows)
private def box30129_8_gram91_run0 : Option (Grid 12) := box30129_8_gram91_run0Rows.map Grid.ofRows
private theorem box30129_8_gram91_run0_eq : (box30129_8_gram90_left.bind (run row30129Orientation.signs 14 0x654161bab1a6a6b16120605461424051215450424251b19421949154)) = box30129_8_gram91_run0 := by decide +kernel

private theorem box30129_8_gram91_run : box30129_8_gram90_left.bind (run row30129Orientation.signs 14 0x654161bab1a6a6b16120605461424051215450424251b19421949154) = box30129_8_gram91_run0 :=
  box30129_8_gram91_run0_eq

def box30129_8_gram91 : Tree 12 := .close 14 0x654161bab1a6a6b16120605461424051215450424251b19421949154
private theorem box30129_8_gram91_checked : box30129_8_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram90_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram91_run (by decide +kernel)

private def box30129_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram90_right.bind (run row30129Orientation.signs 12 0x205150414062425121ba64856085b1949154806280525041))).map Grid.toRows)
private def box30129_8_gram92_run0 : Option (Grid 12) := box30129_8_gram92_run0Rows.map Grid.ofRows
private theorem box30129_8_gram92_run0_eq : (box30129_8_gram90_right.bind (run row30129Orientation.signs 12 0x205150414062425121ba64856085b1949154806280525041)) = box30129_8_gram92_run0 := by decide +kernel

private theorem box30129_8_gram92_run : box30129_8_gram90_right.bind (run row30129Orientation.signs 12 0x205150414062425121ba64856085b1949154806280525041) = box30129_8_gram92_run0 :=
  box30129_8_gram92_run0_eq

def box30129_8_gram92 : Tree 12 := .close 12 0x205150414062425121ba64856085b1949154806280525041
private theorem box30129_8_gram92_checked : box30129_8_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram90_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram92_run (by decide +kernel)

def box30129_8_gram90 : Tree 12 := .split 22 0x6085a68564b842b8b28686b565828062865286b5a6826582a652865286b5ba85b485b285a285b18565828052 4 5 (139403343787288) box30129_8_gram91 box30129_8_gram92
private theorem box30129_8_gram90_checked : box30129_8_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram89_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram90_run box30129_8_gram90_left_eq box30129_8_gram90_right_eq box30129_8_gram91_checked box30129_8_gram92_checked

private def box30129_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram89_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_8_gram93_run0 : Option (Grid 12) := box30129_8_gram93_run0Rows.map Grid.ofRows
private theorem box30129_8_gram93_run0_eq : (box30129_8_gram89_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_8_gram93_run0 := by decide +kernel

private theorem box30129_8_gram93_run : box30129_8_gram89_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_8_gram93_run0 :=
  box30129_8_gram93_run0_eq

def box30129_8_gram93 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_8_gram93_checked : box30129_8_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram89_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram93_run (by decide +kernel)

def box30129_8_gram89 : Tree 12 := .split 3 0x86b565828652 5 8 (-56225258668982) box30129_8_gram90 box30129_8_gram93
private theorem box30129_8_gram89_checked : box30129_8_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram87_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram89_run box30129_8_gram89_left_eq box30129_8_gram89_right_eq box30129_8_gram90_checked box30129_8_gram93_checked

def box30129_8_gram87 : Tree 12 := .split 0 0x0 2 8 (-170618141446817) box30129_8_gram88 box30129_8_gram89
private theorem box30129_8_gram87_checked : box30129_8_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram86_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram87_run box30129_8_gram87_left_eq box30129_8_gram87_right_eq box30129_8_gram88_checked box30129_8_gram89_checked

private theorem box30129_8_gram94_run : box30129_8_gram86_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram86_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram86_right

private def box30129_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram86_right 0 0 2 8 (-170618141446817) false).map Grid.toRows)
private def box30129_8_gram94_left : Option (Grid 12) := box30129_8_gram94_leftRows.map Grid.ofRows
private theorem box30129_8_gram94_left_eq : splitChild? row30129Orientation.signs box30129_8_gram86_right 0 0 2 8 (-170618141446817) false = box30129_8_gram94_left := by decide +kernel

private def box30129_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram86_right 0 0 2 8 (-170618141446817) true).map Grid.toRows)
private def box30129_8_gram94_right : Option (Grid 12) := box30129_8_gram94_rightRows.map Grid.ofRows
private theorem box30129_8_gram94_right_eq : splitChild? row30129Orientation.signs box30129_8_gram86_right 0 0 2 8 (-170618141446817) true = box30129_8_gram94_right := by decide +kernel

private def box30129_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram94_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_8_gram95_run0 : Option (Grid 12) := box30129_8_gram95_run0Rows.map Grid.ofRows
private theorem box30129_8_gram95_run0_eq : (box30129_8_gram94_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_8_gram95_run0 := by decide +kernel

private theorem box30129_8_gram95_run : box30129_8_gram94_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_8_gram95_run0 :=
  box30129_8_gram95_run0_eq

def box30129_8_gram95 : Tree 12 := .close 2 0x80548562
private theorem box30129_8_gram95_checked : box30129_8_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram94_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram95_run (by decide +kernel)

private def box30129_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram94_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_8_gram96_run0 : Option (Grid 12) := box30129_8_gram96_run0Rows.map Grid.ofRows
private theorem box30129_8_gram96_run0_eq : (box30129_8_gram94_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_8_gram96_run0 := by decide +kernel

private theorem box30129_8_gram96_run : box30129_8_gram94_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_8_gram96_run0 :=
  box30129_8_gram96_run0_eq

private def box30129_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram96_run0 0 0 5 8 (-56225258668982) false).map Grid.toRows)
private def box30129_8_gram96_left : Option (Grid 12) := box30129_8_gram96_leftRows.map Grid.ofRows
private theorem box30129_8_gram96_left_eq : splitChild? row30129Orientation.signs box30129_8_gram96_run0 0 0 5 8 (-56225258668982) false = box30129_8_gram96_left := by decide +kernel

private def box30129_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram96_run0 0 0 5 8 (-56225258668982) true).map Grid.toRows)
private def box30129_8_gram96_right : Option (Grid 12) := box30129_8_gram96_rightRows.map Grid.ofRows
private theorem box30129_8_gram96_right_eq : splitChild? row30129Orientation.signs box30129_8_gram96_run0 0 0 5 8 (-56225258668982) true = box30129_8_gram96_right := by decide +kernel

private def box30129_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram96_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram97_run0 : Option (Grid 12) := box30129_8_gram97_run0Rows.map Grid.ofRows
private theorem box30129_8_gram97_run0_eq : (box30129_8_gram96_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram97_run0 := by decide +kernel

private theorem box30129_8_gram97_run : box30129_8_gram96_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram97_run0 :=
  box30129_8_gram97_run0_eq

def box30129_8_gram97 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram97_checked : box30129_8_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram96_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram97_run (by decide +kernel)

private def box30129_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram96_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_8_gram98_run0 : Option (Grid 12) := box30129_8_gram98_run0Rows.map Grid.ofRows
private theorem box30129_8_gram98_run0_eq : (box30129_8_gram96_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_8_gram98_run0 := by decide +kernel

private theorem box30129_8_gram98_run : box30129_8_gram96_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_8_gram98_run0 :=
  box30129_8_gram98_run0_eq

def box30129_8_gram98 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_8_gram98_checked : box30129_8_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram98_run (by decide +kernel)

def box30129_8_gram96 : Tree 12 := .split 2 0x65828652 5 8 (-56225258668982) box30129_8_gram97 box30129_8_gram98
private theorem box30129_8_gram96_checked : box30129_8_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram94_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram96_run box30129_8_gram96_left_eq box30129_8_gram96_right_eq box30129_8_gram97_checked box30129_8_gram98_checked

def box30129_8_gram94 : Tree 12 := .split 0 0x0 2 8 (-170618141446817) box30129_8_gram95 box30129_8_gram96
private theorem box30129_8_gram94_checked : box30129_8_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram86_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram94_run box30129_8_gram94_left_eq box30129_8_gram94_right_eq box30129_8_gram95_checked box30129_8_gram96_checked

def box30129_8_gram86 : Tree 12 := .split 0 0x0 4 5 (161973164625161) box30129_8_gram87 box30129_8_gram94
private theorem box30129_8_gram86_checked : box30129_8_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram74_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram86_run box30129_8_gram86_left_eq box30129_8_gram86_right_eq box30129_8_gram87_checked box30129_8_gram94_checked

def box30129_8_gram74 : Tree 12 := .split 0 0x0 5 8 (-83567690755010) box30129_8_gram75 box30129_8_gram86
private theorem box30129_8_gram74_checked : box30129_8_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram73_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram74_run box30129_8_gram74_left_eq box30129_8_gram74_right_eq box30129_8_gram75_checked box30129_8_gram86_checked

private theorem box30129_8_gram99_run : box30129_8_gram73_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram73_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram73_right

private def box30129_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram73_right 0 0 5 8 (-83567690755010) false).map Grid.toRows)
private def box30129_8_gram99_left : Option (Grid 12) := box30129_8_gram99_leftRows.map Grid.ofRows
private theorem box30129_8_gram99_left_eq : splitChild? row30129Orientation.signs box30129_8_gram73_right 0 0 5 8 (-83567690755010) false = box30129_8_gram99_left := by decide +kernel

private def box30129_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram73_right 0 0 5 8 (-83567690755010) true).map Grid.toRows)
private def box30129_8_gram99_right : Option (Grid 12) := box30129_8_gram99_rightRows.map Grid.ofRows
private theorem box30129_8_gram99_right_eq : splitChild? row30129Orientation.signs box30129_8_gram73_right 0 0 5 8 (-83567690755010) true = box30129_8_gram99_right := by decide +kernel

private def box30129_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram99_left.bind (run row30129Orientation.signs 14 0x915485ba54b881b5ba859185b194915485ba54b8918598b4ba85b485))).map Grid.toRows)
private def box30129_8_gram100_run0 : Option (Grid 12) := box30129_8_gram100_run0Rows.map Grid.ofRows
private theorem box30129_8_gram100_run0_eq : (box30129_8_gram99_left.bind (run row30129Orientation.signs 14 0x915485ba54b881b5ba859185b194915485ba54b8918598b4ba85b485)) = box30129_8_gram100_run0 := by decide +kernel

private theorem box30129_8_gram100_run : box30129_8_gram99_left.bind (run row30129Orientation.signs 14 0x915485ba54b881b5ba859185b194915485ba54b8918598b4ba85b485) = box30129_8_gram100_run0 :=
  box30129_8_gram100_run0_eq

private def box30129_8_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram100_run0 0 0 2 8 (-97628811738635) false).map Grid.toRows)
private def box30129_8_gram100_left : Option (Grid 12) := box30129_8_gram100_leftRows.map Grid.ofRows
private theorem box30129_8_gram100_left_eq : splitChild? row30129Orientation.signs box30129_8_gram100_run0 0 0 2 8 (-97628811738635) false = box30129_8_gram100_left := by decide +kernel

private def box30129_8_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram100_run0 0 0 2 8 (-97628811738635) true).map Grid.toRows)
private def box30129_8_gram100_right : Option (Grid 12) := box30129_8_gram100_rightRows.map Grid.ofRows
private theorem box30129_8_gram100_right_eq : splitChild? row30129Orientation.signs box30129_8_gram100_run0 0 0 2 8 (-97628811738635) true = box30129_8_gram100_right := by decide +kernel

private theorem box30129_8_gram101_run : box30129_8_gram100_left.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram100_left :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram100_left

private def box30129_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram100_left 0 0 5 8 (-111292458142525) false).map Grid.toRows)
private def box30129_8_gram101_left : Option (Grid 12) := box30129_8_gram101_leftRows.map Grid.ofRows
private theorem box30129_8_gram101_left_eq : splitChild? row30129Orientation.signs box30129_8_gram100_left 0 0 5 8 (-111292458142525) false = box30129_8_gram101_left := by decide +kernel

private def box30129_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram100_left 0 0 5 8 (-111292458142525) true).map Grid.toRows)
private def box30129_8_gram101_right : Option (Grid 12) := box30129_8_gram101_rightRows.map Grid.ofRows
private theorem box30129_8_gram101_right_eq : splitChild? row30129Orientation.signs box30129_8_gram100_left 0 0 5 8 (-111292458142525) true = box30129_8_gram101_right := by decide +kernel

private def box30129_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram101_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram102_run0 : Option (Grid 12) := box30129_8_gram102_run0Rows.map Grid.ofRows
private theorem box30129_8_gram102_run0_eq : (box30129_8_gram101_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram102_run0 := by decide +kernel

private theorem box30129_8_gram102_run : box30129_8_gram101_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram102_run0 :=
  box30129_8_gram102_run0_eq

def box30129_8_gram102 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram102_checked : box30129_8_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram101_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram102_run (by decide +kernel)

private def box30129_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram101_right.bind (run row30129Orientation.signs 10 0x21bab194915454b842b8b2a572a5ba85a2856582))).map Grid.toRows)
private def box30129_8_gram103_run0 : Option (Grid 12) := box30129_8_gram103_run0Rows.map Grid.ofRows
private theorem box30129_8_gram103_run0_eq : (box30129_8_gram101_right.bind (run row30129Orientation.signs 10 0x21bab194915454b842b8b2a572a5ba85a2856582)) = box30129_8_gram103_run0 := by decide +kernel

private theorem box30129_8_gram103_run : box30129_8_gram101_right.bind (run row30129Orientation.signs 10 0x21bab194915454b842b8b2a572a5ba85a2856582) = box30129_8_gram103_run0 :=
  box30129_8_gram103_run0_eq

private def box30129_8_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram103_run0 0 0 4 5 (138892650844391) false).map Grid.toRows)
private def box30129_8_gram103_left : Option (Grid 12) := box30129_8_gram103_leftRows.map Grid.ofRows
private theorem box30129_8_gram103_left_eq : splitChild? row30129Orientation.signs box30129_8_gram103_run0 0 0 4 5 (138892650844391) false = box30129_8_gram103_left := by decide +kernel

private def box30129_8_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram103_run0 0 0 4 5 (138892650844391) true).map Grid.toRows)
private def box30129_8_gram103_right : Option (Grid 12) := box30129_8_gram103_rightRows.map Grid.ofRows
private theorem box30129_8_gram103_right_eq : splitChild? row30129Orientation.signs box30129_8_gram103_run0 0 0 4 5 (138892650844391) true = box30129_8_gram103_right := by decide +kernel

private def box30129_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram103_left.bind (run row30129Orientation.signs 32 0x5064607350b26582b062605240527642704250b142b864b5b26572a4b0a4b284a25486b2b0926582b062a45260329081a041321064b842b82185b2658194b28486b26582905140513120321042b886b581b5ba85b594b194b28491542154a0528052984250424251))).map Grid.toRows)
private def box30129_8_gram104_run0 : Option (Grid 12) := box30129_8_gram104_run0Rows.map Grid.ofRows
private theorem box30129_8_gram104_run0_eq : (box30129_8_gram103_left.bind (run row30129Orientation.signs 32 0x5064607350b26582b062605240527642704250b142b864b5b26572a4b0a4b284a25486b2b0926582b062a45260329081a041321064b842b82185b2658194b28486b26582905140513120321042b886b581b5ba85b594b194b28491542154a0528052984250424251)) = box30129_8_gram104_run0 := by decide +kernel

private def box30129_8_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram104_run0.bind (run row30129Orientation.signs 20 0x5064607350b26582b062605240527642704250b142b864b5b26572a4b0a4b284a25486b2b0926582))).map Grid.toRows)
private def box30129_8_gram104_run32 : Option (Grid 12) := box30129_8_gram104_run32Rows.map Grid.ofRows
private theorem box30129_8_gram104_run32_eq : (box30129_8_gram104_run0.bind (run row30129Orientation.signs 20 0x5064607350b26582b062605240527642704250b142b864b5b26572a4b0a4b284a25486b2b0926582)) = box30129_8_gram104_run32 := by decide +kernel

private theorem box30129_8_gram104_run : box30129_8_gram103_left.bind (run row30129Orientation.signs 52 0x5064607350b26582b062605240527642704250b142b864b5b26572a4b0a4b284a25486b2b0926582b062a45260329081a041321064b842b82185b2658194b28486b26582905140513120321042b886b581b5ba85b594b194b28491542154a0528052984250424251) = box30129_8_gram104_run32 :=
  run_from_eq row30129Orientation.signs 32 20 0x5064607350b26582b062605240527642704250b142b864b5b26572a4b0a4b284a25486b2b0926582b062a45260329081a041321064b842b82185b2658194b28486b26582905140513120321042b886b581b5ba85b594b194b28491542154a0528052984250424251 box30129_8_gram104_run0_eq (box30129_8_gram104_run32_eq)

def box30129_8_gram104 : Tree 12 := .close 52 0x5064607350b26582b062605240527642704250b142b864b5b26572a4b0a4b284a25486b2b0926582b062a45260329081a041321064b842b82185b2658194b28486b26582905140513120321042b886b581b5ba85b594b194b28491542154a0528052984250424251
private theorem box30129_8_gram104_checked : box30129_8_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram103_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram104_run (by decide +kernel)

private def box30129_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram103_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram105_run0 : Option (Grid 12) := box30129_8_gram105_run0Rows.map Grid.ofRows
private theorem box30129_8_gram105_run0_eq : (box30129_8_gram103_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram105_run0 := by decide +kernel

private theorem box30129_8_gram105_run : box30129_8_gram103_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram105_run0 :=
  box30129_8_gram105_run0_eq

def box30129_8_gram105 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram105_checked : box30129_8_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram103_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram105_run (by decide +kernel)

def box30129_8_gram103 : Tree 12 := .split 10 0x21bab194915454b842b8b2a572a5ba85a2856582 4 5 (138892650844391) box30129_8_gram104 box30129_8_gram105
private theorem box30129_8_gram103_checked : box30129_8_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram101_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram103_run box30129_8_gram103_left_eq box30129_8_gram103_right_eq box30129_8_gram104_checked box30129_8_gram105_checked

def box30129_8_gram101 : Tree 12 := .split 0 0x0 5 8 (-111292458142525) box30129_8_gram102 box30129_8_gram103
private theorem box30129_8_gram101_checked : box30129_8_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram100_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram101_run box30129_8_gram101_left_eq box30129_8_gram101_right_eq box30129_8_gram102_checked box30129_8_gram103_checked

private def box30129_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram100_right.bind (run row30129Orientation.signs 32 0x425142b882b5b265b284b582658254828542425154b842b882b5b285b284215486b2b58254828542425142b8b2a5a2852194b28454828542425154b842b8b2a5a28591852194b2848542425142b82198b2a5a285))).map Grid.toRows)
private def box30129_8_gram106_run0 : Option (Grid 12) := box30129_8_gram106_run0Rows.map Grid.ofRows
private theorem box30129_8_gram106_run0_eq : (box30129_8_gram100_right.bind (run row30129Orientation.signs 32 0x425142b882b5b265b284b582658254828542425154b842b882b5b285b284215486b2b58254828542425142b8b2a5a2852194b28454828542425154b842b8b2a5a28591852194b2848542425142b82198b2a5a285)) = box30129_8_gram106_run0 := by decide +kernel

private def box30129_8_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram106_run0.bind (run row30129Orientation.signs 10 0x425142b882b5b265b284b5826582548285424251))).map Grid.toRows)
private def box30129_8_gram106_run32 : Option (Grid 12) := box30129_8_gram106_run32Rows.map Grid.ofRows
private theorem box30129_8_gram106_run32_eq : (box30129_8_gram106_run0.bind (run row30129Orientation.signs 10 0x425142b882b5b265b284b5826582548285424251)) = box30129_8_gram106_run32 := by decide +kernel

private theorem box30129_8_gram106_run : box30129_8_gram100_right.bind (run row30129Orientation.signs 42 0x425142b882b5b265b284b582658254828542425154b842b882b5b285b284215486b2b58254828542425142b8b2a5a2852194b28454828542425154b842b8b2a5a28591852194b2848542425142b82198b2a5a285) = box30129_8_gram106_run32 :=
  run_from_eq row30129Orientation.signs 32 10 0x425142b882b5b265b284b582658254828542425154b842b882b5b285b284215486b2b58254828542425142b8b2a5a2852194b28454828542425154b842b8b2a5a28591852194b2848542425142b82198b2a5a285 box30129_8_gram106_run0_eq (box30129_8_gram106_run32_eq)

def box30129_8_gram106 : Tree 12 := .close 42 0x425142b882b5b265b284b582658254828542425154b842b882b5b285b284215486b2b58254828542425142b8b2a5a2852194b28454828542425154b842b8b2a5a28591852194b2848542425142b82198b2a5a285
private theorem box30129_8_gram106_checked : box30129_8_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram100_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram106_run (by decide +kernel)

def box30129_8_gram100 : Tree 12 := .split 14 0x915485ba54b881b5ba859185b194915485ba54b8918598b4ba85b485 2 8 (-97628811738635) box30129_8_gram101 box30129_8_gram106
private theorem box30129_8_gram100_checked : box30129_8_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram99_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram100_run box30129_8_gram100_left_eq box30129_8_gram100_right_eq box30129_8_gram101_checked box30129_8_gram106_checked

private theorem box30129_8_gram107_run : box30129_8_gram99_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram99_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram99_right

private def box30129_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram99_right 0 0 4 5 (161973164625161) false).map Grid.toRows)
private def box30129_8_gram107_left : Option (Grid 12) := box30129_8_gram107_leftRows.map Grid.ofRows
private theorem box30129_8_gram107_left_eq : splitChild? row30129Orientation.signs box30129_8_gram99_right 0 0 4 5 (161973164625161) false = box30129_8_gram107_left := by decide +kernel

private def box30129_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram99_right 0 0 4 5 (161973164625161) true).map Grid.toRows)
private def box30129_8_gram107_right : Option (Grid 12) := box30129_8_gram107_rightRows.map Grid.ofRows
private theorem box30129_8_gram107_right_eq : splitChild? row30129Orientation.signs box30129_8_gram99_right 0 0 4 5 (161973164625161) true = box30129_8_gram107_right := by decide +kernel

private def box30129_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram107_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_8_gram108_run0 : Option (Grid 12) := box30129_8_gram108_run0Rows.map Grid.ofRows
private theorem box30129_8_gram108_run0_eq : (box30129_8_gram107_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_8_gram108_run0 := by decide +kernel

private theorem box30129_8_gram108_run : box30129_8_gram107_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_8_gram108_run0 :=
  box30129_8_gram108_run0_eq

private def box30129_8_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram108_run0 0 0 2 8 (-97628811738635) false).map Grid.toRows)
private def box30129_8_gram108_left : Option (Grid 12) := box30129_8_gram108_leftRows.map Grid.ofRows
private theorem box30129_8_gram108_left_eq : splitChild? row30129Orientation.signs box30129_8_gram108_run0 0 0 2 8 (-97628811738635) false = box30129_8_gram108_left := by decide +kernel

private def box30129_8_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram108_run0 0 0 2 8 (-97628811738635) true).map Grid.toRows)
private def box30129_8_gram108_right : Option (Grid 12) := box30129_8_gram108_rightRows.map Grid.ofRows
private theorem box30129_8_gram108_right_eq : splitChild? row30129Orientation.signs box30129_8_gram108_run0 0 0 2 8 (-97628811738635) true = box30129_8_gram108_right := by decide +kernel

private def box30129_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram108_left.bind (run row30129Orientation.signs 10 0x658286b5658286b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_8_gram109_run0 : Option (Grid 12) := box30129_8_gram109_run0Rows.map Grid.ofRows
private theorem box30129_8_gram109_run0_eq : (box30129_8_gram108_left.bind (run row30129Orientation.signs 10 0x658286b5658286b5658286b5658286b565828652)) = box30129_8_gram109_run0 := by decide +kernel

private theorem box30129_8_gram109_run : box30129_8_gram108_left.bind (run row30129Orientation.signs 10 0x658286b5658286b5658286b5658286b565828652) = box30129_8_gram109_run0 :=
  box30129_8_gram109_run0_eq

private def box30129_8_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram109_run0 0 0 5 8 (-52899362576551) false).map Grid.toRows)
private def box30129_8_gram109_left : Option (Grid 12) := box30129_8_gram109_leftRows.map Grid.ofRows
private theorem box30129_8_gram109_left_eq : splitChild? row30129Orientation.signs box30129_8_gram109_run0 0 0 5 8 (-52899362576551) false = box30129_8_gram109_left := by decide +kernel

private def box30129_8_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram109_run0 0 0 5 8 (-52899362576551) true).map Grid.toRows)
private def box30129_8_gram109_right : Option (Grid 12) := box30129_8_gram109_rightRows.map Grid.ofRows
private theorem box30129_8_gram109_right_eq : splitChild? row30129Orientation.signs box30129_8_gram109_run0 0 0 5 8 (-52899362576551) true = box30129_8_gram109_right := by decide +kernel

private def box30129_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram109_left.bind (run row30129Orientation.signs 18 0xb29421946582425164b842b886b5b26521946582425121ba42b8ba85b485b285a285b265))).map Grid.toRows)
private def box30129_8_gram110_run0 : Option (Grid 12) := box30129_8_gram110_run0Rows.map Grid.ofRows
private theorem box30129_8_gram110_run0_eq : (box30129_8_gram109_left.bind (run row30129Orientation.signs 18 0xb29421946582425164b842b886b5b26521946582425121ba42b8ba85b485b285a285b265)) = box30129_8_gram110_run0 := by decide +kernel

private theorem box30129_8_gram110_run : box30129_8_gram109_left.bind (run row30129Orientation.signs 18 0xb29421946582425164b842b886b5b26521946582425121ba42b8ba85b485b285a285b265) = box30129_8_gram110_run0 :=
  box30129_8_gram110_run0_eq

private def box30129_8_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram110_run0 0 0 4 5 (139403343787288) false).map Grid.toRows)
private def box30129_8_gram110_left : Option (Grid 12) := box30129_8_gram110_leftRows.map Grid.ofRows
private theorem box30129_8_gram110_left_eq : splitChild? row30129Orientation.signs box30129_8_gram110_run0 0 0 4 5 (139403343787288) false = box30129_8_gram110_left := by decide +kernel

private def box30129_8_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram110_run0 0 0 4 5 (139403343787288) true).map Grid.toRows)
private def box30129_8_gram110_right : Option (Grid 12) := box30129_8_gram110_rightRows.map Grid.ofRows
private theorem box30129_8_gram110_right_eq : splitChild? row30129Orientation.signs box30129_8_gram110_run0 0 0 4 5 (139403343787288) true = box30129_8_gram110_right := by decide +kernel

private def box30129_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram110_left.bind (run row30129Orientation.signs 22 0x65416420612064b842b886b560b5b2652154b054b482b562b0624062b052605250424051b284645250424251))).map Grid.toRows)
private def box30129_8_gram111_run0 : Option (Grid 12) := box30129_8_gram111_run0Rows.map Grid.ofRows
private theorem box30129_8_gram111_run0_eq : (box30129_8_gram110_left.bind (run row30129Orientation.signs 22 0x65416420612064b842b886b560b5b2652154b054b482b562b0624062b052605250424051b284645250424251)) = box30129_8_gram111_run0 := by decide +kernel

private theorem box30129_8_gram111_run : box30129_8_gram110_left.bind (run row30129Orientation.signs 22 0x65416420612064b842b886b560b5b2652154b054b482b562b0624062b052605250424051b284645250424251) = box30129_8_gram111_run0 :=
  box30129_8_gram111_run0_eq

def box30129_8_gram111 : Tree 12 := .close 22 0x65416420612064b842b886b560b5b2652154b054b482b562b0624062b052605250424051b284645250424251
private theorem box30129_8_gram111_checked : box30129_8_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram110_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram111_run (by decide +kernel)

private def box30129_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram110_right.bind (run row30129Orientation.signs 19 0x607376427042604264514051612072a5a2546054504242514051648575a42154a45250424251))).map Grid.toRows)
private def box30129_8_gram112_run0 : Option (Grid 12) := box30129_8_gram112_run0Rows.map Grid.ofRows
private theorem box30129_8_gram112_run0_eq : (box30129_8_gram110_right.bind (run row30129Orientation.signs 19 0x607376427042604264514051612072a5a2546054504242514051648575a42154a45250424251)) = box30129_8_gram112_run0 := by decide +kernel

private theorem box30129_8_gram112_run : box30129_8_gram110_right.bind (run row30129Orientation.signs 19 0x607376427042604264514051612072a5a2546054504242514051648575a42154a45250424251) = box30129_8_gram112_run0 :=
  box30129_8_gram112_run0_eq

def box30129_8_gram112 : Tree 12 := .close 19 0x607376427042604264514051612072a5a2546054504242514051648575a42154a45250424251
private theorem box30129_8_gram112_checked : box30129_8_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram110_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram112_run (by decide +kernel)

def box30129_8_gram110 : Tree 12 := .split 18 0xb29421946582425164b842b886b5b26521946582425121ba42b8ba85b485b285a285b265 4 5 (139403343787288) box30129_8_gram111 box30129_8_gram112
private theorem box30129_8_gram110_checked : box30129_8_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram109_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram110_run box30129_8_gram110_left_eq box30129_8_gram110_right_eq box30129_8_gram111_checked box30129_8_gram112_checked

private def box30129_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram109_right.bind (run row30129Orientation.signs 32 0x50415082806240626452605240524251504164b842b8b28686b5b485218581a421946582856240628652425164b842b8b586b28686b5b485a4856485608521946582856286528052425121ba42b8b586b28686b5ba85a285658285628652b152b28686b5658280628652))).map Grid.toRows)
private def box30129_8_gram113_run0 : Option (Grid 12) := box30129_8_gram113_run0Rows.map Grid.ofRows
private theorem box30129_8_gram113_run0_eq : (box30129_8_gram109_right.bind (run row30129Orientation.signs 32 0x50415082806240626452605240524251504164b842b8b28686b5b485218581a421946582856240628652425164b842b8b586b28686b5b485a4856485608521946582856286528052425121ba42b8b586b28686b5ba85a285658285628652b152b28686b5658280628652)) = box30129_8_gram113_run0 := by decide +kernel

private def box30129_8_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram113_run0.bind (run row30129Orientation.signs 21 0x50415082806240626452605240524251504164b842b8b28686b5b485218581a421946582856240628652))).map Grid.toRows)
private def box30129_8_gram113_run32 : Option (Grid 12) := box30129_8_gram113_run32Rows.map Grid.ofRows
private theorem box30129_8_gram113_run32_eq : (box30129_8_gram113_run0.bind (run row30129Orientation.signs 21 0x50415082806240626452605240524251504164b842b8b28686b5b485218581a421946582856240628652)) = box30129_8_gram113_run32 := by decide +kernel

private theorem box30129_8_gram113_run : box30129_8_gram109_right.bind (run row30129Orientation.signs 53 0x50415082806240626452605240524251504164b842b8b28686b5b485218581a421946582856240628652425164b842b8b586b28686b5b485a4856485608521946582856286528052425121ba42b8b586b28686b5ba85a285658285628652b152b28686b5658280628652) = box30129_8_gram113_run32 :=
  run_from_eq row30129Orientation.signs 32 21 0x50415082806240626452605240524251504164b842b8b28686b5b485218581a421946582856240628652425164b842b8b586b28686b5b485a4856485608521946582856286528052425121ba42b8b586b28686b5ba85a285658285628652b152b28686b5658280628652 box30129_8_gram113_run0_eq (box30129_8_gram113_run32_eq)

def box30129_8_gram113 : Tree 12 := .close 53 0x50415082806240626452605240524251504164b842b8b28686b5b485218581a421946582856240628652425164b842b8b586b28686b5b485a4856485608521946582856286528052425121ba42b8b586b28686b5ba85a285658285628652b152b28686b5658280628652
private theorem box30129_8_gram113_checked : box30129_8_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram109_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram113_run (by decide +kernel)

def box30129_8_gram109 : Tree 12 := .split 10 0x658286b5658286b5658286b5658286b565828652 5 8 (-52899362576551) box30129_8_gram110 box30129_8_gram113
private theorem box30129_8_gram109_checked : box30129_8_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram108_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram109_run box30129_8_gram109_left_eq box30129_8_gram109_right_eq box30129_8_gram110_checked box30129_8_gram113_checked

private theorem box30129_8_gram114_run : box30129_8_gram108_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram108_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram108_right

private def box30129_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram108_right 0 0 5 8 (-52899362576551) false).map Grid.toRows)
private def box30129_8_gram114_left : Option (Grid 12) := box30129_8_gram114_leftRows.map Grid.ofRows
private theorem box30129_8_gram114_left_eq : splitChild? row30129Orientation.signs box30129_8_gram108_right 0 0 5 8 (-52899362576551) false = box30129_8_gram114_left := by decide +kernel

private def box30129_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram108_right 0 0 5 8 (-52899362576551) true).map Grid.toRows)
private def box30129_8_gram114_right : Option (Grid 12) := box30129_8_gram114_rightRows.map Grid.ofRows
private theorem box30129_8_gram114_right_eq : splitChild? row30129Orientation.signs box30129_8_gram108_right 0 0 5 8 (-52899362576551) true = box30129_8_gram114_right := by decide +kernel

private def box30129_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram114_left.bind (run row30129Orientation.signs 32 0x5142546142516541542161ba42b86198a6b596b564b521b5ba85b265b1846582b5628152615264b8b49881a4b284215486b2b1a26582a4829842425121ba42b886b5a2b5ba85b2656582b562b28486b2425142b8b1942194b284b482425142b8b2942194425121ba42b8ba85b485a485b285a285b185))).map Grid.toRows)
private def box30129_8_gram115_run0 : Option (Grid 12) := box30129_8_gram115_run0Rows.map Grid.ofRows
private theorem box30129_8_gram115_run0_eq : (box30129_8_gram114_left.bind (run row30129Orientation.signs 32 0x5142546142516541542161ba42b86198a6b596b564b521b5ba85b265b1846582b5628152615264b8b49881a4b284215486b2b1a26582a4829842425121ba42b886b5a2b5ba85b2656582b562b28486b2425142b8b1942194b284b482425142b8b2942194425121ba42b8ba85b485a485b285a285b185)) = box30129_8_gram115_run0 := by decide +kernel

private def box30129_8_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram115_run0.bind (run row30129Orientation.signs 27 0x5142546142516541542161ba42b86198a6b596b564b521b5ba85b265b1846582b5628152615264b8b49881a4b284215486b2b1a26582))).map Grid.toRows)
private def box30129_8_gram115_run32 : Option (Grid 12) := box30129_8_gram115_run32Rows.map Grid.ofRows
private theorem box30129_8_gram115_run32_eq : (box30129_8_gram115_run0.bind (run row30129Orientation.signs 27 0x5142546142516541542161ba42b86198a6b596b564b521b5ba85b265b1846582b5628152615264b8b49881a4b284215486b2b1a26582)) = box30129_8_gram115_run32 := by decide +kernel

private theorem box30129_8_gram115_run : box30129_8_gram114_left.bind (run row30129Orientation.signs 59 0x5142546142516541542161ba42b86198a6b596b564b521b5ba85b265b1846582b5628152615264b8b49881a4b284215486b2b1a26582a4829842425121ba42b886b5a2b5ba85b2656582b562b28486b2425142b8b1942194b284b482425142b8b2942194425121ba42b8ba85b485a485b285a285b185) = box30129_8_gram115_run32 :=
  run_from_eq row30129Orientation.signs 32 27 0x5142546142516541542161ba42b86198a6b596b564b521b5ba85b265b1846582b5628152615264b8b49881a4b284215486b2b1a26582a4829842425121ba42b886b5a2b5ba85b2656582b562b28486b2425142b8b1942194b284b482425142b8b2942194425121ba42b8ba85b485a485b285a285b185 box30129_8_gram115_run0_eq (box30129_8_gram115_run32_eq)

def box30129_8_gram115 : Tree 12 := .close 59 0x5142546142516541542161ba42b86198a6b596b564b521b5ba85b265b1846582b5628152615264b8b49881a4b284215486b2b1a26582a4829842425121ba42b886b5a2b5ba85b2656582b562b28486b2425142b8b1942194b284b482425142b8b2942194425121ba42b8ba85b485a485b285a285b185
private theorem box30129_8_gram115_checked : box30129_8_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram114_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram115_run (by decide +kernel)

private def box30129_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram114_right.bind (run row30129Orientation.signs 11 0x42b8b265658286b5658286b5658286b5b28565828652))).map Grid.toRows)
private def box30129_8_gram116_run0 : Option (Grid 12) := box30129_8_gram116_run0Rows.map Grid.ofRows
private theorem box30129_8_gram116_run0_eq : (box30129_8_gram114_right.bind (run row30129Orientation.signs 11 0x42b8b265658286b5658286b5658286b5b28565828652)) = box30129_8_gram116_run0 := by decide +kernel

private theorem box30129_8_gram116_run : box30129_8_gram114_right.bind (run row30129Orientation.signs 11 0x42b8b265658286b5658286b5658286b5b28565828652) = box30129_8_gram116_run0 :=
  box30129_8_gram116_run0_eq

private def box30129_8_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram116_run0 0 0 4 5 (139403343787288) false).map Grid.toRows)
private def box30129_8_gram116_left : Option (Grid 12) := box30129_8_gram116_leftRows.map Grid.ofRows
private theorem box30129_8_gram116_left_eq : splitChild? row30129Orientation.signs box30129_8_gram116_run0 0 0 4 5 (139403343787288) false = box30129_8_gram116_left := by decide +kernel

private def box30129_8_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram116_run0 0 0 4 5 (139403343787288) true).map Grid.toRows)
private def box30129_8_gram116_right : Option (Grid 12) := box30129_8_gram116_rightRows.map Grid.ofRows
private theorem box30129_8_gram116_right_eq : splitChild? row30129Orientation.signs box30129_8_gram116_run0 0 0 4 5 (139403343787288) true = box30129_8_gram116_right := by decide +kernel

private def box30129_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram116_left.bind (run row30129Orientation.signs 10 0x514242b8b4982194b28498424251219491544251))).map Grid.toRows)
private def box30129_8_gram117_run0 : Option (Grid 12) := box30129_8_gram117_run0Rows.map Grid.ofRows
private theorem box30129_8_gram117_run0_eq : (box30129_8_gram116_left.bind (run row30129Orientation.signs 10 0x514242b8b4982194b28498424251219491544251)) = box30129_8_gram117_run0 := by decide +kernel

private theorem box30129_8_gram117_run : box30129_8_gram116_left.bind (run row30129Orientation.signs 10 0x514242b8b4982194b28498424251219491544251) = box30129_8_gram117_run0 :=
  box30129_8_gram117_run0_eq

def box30129_8_gram117 : Tree 12 := .close 10 0x514242b8b4982194b28498424251219491544251
private theorem box30129_8_gram117_checked : box30129_8_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram116_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram117_run (by decide +kernel)

private def box30129_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram116_right.bind (run row30129Orientation.signs 26 0x602121b661b5b265b165b594b194b2846184b4826482645281526152425164b842b8b485218581a4219491546052a45142515041))).map Grid.toRows)
private def box30129_8_gram118_run0 : Option (Grid 12) := box30129_8_gram118_run0Rows.map Grid.ofRows
private theorem box30129_8_gram118_run0_eq : (box30129_8_gram116_right.bind (run row30129Orientation.signs 26 0x602121b661b5b265b165b594b194b2846184b4826482645281526152425164b842b8b485218581a4219491546052a45142515041)) = box30129_8_gram118_run0 := by decide +kernel

private theorem box30129_8_gram118_run : box30129_8_gram116_right.bind (run row30129Orientation.signs 26 0x602121b661b5b265b165b594b194b2846184b4826482645281526152425164b842b8b485218581a4219491546052a45142515041) = box30129_8_gram118_run0 :=
  box30129_8_gram118_run0_eq

def box30129_8_gram118 : Tree 12 := .close 26 0x602121b661b5b265b165b594b194b2846184b4826482645281526152425164b842b8b485218581a4219491546052a45142515041
private theorem box30129_8_gram118_checked : box30129_8_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram116_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram118_run (by decide +kernel)

def box30129_8_gram116 : Tree 12 := .split 11 0x42b8b265658286b5658286b5658286b5b28565828652 4 5 (139403343787288) box30129_8_gram117 box30129_8_gram118
private theorem box30129_8_gram116_checked : box30129_8_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram114_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram116_run box30129_8_gram116_left_eq box30129_8_gram116_right_eq box30129_8_gram117_checked box30129_8_gram118_checked

def box30129_8_gram114 : Tree 12 := .split 0 0x0 5 8 (-52899362576551) box30129_8_gram115 box30129_8_gram116
private theorem box30129_8_gram114_checked : box30129_8_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram108_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram114_run box30129_8_gram114_left_eq box30129_8_gram114_right_eq box30129_8_gram115_checked box30129_8_gram116_checked

def box30129_8_gram108 : Tree 12 := .split 2 0xb1949154 2 8 (-97628811738635) box30129_8_gram109 box30129_8_gram114
private theorem box30129_8_gram108_checked : box30129_8_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram107_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram108_run box30129_8_gram108_left_eq box30129_8_gram108_right_eq box30129_8_gram109_checked box30129_8_gram114_checked

private def box30129_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram107_right.bind (run row30129Orientation.signs 8 0x405121505041b48581a4a45140515041))).map Grid.toRows)
private def box30129_8_gram119_run0 : Option (Grid 12) := box30129_8_gram119_run0Rows.map Grid.ofRows
private theorem box30129_8_gram119_run0_eq : (box30129_8_gram107_right.bind (run row30129Orientation.signs 8 0x405121505041b48581a4a45140515041)) = box30129_8_gram119_run0 := by decide +kernel

private theorem box30129_8_gram119_run : box30129_8_gram107_right.bind (run row30129Orientation.signs 8 0x405121505041b48581a4a45140515041) = box30129_8_gram119_run0 :=
  box30129_8_gram119_run0_eq

private def box30129_8_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram119_run0 0 0 2 8 (-97628811738635) false).map Grid.toRows)
private def box30129_8_gram119_left : Option (Grid 12) := box30129_8_gram119_leftRows.map Grid.ofRows
private theorem box30129_8_gram119_left_eq : splitChild? row30129Orientation.signs box30129_8_gram119_run0 0 0 2 8 (-97628811738635) false = box30129_8_gram119_left := by decide +kernel

private def box30129_8_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram119_run0 0 0 2 8 (-97628811738635) true).map Grid.toRows)
private def box30129_8_gram119_right : Option (Grid 12) := box30129_8_gram119_rightRows.map Grid.ofRows
private theorem box30129_8_gram119_right_eq : splitChild? row30129Orientation.signs box30129_8_gram119_run0 0 0 2 8 (-97628811738635) true = box30129_8_gram119_right := by decide +kernel

private def box30129_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram119_left.bind (run row30129Orientation.signs 7 0x86b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_8_gram120_run0 : Option (Grid 12) := box30129_8_gram120_run0Rows.map Grid.ofRows
private theorem box30129_8_gram120_run0_eq : (box30129_8_gram119_left.bind (run row30129Orientation.signs 7 0x86b5658286b5658286b565828652)) = box30129_8_gram120_run0 := by decide +kernel

private theorem box30129_8_gram120_run : box30129_8_gram119_left.bind (run row30129Orientation.signs 7 0x86b5658286b5658286b565828652) = box30129_8_gram120_run0 :=
  box30129_8_gram120_run0_eq

private def box30129_8_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram120_run0 0 0 5 8 (-52899362576551) false).map Grid.toRows)
private def box30129_8_gram120_left : Option (Grid 12) := box30129_8_gram120_leftRows.map Grid.ofRows
private theorem box30129_8_gram120_left_eq : splitChild? row30129Orientation.signs box30129_8_gram120_run0 0 0 5 8 (-52899362576551) false = box30129_8_gram120_left := by decide +kernel

private def box30129_8_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram120_run0 0 0 5 8 (-52899362576551) true).map Grid.toRows)
private def box30129_8_gram120_right : Option (Grid 12) := box30129_8_gram120_rightRows.map Grid.ofRows
private theorem box30129_8_gram120_right_eq : splitChild? row30129Orientation.signs box30129_8_gram120_run0 0 0 5 8 (-52899362576551) true = box30129_8_gram120_right := by decide +kernel

private def box30129_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram120_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram121_run0 : Option (Grid 12) := box30129_8_gram121_run0Rows.map Grid.ofRows
private theorem box30129_8_gram121_run0_eq : (box30129_8_gram120_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram121_run0 := by decide +kernel

private theorem box30129_8_gram121_run : box30129_8_gram120_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram121_run0 :=
  box30129_8_gram121_run0_eq

def box30129_8_gram121 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram121_checked : box30129_8_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram120_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram121_run (by decide +kernel)

private def box30129_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram120_right.bind (run row30129Orientation.signs 32 0x506440624051504164b842b840b8548686b5b48564856085658250828562b06280628652b28686b5b285b0856085b08465828062865286b560856582806286528052))).map Grid.toRows)
private def box30129_8_gram122_run0 : Option (Grid 12) := box30129_8_gram122_run0Rows.map Grid.ofRows
private theorem box30129_8_gram122_run0_eq : (box30129_8_gram120_right.bind (run row30129Orientation.signs 32 0x506440624051504164b842b840b8548686b5b48564856085658250828562b06280628652b28686b5b285b0856085b08465828062865286b560856582806286528052)) = box30129_8_gram122_run0 := by decide +kernel

private def box30129_8_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram122_run0.bind (run row30129Orientation.signs 1 0x5064))).map Grid.toRows)
private def box30129_8_gram122_run32 : Option (Grid 12) := box30129_8_gram122_run32Rows.map Grid.ofRows
private theorem box30129_8_gram122_run32_eq : (box30129_8_gram122_run0.bind (run row30129Orientation.signs 1 0x5064)) = box30129_8_gram122_run32 := by decide +kernel

private theorem box30129_8_gram122_run : box30129_8_gram120_right.bind (run row30129Orientation.signs 33 0x506440624051504164b842b840b8548686b5b48564856085658250828562b06280628652b28686b5b285b0856085b08465828062865286b560856582806286528052) = box30129_8_gram122_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0x506440624051504164b842b840b8548686b5b48564856085658250828562b06280628652b28686b5b285b0856085b08465828062865286b560856582806286528052 box30129_8_gram122_run0_eq (box30129_8_gram122_run32_eq)

def box30129_8_gram122 : Tree 12 := .close 33 0x506440624051504164b842b840b8548686b5b48564856085658250828562b06280628652b28686b5b285b0856085b08465828062865286b560856582806286528052
private theorem box30129_8_gram122_checked : box30129_8_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram120_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram122_run (by decide +kernel)

def box30129_8_gram120 : Tree 12 := .split 7 0x86b5658286b5658286b565828652 5 8 (-52899362576551) box30129_8_gram121 box30129_8_gram122
private theorem box30129_8_gram120_checked : box30129_8_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram119_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram120_run box30129_8_gram120_left_eq box30129_8_gram120_right_eq box30129_8_gram121_checked box30129_8_gram122_checked

private theorem box30129_8_gram123_run : box30129_8_gram119_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram119_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram119_right

private def box30129_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram119_right 0 0 5 8 (-52899362576551) false).map Grid.toRows)
private def box30129_8_gram123_left : Option (Grid 12) := box30129_8_gram123_leftRows.map Grid.ofRows
private theorem box30129_8_gram123_left_eq : splitChild? row30129Orientation.signs box30129_8_gram119_right 0 0 5 8 (-52899362576551) false = box30129_8_gram123_left := by decide +kernel

private def box30129_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram119_right 0 0 5 8 (-52899362576551) true).map Grid.toRows)
private def box30129_8_gram123_right : Option (Grid 12) := box30129_8_gram123_rightRows.map Grid.ofRows
private theorem box30129_8_gram123_right_eq : splitChild? row30129Orientation.signs box30129_8_gram119_right 0 0 5 8 (-52899362576551) true = box30129_8_gram123_right := by decide +kernel

private def box30129_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram123_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram124_run0 : Option (Grid 12) := box30129_8_gram124_run0Rows.map Grid.ofRows
private theorem box30129_8_gram124_run0_eq : (box30129_8_gram123_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram124_run0 := by decide +kernel

private theorem box30129_8_gram124_run : box30129_8_gram123_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram124_run0 :=
  box30129_8_gram124_run0_eq

def box30129_8_gram124 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram124_checked : box30129_8_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram123_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram124_run (by decide +kernel)

private def box30129_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram123_right.bind (run row30129Orientation.signs 17 0xb26564b842b886b5658286b5b265658286b5658286b5658286b5b285658286528052))).map Grid.toRows)
private def box30129_8_gram125_run0 : Option (Grid 12) := box30129_8_gram125_run0Rows.map Grid.ofRows
private theorem box30129_8_gram125_run0_eq : (box30129_8_gram123_right.bind (run row30129Orientation.signs 17 0xb26564b842b886b5658286b5b265658286b5658286b5658286b5b285658286528052)) = box30129_8_gram125_run0 := by decide +kernel

private theorem box30129_8_gram125_run : box30129_8_gram123_right.bind (run row30129Orientation.signs 17 0xb26564b842b886b5658286b5b265658286b5658286b5658286b5b285658286528052) = box30129_8_gram125_run0 :=
  box30129_8_gram125_run0_eq

private def box30129_8_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram125_run0 0 0 4 5 (184542985463034) false).map Grid.toRows)
private def box30129_8_gram125_left : Option (Grid 12) := box30129_8_gram125_leftRows.map Grid.ofRows
private theorem box30129_8_gram125_left_eq : splitChild? row30129Orientation.signs box30129_8_gram125_run0 0 0 4 5 (184542985463034) false = box30129_8_gram125_left := by decide +kernel

private def box30129_8_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram125_run0 0 0 4 5 (184542985463034) true).map Grid.toRows)
private def box30129_8_gram125_right : Option (Grid 12) := box30129_8_gram125_rightRows.map Grid.ofRows
private theorem box30129_8_gram125_right_eq : splitChild? row30129Orientation.signs box30129_8_gram125_run0 0 0 4 5 (184542985463034) true = box30129_8_gram125_right := by decide +kernel

private def box30129_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram125_left.bind (run row30129Orientation.signs 32 0x20515041402121b661b5b165b28461544062605250b16451405142b8b185b284b184b084b482b0628062645281526152504242514051218560852194915442515041))).map Grid.toRows)
private def box30129_8_gram126_run0 : Option (Grid 12) := box30129_8_gram126_run0Rows.map Grid.ofRows
private theorem box30129_8_gram126_run0_eq : (box30129_8_gram125_left.bind (run row30129Orientation.signs 32 0x20515041402121b661b5b165b28461544062605250b16451405142b8b185b284b184b084b482b0628062645281526152504242514051218560852194915442515041)) = box30129_8_gram126_run0 := by decide +kernel

private def box30129_8_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram126_run0.bind (run row30129Orientation.signs 1 0x2051))).map Grid.toRows)
private def box30129_8_gram126_run32 : Option (Grid 12) := box30129_8_gram126_run32Rows.map Grid.ofRows
private theorem box30129_8_gram126_run32_eq : (box30129_8_gram126_run0.bind (run row30129Orientation.signs 1 0x2051)) = box30129_8_gram126_run32 := by decide +kernel

private theorem box30129_8_gram126_run : box30129_8_gram125_left.bind (run row30129Orientation.signs 33 0x20515041402121b661b5b165b28461544062605250b16451405142b8b185b284b184b084b482b0628062645281526152504242514051218560852194915442515041) = box30129_8_gram126_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0x20515041402121b661b5b165b28461544062605250b16451405142b8b185b284b184b084b482b0628062645281526152504242514051218560852194915442515041 box30129_8_gram126_run0_eq (box30129_8_gram126_run32_eq)

def box30129_8_gram126 : Tree 12 := .close 33 0x20515041402121b661b5b165b28461544062605250b16451405142b8b185b284b184b084b482b0628062645281526152504242514051218560852194915442515041
private theorem box30129_8_gram126_checked : box30129_8_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram125_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram126_run (by decide +kernel)

private def box30129_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram125_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram127_run0 : Option (Grid 12) := box30129_8_gram127_run0Rows.map Grid.ofRows
private theorem box30129_8_gram127_run0_eq : (box30129_8_gram125_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram127_run0 := by decide +kernel

private theorem box30129_8_gram127_run : box30129_8_gram125_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram127_run0 :=
  box30129_8_gram127_run0_eq

def box30129_8_gram127 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram127_checked : box30129_8_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram125_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram127_run (by decide +kernel)

def box30129_8_gram125 : Tree 12 := .split 17 0xb26564b842b886b5658286b5b265658286b5658286b5658286b5b285658286528052 4 5 (184542985463034) box30129_8_gram126 box30129_8_gram127
private theorem box30129_8_gram125_checked : box30129_8_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram123_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram125_run box30129_8_gram125_left_eq box30129_8_gram125_right_eq box30129_8_gram126_checked box30129_8_gram127_checked

def box30129_8_gram123 : Tree 12 := .split 0 0x0 5 8 (-52899362576551) box30129_8_gram124 box30129_8_gram125
private theorem box30129_8_gram123_checked : box30129_8_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram119_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram123_run box30129_8_gram123_left_eq box30129_8_gram123_right_eq box30129_8_gram124_checked box30129_8_gram125_checked

def box30129_8_gram119 : Tree 12 := .split 8 0x405121505041b48581a4a45140515041 2 8 (-97628811738635) box30129_8_gram120 box30129_8_gram123
private theorem box30129_8_gram119_checked : box30129_8_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram107_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram119_run box30129_8_gram119_left_eq box30129_8_gram119_right_eq box30129_8_gram120_checked box30129_8_gram123_checked

def box30129_8_gram107 : Tree 12 := .split 0 0x0 4 5 (161973164625161) box30129_8_gram108 box30129_8_gram119
private theorem box30129_8_gram107_checked : box30129_8_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram107_run box30129_8_gram107_left_eq box30129_8_gram107_right_eq box30129_8_gram108_checked box30129_8_gram119_checked

def box30129_8_gram99 : Tree 12 := .split 0 0x0 5 8 (-83567690755010) box30129_8_gram100 box30129_8_gram107
private theorem box30129_8_gram99_checked : box30129_8_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram73_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram99_run box30129_8_gram99_left_eq box30129_8_gram99_right_eq box30129_8_gram100_checked box30129_8_gram107_checked

def box30129_8_gram73 : Tree 12 := .split 2 0xb4855041 2 8 (-134123476592726) box30129_8_gram74 box30129_8_gram99
theorem box30129_8_gram73_checked : box30129_8_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram73_run box30129_8_gram73_left_eq box30129_8_gram73_right_eq box30129_8_gram74_checked box30129_8_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
