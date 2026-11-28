module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.Bounds

/-! # Gram checks for row 12266 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12266_15_gram75_run : box12266_15_gram1_right.bind (run row12266Orientation.signs 0 0x0) = box12266_15_gram1_right :=
  run_from_zero row12266Orientation.signs 0 box12266_15_gram1_right

private def box12266_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram1_right 0 0 3 6 (115344141586572) false).map Grid.toRows)
private def box12266_15_gram75_left : Option (Grid 12) := box12266_15_gram75_leftRows.map Grid.ofRows
private theorem box12266_15_gram75_left_eq : splitChild? row12266Orientation.signs box12266_15_gram1_right 0 0 3 6 (115344141586572) false = box12266_15_gram75_left := by decide +kernel

private def box12266_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram1_right 0 0 3 6 (115344141586572) true).map Grid.toRows)
private def box12266_15_gram75_right : Option (Grid 12) := box12266_15_gram75_rightRows.map Grid.ofRows
private theorem box12266_15_gram75_right_eq : splitChild? row12266Orientation.signs box12266_15_gram1_right 0 0 3 6 (115344141586572) true = box12266_15_gram75_right := by decide +kernel

private def box12266_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram75_left.bind (run row12266Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12266_15_gram76_run0 : Option (Grid 12) := box12266_15_gram76_run0Rows.map Grid.ofRows
private theorem box12266_15_gram76_run0_eq : (box12266_15_gram75_left.bind (run row12266Orientation.signs 1 0x6173)) = box12266_15_gram76_run0 := by decide +kernel

private theorem box12266_15_gram76_run : box12266_15_gram75_left.bind (run row12266Orientation.signs 1 0x6173) = box12266_15_gram76_run0 :=
  box12266_15_gram76_run0_eq

private def box12266_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram76_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box12266_15_gram76_left : Option (Grid 12) := box12266_15_gram76_leftRows.map Grid.ofRows
private theorem box12266_15_gram76_left_eq : splitChild? row12266Orientation.signs box12266_15_gram76_run0 0 0 4 6 (-74831993377562) false = box12266_15_gram76_left := by decide +kernel

private def box12266_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram76_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box12266_15_gram76_right : Option (Grid 12) := box12266_15_gram76_rightRows.map Grid.ofRows
private theorem box12266_15_gram76_right_eq : splitChild? row12266Orientation.signs box12266_15_gram76_run0 0 0 4 6 (-74831993377562) true = box12266_15_gram76_right := by decide +kernel

private def box12266_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram76_left.bind (run row12266Orientation.signs 5 0x74a642a691a4a194a964))).map Grid.toRows)
private def box12266_15_gram77_run0 : Option (Grid 12) := box12266_15_gram77_run0Rows.map Grid.ofRows
private theorem box12266_15_gram77_run0_eq : (box12266_15_gram76_left.bind (run row12266Orientation.signs 5 0x74a642a691a4a194a964)) = box12266_15_gram77_run0 := by decide +kernel

private theorem box12266_15_gram77_run : box12266_15_gram76_left.bind (run row12266Orientation.signs 5 0x74a642a691a4a194a964) = box12266_15_gram77_run0 :=
  box12266_15_gram77_run0_eq

private def box12266_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram77_run0 0 0 3 4 (74831993377561) false).map Grid.toRows)
private def box12266_15_gram77_left : Option (Grid 12) := box12266_15_gram77_leftRows.map Grid.ofRows
private theorem box12266_15_gram77_left_eq : splitChild? row12266Orientation.signs box12266_15_gram77_run0 0 0 3 4 (74831993377561) false = box12266_15_gram77_left := by decide +kernel

private def box12266_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram77_run0 0 0 3 4 (74831993377561) true).map Grid.toRows)
private def box12266_15_gram77_right : Option (Grid 12) := box12266_15_gram77_rightRows.map Grid.ofRows
private theorem box12266_15_gram77_right_eq : splitChild? row12266Orientation.signs box12266_15_gram77_run0 0 0 3 4 (74831993377561) true = box12266_15_gram77_right := by decide +kernel

private def box12266_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram77_left.bind (run row12266Orientation.signs 25 0x7043403143104073706363716031403174a661949143a79143916371a194619491749143934174a6a794917474a6a7947431))).map Grid.toRows)
private def box12266_15_gram78_run0 : Option (Grid 12) := box12266_15_gram78_run0Rows.map Grid.ofRows
private theorem box12266_15_gram78_run0_eq : (box12266_15_gram77_left.bind (run row12266Orientation.signs 25 0x7043403143104073706363716031403174a661949143a79143916371a194619491749143934174a6a794917474a6a7947431)) = box12266_15_gram78_run0 := by decide +kernel

private theorem box12266_15_gram78_run : box12266_15_gram77_left.bind (run row12266Orientation.signs 25 0x7043403143104073706363716031403174a661949143a79143916371a194619491749143934174a6a794917474a6a7947431) = box12266_15_gram78_run0 :=
  box12266_15_gram78_run0_eq

def box12266_15_gram78 : Tree 12 := .close 25 0x7043403143104073706363716031403174a661949143a79143916371a194619491749143934174a6a794917474a6a7947431
private theorem box12266_15_gram78_checked : box12266_15_gram78.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram78_run (by decide +kernel)

private def box12266_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram77_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_15_gram79_run0 : Option (Grid 12) := box12266_15_gram79_run0Rows.map Grid.ofRows
private theorem box12266_15_gram79_run0_eq : (box12266_15_gram77_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_15_gram79_run0 := by decide +kernel

private theorem box12266_15_gram79_run : box12266_15_gram77_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_15_gram79_run0 :=
  box12266_15_gram79_run0_eq

private def box12266_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram79_run0 0 0 3 6 (72610256770087) false).map Grid.toRows)
private def box12266_15_gram79_left : Option (Grid 12) := box12266_15_gram79_leftRows.map Grid.ofRows
private theorem box12266_15_gram79_left_eq : splitChild? row12266Orientation.signs box12266_15_gram79_run0 0 0 3 6 (72610256770087) false = box12266_15_gram79_left := by decide +kernel

private def box12266_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram79_run0 0 0 3 6 (72610256770087) true).map Grid.toRows)
private def box12266_15_gram79_right : Option (Grid 12) := box12266_15_gram79_rightRows.map Grid.ofRows
private theorem box12266_15_gram79_right_eq : splitChild? row12266Orientation.signs box12266_15_gram79_run0 0 0 3 6 (72610256770087) true = box12266_15_gram79_right := by decide +kernel

private def box12266_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram79_left.bind (run row12266Orientation.signs 9 0x432042634361634132406140421061736043))).map Grid.toRows)
private def box12266_15_gram80_run0 : Option (Grid 12) := box12266_15_gram80_run0Rows.map Grid.ofRows
private theorem box12266_15_gram80_run0_eq : (box12266_15_gram79_left.bind (run row12266Orientation.signs 9 0x432042634361634132406140421061736043)) = box12266_15_gram80_run0 := by decide +kernel

private theorem box12266_15_gram80_run : box12266_15_gram79_left.bind (run row12266Orientation.signs 9 0x432042634361634132406140421061736043) = box12266_15_gram80_run0 :=
  box12266_15_gram80_run0_eq

def box12266_15_gram80 : Tree 12 := .close 9 0x432042634361634132406140421061736043
private theorem box12266_15_gram80_checked : box12266_15_gram80.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram80_run (by decide +kernel)

private def box12266_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram79_right.bind (run row12266Orientation.signs 23 0x724142317421213032102174726342634231324021304296927142a0917474a6a076a79472633260743070636043))).map Grid.toRows)
private def box12266_15_gram81_run0 : Option (Grid 12) := box12266_15_gram81_run0Rows.map Grid.ofRows
private theorem box12266_15_gram81_run0_eq : (box12266_15_gram79_right.bind (run row12266Orientation.signs 23 0x724142317421213032102174726342634231324021304296927142a0917474a6a076a79472633260743070636043)) = box12266_15_gram81_run0 := by decide +kernel

private theorem box12266_15_gram81_run : box12266_15_gram79_right.bind (run row12266Orientation.signs 23 0x724142317421213032102174726342634231324021304296927142a0917474a6a076a79472633260743070636043) = box12266_15_gram81_run0 :=
  box12266_15_gram81_run0_eq

def box12266_15_gram81 : Tree 12 := .close 23 0x724142317421213032102174726342634231324021304296927142a0917474a6a076a79472633260743070636043
private theorem box12266_15_gram81_checked : box12266_15_gram81.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram81_run (by decide +kernel)

def box12266_15_gram79 : Tree 12 := .split 1 0x4031 3 6 (72610256770087) box12266_15_gram80 box12266_15_gram81
private theorem box12266_15_gram79_checked : box12266_15_gram79.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram79_run box12266_15_gram79_left_eq box12266_15_gram79_right_eq box12266_15_gram80_checked box12266_15_gram81_checked

def box12266_15_gram77 : Tree 12 := .split 5 0x74a642a691a4a194a964 3 4 (74831993377561) box12266_15_gram78 box12266_15_gram79
private theorem box12266_15_gram77_checked : box12266_15_gram77.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram77_run box12266_15_gram77_left_eq box12266_15_gram77_right_eq box12266_15_gram78_checked box12266_15_gram79_checked

private def box12266_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram76_right.bind (run row12266Orientation.signs 9 0xa96464a9a96464a9a96464a9a96464a9a964))).map Grid.toRows)
private def box12266_15_gram82_run0 : Option (Grid 12) := box12266_15_gram82_run0Rows.map Grid.ofRows
private theorem box12266_15_gram82_run0_eq : (box12266_15_gram76_right.bind (run row12266Orientation.signs 9 0xa96464a9a96464a9a96464a9a96464a9a964)) = box12266_15_gram82_run0 := by decide +kernel

private theorem box12266_15_gram82_run : box12266_15_gram76_right.bind (run row12266Orientation.signs 9 0xa96464a9a96464a9a96464a9a96464a9a964) = box12266_15_gram82_run0 :=
  box12266_15_gram82_run0_eq

def box12266_15_gram82 : Tree 12 := .close 9 0xa96464a9a96464a9a96464a9a96464a9a964
private theorem box12266_15_gram82_checked : box12266_15_gram82.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram82_run (by decide +kernel)

def box12266_15_gram76 : Tree 12 := .split 1 0x6173 4 6 (-74831993377562) box12266_15_gram77 box12266_15_gram82
private theorem box12266_15_gram76_checked : box12266_15_gram76.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram76_run box12266_15_gram76_left_eq box12266_15_gram76_right_eq box12266_15_gram77_checked box12266_15_gram82_checked

private theorem box12266_15_gram83_run : box12266_15_gram75_right.bind (run row12266Orientation.signs 0 0x0) = box12266_15_gram75_right :=
  run_from_zero row12266Orientation.signs 0 box12266_15_gram75_right

private def box12266_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram75_right 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box12266_15_gram83_left : Option (Grid 12) := box12266_15_gram83_leftRows.map Grid.ofRows
private theorem box12266_15_gram83_left_eq : splitChild? row12266Orientation.signs box12266_15_gram75_right 0 0 4 6 (-74831993377562) false = box12266_15_gram83_left := by decide +kernel

private def box12266_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram75_right 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box12266_15_gram83_right : Option (Grid 12) := box12266_15_gram83_rightRows.map Grid.ofRows
private theorem box12266_15_gram83_right_eq : splitChild? row12266Orientation.signs box12266_15_gram75_right 0 0 4 6 (-74831993377562) true = box12266_15_gram83_right := by decide +kernel

private def box12266_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram83_left.bind (run row12266Orientation.signs 5 0x74a642a691a4a194a964))).map Grid.toRows)
private def box12266_15_gram84_run0 : Option (Grid 12) := box12266_15_gram84_run0Rows.map Grid.ofRows
private theorem box12266_15_gram84_run0_eq : (box12266_15_gram83_left.bind (run row12266Orientation.signs 5 0x74a642a691a4a194a964)) = box12266_15_gram84_run0 := by decide +kernel

private theorem box12266_15_gram84_run : box12266_15_gram83_left.bind (run row12266Orientation.signs 5 0x74a642a691a4a194a964) = box12266_15_gram84_run0 :=
  box12266_15_gram84_run0_eq

private def box12266_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram84_run0 0 0 3 4 (74831993377561) false).map Grid.toRows)
private def box12266_15_gram84_left : Option (Grid 12) := box12266_15_gram84_leftRows.map Grid.ofRows
private theorem box12266_15_gram84_left_eq : splitChild? row12266Orientation.signs box12266_15_gram84_run0 0 0 3 4 (74831993377561) false = box12266_15_gram84_left := by decide +kernel

private def box12266_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram84_run0 0 0 3 4 (74831993377561) true).map Grid.toRows)
private def box12266_15_gram84_right : Option (Grid 12) := box12266_15_gram84_rightRows.map Grid.ofRows
private theorem box12266_15_gram84_right_eq : splitChild? row12266Orientation.signs box12266_15_gram84_run0 0 0 3 4 (74831993377561) true = box12266_15_gram84_right := by decide +kernel

private def box12266_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram84_left.bind (run row12266Orientation.signs 15 0x94a3a943a37693a463a4a3949341a37693a4a794917474a6a376a7947431))).map Grid.toRows)
private def box12266_15_gram85_run0 : Option (Grid 12) := box12266_15_gram85_run0Rows.map Grid.ofRows
private theorem box12266_15_gram85_run0_eq : (box12266_15_gram84_left.bind (run row12266Orientation.signs 15 0x94a3a943a37693a463a4a3949341a37693a4a794917474a6a376a7947431)) = box12266_15_gram85_run0 := by decide +kernel

private theorem box12266_15_gram85_run : box12266_15_gram84_left.bind (run row12266Orientation.signs 15 0x94a3a943a37693a463a4a3949341a37693a4a794917474a6a376a7947431) = box12266_15_gram85_run0 :=
  box12266_15_gram85_run0_eq

def box12266_15_gram85 : Tree 12 := .close 15 0x94a3a943a37693a463a4a3949341a37693a4a794917474a6a376a7947431
private theorem box12266_15_gram85_checked : box12266_15_gram85.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram85_run (by decide +kernel)

private def box12266_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram84_right.bind (run row12266Orientation.signs 3 0x324042104031))).map Grid.toRows)
private def box12266_15_gram86_run0 : Option (Grid 12) := box12266_15_gram86_run0Rows.map Grid.ofRows
private theorem box12266_15_gram86_run0_eq : (box12266_15_gram84_right.bind (run row12266Orientation.signs 3 0x324042104031)) = box12266_15_gram86_run0 := by decide +kernel

private theorem box12266_15_gram86_run : box12266_15_gram84_right.bind (run row12266Orientation.signs 3 0x324042104031) = box12266_15_gram86_run0 :=
  box12266_15_gram86_run0_eq

private def box12266_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram86_run0 0 0 3 6 (158078026403057) false).map Grid.toRows)
private def box12266_15_gram86_left : Option (Grid 12) := box12266_15_gram86_leftRows.map Grid.ofRows
private theorem box12266_15_gram86_left_eq : splitChild? row12266Orientation.signs box12266_15_gram86_run0 0 0 3 6 (158078026403057) false = box12266_15_gram86_left := by decide +kernel

private def box12266_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram86_run0 0 0 3 6 (158078026403057) true).map Grid.toRows)
private def box12266_15_gram86_right : Option (Grid 12) := box12266_15_gram86_rightRows.map Grid.ofRows
private theorem box12266_15_gram86_right_eq : splitChild? row12266Orientation.signs box12266_15_gram86_run0 0 0 3 6 (158078026403057) true = box12266_15_gram86_right := by decide +kernel

private def box12266_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram86_left.bind (run row12266Orientation.signs 32 0xa376a3947263a73232402130421093a64296a3769276a3947263a73232402130421093a64296a3769276a394726332402130421093a642969276a39472633240213093a642969276a39472633240421093a642969276a39472632130))).map Grid.toRows)
private def box12266_15_gram87_run0 : Option (Grid 12) := box12266_15_gram87_run0Rows.map Grid.ofRows
private theorem box12266_15_gram87_run0_eq : (box12266_15_gram86_left.bind (run row12266Orientation.signs 32 0xa376a3947263a73232402130421093a64296a3769276a3947263a73232402130421093a64296a3769276a394726332402130421093a642969276a39472633240213093a642969276a39472633240421093a642969276a39472632130)) = box12266_15_gram87_run0 := by decide +kernel

private def box12266_15_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram87_run0.bind (run row12266Orientation.signs 14 0xa376a3947263a73232402130421093a64296a3769276a3947263a732))).map Grid.toRows)
private def box12266_15_gram87_run32 : Option (Grid 12) := box12266_15_gram87_run32Rows.map Grid.ofRows
private theorem box12266_15_gram87_run32_eq : (box12266_15_gram87_run0.bind (run row12266Orientation.signs 14 0xa376a3947263a73232402130421093a64296a3769276a3947263a732)) = box12266_15_gram87_run32 := by decide +kernel

private theorem box12266_15_gram87_run : box12266_15_gram86_left.bind (run row12266Orientation.signs 46 0xa376a3947263a73232402130421093a64296a3769276a3947263a73232402130421093a64296a3769276a394726332402130421093a642969276a39472633240213093a642969276a39472633240421093a642969276a39472632130) = box12266_15_gram87_run32 :=
  run_from_eq row12266Orientation.signs 32 14 0xa376a3947263a73232402130421093a64296a3769276a3947263a73232402130421093a64296a3769276a394726332402130421093a642969276a39472633240213093a642969276a39472633240421093a642969276a39472632130 box12266_15_gram87_run0_eq (box12266_15_gram87_run32_eq)

private def box12266_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram87_run32 0 0 3 4 (97309804089540) false).map Grid.toRows)
private def box12266_15_gram87_left : Option (Grid 12) := box12266_15_gram87_leftRows.map Grid.ofRows
private theorem box12266_15_gram87_left_eq : splitChild? row12266Orientation.signs box12266_15_gram87_run32 0 0 3 4 (97309804089540) false = box12266_15_gram87_left := by decide +kernel

private def box12266_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram87_run32 0 0 3 4 (97309804089540) true).map Grid.toRows)
private def box12266_15_gram87_right : Option (Grid 12) := box12266_15_gram87_rightRows.map Grid.ofRows
private theorem box12266_15_gram87_right_eq : splitChild? row12266Orientation.signs box12266_15_gram87_run32 0 0 3 4 (97309804089540) true = box12266_15_gram87_right := by decide +kernel

private def box12266_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram87_left.bind (run row12266Orientation.signs 2 0x309693a4))).map Grid.toRows)
private def box12266_15_gram88_run0 : Option (Grid 12) := box12266_15_gram88_run0Rows.map Grid.ofRows
private theorem box12266_15_gram88_run0_eq : (box12266_15_gram87_left.bind (run row12266Orientation.signs 2 0x309693a4)) = box12266_15_gram88_run0 := by decide +kernel

private theorem box12266_15_gram88_run : box12266_15_gram87_left.bind (run row12266Orientation.signs 2 0x309693a4) = box12266_15_gram88_run0 :=
  box12266_15_gram88_run0_eq

def box12266_15_gram88 : Tree 12 := .close 2 0x309693a4
private theorem box12266_15_gram88_checked : box12266_15_gram88.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram88_run (by decide +kernel)

private def box12266_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram87_right.bind (run row12266Orientation.signs 13 0xa243a342324043104296a37692a4a73242314031324021304210))).map Grid.toRows)
private def box12266_15_gram89_run0 : Option (Grid 12) := box12266_15_gram89_run0Rows.map Grid.ofRows
private theorem box12266_15_gram89_run0_eq : (box12266_15_gram87_right.bind (run row12266Orientation.signs 13 0xa243a342324043104296a37692a4a73242314031324021304210)) = box12266_15_gram89_run0 := by decide +kernel

private theorem box12266_15_gram89_run : box12266_15_gram87_right.bind (run row12266Orientation.signs 13 0xa243a342324043104296a37692a4a73242314031324021304210) = box12266_15_gram89_run0 :=
  box12266_15_gram89_run0_eq

def box12266_15_gram89 : Tree 12 := .close 13 0xa243a342324043104296a37692a4a73242314031324021304210
private theorem box12266_15_gram89_checked : box12266_15_gram89.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram89_run (by decide +kernel)

def box12266_15_gram87 : Tree 12 := .split 46 0xa376a3947263a73232402130421093a64296a3769276a3947263a73232402130421093a64296a3769276a394726332402130421093a642969276a39472633240213093a642969276a39472633240421093a642969276a39472632130 3 4 (97309804089540) box12266_15_gram88 box12266_15_gram89
private theorem box12266_15_gram87_checked : box12266_15_gram87.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram87_run box12266_15_gram87_left_eq box12266_15_gram87_right_eq box12266_15_gram88_checked box12266_15_gram89_checked

private def box12266_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram86_right.bind (run row12266Orientation.signs 19 0x312032a7219791a4a394a172a73292717261613021304320a37693763276a394936460837263))).map Grid.toRows)
private def box12266_15_gram90_run0 : Option (Grid 12) := box12266_15_gram90_run0Rows.map Grid.ofRows
private theorem box12266_15_gram90_run0_eq : (box12266_15_gram86_right.bind (run row12266Orientation.signs 19 0x312032a7219791a4a394a172a73292717261613021304320a37693763276a394936460837263)) = box12266_15_gram90_run0 := by decide +kernel

private theorem box12266_15_gram90_run : box12266_15_gram86_right.bind (run row12266Orientation.signs 19 0x312032a7219791a4a394a172a73292717261613021304320a37693763276a394936460837263) = box12266_15_gram90_run0 :=
  box12266_15_gram90_run0_eq

def box12266_15_gram90 : Tree 12 := .close 19 0x312032a7219791a4a394a172a73292717261613021304320a37693763276a394936460837263
private theorem box12266_15_gram90_checked : box12266_15_gram90.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram86_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram90_run (by decide +kernel)

def box12266_15_gram86 : Tree 12 := .split 3 0x324042104031 3 6 (158078026403057) box12266_15_gram87 box12266_15_gram90
private theorem box12266_15_gram86_checked : box12266_15_gram86.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram84_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram86_run box12266_15_gram86_left_eq box12266_15_gram86_right_eq box12266_15_gram87_checked box12266_15_gram90_checked

def box12266_15_gram84 : Tree 12 := .split 5 0x74a642a691a4a194a964 3 4 (74831993377561) box12266_15_gram85 box12266_15_gram86
private theorem box12266_15_gram84_checked : box12266_15_gram84.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram84_run box12266_15_gram84_left_eq box12266_15_gram84_right_eq box12266_15_gram85_checked box12266_15_gram86_checked

private def box12266_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram83_right.bind (run row12266Orientation.signs 9 0xa96464a9a96464a9a96464a9a96464a9a964))).map Grid.toRows)
private def box12266_15_gram91_run0 : Option (Grid 12) := box12266_15_gram91_run0Rows.map Grid.ofRows
private theorem box12266_15_gram91_run0_eq : (box12266_15_gram83_right.bind (run row12266Orientation.signs 9 0xa96464a9a96464a9a96464a9a96464a9a964)) = box12266_15_gram91_run0 := by decide +kernel

private theorem box12266_15_gram91_run : box12266_15_gram83_right.bind (run row12266Orientation.signs 9 0xa96464a9a96464a9a96464a9a96464a9a964) = box12266_15_gram91_run0 :=
  box12266_15_gram91_run0_eq

def box12266_15_gram91 : Tree 12 := .close 9 0xa96464a9a96464a9a96464a9a96464a9a964
private theorem box12266_15_gram91_checked : box12266_15_gram91.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram91_run (by decide +kernel)

def box12266_15_gram83 : Tree 12 := .split 0 0x0 4 6 (-74831993377562) box12266_15_gram84 box12266_15_gram91
private theorem box12266_15_gram83_checked : box12266_15_gram83.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram83_run box12266_15_gram83_left_eq box12266_15_gram83_right_eq box12266_15_gram84_checked box12266_15_gram91_checked

def box12266_15_gram75 : Tree 12 := .split 0 0x0 3 6 (115344141586572) box12266_15_gram76 box12266_15_gram83
theorem box12266_15_gram75_checked : box12266_15_gram75.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram75_run box12266_15_gram75_left_eq box12266_15_gram75_right_eq box12266_15_gram76_checked box12266_15_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
