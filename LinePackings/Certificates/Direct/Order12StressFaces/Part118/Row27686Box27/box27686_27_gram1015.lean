module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram1015_run : box27686_27_gram1014_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1014_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1014_left

private def box27686_27_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1014_left 0 0 3 7 (44084476504053) false).map Grid.toRows)
private def box27686_27_gram1015_left : Option (Grid 12) := box27686_27_gram1015_leftRows.map Grid.ofRows
private theorem box27686_27_gram1015_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1014_left 0 0 3 7 (44084476504053) false = box27686_27_gram1015_left := by decide +kernel

private def box27686_27_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1014_left 0 0 3 7 (44084476504053) true).map Grid.toRows)
private def box27686_27_gram1015_right : Option (Grid 12) := box27686_27_gram1015_rightRows.map Grid.ofRows
private theorem box27686_27_gram1015_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1014_left 0 0 3 7 (44084476504053) true = box27686_27_gram1015_right := by decide +kernel

private theorem box27686_27_gram1016_run : box27686_27_gram1015_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1015_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1015_left

private def box27686_27_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1015_left 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram1016_left : Option (Grid 12) := box27686_27_gram1016_leftRows.map Grid.ofRows
private theorem box27686_27_gram1016_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1015_left 0 0 1 10 (50821322375375) false = box27686_27_gram1016_left := by decide +kernel

private def box27686_27_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1015_left 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram1016_right : Option (Grid 12) := box27686_27_gram1016_rightRows.map Grid.ofRows
private theorem box27686_27_gram1016_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1015_left 0 0 1 10 (50821322375375) true = box27686_27_gram1016_right := by decide +kernel

private theorem box27686_27_gram1017_run : box27686_27_gram1016_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1016_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1016_left

private def box27686_27_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1016_left 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1017_left : Option (Grid 12) := box27686_27_gram1017_leftRows.map Grid.ofRows
private theorem box27686_27_gram1017_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1016_left 0 0 1 7 (-95348848973888) false = box27686_27_gram1017_left := by decide +kernel

private def box27686_27_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1016_left 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1017_right : Option (Grid 12) := box27686_27_gram1017_rightRows.map Grid.ofRows
private theorem box27686_27_gram1017_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1016_left 0 0 1 7 (-95348848973888) true = box27686_27_gram1017_right := by decide +kernel

private def box27686_27_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1017_left.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_27_gram1018_run0 : Option (Grid 12) := box27686_27_gram1018_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1018_run0_eq : (box27686_27_gram1017_left.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_27_gram1018_run0 := by decide +kernel

private theorem box27686_27_gram1018_run : box27686_27_gram1017_left.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_27_gram1018_run0 :=
  box27686_27_gram1018_run0_eq

private def box27686_27_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1018_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
private def box27686_27_gram1018_left : Option (Grid 12) := box27686_27_gram1018_leftRows.map Grid.ofRows
private theorem box27686_27_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1018_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1018_left := by decide +kernel

private def box27686_27_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1018_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
private def box27686_27_gram1018_right : Option (Grid 12) := box27686_27_gram1018_rightRows.map Grid.ofRows
private theorem box27686_27_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1018_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1018_right := by decide +kernel

private def box27686_27_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1018_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram1019_run0 : Option (Grid 12) := box27686_27_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1019_run0_eq : (box27686_27_gram1018_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_27_gram1019_run0 := by decide +kernel

private theorem box27686_27_gram1019_run : box27686_27_gram1018_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_27_gram1019_run0 :=
  box27686_27_gram1019_run0_eq

def box27686_27_gram1019 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_27_gram1019_checked : box27686_27_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1018_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1019_run (by decide +kernel)

private def box27686_27_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1018_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_27_gram1020_run0 : Option (Grid 12) := box27686_27_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1020_run0_eq : (box27686_27_gram1018_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_27_gram1020_run0 := by decide +kernel

private theorem box27686_27_gram1020_run : box27686_27_gram1018_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_27_gram1020_run0 :=
  box27686_27_gram1020_run0_eq

private def box27686_27_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1020_run0 0 0 1 10 (39525703556789) false).map Grid.toRows)
private def box27686_27_gram1020_left : Option (Grid 12) := box27686_27_gram1020_leftRows.map Grid.ofRows
private theorem box27686_27_gram1020_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1020_run0 0 0 1 10 (39525703556789) false = box27686_27_gram1020_left := by decide +kernel

private def box27686_27_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1020_run0 0 0 1 10 (39525703556789) true).map Grid.toRows)
private def box27686_27_gram1020_right : Option (Grid 12) := box27686_27_gram1020_rightRows.map Grid.ofRows
private theorem box27686_27_gram1020_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1020_run0 0 0 1 10 (39525703556789) true = box27686_27_gram1020_right := by decide +kernel

private def box27686_27_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1020_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_27_gram1021_run0 : Option (Grid 12) := box27686_27_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1021_run0_eq : (box27686_27_gram1020_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_27_gram1021_run0 := by decide +kernel

private theorem box27686_27_gram1021_run : box27686_27_gram1020_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_27_gram1021_run0 :=
  box27686_27_gram1021_run0_eq

def box27686_27_gram1021 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_27_gram1021_checked : box27686_27_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1020_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1021_run (by decide +kernel)

private def box27686_27_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1020_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_27_gram1022_run0 : Option (Grid 12) := box27686_27_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1022_run0_eq : (box27686_27_gram1020_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_27_gram1022_run0 := by decide +kernel

private theorem box27686_27_gram1022_run : box27686_27_gram1020_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_27_gram1022_run0 :=
  box27686_27_gram1022_run0_eq

def box27686_27_gram1022 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_27_gram1022_checked : box27686_27_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1020_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1022_run (by decide +kernel)

def box27686_27_gram1020 : Tree 12 := .split 3 0x87a3a3717031 1 10 (39525703556789) box27686_27_gram1021 box27686_27_gram1022
private theorem box27686_27_gram1020_checked : box27686_27_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1018_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1020_run box27686_27_gram1020_left_eq box27686_27_gram1020_right_eq box27686_27_gram1021_checked box27686_27_gram1022_checked

def box27686_27_gram1018 : Tree 12 := .split 2 0xa4718471 3 7 (32307654408944) box27686_27_gram1019 box27686_27_gram1020
private theorem box27686_27_gram1018_checked : box27686_27_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1017_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1018_run box27686_27_gram1018_left_eq box27686_27_gram1018_right_eq box27686_27_gram1019_checked box27686_27_gram1020_checked

private def box27686_27_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1017_right.bind (run row27686Orientation.signs 12 0x81a7817487418490984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_27_gram1023_run0 : Option (Grid 12) := box27686_27_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1023_run0_eq : (box27686_27_gram1017_right.bind (run row27686Orientation.signs 12 0x81a7817487418490984084a78173807387a1a47184717031)) = box27686_27_gram1023_run0 := by decide +kernel

private theorem box27686_27_gram1023_run : box27686_27_gram1017_right.bind (run row27686Orientation.signs 12 0x81a7817487418490984084a78173807387a1a47184717031) = box27686_27_gram1023_run0 :=
  box27686_27_gram1023_run0_eq

def box27686_27_gram1023 : Tree 12 := .close 12 0x81a7817487418490984084a78173807387a1a47184717031
private theorem box27686_27_gram1023_checked : box27686_27_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1017_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1023_run (by decide +kernel)

def box27686_27_gram1017 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1018 box27686_27_gram1023
private theorem box27686_27_gram1017_checked : box27686_27_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1016_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1017_run box27686_27_gram1017_left_eq box27686_27_gram1017_right_eq box27686_27_gram1018_checked box27686_27_gram1023_checked

private theorem box27686_27_gram1024_run : box27686_27_gram1016_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1016_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1016_right

private def box27686_27_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1016_right 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1024_left : Option (Grid 12) := box27686_27_gram1024_leftRows.map Grid.ofRows
private theorem box27686_27_gram1024_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1016_right 0 0 1 7 (-95348848973888) false = box27686_27_gram1024_left := by decide +kernel

private def box27686_27_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1016_right 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1024_right : Option (Grid 12) := box27686_27_gram1024_rightRows.map Grid.ofRows
private theorem box27686_27_gram1024_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1016_right 0 0 1 7 (-95348848973888) true = box27686_27_gram1024_right := by decide +kernel

private theorem box27686_27_gram1025_run : box27686_27_gram1024_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1024_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1024_left

private def box27686_27_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1024_left 0 0 3 7 (32307654408944) false).map Grid.toRows)
private def box27686_27_gram1025_left : Option (Grid 12) := box27686_27_gram1025_leftRows.map Grid.ofRows
private theorem box27686_27_gram1025_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1024_left 0 0 3 7 (32307654408944) false = box27686_27_gram1025_left := by decide +kernel

private def box27686_27_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1024_left 0 0 3 7 (32307654408944) true).map Grid.toRows)
private def box27686_27_gram1025_right : Option (Grid 12) := box27686_27_gram1025_rightRows.map Grid.ofRows
private theorem box27686_27_gram1025_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1024_left 0 0 3 7 (32307654408944) true = box27686_27_gram1025_right := by decide +kernel

private def box27686_27_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1025_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram1026_run0 : Option (Grid 12) := box27686_27_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1026_run0_eq : (box27686_27_gram1025_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031)) = box27686_27_gram1026_run0 := by decide +kernel

private theorem box27686_27_gram1026_run : box27686_27_gram1025_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031) = box27686_27_gram1026_run0 :=
  box27686_27_gram1026_run0_eq

def box27686_27_gram1026 : Tree 12 := .close 10 0x91749783917397809830807387a187a3a3717031
private theorem box27686_27_gram1026_checked : box27686_27_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1025_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1026_run (by decide +kernel)

private def box27686_27_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1025_right.bind (run row27686Orientation.signs 9 0x9174978391739830807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram1027_run0 : Option (Grid 12) := box27686_27_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1027_run0_eq : (box27686_27_gram1025_right.bind (run row27686Orientation.signs 9 0x9174978391739830807387a187a3a3717031)) = box27686_27_gram1027_run0 := by decide +kernel

private theorem box27686_27_gram1027_run : box27686_27_gram1025_right.bind (run row27686Orientation.signs 9 0x9174978391739830807387a187a3a3717031) = box27686_27_gram1027_run0 :=
  box27686_27_gram1027_run0_eq

def box27686_27_gram1027 : Tree 12 := .close 9 0x9174978391739830807387a187a3a3717031
private theorem box27686_27_gram1027_checked : box27686_27_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1025_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1027_run (by decide +kernel)

def box27686_27_gram1025 : Tree 12 := .split 0 0x0 3 7 (32307654408944) box27686_27_gram1026 box27686_27_gram1027
private theorem box27686_27_gram1025_checked : box27686_27_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1024_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1025_run box27686_27_gram1025_left_eq box27686_27_gram1025_right_eq box27686_27_gram1026_checked box27686_27_gram1027_checked

private def box27686_27_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1024_right.bind (run row27686Orientation.signs 19 0xa981a97197318190918098107194917497839180984084a7807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_27_gram1028_run0 : Option (Grid 12) := box27686_27_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1028_run0_eq : (box27686_27_gram1024_right.bind (run row27686Orientation.signs 19 0xa981a97197318190918098107194917497839180984084a7807387a187a3a4718471a3717031)) = box27686_27_gram1028_run0 := by decide +kernel

private theorem box27686_27_gram1028_run : box27686_27_gram1024_right.bind (run row27686Orientation.signs 19 0xa981a97197318190918098107194917497839180984084a7807387a187a3a4718471a3717031) = box27686_27_gram1028_run0 :=
  box27686_27_gram1028_run0_eq

def box27686_27_gram1028 : Tree 12 := .close 19 0xa981a97197318190918098107194917497839180984084a7807387a187a3a4718471a3717031
private theorem box27686_27_gram1028_checked : box27686_27_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1024_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1028_run (by decide +kernel)

def box27686_27_gram1024 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1025 box27686_27_gram1028
private theorem box27686_27_gram1024_checked : box27686_27_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1016_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1024_run box27686_27_gram1024_left_eq box27686_27_gram1024_right_eq box27686_27_gram1025_checked box27686_27_gram1028_checked

def box27686_27_gram1016 : Tree 12 := .split 0 0x0 1 10 (50821322375375) box27686_27_gram1017 box27686_27_gram1024
private theorem box27686_27_gram1016_checked : box27686_27_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1015_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1016_run box27686_27_gram1016_left_eq box27686_27_gram1016_right_eq box27686_27_gram1017_checked box27686_27_gram1024_checked

private theorem box27686_27_gram1029_run : box27686_27_gram1015_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1015_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1015_right

private def box27686_27_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1015_right 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram1029_left : Option (Grid 12) := box27686_27_gram1029_leftRows.map Grid.ofRows
private theorem box27686_27_gram1029_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1015_right 0 0 1 10 (50821322375375) false = box27686_27_gram1029_left := by decide +kernel

private def box27686_27_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1015_right 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram1029_right : Option (Grid 12) := box27686_27_gram1029_rightRows.map Grid.ofRows
private theorem box27686_27_gram1029_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1015_right 0 0 1 10 (50821322375375) true = box27686_27_gram1029_right := by decide +kernel

private theorem box27686_27_gram1030_run : box27686_27_gram1029_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1029_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1029_left

private def box27686_27_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1029_left 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1030_left : Option (Grid 12) := box27686_27_gram1030_leftRows.map Grid.ofRows
private theorem box27686_27_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1029_left 0 0 1 7 (-95348848973888) false = box27686_27_gram1030_left := by decide +kernel

private def box27686_27_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1029_left 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1030_right : Option (Grid 12) := box27686_27_gram1030_rightRows.map Grid.ofRows
private theorem box27686_27_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1029_left 0 0 1 7 (-95348848973888) true = box27686_27_gram1030_right := by decide +kernel

private def box27686_27_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1030_left.bind (run row27686Orientation.signs 8 0xa2512130321084312130321043713271))).map Grid.toRows)
private def box27686_27_gram1031_run0 : Option (Grid 12) := box27686_27_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1031_run0_eq : (box27686_27_gram1030_left.bind (run row27686Orientation.signs 8 0xa2512130321084312130321043713271)) = box27686_27_gram1031_run0 := by decide +kernel

private theorem box27686_27_gram1031_run : box27686_27_gram1030_left.bind (run row27686Orientation.signs 8 0xa2512130321084312130321043713271) = box27686_27_gram1031_run0 :=
  box27686_27_gram1031_run0_eq

private def box27686_27_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1031_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
private def box27686_27_gram1031_left : Option (Grid 12) := box27686_27_gram1031_leftRows.map Grid.ofRows
private theorem box27686_27_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1031_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1031_left := by decide +kernel

private def box27686_27_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1031_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
private def box27686_27_gram1031_right : Option (Grid 12) := box27686_27_gram1031_rightRows.map Grid.ofRows
private theorem box27686_27_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1031_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1031_right := by decide +kernel

private def box27686_27_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1031_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram1032_run0 : Option (Grid 12) := box27686_27_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1032_run0_eq : (box27686_27_gram1031_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram1032_run0 := by decide +kernel

private theorem box27686_27_gram1032_run : box27686_27_gram1031_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram1032_run0 :=
  box27686_27_gram1032_run0_eq

private def box27686_27_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1032_run0 0 0 1 10 (39525703556789) false).map Grid.toRows)
private def box27686_27_gram1032_left : Option (Grid 12) := box27686_27_gram1032_leftRows.map Grid.ofRows
private theorem box27686_27_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1032_run0 0 0 1 10 (39525703556789) false = box27686_27_gram1032_left := by decide +kernel

private def box27686_27_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1032_run0 0 0 1 10 (39525703556789) true).map Grid.toRows)
private def box27686_27_gram1032_right : Option (Grid 12) := box27686_27_gram1032_rightRows.map Grid.ofRows
private theorem box27686_27_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1032_run0 0 0 1 10 (39525703556789) true = box27686_27_gram1032_right := by decide +kernel

private def box27686_27_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1032_left.bind (run row27686Orientation.signs 9 0x8741849098308173807387a187a585a175a1))).map Grid.toRows)
private def box27686_27_gram1033_run0 : Option (Grid 12) := box27686_27_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1033_run0_eq : (box27686_27_gram1032_left.bind (run row27686Orientation.signs 9 0x8741849098308173807387a187a585a175a1)) = box27686_27_gram1033_run0 := by decide +kernel

private theorem box27686_27_gram1033_run : box27686_27_gram1032_left.bind (run row27686Orientation.signs 9 0x8741849098308173807387a187a585a175a1) = box27686_27_gram1033_run0 :=
  box27686_27_gram1033_run0_eq

def box27686_27_gram1033 : Tree 12 := .close 9 0x8741849098308173807387a187a585a175a1
private theorem box27686_27_gram1033_checked : box27686_27_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1032_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1033_run (by decide +kernel)

private def box27686_27_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1032_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_27_gram1034_run0 : Option (Grid 12) := box27686_27_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1034_run0_eq : (box27686_27_gram1032_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371)) = box27686_27_gram1034_run0 := by decide +kernel

private theorem box27686_27_gram1034_run : box27686_27_gram1032_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371) = box27686_27_gram1034_run0 :=
  box27686_27_gram1034_run0_eq

def box27686_27_gram1034 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a471a371
private theorem box27686_27_gram1034_checked : box27686_27_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1032_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1034_run (by decide +kernel)

def box27686_27_gram1032 : Tree 12 := .split 1 0x7031 1 10 (39525703556789) box27686_27_gram1033 box27686_27_gram1034
private theorem box27686_27_gram1032_checked : box27686_27_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1031_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1032_run box27686_27_gram1032_left_eq box27686_27_gram1032_right_eq box27686_27_gram1033_checked box27686_27_gram1034_checked

private def box27686_27_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1031_right.bind (run row27686Orientation.signs 12 0x9231213032108273a3219230213032109173437132717031))).map Grid.toRows)
private def box27686_27_gram1035_run0 : Option (Grid 12) := box27686_27_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1035_run0_eq : (box27686_27_gram1031_right.bind (run row27686Orientation.signs 12 0x9231213032108273a3219230213032109173437132717031)) = box27686_27_gram1035_run0 := by decide +kernel

private theorem box27686_27_gram1035_run : box27686_27_gram1031_right.bind (run row27686Orientation.signs 12 0x9231213032108273a3219230213032109173437132717031) = box27686_27_gram1035_run0 :=
  box27686_27_gram1035_run0_eq

private def box27686_27_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1035_run0 0 0 1 10 (39525703556789) false).map Grid.toRows)
private def box27686_27_gram1035_left : Option (Grid 12) := box27686_27_gram1035_leftRows.map Grid.ofRows
private theorem box27686_27_gram1035_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1035_run0 0 0 1 10 (39525703556789) false = box27686_27_gram1035_left := by decide +kernel

private def box27686_27_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1035_run0 0 0 1 10 (39525703556789) true).map Grid.toRows)
private def box27686_27_gram1035_right : Option (Grid 12) := box27686_27_gram1035_rightRows.map Grid.ofRows
private theorem box27686_27_gram1035_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1035_run0 0 0 1 10 (39525703556789) true = box27686_27_gram1035_right := by decide +kernel

private def box27686_27_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1035_left.bind (run row27686Orientation.signs 18 0xa84184a08490983084a58493a0838073a0729832873285a154a182a1a471a371a271a251))).map Grid.toRows)
private def box27686_27_gram1036_run0 : Option (Grid 12) := box27686_27_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1036_run0_eq : (box27686_27_gram1035_left.bind (run row27686Orientation.signs 18 0xa84184a08490983084a58493a0838073a0729832873285a154a182a1a471a371a271a251)) = box27686_27_gram1036_run0 := by decide +kernel

private theorem box27686_27_gram1036_run : box27686_27_gram1035_left.bind (run row27686Orientation.signs 18 0xa84184a08490983084a58493a0838073a0729832873285a154a182a1a471a371a271a251) = box27686_27_gram1036_run0 :=
  box27686_27_gram1036_run0_eq

def box27686_27_gram1036 : Tree 12 := .close 18 0xa84184a08490983084a58493a0838073a0729832873285a154a182a1a471a371a271a251
private theorem box27686_27_gram1036_checked : box27686_27_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1035_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1036_run (by decide +kernel)

private def box27686_27_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1035_right.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371))).map Grid.toRows)
private def box27686_27_gram1037_run0 : Option (Grid 12) := box27686_27_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1037_run0_eq : (box27686_27_gram1035_right.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371)) = box27686_27_gram1037_run0 := by decide +kernel

private theorem box27686_27_gram1037_run : box27686_27_gram1035_right.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371) = box27686_27_gram1037_run0 :=
  box27686_27_gram1037_run0_eq

def box27686_27_gram1037 : Tree 12 := .close 7 0x874184909830807387a187a3a371
private theorem box27686_27_gram1037_checked : box27686_27_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1035_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1037_run (by decide +kernel)

def box27686_27_gram1035 : Tree 12 := .split 12 0x9231213032108273a3219230213032109173437132717031 1 10 (39525703556789) box27686_27_gram1036 box27686_27_gram1037
private theorem box27686_27_gram1035_checked : box27686_27_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1031_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1035_run box27686_27_gram1035_left_eq box27686_27_gram1035_right_eq box27686_27_gram1036_checked box27686_27_gram1037_checked

def box27686_27_gram1031 : Tree 12 := .split 8 0xa2512130321084312130321043713271 3 7 (55861298599161) box27686_27_gram1032 box27686_27_gram1035
private theorem box27686_27_gram1031_checked : box27686_27_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1030_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1031_run box27686_27_gram1031_left_eq box27686_27_gram1031_right_eq box27686_27_gram1032_checked box27686_27_gram1035_checked

private def box27686_27_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1030_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_27_gram1038_run0 : Option (Grid 12) := box27686_27_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1038_run0_eq : (box27686_27_gram1030_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031)) = box27686_27_gram1038_run0 := by decide +kernel

private theorem box27686_27_gram1038_run : box27686_27_gram1030_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031) = box27686_27_gram1038_run0 :=
  box27686_27_gram1038_run0_eq

def box27686_27_gram1038 : Tree 12 := .close 9 0x81748490984084a7807387a1a47184717031
private theorem box27686_27_gram1038_checked : box27686_27_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1030_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1038_run (by decide +kernel)

def box27686_27_gram1030 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1031 box27686_27_gram1038
private theorem box27686_27_gram1030_checked : box27686_27_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1029_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1030_run box27686_27_gram1030_left_eq box27686_27_gram1030_right_eq box27686_27_gram1031_checked box27686_27_gram1038_checked

private theorem box27686_27_gram1039_run : box27686_27_gram1029_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1029_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1029_right

private def box27686_27_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1029_right 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1039_left : Option (Grid 12) := box27686_27_gram1039_leftRows.map Grid.ofRows
private theorem box27686_27_gram1039_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1029_right 0 0 1 7 (-95348848973888) false = box27686_27_gram1039_left := by decide +kernel

private def box27686_27_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1029_right 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1039_right : Option (Grid 12) := box27686_27_gram1039_rightRows.map Grid.ofRows
private theorem box27686_27_gram1039_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1029_right 0 0 1 7 (-95348848973888) true = box27686_27_gram1039_right := by decide +kernel

private def box27686_27_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1039_left.bind (run row27686Orientation.signs 5 0xa341435154a1a4714371))).map Grid.toRows)
private def box27686_27_gram1040_run0 : Option (Grid 12) := box27686_27_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1040_run0_eq : (box27686_27_gram1039_left.bind (run row27686Orientation.signs 5 0xa341435154a1a4714371)) = box27686_27_gram1040_run0 := by decide +kernel

private theorem box27686_27_gram1040_run : box27686_27_gram1039_left.bind (run row27686Orientation.signs 5 0xa341435154a1a4714371) = box27686_27_gram1040_run0 :=
  box27686_27_gram1040_run0_eq

private def box27686_27_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1040_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
private def box27686_27_gram1040_left : Option (Grid 12) := box27686_27_gram1040_leftRows.map Grid.ofRows
private theorem box27686_27_gram1040_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1040_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1040_left := by decide +kernel

private def box27686_27_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1040_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
private def box27686_27_gram1040_right : Option (Grid 12) := box27686_27_gram1040_rightRows.map Grid.ofRows
private theorem box27686_27_gram1040_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1040_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1040_right := by decide +kernel

private def box27686_27_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1040_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram1041_run0 : Option (Grid 12) := box27686_27_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1041_run0_eq : (box27686_27_gram1040_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram1041_run0 := by decide +kernel

private theorem box27686_27_gram1041_run : box27686_27_gram1040_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram1041_run0 :=
  box27686_27_gram1041_run0_eq

private def box27686_27_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1041_run0 0 0 1 10 (62116941193960) false).map Grid.toRows)
private def box27686_27_gram1041_left : Option (Grid 12) := box27686_27_gram1041_leftRows.map Grid.ofRows
private theorem box27686_27_gram1041_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1041_run0 0 0 1 10 (62116941193960) false = box27686_27_gram1041_left := by decide +kernel

private def box27686_27_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1041_run0 0 0 1 10 (62116941193960) true).map Grid.toRows)
private def box27686_27_gram1041_right : Option (Grid 12) := box27686_27_gram1041_rightRows.map Grid.ofRows
private theorem box27686_27_gram1041_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1041_run0 0 0 1 10 (62116941193960) true = box27686_27_gram1041_right := by decide +kernel

private def box27686_27_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1041_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371))).map Grid.toRows)
private def box27686_27_gram1042_run0 : Option (Grid 12) := box27686_27_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1042_run0_eq : (box27686_27_gram1041_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371)) = box27686_27_gram1042_run0 := by decide +kernel

private theorem box27686_27_gram1042_run : box27686_27_gram1041_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371) = box27686_27_gram1042_run0 :=
  box27686_27_gram1042_run0_eq

def box27686_27_gram1042 : Tree 12 := .close 9 0x87418490984084a78493807387a187a3a371
private theorem box27686_27_gram1042_checked : box27686_27_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1041_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1042_run (by decide +kernel)

private def box27686_27_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1041_right.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371))).map Grid.toRows)
private def box27686_27_gram1043_run0 : Option (Grid 12) := box27686_27_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1043_run0_eq : (box27686_27_gram1041_right.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371)) = box27686_27_gram1043_run0 := by decide +kernel

private theorem box27686_27_gram1043_run : box27686_27_gram1041_right.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371) = box27686_27_gram1043_run0 :=
  box27686_27_gram1043_run0_eq

def box27686_27_gram1043 : Tree 12 := .close 9 0x87418490984084a78493807387a187a3a371
private theorem box27686_27_gram1043_checked : box27686_27_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1041_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1043_run (by decide +kernel)

def box27686_27_gram1041 : Tree 12 := .split 1 0x7031 1 10 (62116941193960) box27686_27_gram1042 box27686_27_gram1043
private theorem box27686_27_gram1041_checked : box27686_27_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1040_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1041_run box27686_27_gram1041_left_eq box27686_27_gram1041_right_eq box27686_27_gram1042_checked box27686_27_gram1043_checked

private def box27686_27_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1040_right.bind (run row27686Orientation.signs 2 0x91737031))).map Grid.toRows)
private def box27686_27_gram1044_run0 : Option (Grid 12) := box27686_27_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1044_run0_eq : (box27686_27_gram1040_right.bind (run row27686Orientation.signs 2 0x91737031)) = box27686_27_gram1044_run0 := by decide +kernel

private theorem box27686_27_gram1044_run : box27686_27_gram1040_right.bind (run row27686Orientation.signs 2 0x91737031) = box27686_27_gram1044_run0 :=
  box27686_27_gram1044_run0_eq

private def box27686_27_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1044_run0 0 0 1 10 (62116941193960) false).map Grid.toRows)
private def box27686_27_gram1044_left : Option (Grid 12) := box27686_27_gram1044_leftRows.map Grid.ofRows
private theorem box27686_27_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1044_run0 0 0 1 10 (62116941193960) false = box27686_27_gram1044_left := by decide +kernel

private def box27686_27_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1044_run0 0 0 1 10 (62116941193960) true).map Grid.toRows)
private def box27686_27_gram1044_right : Option (Grid 12) := box27686_27_gram1044_rightRows.map Grid.ofRows
private theorem box27686_27_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1044_run0 0 0 1 10 (62116941193960) true = box27686_27_gram1044_right := by decide +kernel

private def box27686_27_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1044_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371))).map Grid.toRows)
private def box27686_27_gram1045_run0 : Option (Grid 12) := box27686_27_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1045_run0_eq : (box27686_27_gram1044_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371)) = box27686_27_gram1045_run0 := by decide +kernel

private theorem box27686_27_gram1045_run : box27686_27_gram1044_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371) = box27686_27_gram1045_run0 :=
  box27686_27_gram1045_run0_eq

def box27686_27_gram1045 : Tree 12 := .close 8 0x8741849098308173807387a187a3a371
private theorem box27686_27_gram1045_checked : box27686_27_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1044_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1045_run (by decide +kernel)

private def box27686_27_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1044_right.bind (run row27686Orientation.signs 25 0x849084709840981090a884a7a983a0837083a073807387a1a3414031983087a3807343714351a941a34187a354a1a471a371))).map Grid.toRows)
private def box27686_27_gram1046_run0 : Option (Grid 12) := box27686_27_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1046_run0_eq : (box27686_27_gram1044_right.bind (run row27686Orientation.signs 25 0x849084709840981090a884a7a983a0837083a073807387a1a3414031983087a3807343714351a941a34187a354a1a471a371)) = box27686_27_gram1046_run0 := by decide +kernel

private theorem box27686_27_gram1046_run : box27686_27_gram1044_right.bind (run row27686Orientation.signs 25 0x849084709840981090a884a7a983a0837083a073807387a1a3414031983087a3807343714351a941a34187a354a1a471a371) = box27686_27_gram1046_run0 :=
  box27686_27_gram1046_run0_eq

def box27686_27_gram1046 : Tree 12 := .close 25 0x849084709840981090a884a7a983a0837083a073807387a1a3414031983087a3807343714351a941a34187a354a1a471a371
private theorem box27686_27_gram1046_checked : box27686_27_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1044_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1046_run (by decide +kernel)

def box27686_27_gram1044 : Tree 12 := .split 2 0x91737031 1 10 (62116941193960) box27686_27_gram1045 box27686_27_gram1046
private theorem box27686_27_gram1044_checked : box27686_27_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1040_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1044_run box27686_27_gram1044_left_eq box27686_27_gram1044_right_eq box27686_27_gram1045_checked box27686_27_gram1046_checked

def box27686_27_gram1040 : Tree 12 := .split 5 0xa341435154a1a4714371 3 7 (55861298599161) box27686_27_gram1041 box27686_27_gram1044
private theorem box27686_27_gram1040_checked : box27686_27_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1039_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1040_run box27686_27_gram1040_left_eq box27686_27_gram1040_right_eq box27686_27_gram1041_checked box27686_27_gram1044_checked

private def box27686_27_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1039_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_27_gram1047_run0 : Option (Grid 12) := box27686_27_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1047_run0_eq : (box27686_27_gram1039_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_27_gram1047_run0 := by decide +kernel

private theorem box27686_27_gram1047_run : box27686_27_gram1039_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_27_gram1047_run0 :=
  box27686_27_gram1047_run0_eq

private def box27686_27_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1047_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
private def box27686_27_gram1047_left : Option (Grid 12) := box27686_27_gram1047_leftRows.map Grid.ofRows
private theorem box27686_27_gram1047_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1047_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1047_left := by decide +kernel

private def box27686_27_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1047_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
private def box27686_27_gram1047_right : Option (Grid 12) := box27686_27_gram1047_rightRows.map Grid.ofRows
private theorem box27686_27_gram1047_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1047_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1047_right := by decide +kernel

private def box27686_27_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1047_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram1048_run0 : Option (Grid 12) := box27686_27_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1048_run0_eq : (box27686_27_gram1047_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_27_gram1048_run0 := by decide +kernel

private theorem box27686_27_gram1048_run : box27686_27_gram1047_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_27_gram1048_run0 :=
  box27686_27_gram1048_run0_eq

def box27686_27_gram1048 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_27_gram1048_checked : box27686_27_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1047_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1048_run (by decide +kernel)

private def box27686_27_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1047_right.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram1049_run0 : Option (Grid 12) := box27686_27_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1049_run0_eq : (box27686_27_gram1047_right.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031)) = box27686_27_gram1049_run0 := by decide +kernel

private theorem box27686_27_gram1049_run : box27686_27_gram1047_right.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031) = box27686_27_gram1049_run0 :=
  box27686_27_gram1049_run0_eq

def box27686_27_gram1049 : Tree 12 := .close 9 0x81748490983084a7807387a187a3a3717031
private theorem box27686_27_gram1049_checked : box27686_27_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1047_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1049_run (by decide +kernel)

def box27686_27_gram1047 : Tree 12 := .split 2 0xa4718471 3 7 (55861298599161) box27686_27_gram1048 box27686_27_gram1049
private theorem box27686_27_gram1047_checked : box27686_27_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1039_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1047_run box27686_27_gram1047_left_eq box27686_27_gram1047_right_eq box27686_27_gram1048_checked box27686_27_gram1049_checked

def box27686_27_gram1039 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1040 box27686_27_gram1047
private theorem box27686_27_gram1039_checked : box27686_27_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1029_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1039_run box27686_27_gram1039_left_eq box27686_27_gram1039_right_eq box27686_27_gram1040_checked box27686_27_gram1047_checked

def box27686_27_gram1029 : Tree 12 := .split 0 0x0 1 10 (50821322375375) box27686_27_gram1030 box27686_27_gram1039
private theorem box27686_27_gram1029_checked : box27686_27_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1015_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1029_run box27686_27_gram1029_left_eq box27686_27_gram1029_right_eq box27686_27_gram1030_checked box27686_27_gram1039_checked

def box27686_27_gram1015 : Tree 12 := .split 0 0x0 3 7 (44084476504053) box27686_27_gram1016 box27686_27_gram1029
theorem box27686_27_gram1015_checked : box27686_27_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1014_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1015_run box27686_27_gram1015_left_eq box27686_27_gram1015_right_eq box27686_27_gram1016_checked box27686_27_gram1029_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
