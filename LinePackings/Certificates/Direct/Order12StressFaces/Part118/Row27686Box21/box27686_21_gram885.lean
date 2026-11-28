module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram885_run : box27686_21_gram884_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram884_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram884_left

private def box27686_21_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram884_left 0 0 1 10 (70675871172963) false).map Grid.toRows)
private def box27686_21_gram885_left : Option (Grid 12) := box27686_21_gram885_leftRows.map Grid.ofRows
private theorem box27686_21_gram885_left_eq : splitChild? row27686Orientation.signs box27686_21_gram884_left 0 0 1 10 (70675871172963) false = box27686_21_gram885_left := by decide +kernel

private def box27686_21_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram884_left 0 0 1 10 (70675871172963) true).map Grid.toRows)
private def box27686_21_gram885_right : Option (Grid 12) := box27686_21_gram885_rightRows.map Grid.ofRows
private theorem box27686_21_gram885_right_eq : splitChild? row27686Orientation.signs box27686_21_gram884_left 0 0 1 10 (70675871172963) true = box27686_21_gram885_right := by decide +kernel

private theorem box27686_21_gram886_run : box27686_21_gram885_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram885_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram885_left

private def box27686_21_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram885_left 0 0 3 7 (89197175071735) false).map Grid.toRows)
private def box27686_21_gram886_left : Option (Grid 12) := box27686_21_gram886_leftRows.map Grid.ofRows
private theorem box27686_21_gram886_left_eq : splitChild? row27686Orientation.signs box27686_21_gram885_left 0 0 3 7 (89197175071735) false = box27686_21_gram886_left := by decide +kernel

private def box27686_21_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram885_left 0 0 3 7 (89197175071735) true).map Grid.toRows)
private def box27686_21_gram886_right : Option (Grid 12) := box27686_21_gram886_rightRows.map Grid.ofRows
private theorem box27686_21_gram886_right_eq : splitChild? row27686Orientation.signs box27686_21_gram885_left 0 0 3 7 (89197175071735) true = box27686_21_gram886_right := by decide +kernel

private theorem box27686_21_gram887_run : box27686_21_gram886_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram886_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram886_left

private def box27686_21_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram886_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram887_left : Option (Grid 12) := box27686_21_gram887_leftRows.map Grid.ofRows
private theorem box27686_21_gram887_left_eq : splitChild? row27686Orientation.signs box27686_21_gram886_left 0 0 1 7 (-93538505663266) false = box27686_21_gram887_left := by decide +kernel

private def box27686_21_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram886_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram887_right : Option (Grid 12) := box27686_21_gram887_rightRows.map Grid.ofRows
private theorem box27686_21_gram887_right_eq : splitChild? row27686Orientation.signs box27686_21_gram886_left 0 0 1 7 (-93538505663266) true = box27686_21_gram887_right := by decide +kernel

private def box27686_21_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram887_left.bind (run row27686Orientation.signs 16 0x2130321082732130321021303210a25192308230213032102173437132718731))).map Grid.toRows)
private def box27686_21_gram888_run0 : Option (Grid 12) := box27686_21_gram888_run0Rows.map Grid.ofRows
private theorem box27686_21_gram888_run0_eq : (box27686_21_gram887_left.bind (run row27686Orientation.signs 16 0x2130321082732130321021303210a25192308230213032102173437132718731)) = box27686_21_gram888_run0 := by decide +kernel

private theorem box27686_21_gram888_run : box27686_21_gram887_left.bind (run row27686Orientation.signs 16 0x2130321082732130321021303210a25192308230213032102173437132718731) = box27686_21_gram888_run0 :=
  box27686_21_gram888_run0_eq

private def box27686_21_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram888_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram888_left : Option (Grid 12) := box27686_21_gram888_leftRows.map Grid.ofRows
private theorem box27686_21_gram888_left_eq : splitChild? row27686Orientation.signs box27686_21_gram888_run0 0 0 1 10 (47813236682661) false = box27686_21_gram888_left := by decide +kernel

private def box27686_21_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram888_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram888_right : Option (Grid 12) := box27686_21_gram888_rightRows.map Grid.ofRows
private theorem box27686_21_gram888_right_eq : splitChild? row27686Orientation.signs box27686_21_gram888_run0 0 0 1 10 (47813236682661) true = box27686_21_gram888_right := by decide +kernel

private def box27686_21_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram888_left.bind (run row27686Orientation.signs 5 0xa18787a1872182a1a271))).map Grid.toRows)
private def box27686_21_gram889_run0 : Option (Grid 12) := box27686_21_gram889_run0Rows.map Grid.ofRows
private theorem box27686_21_gram889_run0_eq : (box27686_21_gram888_left.bind (run row27686Orientation.signs 5 0xa18787a1872182a1a271)) = box27686_21_gram889_run0 := by decide +kernel

private theorem box27686_21_gram889_run : box27686_21_gram888_left.bind (run row27686Orientation.signs 5 0xa18787a1872182a1a271) = box27686_21_gram889_run0 :=
  box27686_21_gram889_run0_eq

def box27686_21_gram889 : Tree 12 := .close 5 0xa18787a1872182a1a271
private theorem box27686_21_gram889_checked : box27686_21_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram888_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram889_run (by decide +kernel)

private def box27686_21_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram888_right.bind (run row27686Orientation.signs 5 0x435154a142a1a471a271))).map Grid.toRows)
private def box27686_21_gram890_run0 : Option (Grid 12) := box27686_21_gram890_run0Rows.map Grid.ofRows
private theorem box27686_21_gram890_run0_eq : (box27686_21_gram888_right.bind (run row27686Orientation.signs 5 0x435154a142a1a471a271)) = box27686_21_gram890_run0 := by decide +kernel

private theorem box27686_21_gram890_run : box27686_21_gram888_right.bind (run row27686Orientation.signs 5 0x435154a142a1a471a271) = box27686_21_gram890_run0 :=
  box27686_21_gram890_run0_eq

private def box27686_21_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram890_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram890_left : Option (Grid 12) := box27686_21_gram890_leftRows.map Grid.ofRows
private theorem box27686_21_gram890_left_eq : splitChild? row27686Orientation.signs box27686_21_gram890_run0 0 0 3 7 (77331724767431) false = box27686_21_gram890_left := by decide +kernel

private def box27686_21_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram890_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram890_right : Option (Grid 12) := box27686_21_gram890_rightRows.map Grid.ofRows
private theorem box27686_21_gram890_right_eq : splitChild? row27686Orientation.signs box27686_21_gram890_run0 0 0 3 7 (77331724767431) true = box27686_21_gram890_right := by decide +kernel

private def box27686_21_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram890_left.bind (run row27686Orientation.signs 14 0x8174847287a184909830849380739832873282a19231827391737031))).map Grid.toRows)
private def box27686_21_gram891_run0 : Option (Grid 12) := box27686_21_gram891_run0Rows.map Grid.ofRows
private theorem box27686_21_gram891_run0_eq : (box27686_21_gram890_left.bind (run row27686Orientation.signs 14 0x8174847287a184909830849380739832873282a19231827391737031)) = box27686_21_gram891_run0 := by decide +kernel

private theorem box27686_21_gram891_run : box27686_21_gram890_left.bind (run row27686Orientation.signs 14 0x8174847287a184909830849380739832873282a19231827391737031) = box27686_21_gram891_run0 :=
  box27686_21_gram891_run0_eq

def box27686_21_gram891 : Tree 12 := .close 14 0x8174847287a184909830849380739832873282a19231827391737031
private theorem box27686_21_gram891_checked : box27686_21_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram890_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram891_run (by decide +kernel)

private def box27686_21_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram890_right.bind (run row27686Orientation.signs 13 0x9174978387a2983282a1a281a271923182302130827391733271))).map Grid.toRows)
private def box27686_21_gram892_run0 : Option (Grid 12) := box27686_21_gram892_run0Rows.map Grid.ofRows
private theorem box27686_21_gram892_run0_eq : (box27686_21_gram890_right.bind (run row27686Orientation.signs 13 0x9174978387a2983282a1a281a271923182302130827391733271)) = box27686_21_gram892_run0 := by decide +kernel

private theorem box27686_21_gram892_run : box27686_21_gram890_right.bind (run row27686Orientation.signs 13 0x9174978387a2983282a1a281a271923182302130827391733271) = box27686_21_gram892_run0 :=
  box27686_21_gram892_run0_eq

def box27686_21_gram892 : Tree 12 := .close 13 0x9174978387a2983282a1a281a271923182302130827391733271
private theorem box27686_21_gram892_checked : box27686_21_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram890_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram892_run (by decide +kernel)

def box27686_21_gram890 : Tree 12 := .split 5 0x435154a142a1a471a271 3 7 (77331724767431) box27686_21_gram891 box27686_21_gram892
private theorem box27686_21_gram890_checked : box27686_21_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram888_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram890_run box27686_21_gram890_left_eq box27686_21_gram890_right_eq box27686_21_gram891_checked box27686_21_gram892_checked

def box27686_21_gram888 : Tree 12 := .split 16 0x2130321082732130321021303210a25192308230213032102173437132718731 1 10 (47813236682661) box27686_21_gram889 box27686_21_gram890
private theorem box27686_21_gram888_checked : box27686_21_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram887_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram888_run box27686_21_gram888_left_eq box27686_21_gram888_right_eq box27686_21_gram889_checked box27686_21_gram890_checked

private def box27686_21_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram887_right.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_21_gram893_run0 : Option (Grid 12) := box27686_21_gram893_run0Rows.map Grid.ofRows
private theorem box27686_21_gram893_run0_eq : (box27686_21_gram887_right.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_21_gram893_run0 := by decide +kernel

private theorem box27686_21_gram893_run : box27686_21_gram887_right.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_21_gram893_run0 :=
  box27686_21_gram893_run0_eq

private def box27686_21_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram893_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram893_left : Option (Grid 12) := box27686_21_gram893_leftRows.map Grid.ofRows
private theorem box27686_21_gram893_left_eq : splitChild? row27686Orientation.signs box27686_21_gram893_run0 0 0 1 10 (47813236682661) false = box27686_21_gram893_left := by decide +kernel

private def box27686_21_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram893_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram893_right : Option (Grid 12) := box27686_21_gram893_rightRows.map Grid.ofRows
private theorem box27686_21_gram893_right_eq : splitChild? row27686Orientation.signs box27686_21_gram893_run0 0 0 1 10 (47813236682661) true = box27686_21_gram893_right := by decide +kernel

private def box27686_21_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram893_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_21_gram894_run0 : Option (Grid 12) := box27686_21_gram894_run0Rows.map Grid.ofRows
private theorem box27686_21_gram894_run0_eq : (box27686_21_gram893_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_21_gram894_run0 := by decide +kernel

private theorem box27686_21_gram894_run : box27686_21_gram893_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_21_gram894_run0 :=
  box27686_21_gram894_run0_eq

def box27686_21_gram894 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_21_gram894_checked : box27686_21_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram893_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram894_run (by decide +kernel)

private def box27686_21_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram893_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_21_gram895_run0 : Option (Grid 12) := box27686_21_gram895_run0Rows.map Grid.ofRows
private theorem box27686_21_gram895_run0_eq : (box27686_21_gram893_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_21_gram895_run0 := by decide +kernel

private theorem box27686_21_gram895_run : box27686_21_gram893_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_21_gram895_run0 :=
  box27686_21_gram895_run0_eq

private def box27686_21_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram895_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram895_left : Option (Grid 12) := box27686_21_gram895_leftRows.map Grid.ofRows
private theorem box27686_21_gram895_left_eq : splitChild? row27686Orientation.signs box27686_21_gram895_run0 0 0 3 7 (77331724767431) false = box27686_21_gram895_left := by decide +kernel

private def box27686_21_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram895_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram895_right : Option (Grid 12) := box27686_21_gram895_rightRows.map Grid.ofRows
private theorem box27686_21_gram895_right_eq : splitChild? row27686Orientation.signs box27686_21_gram895_run0 0 0 3 7 (77331724767431) true = box27686_21_gram895_right := by decide +kernel

private def box27686_21_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram895_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_21_gram896_run0 : Option (Grid 12) := box27686_21_gram896_run0Rows.map Grid.ofRows
private theorem box27686_21_gram896_run0_eq : (box27686_21_gram895_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371)) = box27686_21_gram896_run0 := by decide +kernel

private theorem box27686_21_gram896_run : box27686_21_gram895_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371) = box27686_21_gram896_run0 :=
  box27686_21_gram896_run0_eq

def box27686_21_gram896 : Tree 12 := .close 9 0x87418490983084a78173807387a187a3a371
private theorem box27686_21_gram896_checked : box27686_21_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram895_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram896_run (by decide +kernel)

private def box27686_21_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram895_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_21_gram897_run0 : Option (Grid 12) := box27686_21_gram897_run0Rows.map Grid.ofRows
private theorem box27686_21_gram897_run0_eq : (box27686_21_gram895_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371)) = box27686_21_gram897_run0 := by decide +kernel

private theorem box27686_21_gram897_run : box27686_21_gram895_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371) = box27686_21_gram897_run0 :=
  box27686_21_gram897_run0_eq

def box27686_21_gram897 : Tree 12 := .close 9 0x87418490983084a78173807387a187a3a371
private theorem box27686_21_gram897_checked : box27686_21_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram895_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram897_run (by decide +kernel)

def box27686_21_gram895 : Tree 12 := .split 2 0xa341a471 3 7 (77331724767431) box27686_21_gram896 box27686_21_gram897
private theorem box27686_21_gram895_checked : box27686_21_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram893_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram895_run box27686_21_gram895_left_eq box27686_21_gram895_right_eq box27686_21_gram896_checked box27686_21_gram897_checked

def box27686_21_gram893 : Tree 12 := .split 3 0x847143717031 1 10 (47813236682661) box27686_21_gram894 box27686_21_gram895
private theorem box27686_21_gram893_checked : box27686_21_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram887_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram893_run box27686_21_gram893_left_eq box27686_21_gram893_right_eq box27686_21_gram894_checked box27686_21_gram895_checked

def box27686_21_gram887 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram888 box27686_21_gram893
private theorem box27686_21_gram887_checked : box27686_21_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram886_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram887_run box27686_21_gram887_left_eq box27686_21_gram887_right_eq box27686_21_gram888_checked box27686_21_gram893_checked

private def box27686_21_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram886_right.bind (run row27686Orientation.signs 12 0x82a1a27121303210827321303210a2512130321021303271))).map Grid.toRows)
private def box27686_21_gram898_run0 : Option (Grid 12) := box27686_21_gram898_run0Rows.map Grid.ofRows
private theorem box27686_21_gram898_run0_eq : (box27686_21_gram886_right.bind (run row27686Orientation.signs 12 0x82a1a27121303210827321303210a2512130321021303271)) = box27686_21_gram898_run0 := by decide +kernel

private theorem box27686_21_gram898_run : box27686_21_gram886_right.bind (run row27686Orientation.signs 12 0x82a1a27121303210827321303210a2512130321021303271) = box27686_21_gram898_run0 :=
  box27686_21_gram898_run0_eq

private def box27686_21_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram898_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram898_left : Option (Grid 12) := box27686_21_gram898_leftRows.map Grid.ofRows
private theorem box27686_21_gram898_left_eq : splitChild? row27686Orientation.signs box27686_21_gram898_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram898_left := by decide +kernel

private def box27686_21_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram898_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram898_right : Option (Grid 12) := box27686_21_gram898_rightRows.map Grid.ofRows
private theorem box27686_21_gram898_right_eq : splitChild? row27686Orientation.signs box27686_21_gram898_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram898_right := by decide +kernel

private def box27686_21_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram898_left.bind (run row27686Orientation.signs 3 0x87a187318721))).map Grid.toRows)
private def box27686_21_gram899_run0 : Option (Grid 12) := box27686_21_gram899_run0Rows.map Grid.ofRows
private theorem box27686_21_gram899_run0_eq : (box27686_21_gram898_left.bind (run row27686Orientation.signs 3 0x87a187318721)) = box27686_21_gram899_run0 := by decide +kernel

private theorem box27686_21_gram899_run : box27686_21_gram898_left.bind (run row27686Orientation.signs 3 0x87a187318721) = box27686_21_gram899_run0 :=
  box27686_21_gram899_run0_eq

def box27686_21_gram899 : Tree 12 := .close 3 0x87a187318721
private theorem box27686_21_gram899_checked : box27686_21_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram898_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram899_run (by decide +kernel)

private def box27686_21_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram898_right.bind (run row27686Orientation.signs 4 0x71a887a187318721))).map Grid.toRows)
private def box27686_21_gram900_run0 : Option (Grid 12) := box27686_21_gram900_run0Rows.map Grid.ofRows
private theorem box27686_21_gram900_run0_eq : (box27686_21_gram898_right.bind (run row27686Orientation.signs 4 0x71a887a187318721)) = box27686_21_gram900_run0 := by decide +kernel

private theorem box27686_21_gram900_run : box27686_21_gram898_right.bind (run row27686Orientation.signs 4 0x71a887a187318721) = box27686_21_gram900_run0 :=
  box27686_21_gram900_run0_eq

def box27686_21_gram900 : Tree 12 := .close 4 0x71a887a187318721
private theorem box27686_21_gram900_checked : box27686_21_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram898_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram900_run (by decide +kernel)

def box27686_21_gram898 : Tree 12 := .split 12 0x82a1a27121303210827321303210a2512130321021303271 1 7 (-93538505663266) box27686_21_gram899 box27686_21_gram900
private theorem box27686_21_gram898_checked : box27686_21_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram886_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram898_run box27686_21_gram898_left_eq box27686_21_gram898_right_eq box27686_21_gram899_checked box27686_21_gram900_checked

def box27686_21_gram886 : Tree 12 := .split 0 0x0 3 7 (89197175071735) box27686_21_gram887 box27686_21_gram898
private theorem box27686_21_gram886_checked : box27686_21_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram885_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram886_run box27686_21_gram886_left_eq box27686_21_gram886_right_eq box27686_21_gram887_checked box27686_21_gram898_checked

private theorem box27686_21_gram901_run : box27686_21_gram885_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram885_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram885_right

private def box27686_21_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram885_right 0 0 3 7 (89197175071735) false).map Grid.toRows)
private def box27686_21_gram901_left : Option (Grid 12) := box27686_21_gram901_leftRows.map Grid.ofRows
private theorem box27686_21_gram901_left_eq : splitChild? row27686Orientation.signs box27686_21_gram885_right 0 0 3 7 (89197175071735) false = box27686_21_gram901_left := by decide +kernel

private def box27686_21_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram885_right 0 0 3 7 (89197175071735) true).map Grid.toRows)
private def box27686_21_gram901_right : Option (Grid 12) := box27686_21_gram901_rightRows.map Grid.ofRows
private theorem box27686_21_gram901_right_eq : splitChild? row27686Orientation.signs box27686_21_gram885_right 0 0 3 7 (89197175071735) true = box27686_21_gram901_right := by decide +kernel

private theorem box27686_21_gram902_run : box27686_21_gram901_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram901_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram901_left

private def box27686_21_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram901_left 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram902_left : Option (Grid 12) := box27686_21_gram902_leftRows.map Grid.ofRows
private theorem box27686_21_gram902_left_eq : splitChild? row27686Orientation.signs box27686_21_gram901_left 0 0 1 10 (93538505663265) false = box27686_21_gram902_left := by decide +kernel

private def box27686_21_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram901_left 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram902_right : Option (Grid 12) := box27686_21_gram902_rightRows.map Grid.ofRows
private theorem box27686_21_gram902_right_eq : splitChild? row27686Orientation.signs box27686_21_gram901_left 0 0 1 10 (93538505663265) true = box27686_21_gram902_right := by decide +kernel

private def box27686_21_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram902_left.bind (run row27686Orientation.signs 2 0x32102173))).map Grid.toRows)
private def box27686_21_gram903_run0 : Option (Grid 12) := box27686_21_gram903_run0Rows.map Grid.ofRows
private theorem box27686_21_gram903_run0_eq : (box27686_21_gram902_left.bind (run row27686Orientation.signs 2 0x32102173)) = box27686_21_gram903_run0 := by decide +kernel

private theorem box27686_21_gram903_run : box27686_21_gram902_left.bind (run row27686Orientation.signs 2 0x32102173) = box27686_21_gram903_run0 :=
  box27686_21_gram903_run0_eq

private def box27686_21_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram903_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram903_left : Option (Grid 12) := box27686_21_gram903_leftRows.map Grid.ofRows
private theorem box27686_21_gram903_left_eq : splitChild? row27686Orientation.signs box27686_21_gram903_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram903_left := by decide +kernel

private def box27686_21_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram903_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram903_right : Option (Grid 12) := box27686_21_gram903_rightRows.map Grid.ofRows
private theorem box27686_21_gram903_right_eq : splitChild? row27686Orientation.signs box27686_21_gram903_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram903_right := by decide +kernel

private def box27686_21_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram903_left.bind (run row27686Orientation.signs 22 0xa27121303210a3414031213032104351a05121303210a2732173507375a154a1a471a3714371327187317031))).map Grid.toRows)
private def box27686_21_gram904_run0 : Option (Grid 12) := box27686_21_gram904_run0Rows.map Grid.ofRows
private theorem box27686_21_gram904_run0_eq : (box27686_21_gram903_left.bind (run row27686Orientation.signs 22 0xa27121303210a3414031213032104351a05121303210a2732173507375a154a1a471a3714371327187317031)) = box27686_21_gram904_run0 := by decide +kernel

private theorem box27686_21_gram904_run : box27686_21_gram903_left.bind (run row27686Orientation.signs 22 0xa27121303210a3414031213032104351a05121303210a2732173507375a154a1a471a3714371327187317031) = box27686_21_gram904_run0 :=
  box27686_21_gram904_run0_eq

private def box27686_21_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram904_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram904_left : Option (Grid 12) := box27686_21_gram904_leftRows.map Grid.ofRows
private theorem box27686_21_gram904_left_eq : splitChild? row27686Orientation.signs box27686_21_gram904_run0 0 0 3 7 (77331724767431) false = box27686_21_gram904_left := by decide +kernel

private def box27686_21_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram904_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram904_right : Option (Grid 12) := box27686_21_gram904_rightRows.map Grid.ofRows
private theorem box27686_21_gram904_right_eq : splitChild? row27686Orientation.signs box27686_21_gram904_run0 0 0 3 7 (77331724767431) true = box27686_21_gram904_right := by decide +kernel

private def box27686_21_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram904_left.bind (run row27686Orientation.signs 8 0x8493a341403198309173807343717031))).map Grid.toRows)
private def box27686_21_gram905_run0 : Option (Grid 12) := box27686_21_gram905_run0Rows.map Grid.ofRows
private theorem box27686_21_gram905_run0_eq : (box27686_21_gram904_left.bind (run row27686Orientation.signs 8 0x8493a341403198309173807343717031)) = box27686_21_gram905_run0 := by decide +kernel

private theorem box27686_21_gram905_run : box27686_21_gram904_left.bind (run row27686Orientation.signs 8 0x8493a341403198309173807343717031) = box27686_21_gram905_run0 :=
  box27686_21_gram905_run0_eq

private def box27686_21_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram905_run0 0 0 1 10 (82107188418114) false).map Grid.toRows)
private def box27686_21_gram905_left : Option (Grid 12) := box27686_21_gram905_leftRows.map Grid.ofRows
private theorem box27686_21_gram905_left_eq : splitChild? row27686Orientation.signs box27686_21_gram905_run0 0 0 1 10 (82107188418114) false = box27686_21_gram905_left := by decide +kernel

private def box27686_21_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram905_run0 0 0 1 10 (82107188418114) true).map Grid.toRows)
private def box27686_21_gram905_right : Option (Grid 12) := box27686_21_gram905_rightRows.map Grid.ofRows
private theorem box27686_21_gram905_right_eq : splitChild? row27686Orientation.signs box27686_21_gram905_run0 0 0 1 10 (82107188418114) true = box27686_21_gram905_right := by decide +kernel

private def box27686_21_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram905_left.bind (run row27686Orientation.signs 13 0x907497839083807387a1984184a084a787a3a073a471a051a321))).map Grid.toRows)
private def box27686_21_gram906_run0 : Option (Grid 12) := box27686_21_gram906_run0Rows.map Grid.ofRows
private theorem box27686_21_gram906_run0_eq : (box27686_21_gram905_left.bind (run row27686Orientation.signs 13 0x907497839083807387a1984184a084a787a3a073a471a051a321)) = box27686_21_gram906_run0 := by decide +kernel

private theorem box27686_21_gram906_run : box27686_21_gram905_left.bind (run row27686Orientation.signs 13 0x907497839083807387a1984184a084a787a3a073a471a051a321) = box27686_21_gram906_run0 :=
  box27686_21_gram906_run0_eq

def box27686_21_gram906 : Tree 12 := .close 13 0x907497839083807387a1984184a084a787a3a073a471a051a321
private theorem box27686_21_gram906_checked : box27686_21_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram905_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram906_run (by decide +kernel)

private def box27686_21_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram905_right.bind (run row27686Orientation.signs 12 0x9074978387a1984184a084a787a3a073a471a051a341a321))).map Grid.toRows)
private def box27686_21_gram907_run0 : Option (Grid 12) := box27686_21_gram907_run0Rows.map Grid.ofRows
private theorem box27686_21_gram907_run0_eq : (box27686_21_gram905_right.bind (run row27686Orientation.signs 12 0x9074978387a1984184a084a787a3a073a471a051a341a321)) = box27686_21_gram907_run0 := by decide +kernel

private theorem box27686_21_gram907_run : box27686_21_gram905_right.bind (run row27686Orientation.signs 12 0x9074978387a1984184a084a787a3a073a471a051a341a321) = box27686_21_gram907_run0 :=
  box27686_21_gram907_run0_eq

def box27686_21_gram907 : Tree 12 := .close 12 0x9074978387a1984184a084a787a3a073a471a051a341a321
private theorem box27686_21_gram907_checked : box27686_21_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram905_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram907_run (by decide +kernel)

def box27686_21_gram905 : Tree 12 := .split 8 0x8493a341403198309173807343717031 1 10 (82107188418114) box27686_21_gram906 box27686_21_gram907
private theorem box27686_21_gram905_checked : box27686_21_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram904_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram905_run box27686_21_gram905_left_eq box27686_21_gram905_right_eq box27686_21_gram906_checked box27686_21_gram907_checked

private def box27686_21_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram904_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031))).map Grid.toRows)
private def box27686_21_gram908_run0 : Option (Grid 12) := box27686_21_gram908_run0Rows.map Grid.ofRows
private theorem box27686_21_gram908_run0_eq : (box27686_21_gram904_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031)) = box27686_21_gram908_run0 := by decide +kernel

private theorem box27686_21_gram908_run : box27686_21_gram904_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031) = box27686_21_gram908_run0 :=
  box27686_21_gram908_run0_eq

def box27686_21_gram908 : Tree 12 := .close 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031
private theorem box27686_21_gram908_checked : box27686_21_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram904_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram908_run (by decide +kernel)

def box27686_21_gram904 : Tree 12 := .split 22 0xa27121303210a3414031213032104351a05121303210a2732173507375a154a1a471a3714371327187317031 3 7 (77331724767431) box27686_21_gram905 box27686_21_gram908
private theorem box27686_21_gram904_checked : box27686_21_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram903_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram904_run box27686_21_gram904_left_eq box27686_21_gram904_right_eq box27686_21_gram905_checked box27686_21_gram908_checked

private def box27686_21_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram903_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_21_gram909_run0 : Option (Grid 12) := box27686_21_gram909_run0Rows.map Grid.ofRows
private theorem box27686_21_gram909_run0_eq : (box27686_21_gram903_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_21_gram909_run0 := by decide +kernel

private theorem box27686_21_gram909_run : box27686_21_gram903_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_21_gram909_run0 :=
  box27686_21_gram909_run0_eq

private def box27686_21_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram909_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram909_left : Option (Grid 12) := box27686_21_gram909_leftRows.map Grid.ofRows
private theorem box27686_21_gram909_left_eq : splitChild? row27686Orientation.signs box27686_21_gram909_run0 0 0 3 7 (77331724767431) false = box27686_21_gram909_left := by decide +kernel

private def box27686_21_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram909_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram909_right : Option (Grid 12) := box27686_21_gram909_rightRows.map Grid.ofRows
private theorem box27686_21_gram909_right_eq : splitChild? row27686Orientation.signs box27686_21_gram909_run0 0 0 3 7 (77331724767431) true = box27686_21_gram909_right := by decide +kernel

private def box27686_21_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram909_left.bind (run row27686Orientation.signs 13 0x817484718490983084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_21_gram910_run0 : Option (Grid 12) := box27686_21_gram910_run0Rows.map Grid.ofRows
private theorem box27686_21_gram910_run0_eq : (box27686_21_gram909_left.bind (run row27686Orientation.signs 13 0x817484718490983084a7807387a1403187a38493a37143717031)) = box27686_21_gram910_run0 := by decide +kernel

private theorem box27686_21_gram910_run : box27686_21_gram909_left.bind (run row27686Orientation.signs 13 0x817484718490983084a7807387a1403187a38493a37143717031) = box27686_21_gram910_run0 :=
  box27686_21_gram910_run0_eq

def box27686_21_gram910 : Tree 12 := .close 13 0x817484718490983084a7807387a1403187a38493a37143717031
private theorem box27686_21_gram910_checked : box27686_21_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram909_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram910_run (by decide +kernel)

private theorem box27686_21_gram911_run : box27686_21_gram909_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram909_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram909_right

private def box27686_21_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram909_right 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram911_left : Option (Grid 12) := box27686_21_gram911_leftRows.map Grid.ofRows
private theorem box27686_21_gram911_left_eq : splitChild? row27686Orientation.signs box27686_21_gram909_right 0 0 1 7 (-82107188418115) false = box27686_21_gram911_left := by decide +kernel

private def box27686_21_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram909_right 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram911_right : Option (Grid 12) := box27686_21_gram911_rightRows.map Grid.ofRows
private theorem box27686_21_gram911_right_eq : splitChild? row27686Orientation.signs box27686_21_gram909_right 0 0 1 7 (-82107188418115) true = box27686_21_gram911_right := by decide +kernel

private def box27686_21_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram911_left.bind (run row27686Orientation.signs 16 0x907497839083807387a14031984084a787a384938073a471a371437187317031))).map Grid.toRows)
private def box27686_21_gram912_run0 : Option (Grid 12) := box27686_21_gram912_run0Rows.map Grid.ofRows
private theorem box27686_21_gram912_run0_eq : (box27686_21_gram911_left.bind (run row27686Orientation.signs 16 0x907497839083807387a14031984084a787a384938073a471a371437187317031)) = box27686_21_gram912_run0 := by decide +kernel

private theorem box27686_21_gram912_run : box27686_21_gram911_left.bind (run row27686Orientation.signs 16 0x907497839083807387a14031984084a787a384938073a471a371437187317031) = box27686_21_gram912_run0 :=
  box27686_21_gram912_run0_eq

def box27686_21_gram912 : Tree 12 := .close 16 0x907497839083807387a14031984084a787a384938073a471a371437187317031
private theorem box27686_21_gram912_checked : box27686_21_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram911_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram912_run (by decide +kernel)

private def box27686_21_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram911_right.bind (run row27686Orientation.signs 13 0x81748493817387a19871974184a787a39143a471a37143718731))).map Grid.toRows)
private def box27686_21_gram913_run0 : Option (Grid 12) := box27686_21_gram913_run0Rows.map Grid.ofRows
private theorem box27686_21_gram913_run0_eq : (box27686_21_gram911_right.bind (run row27686Orientation.signs 13 0x81748493817387a19871974184a787a39143a471a37143718731)) = box27686_21_gram913_run0 := by decide +kernel

private theorem box27686_21_gram913_run : box27686_21_gram911_right.bind (run row27686Orientation.signs 13 0x81748493817387a19871974184a787a39143a471a37143718731) = box27686_21_gram913_run0 :=
  box27686_21_gram913_run0_eq

def box27686_21_gram913 : Tree 12 := .close 13 0x81748493817387a19871974184a787a39143a471a37143718731
private theorem box27686_21_gram913_checked : box27686_21_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram911_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram913_run (by decide +kernel)

def box27686_21_gram911 : Tree 12 := .split 0 0x0 1 7 (-82107188418115) box27686_21_gram912 box27686_21_gram913
private theorem box27686_21_gram911_checked : box27686_21_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram909_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram911_run box27686_21_gram911_left_eq box27686_21_gram911_right_eq box27686_21_gram912_checked box27686_21_gram913_checked

def box27686_21_gram909 : Tree 12 := .split 3 0x435154a1a471 3 7 (77331724767431) box27686_21_gram910 box27686_21_gram911
private theorem box27686_21_gram909_checked : box27686_21_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram903_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram909_run box27686_21_gram909_left_eq box27686_21_gram909_right_eq box27686_21_gram910_checked box27686_21_gram911_checked

def box27686_21_gram903 : Tree 12 := .split 2 0x32102173 1 7 (-93538505663266) box27686_21_gram904 box27686_21_gram909
private theorem box27686_21_gram903_checked : box27686_21_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram902_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram903_run box27686_21_gram903_left_eq box27686_21_gram903_right_eq box27686_21_gram904_checked box27686_21_gram909_checked

private theorem box27686_21_gram914_run : box27686_21_gram902_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram902_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram902_right

private def box27686_21_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram902_right 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram914_left : Option (Grid 12) := box27686_21_gram914_leftRows.map Grid.ofRows
private theorem box27686_21_gram914_left_eq : splitChild? row27686Orientation.signs box27686_21_gram902_right 0 0 1 7 (-93538505663266) false = box27686_21_gram914_left := by decide +kernel

private def box27686_21_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram902_right 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram914_right : Option (Grid 12) := box27686_21_gram914_rightRows.map Grid.ofRows
private theorem box27686_21_gram914_right_eq : splitChild? row27686Orientation.signs box27686_21_gram902_right 0 0 1 7 (-93538505663266) true = box27686_21_gram914_right := by decide +kernel

private def box27686_21_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram914_left.bind (run row27686Orientation.signs 11 0xa34140314351a051a941507375a154a1a47143717031))).map Grid.toRows)
private def box27686_21_gram915_run0 : Option (Grid 12) := box27686_21_gram915_run0Rows.map Grid.ofRows
private theorem box27686_21_gram915_run0_eq : (box27686_21_gram914_left.bind (run row27686Orientation.signs 11 0xa34140314351a051a941507375a154a1a47143717031)) = box27686_21_gram915_run0 := by decide +kernel

private theorem box27686_21_gram915_run : box27686_21_gram914_left.bind (run row27686Orientation.signs 11 0xa34140314351a051a941507375a154a1a47143717031) = box27686_21_gram915_run0 :=
  box27686_21_gram915_run0_eq

private def box27686_21_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram915_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram915_left : Option (Grid 12) := box27686_21_gram915_leftRows.map Grid.ofRows
private theorem box27686_21_gram915_left_eq : splitChild? row27686Orientation.signs box27686_21_gram915_run0 0 0 3 7 (77331724767431) false = box27686_21_gram915_left := by decide +kernel

private def box27686_21_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram915_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram915_right : Option (Grid 12) := box27686_21_gram915_rightRows.map Grid.ofRows
private theorem box27686_21_gram915_right_eq : splitChild? row27686Orientation.signs box27686_21_gram915_run0 0 0 3 7 (77331724767431) true = box27686_21_gram915_right := by decide +kernel

private def box27686_21_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram915_left.bind (run row27686Orientation.signs 23 0x9174978387a1874198a087a084a08490807387a08493a983807387a0983084a7807387a0a9409173a07380737031))).map Grid.toRows)
private def box27686_21_gram916_run0 : Option (Grid 12) := box27686_21_gram916_run0Rows.map Grid.ofRows
private theorem box27686_21_gram916_run0_eq : (box27686_21_gram915_left.bind (run row27686Orientation.signs 23 0x9174978387a1874198a087a084a08490807387a08493a983807387a0983084a7807387a0a9409173a07380737031)) = box27686_21_gram916_run0 := by decide +kernel

private theorem box27686_21_gram916_run : box27686_21_gram915_left.bind (run row27686Orientation.signs 23 0x9174978387a1874198a087a084a08490807387a08493a983807387a0983084a7807387a0a9409173a07380737031) = box27686_21_gram916_run0 :=
  box27686_21_gram916_run0_eq

def box27686_21_gram916 : Tree 12 := .close 23 0x9174978387a1874198a087a084a08490807387a08493a983807387a0983084a7807387a0a9409173a07380737031
private theorem box27686_21_gram916_checked : box27686_21_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram915_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram916_run (by decide +kernel)

private def box27686_21_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram915_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031))).map Grid.toRows)
private def box27686_21_gram917_run0 : Option (Grid 12) := box27686_21_gram917_run0Rows.map Grid.ofRows
private theorem box27686_21_gram917_run0_eq : (box27686_21_gram915_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031)) = box27686_21_gram917_run0 := by decide +kernel

private theorem box27686_21_gram917_run : box27686_21_gram915_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031) = box27686_21_gram917_run0 :=
  box27686_21_gram917_run0_eq

def box27686_21_gram917 : Tree 12 := .close 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031
private theorem box27686_21_gram917_checked : box27686_21_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram915_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram917_run (by decide +kernel)

def box27686_21_gram915 : Tree 12 := .split 11 0xa34140314351a051a941507375a154a1a47143717031 3 7 (77331724767431) box27686_21_gram916 box27686_21_gram917
private theorem box27686_21_gram915_checked : box27686_21_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram914_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram915_run box27686_21_gram915_left_eq box27686_21_gram915_right_eq box27686_21_gram916_checked box27686_21_gram917_checked

private def box27686_21_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram914_right.bind (run row27686Orientation.signs 8 0x4351a051a941507375a154a1a4717031))).map Grid.toRows)
private def box27686_21_gram918_run0 : Option (Grid 12) := box27686_21_gram918_run0Rows.map Grid.ofRows
private theorem box27686_21_gram918_run0_eq : (box27686_21_gram914_right.bind (run row27686Orientation.signs 8 0x4351a051a941507375a154a1a4717031)) = box27686_21_gram918_run0 := by decide +kernel

private theorem box27686_21_gram918_run : box27686_21_gram914_right.bind (run row27686Orientation.signs 8 0x4351a051a941507375a154a1a4717031) = box27686_21_gram918_run0 :=
  box27686_21_gram918_run0_eq

private def box27686_21_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram918_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram918_left : Option (Grid 12) := box27686_21_gram918_leftRows.map Grid.ofRows
private theorem box27686_21_gram918_left_eq : splitChild? row27686Orientation.signs box27686_21_gram918_run0 0 0 3 7 (77331724767431) false = box27686_21_gram918_left := by decide +kernel

private def box27686_21_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram918_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram918_right : Option (Grid 12) := box27686_21_gram918_rightRows.map Grid.ofRows
private theorem box27686_21_gram918_right_eq : splitChild? row27686Orientation.signs box27686_21_gram918_run0 0 0 3 7 (77331724767431) true = box27686_21_gram918_right := by decide +kernel

private def box27686_21_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram918_left.bind (run row27686Orientation.signs 4 0x9741403191734371))).map Grid.toRows)
private def box27686_21_gram919_run0 : Option (Grid 12) := box27686_21_gram919_run0Rows.map Grid.ofRows
private theorem box27686_21_gram919_run0_eq : (box27686_21_gram918_left.bind (run row27686Orientation.signs 4 0x9741403191734371)) = box27686_21_gram919_run0 := by decide +kernel

private theorem box27686_21_gram919_run : box27686_21_gram918_left.bind (run row27686Orientation.signs 4 0x9741403191734371) = box27686_21_gram919_run0 :=
  box27686_21_gram919_run0_eq

private def box27686_21_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram919_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram919_left : Option (Grid 12) := box27686_21_gram919_leftRows.map Grid.ofRows
private theorem box27686_21_gram919_left_eq : splitChild? row27686Orientation.signs box27686_21_gram919_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram919_left := by decide +kernel

private def box27686_21_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram919_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram919_right : Option (Grid 12) := box27686_21_gram919_rightRows.map Grid.ofRows
private theorem box27686_21_gram919_right_eq : splitChild? row27686Orientation.signs box27686_21_gram919_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram919_right := by decide +kernel

private def box27686_21_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram919_left.bind (run row27686Orientation.signs 26 0xa91090a8a08491748493a9839783807387a198718471a34184a0a940974084a787a380a39173a0739143a471a371437187317031))).map Grid.toRows)
private def box27686_21_gram920_run0 : Option (Grid 12) := box27686_21_gram920_run0Rows.map Grid.ofRows
private theorem box27686_21_gram920_run0_eq : (box27686_21_gram919_left.bind (run row27686Orientation.signs 26 0xa91090a8a08491748493a9839783807387a198718471a34184a0a940974084a787a380a39173a0739143a471a371437187317031)) = box27686_21_gram920_run0 := by decide +kernel

private theorem box27686_21_gram920_run : box27686_21_gram919_left.bind (run row27686Orientation.signs 26 0xa91090a8a08491748493a9839783807387a198718471a34184a0a940974084a787a380a39173a0739143a471a371437187317031) = box27686_21_gram920_run0 :=
  box27686_21_gram920_run0_eq

def box27686_21_gram920 : Tree 12 := .close 26 0xa91090a8a08491748493a9839783807387a198718471a34184a0a940974084a787a380a39173a0739143a471a371437187317031
private theorem box27686_21_gram920_checked : box27686_21_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram919_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram920_run (by decide +kernel)

private def box27686_21_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram919_right.bind (run row27686Orientation.signs 24 0x91749783917387a18193978391739843874184a09810917484939783807387a19871974087a3a0739143a37143717031))).map Grid.toRows)
private def box27686_21_gram921_run0 : Option (Grid 12) := box27686_21_gram921_run0Rows.map Grid.ofRows
private theorem box27686_21_gram921_run0_eq : (box27686_21_gram919_right.bind (run row27686Orientation.signs 24 0x91749783917387a18193978391739843874184a09810917484939783807387a19871974087a3a0739143a37143717031)) = box27686_21_gram921_run0 := by decide +kernel

private theorem box27686_21_gram921_run : box27686_21_gram919_right.bind (run row27686Orientation.signs 24 0x91749783917387a18193978391739843874184a09810917484939783807387a19871974087a3a0739143a37143717031) = box27686_21_gram921_run0 :=
  box27686_21_gram921_run0_eq

def box27686_21_gram921 : Tree 12 := .close 24 0x91749783917387a18193978391739843874184a09810917484939783807387a19871974087a3a0739143a37143717031
private theorem box27686_21_gram921_checked : box27686_21_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram919_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram921_run (by decide +kernel)

def box27686_21_gram919 : Tree 12 := .split 4 0x9741403191734371 1 7 (-82107188418115) box27686_21_gram920 box27686_21_gram921
private theorem box27686_21_gram919_checked : box27686_21_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram918_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram919_run box27686_21_gram919_left_eq box27686_21_gram919_right_eq box27686_21_gram920_checked box27686_21_gram921_checked

private def box27686_21_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram918_right.bind (run row27686Orientation.signs 3 0x983080737031))).map Grid.toRows)
private def box27686_21_gram922_run0 : Option (Grid 12) := box27686_21_gram922_run0Rows.map Grid.ofRows
private theorem box27686_21_gram922_run0_eq : (box27686_21_gram918_right.bind (run row27686Orientation.signs 3 0x983080737031)) = box27686_21_gram922_run0 := by decide +kernel

private theorem box27686_21_gram922_run : box27686_21_gram918_right.bind (run row27686Orientation.signs 3 0x983080737031) = box27686_21_gram922_run0 :=
  box27686_21_gram922_run0_eq

private def box27686_21_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram922_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram922_left : Option (Grid 12) := box27686_21_gram922_leftRows.map Grid.ofRows
private theorem box27686_21_gram922_left_eq : splitChild? row27686Orientation.signs box27686_21_gram922_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram922_left := by decide +kernel

private def box27686_21_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram922_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram922_right : Option (Grid 12) := box27686_21_gram922_rightRows.map Grid.ofRows
private theorem box27686_21_gram922_right_eq : splitChild? row27686Orientation.signs box27686_21_gram922_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram922_right := by decide +kernel

private def box27686_21_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram922_left.bind (run row27686Orientation.signs 28 0x917497839183817387a198a087a0a9408193a9838073403198a0a940984084a787a38493a9839173a07380739143a471a371437187317031))).map Grid.toRows)
private def box27686_21_gram923_run0 : Option (Grid 12) := box27686_21_gram923_run0Rows.map Grid.ofRows
private theorem box27686_21_gram923_run0_eq : (box27686_21_gram922_left.bind (run row27686Orientation.signs 28 0x917497839183817387a198a087a0a9408193a9838073403198a0a940984084a787a38493a9839173a07380739143a471a371437187317031)) = box27686_21_gram923_run0 := by decide +kernel

private theorem box27686_21_gram923_run : box27686_21_gram922_left.bind (run row27686Orientation.signs 28 0x917497839183817387a198a087a0a9408193a9838073403198a0a940984084a787a38493a9839173a07380739143a471a371437187317031) = box27686_21_gram923_run0 :=
  box27686_21_gram923_run0_eq

def box27686_21_gram923 : Tree 12 := .close 28 0x917497839183817387a198a087a0a9408193a9838073403198a0a940984084a787a38493a9839173a07380739143a471a371437187317031
private theorem box27686_21_gram923_checked : box27686_21_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram922_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram923_run (by decide +kernel)

private def box27686_21_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram922_right.bind (run row27686Orientation.signs 32 0x91749783917397a187a1874191a081a08490a980984080a4a084917481939783874198a084a08490807387a1987197414031a94087a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram924_run0 : Option (Grid 12) := box27686_21_gram924_run0Rows.map Grid.ofRows
private theorem box27686_21_gram924_run0_eq : (box27686_21_gram922_right.bind (run row27686Orientation.signs 32 0x91749783917397a187a1874191a081a08490a980984080a4a084917481939783874198a084a08490807387a1987197414031a94087a38493a0739143a471a37143717031)) = box27686_21_gram924_run0 := by decide +kernel

private def box27686_21_gram924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram924_run0.bind (run row27686Orientation.signs 2 0x91749783))).map Grid.toRows)
private def box27686_21_gram924_run32 : Option (Grid 12) := box27686_21_gram924_run32Rows.map Grid.ofRows
private theorem box27686_21_gram924_run32_eq : (box27686_21_gram924_run0.bind (run row27686Orientation.signs 2 0x91749783)) = box27686_21_gram924_run32 := by decide +kernel

private theorem box27686_21_gram924_run : box27686_21_gram922_right.bind (run row27686Orientation.signs 34 0x91749783917397a187a1874191a081a08490a980984080a4a084917481939783874198a084a08490807387a1987197414031a94087a38493a0739143a471a37143717031) = box27686_21_gram924_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x91749783917397a187a1874191a081a08490a980984080a4a084917481939783874198a084a08490807387a1987197414031a94087a38493a0739143a471a37143717031 box27686_21_gram924_run0_eq (box27686_21_gram924_run32_eq)

def box27686_21_gram924 : Tree 12 := .close 34 0x91749783917397a187a1874191a081a08490a980984080a4a084917481939783874198a084a08490807387a1987197414031a94087a38493a0739143a471a37143717031
private theorem box27686_21_gram924_checked : box27686_21_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram922_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram924_run (by decide +kernel)

def box27686_21_gram922 : Tree 12 := .split 3 0x983080737031 1 7 (-82107188418115) box27686_21_gram923 box27686_21_gram924
private theorem box27686_21_gram922_checked : box27686_21_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram918_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram922_run box27686_21_gram922_left_eq box27686_21_gram922_right_eq box27686_21_gram923_checked box27686_21_gram924_checked

def box27686_21_gram918 : Tree 12 := .split 8 0x4351a051a941507375a154a1a4717031 3 7 (77331724767431) box27686_21_gram919 box27686_21_gram922
private theorem box27686_21_gram918_checked : box27686_21_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram914_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram918_run box27686_21_gram918_left_eq box27686_21_gram918_right_eq box27686_21_gram919_checked box27686_21_gram922_checked

def box27686_21_gram914 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram915 box27686_21_gram918
private theorem box27686_21_gram914_checked : box27686_21_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram902_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram914_run box27686_21_gram914_left_eq box27686_21_gram914_right_eq box27686_21_gram915_checked box27686_21_gram918_checked

def box27686_21_gram902 : Tree 12 := .split 0 0x0 1 10 (93538505663265) box27686_21_gram903 box27686_21_gram914
private theorem box27686_21_gram902_checked : box27686_21_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram901_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram902_run box27686_21_gram902_left_eq box27686_21_gram902_right_eq box27686_21_gram903_checked box27686_21_gram914_checked

private def box27686_21_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram901_right.bind (run row27686Orientation.signs 10 0x8273321021303210a27321303210823021303271))).map Grid.toRows)
private def box27686_21_gram925_run0 : Option (Grid 12) := box27686_21_gram925_run0Rows.map Grid.ofRows
private theorem box27686_21_gram925_run0_eq : (box27686_21_gram901_right.bind (run row27686Orientation.signs 10 0x8273321021303210a27321303210823021303271)) = box27686_21_gram925_run0 := by decide +kernel

private theorem box27686_21_gram925_run : box27686_21_gram901_right.bind (run row27686Orientation.signs 10 0x8273321021303210a27321303210823021303271) = box27686_21_gram925_run0 :=
  box27686_21_gram925_run0_eq

private def box27686_21_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram925_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram925_left : Option (Grid 12) := box27686_21_gram925_leftRows.map Grid.ofRows
private theorem box27686_21_gram925_left_eq : splitChild? row27686Orientation.signs box27686_21_gram925_run0 0 0 1 10 (93538505663265) false = box27686_21_gram925_left := by decide +kernel

private def box27686_21_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram925_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram925_right : Option (Grid 12) := box27686_21_gram925_rightRows.map Grid.ofRows
private theorem box27686_21_gram925_right_eq : splitChild? row27686Orientation.signs box27686_21_gram925_run0 0 0 1 10 (93538505663265) true = box27686_21_gram925_right := by decide +kernel

private theorem box27686_21_gram926_run : box27686_21_gram925_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram925_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram925_left

private def box27686_21_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram925_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram926_left : Option (Grid 12) := box27686_21_gram926_leftRows.map Grid.ofRows
private theorem box27686_21_gram926_left_eq : splitChild? row27686Orientation.signs box27686_21_gram925_left 0 0 1 7 (-93538505663266) false = box27686_21_gram926_left := by decide +kernel

private def box27686_21_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram925_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram926_right : Option (Grid 12) := box27686_21_gram926_rightRows.map Grid.ofRows
private theorem box27686_21_gram926_right_eq : splitChild? row27686Orientation.signs box27686_21_gram925_left 0 0 1 7 (-93538505663266) true = box27686_21_gram926_right := by decide +kernel

private def box27686_21_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram926_left.bind (run row27686Orientation.signs 8 0xa38787a5a375857387a175a187317531))).map Grid.toRows)
private def box27686_21_gram927_run0 : Option (Grid 12) := box27686_21_gram927_run0Rows.map Grid.ofRows
private theorem box27686_21_gram927_run0_eq : (box27686_21_gram926_left.bind (run row27686Orientation.signs 8 0xa38787a5a375857387a175a187317531)) = box27686_21_gram927_run0 := by decide +kernel

private theorem box27686_21_gram927_run : box27686_21_gram926_left.bind (run row27686Orientation.signs 8 0xa38787a5a375857387a175a187317531) = box27686_21_gram927_run0 :=
  box27686_21_gram927_run0_eq

def box27686_21_gram927 : Tree 12 := .close 8 0xa38787a5a375857387a175a187317531
private theorem box27686_21_gram927_checked : box27686_21_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram926_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram927_run (by decide +kernel)

private def box27686_21_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram926_right.bind (run row27686Orientation.signs 25 0x87a1874184a08490984084a7a08770838173a073807387a1a081a0518073507387a275a182a1a4718471a371a27187317031))).map Grid.toRows)
private def box27686_21_gram928_run0 : Option (Grid 12) := box27686_21_gram928_run0Rows.map Grid.ofRows
private theorem box27686_21_gram928_run0_eq : (box27686_21_gram926_right.bind (run row27686Orientation.signs 25 0x87a1874184a08490984084a7a08770838173a073807387a1a081a0518073507387a275a182a1a4718471a371a27187317031)) = box27686_21_gram928_run0 := by decide +kernel

private theorem box27686_21_gram928_run : box27686_21_gram926_right.bind (run row27686Orientation.signs 25 0x87a1874184a08490984084a7a08770838173a073807387a1a081a0518073507387a275a182a1a4718471a371a27187317031) = box27686_21_gram928_run0 :=
  box27686_21_gram928_run0_eq

def box27686_21_gram928 : Tree 12 := .close 25 0x87a1874184a08490984084a7a08770838173a073807387a1a081a0518073507387a275a182a1a4718471a371a27187317031
private theorem box27686_21_gram928_checked : box27686_21_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram926_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram928_run (by decide +kernel)

def box27686_21_gram926 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram927 box27686_21_gram928
private theorem box27686_21_gram926_checked : box27686_21_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram925_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram926_run box27686_21_gram926_left_eq box27686_21_gram926_right_eq box27686_21_gram927_checked box27686_21_gram928_checked

private theorem box27686_21_gram929_run : box27686_21_gram925_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram925_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram925_right

private def box27686_21_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram925_right 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram929_left : Option (Grid 12) := box27686_21_gram929_leftRows.map Grid.ofRows
private theorem box27686_21_gram929_left_eq : splitChild? row27686Orientation.signs box27686_21_gram925_right 0 0 1 7 (-93538505663266) false = box27686_21_gram929_left := by decide +kernel

private def box27686_21_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram925_right 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram929_right : Option (Grid 12) := box27686_21_gram929_rightRows.map Grid.ofRows
private theorem box27686_21_gram929_right_eq : splitChild? row27686Orientation.signs box27686_21_gram925_right 0 0 1 7 (-93538505663266) true = box27686_21_gram929_right := by decide +kernel

private def box27686_21_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram929_left.bind (run row27686Orientation.signs 5 0xa175713275a132717531))).map Grid.toRows)
private def box27686_21_gram930_run0 : Option (Grid 12) := box27686_21_gram930_run0Rows.map Grid.ofRows
private theorem box27686_21_gram930_run0_eq : (box27686_21_gram929_left.bind (run row27686Orientation.signs 5 0xa175713275a132717531)) = box27686_21_gram930_run0 := by decide +kernel

private theorem box27686_21_gram930_run : box27686_21_gram929_left.bind (run row27686Orientation.signs 5 0xa175713275a132717531) = box27686_21_gram930_run0 :=
  box27686_21_gram930_run0_eq

def box27686_21_gram930 : Tree 12 := .close 5 0xa175713275a132717531
private theorem box27686_21_gram930_checked : box27686_21_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram929_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram930_run (by decide +kernel)

private def box27686_21_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram929_right.bind (run row27686Orientation.signs 11 0x4351a051a32184a7507375a154a1a471a27187317031))).map Grid.toRows)
private def box27686_21_gram931_run0 : Option (Grid 12) := box27686_21_gram931_run0Rows.map Grid.ofRows
private theorem box27686_21_gram931_run0_eq : (box27686_21_gram929_right.bind (run row27686Orientation.signs 11 0x4351a051a32184a7507375a154a1a471a27187317031)) = box27686_21_gram931_run0 := by decide +kernel

private theorem box27686_21_gram931_run : box27686_21_gram929_right.bind (run row27686Orientation.signs 11 0x4351a051a32184a7507375a154a1a471a27187317031) = box27686_21_gram931_run0 :=
  box27686_21_gram931_run0_eq

private def box27686_21_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram931_run0 0 0 3 7 (101062625376039) false).map Grid.toRows)
private def box27686_21_gram931_left : Option (Grid 12) := box27686_21_gram931_leftRows.map Grid.ofRows
private theorem box27686_21_gram931_left_eq : splitChild? row27686Orientation.signs box27686_21_gram931_run0 0 0 3 7 (101062625376039) false = box27686_21_gram931_left := by decide +kernel

private def box27686_21_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram931_run0 0 0 3 7 (101062625376039) true).map Grid.toRows)
private def box27686_21_gram931_right : Option (Grid 12) := box27686_21_gram931_rightRows.map Grid.ofRows
private theorem box27686_21_gram931_right_eq : splitChild? row27686Orientation.signs box27686_21_gram931_run0 0 0 3 7 (101062625376039) true = box27686_21_gram931_right := by decide +kernel

private def box27686_21_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram931_left.bind (run row27686Orientation.signs 31 0xa871873171a887938193917397319174978387a187a0807387a09840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_21_gram932_run0 : Option (Grid 12) := box27686_21_gram932_run0Rows.map Grid.ofRows
private theorem box27686_21_gram932_run0_eq : (box27686_21_gram931_left.bind (run row27686Orientation.signs 31 0xa871873171a887938193917397319174978387a187a0807387a09840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_21_gram932_run0 := by decide +kernel

private theorem box27686_21_gram932_run : box27686_21_gram931_left.bind (run row27686Orientation.signs 31 0xa871873171a887938193917397319174978387a187a0807387a09840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_21_gram932_run0 :=
  box27686_21_gram932_run0_eq

def box27686_21_gram932 : Tree 12 := .close 31 0xa871873171a887938193917397319174978387a187a0807387a09840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031
private theorem box27686_21_gram932_checked : box27686_21_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram931_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram932_run (by decide +kernel)

private def box27686_21_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram931_right.bind (run row27686Orientation.signs 32 0x917397a1a9809840a08491749783807387a187a084a0a4908490a980a94098408493a07380734031a32187a084a09840213084939173a07380734371327170517031))).map Grid.toRows)
private def box27686_21_gram933_run0 : Option (Grid 12) := box27686_21_gram933_run0Rows.map Grid.ofRows
private theorem box27686_21_gram933_run0_eq : (box27686_21_gram931_right.bind (run row27686Orientation.signs 32 0x917397a1a9809840a08491749783807387a187a084a0a4908490a980a94098408493a07380734031a32187a084a09840213084939173a07380734371327170517031)) = box27686_21_gram933_run0 := by decide +kernel

private def box27686_21_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram933_run0.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_21_gram933_run32 : Option (Grid 12) := box27686_21_gram933_run32Rows.map Grid.ofRows
private theorem box27686_21_gram933_run32_eq : (box27686_21_gram933_run0.bind (run row27686Orientation.signs 1 0x9173)) = box27686_21_gram933_run32 := by decide +kernel

private theorem box27686_21_gram933_run : box27686_21_gram931_right.bind (run row27686Orientation.signs 33 0x917397a1a9809840a08491749783807387a187a084a0a4908490a980a94098408493a07380734031a32187a084a09840213084939173a07380734371327170517031) = box27686_21_gram933_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x917397a1a9809840a08491749783807387a187a084a0a4908490a980a94098408493a07380734031a32187a084a09840213084939173a07380734371327170517031 box27686_21_gram933_run0_eq (box27686_21_gram933_run32_eq)

def box27686_21_gram933 : Tree 12 := .close 33 0x917397a1a9809840a08491749783807387a187a084a0a4908490a980a94098408493a07380734031a32187a084a09840213084939173a07380734371327170517031
private theorem box27686_21_gram933_checked : box27686_21_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram931_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram933_run (by decide +kernel)

def box27686_21_gram931 : Tree 12 := .split 11 0x4351a051a32184a7507375a154a1a471a27187317031 3 7 (101062625376039) box27686_21_gram932 box27686_21_gram933
private theorem box27686_21_gram931_checked : box27686_21_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram929_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram931_run box27686_21_gram931_left_eq box27686_21_gram931_right_eq box27686_21_gram932_checked box27686_21_gram933_checked

def box27686_21_gram929 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram930 box27686_21_gram931
private theorem box27686_21_gram929_checked : box27686_21_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram925_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram929_run box27686_21_gram929_left_eq box27686_21_gram929_right_eq box27686_21_gram930_checked box27686_21_gram931_checked

def box27686_21_gram925 : Tree 12 := .split 10 0x8273321021303210a27321303210823021303271 1 10 (93538505663265) box27686_21_gram926 box27686_21_gram929
private theorem box27686_21_gram925_checked : box27686_21_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram901_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram925_run box27686_21_gram925_left_eq box27686_21_gram925_right_eq box27686_21_gram926_checked box27686_21_gram929_checked

def box27686_21_gram901 : Tree 12 := .split 0 0x0 3 7 (89197175071735) box27686_21_gram902 box27686_21_gram925
private theorem box27686_21_gram901_checked : box27686_21_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram885_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram901_run box27686_21_gram901_left_eq box27686_21_gram901_right_eq box27686_21_gram902_checked box27686_21_gram925_checked

def box27686_21_gram885 : Tree 12 := .split 0 0x0 1 10 (70675871172963) box27686_21_gram886 box27686_21_gram901
theorem box27686_21_gram885_checked : box27686_21_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram884_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram885_run box27686_21_gram885_left_eq box27686_21_gram885_right_eq box27686_21_gram886_checked box27686_21_gram901_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
