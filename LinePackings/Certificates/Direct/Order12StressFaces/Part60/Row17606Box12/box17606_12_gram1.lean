module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box12.Bounds

/-! # Gram checks for row 17606 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_12_gram1_run : box17606_12_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_12_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_12_gram0_left

private def box17606_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram0_left 0 0 1 5 (119621583717204) false).map Grid.toRows)
private def box17606_12_gram1_left : Option (Grid 12) := box17606_12_gram1_leftRows.map Grid.ofRows
private theorem box17606_12_gram1_left_eq : splitChild? row17606Orientation.signs box17606_12_gram0_left 0 0 1 5 (119621583717204) false = box17606_12_gram1_left := by decide +kernel

private def box17606_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram0_left 0 0 1 5 (119621583717204) true).map Grid.toRows)
private def box17606_12_gram1_right : Option (Grid 12) := box17606_12_gram1_rightRows.map Grid.ofRows
private theorem box17606_12_gram1_right_eq : splitChild? row17606Orientation.signs box17606_12_gram0_left 0 0 1 5 (119621583717204) true = box17606_12_gram1_right := by decide +kernel

private theorem box17606_12_gram2_run : box17606_12_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_12_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_12_gram1_left

private def box17606_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram1_left 0 0 0 5 (75137100611486) false).map Grid.toRows)
private def box17606_12_gram2_left : Option (Grid 12) := box17606_12_gram2_leftRows.map Grid.ofRows
private theorem box17606_12_gram2_left_eq : splitChild? row17606Orientation.signs box17606_12_gram1_left 0 0 0 5 (75137100611486) false = box17606_12_gram2_left := by decide +kernel

private def box17606_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram1_left 0 0 0 5 (75137100611486) true).map Grid.toRows)
private def box17606_12_gram2_right : Option (Grid 12) := box17606_12_gram2_rightRows.map Grid.ofRows
private theorem box17606_12_gram2_right_eq : splitChild? row17606Orientation.signs box17606_12_gram1_left 0 0 0 5 (75137100611486) true = box17606_12_gram2_right := by decide +kernel

private def box17606_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram2_left.bind (run row17606Orientation.signs 9 0x82b121305120321021303210213032102150))).map Grid.toRows)
private def box17606_12_gram3_run0 : Option (Grid 12) := box17606_12_gram3_run0Rows.map Grid.ofRows
private theorem box17606_12_gram3_run0_eq : (box17606_12_gram2_left.bind (run row17606Orientation.signs 9 0x82b121305120321021303210213032102150)) = box17606_12_gram3_run0 := by decide +kernel

private theorem box17606_12_gram3_run : box17606_12_gram2_left.bind (run row17606Orientation.signs 9 0x82b121305120321021303210213032102150) = box17606_12_gram3_run0 :=
  box17606_12_gram3_run0_eq

private def box17606_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram3_run0 0 0 1 5 (69580883031457) false).map Grid.toRows)
private def box17606_12_gram3_left : Option (Grid 12) := box17606_12_gram3_leftRows.map Grid.ofRows
private theorem box17606_12_gram3_left_eq : splitChild? row17606Orientation.signs box17606_12_gram3_run0 0 0 1 5 (69580883031457) false = box17606_12_gram3_left := by decide +kernel

private def box17606_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram3_run0 0 0 1 5 (69580883031457) true).map Grid.toRows)
private def box17606_12_gram3_right : Option (Grid 12) := box17606_12_gram3_rightRows.map Grid.ofRows
private theorem box17606_12_gram3_right_eq : splitChild? row17606Orientation.signs box17606_12_gram3_run0 0 0 1 5 (69580883031457) true = box17606_12_gram3_right := by decide +kernel

private def box17606_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram3_left.bind (run row17606Orientation.signs 10 0x985398519560956292659583985385b185215310))).map Grid.toRows)
private def box17606_12_gram4_run0 : Option (Grid 12) := box17606_12_gram4_run0Rows.map Grid.ofRows
private theorem box17606_12_gram4_run0_eq : (box17606_12_gram3_left.bind (run row17606Orientation.signs 10 0x985398519560956292659583985385b185215310)) = box17606_12_gram4_run0 := by decide +kernel

private theorem box17606_12_gram4_run : box17606_12_gram3_left.bind (run row17606Orientation.signs 10 0x985398519560956292659583985385b185215310) = box17606_12_gram4_run0 :=
  box17606_12_gram4_run0_eq

def box17606_12_gram4 : Tree 12 := .close 10 0x985398519560956292659583985385b185215310
private theorem box17606_12_gram4_checked : box17606_12_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box17606_12_gram4_run (by decide +kernel)

private def box17606_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram3_right.bind (run row17606Orientation.signs 17 0x5096958686939583985386536352605285b153215021213053203210b15485212150))).map Grid.toRows)
private def box17606_12_gram5_run0 : Option (Grid 12) := box17606_12_gram5_run0Rows.map Grid.ofRows
private theorem box17606_12_gram5_run0_eq : (box17606_12_gram3_right.bind (run row17606Orientation.signs 17 0x5096958686939583985386536352605285b153215021213053203210b15485212150)) = box17606_12_gram5_run0 := by decide +kernel

private theorem box17606_12_gram5_run : box17606_12_gram3_right.bind (run row17606Orientation.signs 17 0x5096958686939583985386536352605285b153215021213053203210b15485212150) = box17606_12_gram5_run0 :=
  box17606_12_gram5_run0_eq

def box17606_12_gram5 : Tree 12 := .close 17 0x5096958686939583985386536352605285b153215021213053203210b15485212150
private theorem box17606_12_gram5_checked : box17606_12_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box17606_12_gram5_run (by decide +kernel)

def box17606_12_gram3 : Tree 12 := .split 9 0x82b121305120321021303210213032102150 1 5 (69580883031457) box17606_12_gram4 box17606_12_gram5
private theorem box17606_12_gram3_checked : box17606_12_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box17606_12_gram3_run box17606_12_gram3_left_eq box17606_12_gram3_right_eq box17606_12_gram4_checked box17606_12_gram5_checked

private def box17606_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram2_right.bind (run row17606Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17606_12_gram6_run0 : Option (Grid 12) := box17606_12_gram6_run0Rows.map Grid.ofRows
private theorem box17606_12_gram6_run0_eq : (box17606_12_gram2_right.bind (run row17606Orientation.signs 1 0x4031)) = box17606_12_gram6_run0 := by decide +kernel

private theorem box17606_12_gram6_run : box17606_12_gram2_right.bind (run row17606Orientation.signs 1 0x4031) = box17606_12_gram6_run0 :=
  box17606_12_gram6_run0_eq

private def box17606_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram6_run0 0 0 1 5 (75137100611486) false).map Grid.toRows)
private def box17606_12_gram6_left : Option (Grid 12) := box17606_12_gram6_leftRows.map Grid.ofRows
private theorem box17606_12_gram6_left_eq : splitChild? row17606Orientation.signs box17606_12_gram6_run0 0 0 1 5 (75137100611486) false = box17606_12_gram6_left := by decide +kernel

private def box17606_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram6_run0 0 0 1 5 (75137100611486) true).map Grid.toRows)
private def box17606_12_gram6_right : Option (Grid 12) := box17606_12_gram6_rightRows.map Grid.ofRows
private theorem box17606_12_gram6_right_eq : splitChild? row17606Orientation.signs box17606_12_gram6_run0 0 0 1 5 (75137100611486) true = box17606_12_gram6_right := by decide +kernel

private def box17606_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram6_left.bind (run row17606Orientation.signs 23 0x90659583605285b153415041403185215390956021504310605282b1504140312150954043104031946043104051))).map Grid.toRows)
private def box17606_12_gram7_run0 : Option (Grid 12) := box17606_12_gram7_run0Rows.map Grid.ofRows
private theorem box17606_12_gram7_run0_eq : (box17606_12_gram6_left.bind (run row17606Orientation.signs 23 0x90659583605285b153415041403185215390956021504310605282b1504140312150954043104031946043104051)) = box17606_12_gram7_run0 := by decide +kernel

private theorem box17606_12_gram7_run : box17606_12_gram6_left.bind (run row17606Orientation.signs 23 0x90659583605285b153415041403185215390956021504310605282b1504140312150954043104031946043104051) = box17606_12_gram7_run0 :=
  box17606_12_gram7_run0_eq

def box17606_12_gram7 : Tree 12 := .close 23 0x90659583605285b153415041403185215390956021504310605282b1504140312150954043104031946043104051
private theorem box17606_12_gram7_checked : box17606_12_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box17606_12_gram7_run (by decide +kernel)

private def box17606_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram6_right.bind (run row17606Orientation.signs 7 0x2130321082b121303210b1542150))).map Grid.toRows)
private def box17606_12_gram8_run0 : Option (Grid 12) := box17606_12_gram8_run0Rows.map Grid.ofRows
private theorem box17606_12_gram8_run0_eq : (box17606_12_gram6_right.bind (run row17606Orientation.signs 7 0x2130321082b121303210b1542150)) = box17606_12_gram8_run0 := by decide +kernel

private theorem box17606_12_gram8_run : box17606_12_gram6_right.bind (run row17606Orientation.signs 7 0x2130321082b121303210b1542150) = box17606_12_gram8_run0 :=
  box17606_12_gram8_run0_eq

private def box17606_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram8_run0 0 0 0 5 (97379342164345) false).map Grid.toRows)
private def box17606_12_gram8_left : Option (Grid 12) := box17606_12_gram8_leftRows.map Grid.ofRows
private theorem box17606_12_gram8_left_eq : splitChild? row17606Orientation.signs box17606_12_gram8_run0 0 0 0 5 (97379342164345) false = box17606_12_gram8_left := by decide +kernel

private def box17606_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram8_run0 0 0 0 5 (97379342164345) true).map Grid.toRows)
private def box17606_12_gram8_right : Option (Grid 12) := box17606_12_gram8_rightRows.map Grid.ofRows
private theorem box17606_12_gram8_right_eq : splitChild? row17606Orientation.signs box17606_12_gram8_run0 0 0 0 5 (97379342164345) true = box17606_12_gram8_right := by decide +kernel

private def box17606_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram8_left.bind (run row17606Orientation.signs 8 0x908598539560605285b1852121505310))).map Grid.toRows)
private def box17606_12_gram9_run0 : Option (Grid 12) := box17606_12_gram9_run0Rows.map Grid.ofRows
private theorem box17606_12_gram9_run0_eq : (box17606_12_gram8_left.bind (run row17606Orientation.signs 8 0x908598539560605285b1852121505310)) = box17606_12_gram9_run0 := by decide +kernel

private theorem box17606_12_gram9_run : box17606_12_gram8_left.bind (run row17606Orientation.signs 8 0x908598539560605285b1852121505310) = box17606_12_gram9_run0 :=
  box17606_12_gram9_run0_eq

def box17606_12_gram9 : Tree 12 := .close 8 0x908598539560605285b1852121505310
private theorem box17606_12_gram9_checked : box17606_12_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box17606_12_gram9_run (by decide +kernel)

private def box17606_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram8_right.bind (run row17606Orientation.signs 13 0x90659581985195609183985395629260605285b1852121505310))).map Grid.toRows)
private def box17606_12_gram10_run0 : Option (Grid 12) := box17606_12_gram10_run0Rows.map Grid.ofRows
private theorem box17606_12_gram10_run0_eq : (box17606_12_gram8_right.bind (run row17606Orientation.signs 13 0x90659581985195609183985395629260605285b1852121505310)) = box17606_12_gram10_run0 := by decide +kernel

private theorem box17606_12_gram10_run : box17606_12_gram8_right.bind (run row17606Orientation.signs 13 0x90659581985195609183985395629260605285b1852121505310) = box17606_12_gram10_run0 :=
  box17606_12_gram10_run0_eq

def box17606_12_gram10 : Tree 12 := .close 13 0x90659581985195609183985395629260605285b1852121505310
private theorem box17606_12_gram10_checked : box17606_12_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box17606_12_gram10_run (by decide +kernel)

def box17606_12_gram8 : Tree 12 := .split 7 0x2130321082b121303210b1542150 0 5 (97379342164345) box17606_12_gram9 box17606_12_gram10
private theorem box17606_12_gram8_checked : box17606_12_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box17606_12_gram8_run box17606_12_gram8_left_eq box17606_12_gram8_right_eq box17606_12_gram9_checked box17606_12_gram10_checked

def box17606_12_gram6 : Tree 12 := .split 1 0x4031 1 5 (75137100611486) box17606_12_gram7 box17606_12_gram8
private theorem box17606_12_gram6_checked : box17606_12_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box17606_12_gram6_run box17606_12_gram6_left_eq box17606_12_gram6_right_eq box17606_12_gram7_checked box17606_12_gram8_checked

def box17606_12_gram2 : Tree 12 := .split 0 0x0 0 5 (75137100611486) box17606_12_gram3 box17606_12_gram6
private theorem box17606_12_gram2_checked : box17606_12_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_12_gram2_run box17606_12_gram2_left_eq box17606_12_gram2_right_eq box17606_12_gram3_checked box17606_12_gram6_checked

private def box17606_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram1_right.bind (run row17606Orientation.signs 10 0xb154502121305120321021303210215021303210))).map Grid.toRows)
private def box17606_12_gram11_run0 : Option (Grid 12) := box17606_12_gram11_run0Rows.map Grid.ofRows
private theorem box17606_12_gram11_run0_eq : (box17606_12_gram1_right.bind (run row17606Orientation.signs 10 0xb154502121305120321021303210215021303210)) = box17606_12_gram11_run0 := by decide +kernel

private theorem box17606_12_gram11_run : box17606_12_gram1_right.bind (run row17606Orientation.signs 10 0xb154502121305120321021303210215021303210) = box17606_12_gram11_run0 :=
  box17606_12_gram11_run0_eq

private def box17606_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram11_run0 0 0 0 5 (83402946735134) false).map Grid.toRows)
private def box17606_12_gram11_left : Option (Grid 12) := box17606_12_gram11_leftRows.map Grid.ofRows
private theorem box17606_12_gram11_left_eq : splitChild? row17606Orientation.signs box17606_12_gram11_run0 0 0 0 5 (83402946735134) false = box17606_12_gram11_left := by decide +kernel

private def box17606_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram11_run0 0 0 0 5 (83402946735134) true).map Grid.toRows)
private def box17606_12_gram11_right : Option (Grid 12) := box17606_12_gram11_rightRows.map Grid.ofRows
private theorem box17606_12_gram11_right_eq : splitChild? row17606Orientation.signs box17606_12_gram11_run0 0 0 0 5 (83402946735134) true = box17606_12_gram11_right := by decide +kernel

private def box17606_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram11_left.bind (run row17606Orientation.signs 12 0xb054b0838072705282b14051b32150212150213051203210))).map Grid.toRows)
private def box17606_12_gram12_run0 : Option (Grid 12) := box17606_12_gram12_run0Rows.map Grid.ofRows
private theorem box17606_12_gram12_run0_eq : (box17606_12_gram11_left.bind (run row17606Orientation.signs 12 0xb054b0838072705282b14051b32150212150213051203210)) = box17606_12_gram12_run0 := by decide +kernel

private theorem box17606_12_gram12_run : box17606_12_gram11_left.bind (run row17606Orientation.signs 12 0xb054b0838072705282b14051b32150212150213051203210) = box17606_12_gram12_run0 :=
  box17606_12_gram12_run0_eq

def box17606_12_gram12 : Tree 12 := .close 12 0xb054b0838072705282b14051b32150212150213051203210
private theorem box17606_12_gram12_checked : box17606_12_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_12_gram12_run (by decide +kernel)

private def box17606_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram11_right.bind (run row17606Orientation.signs 25 0x82b142512130532051203210a3959560213053203210a375b154425395629260213053205120321060522150213053103210))).map Grid.toRows)
private def box17606_12_gram13_run0 : Option (Grid 12) := box17606_12_gram13_run0Rows.map Grid.ofRows
private theorem box17606_12_gram13_run0_eq : (box17606_12_gram11_right.bind (run row17606Orientation.signs 25 0x82b142512130532051203210a3959560213053203210a375b154425395629260213053205120321060522150213053103210)) = box17606_12_gram13_run0 := by decide +kernel

private theorem box17606_12_gram13_run : box17606_12_gram11_right.bind (run row17606Orientation.signs 25 0x82b142512130532051203210a3959560213053203210a375b154425395629260213053205120321060522150213053103210) = box17606_12_gram13_run0 :=
  box17606_12_gram13_run0_eq

private def box17606_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram13_run0 0 0 1 5 (143491102528137) false).map Grid.toRows)
private def box17606_12_gram13_left : Option (Grid 12) := box17606_12_gram13_leftRows.map Grid.ofRows
private theorem box17606_12_gram13_left_eq : splitChild? row17606Orientation.signs box17606_12_gram13_run0 0 0 1 5 (143491102528137) false = box17606_12_gram13_left := by decide +kernel

private def box17606_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram13_run0 0 0 1 5 (143491102528137) true).map Grid.toRows)
private def box17606_12_gram13_right : Option (Grid 12) := box17606_12_gram13_rightRows.map Grid.ofRows
private theorem box17606_12_gram13_right_eq : splitChild? row17606Orientation.signs box17606_12_gram13_run0 0 0 1 5 (143491102528137) true = box17606_12_gram13_right := by decide +kernel

private def box17606_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram13_left.bind (run row17606Orientation.signs 10 0xb18585b1859081308095b154985385b185215310))).map Grid.toRows)
private def box17606_12_gram14_run0 : Option (Grid 12) := box17606_12_gram14_run0Rows.map Grid.ofRows
private theorem box17606_12_gram14_run0_eq : (box17606_12_gram13_left.bind (run row17606Orientation.signs 10 0xb18585b1859081308095b154985385b185215310)) = box17606_12_gram14_run0 := by decide +kernel

private theorem box17606_12_gram14_run : box17606_12_gram13_left.bind (run row17606Orientation.signs 10 0xb18585b1859081308095b154985385b185215310) = box17606_12_gram14_run0 :=
  box17606_12_gram14_run0_eq

def box17606_12_gram14 : Tree 12 := .close 10 0xb18585b1859081308095b154985385b185215310
private theorem box17606_12_gram14_checked : box17606_12_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box17606_12_gram14_run (by decide +kernel)

private def box17606_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram13_right.bind (run row17606Orientation.signs 23 0x84b585b1842185909560215081302130321082a78095b154a8539853a243605285b1425185214321502121505310))).map Grid.toRows)
private def box17606_12_gram15_run0 : Option (Grid 12) := box17606_12_gram15_run0Rows.map Grid.ofRows
private theorem box17606_12_gram15_run0_eq : (box17606_12_gram13_right.bind (run row17606Orientation.signs 23 0x84b585b1842185909560215081302130321082a78095b154a8539853a243605285b1425185214321502121505310)) = box17606_12_gram15_run0 := by decide +kernel

private theorem box17606_12_gram15_run : box17606_12_gram13_right.bind (run row17606Orientation.signs 23 0x84b585b1842185909560215081302130321082a78095b154a8539853a243605285b1425185214321502121505310) = box17606_12_gram15_run0 :=
  box17606_12_gram15_run0_eq

def box17606_12_gram15 : Tree 12 := .close 23 0x84b585b1842185909560215081302130321082a78095b154a8539853a243605285b1425185214321502121505310
private theorem box17606_12_gram15_checked : box17606_12_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box17606_12_gram15_run (by decide +kernel)

def box17606_12_gram13 : Tree 12 := .split 25 0x82b142512130532051203210a3959560213053203210a375b154425395629260213053205120321060522150213053103210 1 5 (143491102528137) box17606_12_gram14 box17606_12_gram15
private theorem box17606_12_gram13_checked : box17606_12_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box17606_12_gram13_run box17606_12_gram13_left_eq box17606_12_gram13_right_eq box17606_12_gram14_checked box17606_12_gram15_checked

def box17606_12_gram11 : Tree 12 := .split 10 0xb154502121305120321021303210215021303210 0 5 (83402946735134) box17606_12_gram12 box17606_12_gram13
private theorem box17606_12_gram11_checked : box17606_12_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_12_gram11_run box17606_12_gram11_left_eq box17606_12_gram11_right_eq box17606_12_gram12_checked box17606_12_gram13_checked

def box17606_12_gram1 : Tree 12 := .split 0 0x0 1 5 (119621583717204) box17606_12_gram2 box17606_12_gram11
theorem box17606_12_gram1_checked : box17606_12_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_12_gram1_run box17606_12_gram1_left_eq box17606_12_gram1_right_eq box17606_12_gram2_checked box17606_12_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
