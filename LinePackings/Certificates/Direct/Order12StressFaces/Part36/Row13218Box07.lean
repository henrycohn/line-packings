module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box13218_7_start : Option (Grid 12) := box13218_7_startRows.map Grid.ofRows
private theorem box13218_7_start_eq : (some (angleStart row13218Pattern row13218Cuts (206373934487043, 206743370393976))) = box13218_7_start := by decide +kernel

private def box13218_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_start.bind (run row13218Orientation.signs 8 0x21308496b29564a37263a06365803260))).map Grid.toRows)
private def box13218_7_gram0_run0 : Option (Grid 12) := box13218_7_gram0_run0Rows.map Grid.ofRows
private theorem box13218_7_gram0_run0_eq : (box13218_7_start.bind (run row13218Orientation.signs 8 0x21308496b29564a37263a06365803260)) = box13218_7_gram0_run0 := by decide +kernel

private theorem box13218_7_gram0_run : box13218_7_start.bind (run row13218Orientation.signs 8 0x21308496b29564a37263a06365803260) = box13218_7_gram0_run0 :=
  box13218_7_gram0_run0_eq

private def box13218_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram0_run0 0 0 1 8 (116139792878994) false).map Grid.toRows)
private def box13218_7_gram0_left : Option (Grid 12) := box13218_7_gram0_leftRows.map Grid.ofRows
private theorem box13218_7_gram0_left_eq : splitChild? row13218Orientation.signs box13218_7_gram0_run0 0 0 1 8 (116139792878994) false = box13218_7_gram0_left := by decide +kernel

private def box13218_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram0_run0 0 0 1 8 (116139792878994) true).map Grid.toRows)
private def box13218_7_gram0_right : Option (Grid 12) := box13218_7_gram0_rightRows.map Grid.ofRows
private theorem box13218_7_gram0_right_eq : splitChild? row13218Orientation.signs box13218_7_gram0_run0 0 0 1 8 (116139792878994) true = box13218_7_gram0_right := by decide +kernel

private theorem box13218_7_gram1_run : box13218_7_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_7_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_7_gram0_left

private def box13218_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram0_left 0 0 1 9 (134228958464630) false).map Grid.toRows)
private def box13218_7_gram1_left : Option (Grid 12) := box13218_7_gram1_leftRows.map Grid.ofRows
private theorem box13218_7_gram1_left_eq : splitChild? row13218Orientation.signs box13218_7_gram0_left 0 0 1 9 (134228958464630) false = box13218_7_gram1_left := by decide +kernel

private def box13218_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram0_left 0 0 1 9 (134228958464630) true).map Grid.toRows)
private def box13218_7_gram1_right : Option (Grid 12) := box13218_7_gram1_rightRows.map Grid.ofRows
private theorem box13218_7_gram1_right_eq : splitChild? row13218Orientation.signs box13218_7_gram0_left 0 0 1 9 (134228958464630) true = box13218_7_gram1_right := by decide +kernel

private def box13218_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_7_gram2_run0 : Option (Grid 12) := box13218_7_gram2_run0Rows.map Grid.ofRows
private theorem box13218_7_gram2_run0_eq : (box13218_7_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_7_gram2_run0 := by decide +kernel

private theorem box13218_7_gram2_run : box13218_7_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_7_gram2_run0 :=
  box13218_7_gram2_run0_eq

def box13218_7_gram2 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_7_gram2_checked : box13218_7_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_7_gram2_run (by decide +kernel)

private theorem box13218_7_gram3_run : box13218_7_gram1_right.bind (run row13218Orientation.signs 0 0x0) = box13218_7_gram1_right :=
  run_from_zero row13218Orientation.signs 0 box13218_7_gram1_right

private def box13218_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram1_right 0 0 1 8 (70838004121503) false).map Grid.toRows)
private def box13218_7_gram3_left : Option (Grid 12) := box13218_7_gram3_leftRows.map Grid.ofRows
private theorem box13218_7_gram3_left_eq : splitChild? row13218Orientation.signs box13218_7_gram1_right 0 0 1 8 (70838004121503) false = box13218_7_gram3_left := by decide +kernel

private def box13218_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram1_right 0 0 1 8 (70838004121503) true).map Grid.toRows)
private def box13218_7_gram3_right : Option (Grid 12) := box13218_7_gram3_rightRows.map Grid.ofRows
private theorem box13218_7_gram3_right_eq : splitChild? row13218Orientation.signs box13218_7_gram1_right 0 0 1 8 (70838004121503) true = box13218_7_gram3_right := by decide +kernel

private def box13218_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram3_left.bind (run row13218Orientation.signs 15 0x91848431326043106032403143104031431040316183a381938143819081))).map Grid.toRows)
private def box13218_7_gram4_run0 : Option (Grid 12) := box13218_7_gram4_run0Rows.map Grid.ofRows
private theorem box13218_7_gram4_run0_eq : (box13218_7_gram3_left.bind (run row13218Orientation.signs 15 0x91848431326043106032403143104031431040316183a381938143819081)) = box13218_7_gram4_run0 := by decide +kernel

private theorem box13218_7_gram4_run : box13218_7_gram3_left.bind (run row13218Orientation.signs 15 0x91848431326043106032403143104031431040316183a381938143819081) = box13218_7_gram4_run0 :=
  box13218_7_gram4_run0_eq

private def box13218_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram4_run0 0 0 1 9 (167742476436649) false).map Grid.toRows)
private def box13218_7_gram4_left : Option (Grid 12) := box13218_7_gram4_leftRows.map Grid.ofRows
private theorem box13218_7_gram4_left_eq : splitChild? row13218Orientation.signs box13218_7_gram4_run0 0 0 1 9 (167742476436649) false = box13218_7_gram4_left := by decide +kernel

private def box13218_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram4_run0 0 0 1 9 (167742476436649) true).map Grid.toRows)
private def box13218_7_gram4_right : Option (Grid 12) := box13218_7_gram4_rightRows.map Grid.ofRows
private theorem box13218_7_gram4_right_eq : splitChild? row13218Orientation.signs box13218_7_gram4_run0 0 0 1 9 (167742476436649) true = box13218_7_gram4_right := by decide +kernel

private def box13218_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram4_left.bind (run row13218Orientation.signs 13 0xa261a23121306120321021b961986098a194b192a98190312130))).map Grid.toRows)
private def box13218_7_gram5_run0 : Option (Grid 12) := box13218_7_gram5_run0Rows.map Grid.ofRows
private theorem box13218_7_gram5_run0_eq : (box13218_7_gram4_left.bind (run row13218Orientation.signs 13 0xa261a23121306120321021b961986098a194b192a98190312130)) = box13218_7_gram5_run0 := by decide +kernel

private theorem box13218_7_gram5_run : box13218_7_gram4_left.bind (run row13218Orientation.signs 13 0xa261a23121306120321021b961986098a194b192a98190312130) = box13218_7_gram5_run0 :=
  box13218_7_gram5_run0_eq

def box13218_7_gram5 : Tree 12 := .close 13 0xa261a23121306120321021b961986098a194b192a98190312130
private theorem box13218_7_gram5_checked : box13218_7_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box13218_7_gram5_run (by decide +kernel)

private def box13218_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram4_right.bind (run row13218Orientation.signs 32 0x6021216021306120321021767263603276a1603132606130213072b96098a18497838073876360327081873190318490326063986098918484919381908190314031))).map Grid.toRows)
private def box13218_7_gram6_run0 : Option (Grid 12) := box13218_7_gram6_run0Rows.map Grid.ofRows
private theorem box13218_7_gram6_run0_eq : (box13218_7_gram4_right.bind (run row13218Orientation.signs 32 0x6021216021306120321021767263603276a1603132606130213072b96098a18497838073876360327081873190318490326063986098918484919381908190314031)) = box13218_7_gram6_run0 := by decide +kernel

private def box13218_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram6_run0.bind (run row13218Orientation.signs 1 0x6021))).map Grid.toRows)
private def box13218_7_gram6_run32 : Option (Grid 12) := box13218_7_gram6_run32Rows.map Grid.ofRows
private theorem box13218_7_gram6_run32_eq : (box13218_7_gram6_run0.bind (run row13218Orientation.signs 1 0x6021)) = box13218_7_gram6_run32 := by decide +kernel

private theorem box13218_7_gram6_run : box13218_7_gram4_right.bind (run row13218Orientation.signs 33 0x6021216021306120321021767263603276a1603132606130213072b96098a18497838073876360327081873190318490326063986098918484919381908190314031) = box13218_7_gram6_run32 :=
  run_from_eq row13218Orientation.signs 32 1 0x6021216021306120321021767263603276a1603132606130213072b96098a18497838073876360327081873190318490326063986098918484919381908190314031 box13218_7_gram6_run0_eq (box13218_7_gram6_run32_eq)

def box13218_7_gram6 : Tree 12 := .close 33 0x6021216021306120321021767263603276a1603132606130213072b96098a18497838073876360327081873190318490326063986098918484919381908190314031
private theorem box13218_7_gram6_checked : box13218_7_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box13218_7_gram6_run (by decide +kernel)

def box13218_7_gram4 : Tree 12 := .split 15 0x91848431326043106032403143104031431040316183a381938143819081 1 9 (167742476436649) box13218_7_gram5 box13218_7_gram6
private theorem box13218_7_gram4_checked : box13218_7_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box13218_7_gram4_run box13218_7_gram4_left_eq box13218_7_gram4_right_eq box13218_7_gram5_checked box13218_7_gram6_checked

private def box13218_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram3_right.bind (run row13218Orientation.signs 8 0x213032606032603161a86198768387a1))).map Grid.toRows)
private def box13218_7_gram7_run0 : Option (Grid 12) := box13218_7_gram7_run0Rows.map Grid.ofRows
private theorem box13218_7_gram7_run0_eq : (box13218_7_gram3_right.bind (run row13218Orientation.signs 8 0x213032606032603161a86198768387a1)) = box13218_7_gram7_run0 := by decide +kernel

private theorem box13218_7_gram7_run : box13218_7_gram3_right.bind (run row13218Orientation.signs 8 0x213032606032603161a86198768387a1) = box13218_7_gram7_run0 :=
  box13218_7_gram7_run0_eq

private def box13218_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram7_run0 0 0 1 9 (170486164429303) false).map Grid.toRows)
private def box13218_7_gram7_left : Option (Grid 12) := box13218_7_gram7_leftRows.map Grid.ofRows
private theorem box13218_7_gram7_left_eq : splitChild? row13218Orientation.signs box13218_7_gram7_run0 0 0 1 9 (170486164429303) false = box13218_7_gram7_left := by decide +kernel

private def box13218_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram7_run0 0 0 1 9 (170486164429303) true).map Grid.toRows)
private def box13218_7_gram7_right : Option (Grid 12) := box13218_7_gram7_rightRows.map Grid.ofRows
private theorem box13218_7_gram7_right_eq : splitChild? row13218Orientation.signs box13218_7_gram7_run0 0 0 1 9 (170486164429303) true = box13218_7_gram7_right := by decide +kernel

private def box13218_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram7_left.bind (run row13218Orientation.signs 7 0xb092b052b041b192509290819031))).map Grid.toRows)
private def box13218_7_gram8_run0 : Option (Grid 12) := box13218_7_gram8_run0Rows.map Grid.ofRows
private theorem box13218_7_gram8_run0_eq : (box13218_7_gram7_left.bind (run row13218Orientation.signs 7 0xb092b052b041b192509290819031)) = box13218_7_gram8_run0 := by decide +kernel

private theorem box13218_7_gram8_run : box13218_7_gram7_left.bind (run row13218Orientation.signs 7 0xb092b052b041b192509290819031) = box13218_7_gram8_run0 :=
  box13218_7_gram8_run0_eq

def box13218_7_gram8 : Tree 12 := .close 7 0xb092b052b041b192509290819031
private theorem box13218_7_gram8_checked : box13218_7_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box13218_7_gram8_run (by decide +kernel)

private def box13218_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram7_right.bind (run row13218Orientation.signs 7 0x60323260609876a1903184919381))).map Grid.toRows)
private def box13218_7_gram9_run0 : Option (Grid 12) := box13218_7_gram9_run0Rows.map Grid.ofRows
private theorem box13218_7_gram9_run0_eq : (box13218_7_gram7_right.bind (run row13218Orientation.signs 7 0x60323260609876a1903184919381)) = box13218_7_gram9_run0 := by decide +kernel

private theorem box13218_7_gram9_run : box13218_7_gram7_right.bind (run row13218Orientation.signs 7 0x60323260609876a1903184919381) = box13218_7_gram9_run0 :=
  box13218_7_gram9_run0_eq

private def box13218_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram9_run0 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box13218_7_gram9_left : Option (Grid 12) := box13218_7_gram9_leftRows.map Grid.ofRows
private theorem box13218_7_gram9_left_eq : splitChild? row13218Orientation.signs box13218_7_gram9_run0 0 0 1 8 (93488898500248) false = box13218_7_gram9_left := by decide +kernel

private def box13218_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram9_run0 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box13218_7_gram9_right : Option (Grid 12) := box13218_7_gram9_rightRows.map Grid.ofRows
private theorem box13218_7_gram9_right_eq : splitChild? row13218Orientation.signs box13218_7_gram9_run0 0 0 1 8 (93488898500248) true = box13218_7_gram9_right := by decide +kernel

private def box13218_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram9_left.bind (run row13218Orientation.signs 32 0x7162713276a172a1a2616180a260a2302130321072b921a6a184a08497837263603287a176a1876184906180a2603260a2307230619860989086a184a0848491a3819381a0819081708140818031))).map Grid.toRows)
private def box13218_7_gram10_run0 : Option (Grid 12) := box13218_7_gram10_run0Rows.map Grid.ofRows
private theorem box13218_7_gram10_run0_eq : (box13218_7_gram9_left.bind (run row13218Orientation.signs 32 0x7162713276a172a1a2616180a260a2302130321072b921a6a184a08497837263603287a176a1876184906180a2603260a2307230619860989086a184a0848491a3819381a0819081708140818031)) = box13218_7_gram10_run0 := by decide +kernel

private def box13218_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram10_run0.bind (run row13218Orientation.signs 7 0x7162713276a172a1a2616180a260))).map Grid.toRows)
private def box13218_7_gram10_run32 : Option (Grid 12) := box13218_7_gram10_run32Rows.map Grid.ofRows
private theorem box13218_7_gram10_run32_eq : (box13218_7_gram10_run0.bind (run row13218Orientation.signs 7 0x7162713276a172a1a2616180a260)) = box13218_7_gram10_run32 := by decide +kernel

private theorem box13218_7_gram10_run : box13218_7_gram9_left.bind (run row13218Orientation.signs 39 0x7162713276a172a1a2616180a260a2302130321072b921a6a184a08497837263603287a176a1876184906180a2603260a2307230619860989086a184a0848491a3819381a0819081708140818031) = box13218_7_gram10_run32 :=
  run_from_eq row13218Orientation.signs 32 7 0x7162713276a172a1a2616180a260a2302130321072b921a6a184a08497837263603287a176a1876184906180a2603260a2307230619860989086a184a0848491a3819381a0819081708140818031 box13218_7_gram10_run0_eq (box13218_7_gram10_run32_eq)

def box13218_7_gram10 : Tree 12 := .close 39 0x7162713276a172a1a2616180a260a2302130321072b921a6a184a08497837263603287a176a1876184906180a2603260a2307230619860989086a184a0848491a3819381a0819081708140818031
private theorem box13218_7_gram10_checked : box13218_7_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box13218_7_gram10_run (by decide +kernel)

private def box13218_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram9_right.bind (run row13218Orientation.signs 25 0xb076b095b673b0737063b3925062b652603276a1706160319580658032606130632061986098908650929381908170818031))).map Grid.toRows)
private def box13218_7_gram11_run0 : Option (Grid 12) := box13218_7_gram11_run0Rows.map Grid.ofRows
private theorem box13218_7_gram11_run0_eq : (box13218_7_gram9_right.bind (run row13218Orientation.signs 25 0xb076b095b673b0737063b3925062b652603276a1706160319580658032606130632061986098908650929381908170818031)) = box13218_7_gram11_run0 := by decide +kernel

private theorem box13218_7_gram11_run : box13218_7_gram9_right.bind (run row13218Orientation.signs 25 0xb076b095b673b0737063b3925062b652603276a1706160319580658032606130632061986098908650929381908170818031) = box13218_7_gram11_run0 :=
  box13218_7_gram11_run0_eq

def box13218_7_gram11 : Tree 12 := .close 25 0xb076b095b673b0737063b3925062b652603276a1706160319580658032606130632061986098908650929381908170818031
private theorem box13218_7_gram11_checked : box13218_7_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box13218_7_gram11_run (by decide +kernel)

def box13218_7_gram9 : Tree 12 := .split 7 0x60323260609876a1903184919381 1 8 (93488898500248) box13218_7_gram10 box13218_7_gram11
private theorem box13218_7_gram9_checked : box13218_7_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box13218_7_gram9_run box13218_7_gram9_left_eq box13218_7_gram9_right_eq box13218_7_gram10_checked box13218_7_gram11_checked

def box13218_7_gram7 : Tree 12 := .split 8 0x213032606032603161a86198768387a1 1 9 (170486164429303) box13218_7_gram8 box13218_7_gram9
private theorem box13218_7_gram7_checked : box13218_7_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_7_gram7_run box13218_7_gram7_left_eq box13218_7_gram7_right_eq box13218_7_gram8_checked box13218_7_gram9_checked

def box13218_7_gram3 : Tree 12 := .split 0 0x0 1 8 (70838004121503) box13218_7_gram4 box13218_7_gram7
private theorem box13218_7_gram3_checked : box13218_7_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_7_gram3_run box13218_7_gram3_left_eq box13218_7_gram3_right_eq box13218_7_gram4_checked box13218_7_gram7_checked

def box13218_7_gram1 : Tree 12 := .split 0 0x0 1 9 (134228958464630) box13218_7_gram2 box13218_7_gram3
private theorem box13218_7_gram1_checked : box13218_7_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_7_gram1_run box13218_7_gram1_left_eq box13218_7_gram1_right_eq box13218_7_gram2_checked box13218_7_gram3_checked

private theorem box13218_7_gram12_run : box13218_7_gram0_right.bind (run row13218Orientation.signs 0 0x0) = box13218_7_gram0_right :=
  run_from_zero row13218Orientation.signs 0 box13218_7_gram0_right

private def box13218_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram0_right 0 0 1 9 (134228958464630) false).map Grid.toRows)
private def box13218_7_gram12_left : Option (Grid 12) := box13218_7_gram12_leftRows.map Grid.ofRows
private theorem box13218_7_gram12_left_eq : splitChild? row13218Orientation.signs box13218_7_gram0_right 0 0 1 9 (134228958464630) false = box13218_7_gram12_left := by decide +kernel

private def box13218_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram0_right 0 0 1 9 (134228958464630) true).map Grid.toRows)
private def box13218_7_gram12_right : Option (Grid 12) := box13218_7_gram12_rightRows.map Grid.ofRows
private theorem box13218_7_gram12_right_eq : splitChild? row13218Orientation.signs box13218_7_gram0_right 0 0 1 9 (134228958464630) true = box13218_7_gram12_right := by decide +kernel

private def box13218_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_7_gram13_run0 : Option (Grid 12) := box13218_7_gram13_run0Rows.map Grid.ofRows
private theorem box13218_7_gram13_run0_eq : (box13218_7_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_7_gram13_run0 := by decide +kernel

private theorem box13218_7_gram13_run : box13218_7_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_7_gram13_run0 :=
  box13218_7_gram13_run0_eq

def box13218_7_gram13 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_7_gram13_checked : box13218_7_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box13218_7_gram13_run (by decide +kernel)

private theorem box13218_7_gram14_run : box13218_7_gram12_right.bind (run row13218Orientation.signs 0 0x0) = box13218_7_gram12_right :=
  run_from_zero row13218Orientation.signs 0 box13218_7_gram12_right

private def box13218_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram12_right 0 0 1 8 (161441581636485) false).map Grid.toRows)
private def box13218_7_gram14_left : Option (Grid 12) := box13218_7_gram14_leftRows.map Grid.ofRows
private theorem box13218_7_gram14_left_eq : splitChild? row13218Orientation.signs box13218_7_gram12_right 0 0 1 8 (161441581636485) false = box13218_7_gram14_left := by decide +kernel

private def box13218_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram12_right 0 0 1 8 (161441581636485) true).map Grid.toRows)
private def box13218_7_gram14_right : Option (Grid 12) := box13218_7_gram14_rightRows.map Grid.ofRows
private theorem box13218_7_gram14_right_eq : splitChild? row13218Orientation.signs box13218_7_gram12_right 0 0 1 8 (161441581636485) true = box13218_7_gram14_right := by decide +kernel

private def box13218_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198))).map Grid.toRows)
private def box13218_7_gram15_run0 : Option (Grid 12) := box13218_7_gram15_run0Rows.map Grid.ofRows
private theorem box13218_7_gram15_run0_eq : (box13218_7_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198)) = box13218_7_gram15_run0 := by decide +kernel

private theorem box13218_7_gram15_run : box13218_7_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198) = box13218_7_gram15_run0 :=
  box13218_7_gram15_run0_eq

private def box13218_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram15_run0 0 0 1 9 (170486164429303) false).map Grid.toRows)
private def box13218_7_gram15_left : Option (Grid 12) := box13218_7_gram15_leftRows.map Grid.ofRows
private theorem box13218_7_gram15_left_eq : splitChild? row13218Orientation.signs box13218_7_gram15_run0 0 0 1 9 (170486164429303) false = box13218_7_gram15_left := by decide +kernel

private def box13218_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram15_run0 0 0 1 9 (170486164429303) true).map Grid.toRows)
private def box13218_7_gram15_right : Option (Grid 12) := box13218_7_gram15_rightRows.map Grid.ofRows
private theorem box13218_7_gram15_right_eq : splitChild? row13218Orientation.signs box13218_7_gram15_run0 0 0 1 9 (170486164429303) true = box13218_7_gram15_right := by decide +kernel

private def box13218_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram15_left.bind (run row13218Orientation.signs 12 0x60323261603163212130321021b96198b183b392b1929381))).map Grid.toRows)
private def box13218_7_gram16_run0 : Option (Grid 12) := box13218_7_gram16_run0Rows.map Grid.ofRows
private theorem box13218_7_gram16_run0_eq : (box13218_7_gram15_left.bind (run row13218Orientation.signs 12 0x60323261603163212130321021b96198b183b392b1929381)) = box13218_7_gram16_run0 := by decide +kernel

private theorem box13218_7_gram16_run : box13218_7_gram15_left.bind (run row13218Orientation.signs 12 0x60323261603163212130321021b96198b183b392b1929381) = box13218_7_gram16_run0 :=
  box13218_7_gram16_run0_eq

def box13218_7_gram16 : Tree 12 := .close 12 0x60323261603163212130321021b96198b183b392b1929381
private theorem box13218_7_gram16_checked : box13218_7_gram16.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box13218_7_gram16_run (by decide +kernel)

private def box13218_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram15_right.bind (run row13218Orientation.signs 12 0x2130b0526032326050925062908190316031619893819341))).map Grid.toRows)
private def box13218_7_gram17_run0 : Option (Grid 12) := box13218_7_gram17_run0Rows.map Grid.ofRows
private theorem box13218_7_gram17_run0_eq : (box13218_7_gram15_right.bind (run row13218Orientation.signs 12 0x2130b0526032326050925062908190316031619893819341)) = box13218_7_gram17_run0 := by decide +kernel

private theorem box13218_7_gram17_run : box13218_7_gram15_right.bind (run row13218Orientation.signs 12 0x2130b0526032326050925062908190316031619893819341) = box13218_7_gram17_run0 :=
  box13218_7_gram17_run0_eq

private def box13218_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram17_run0 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box13218_7_gram17_left : Option (Grid 12) := box13218_7_gram17_leftRows.map Grid.ofRows
private theorem box13218_7_gram17_left_eq : splitChild? row13218Orientation.signs box13218_7_gram17_run0 0 0 1 8 (138790687257739) false = box13218_7_gram17_left := by decide +kernel

private def box13218_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_7_gram17_run0 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box13218_7_gram17_right : Option (Grid 12) := box13218_7_gram17_rightRows.map Grid.ofRows
private theorem box13218_7_gram17_right_eq : splitChild? row13218Orientation.signs box13218_7_gram17_run0 0 0 1 8 (138790687257739) true = box13218_7_gram17_right := by decide +kernel

private def box13218_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram17_left.bind (run row13218Orientation.signs 18 0xb0737063b392603276a1b3616031b690326061306320619860989086b092938190818031))).map Grid.toRows)
private def box13218_7_gram18_run0 : Option (Grid 12) := box13218_7_gram18_run0Rows.map Grid.ofRows
private theorem box13218_7_gram18_run0_eq : (box13218_7_gram17_left.bind (run row13218Orientation.signs 18 0xb0737063b392603276a1b3616031b690326061306320619860989086b092938190818031)) = box13218_7_gram18_run0 := by decide +kernel

private theorem box13218_7_gram18_run : box13218_7_gram17_left.bind (run row13218Orientation.signs 18 0xb0737063b392603276a1b3616031b690326061306320619860989086b092938190818031) = box13218_7_gram18_run0 :=
  box13218_7_gram18_run0_eq

def box13218_7_gram18 : Tree 12 := .close 18 0xb0737063b392603276a1b3616031b690326061306320619860989086b092938190818031
private theorem box13218_7_gram18_checked : box13218_7_gram18.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box13218_7_gram18_run (by decide +kernel)

private def box13218_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram17_right.bind (run row13218Orientation.signs 32 0x6021216021306120321021b960989086b176b1837183b673b392b652603287a176a165802130321021b961a861986098b1837183b392509287a1938190818031))).map Grid.toRows)
private def box13218_7_gram19_run0 : Option (Grid 12) := box13218_7_gram19_run0Rows.map Grid.ofRows
private theorem box13218_7_gram19_run0_eq : (box13218_7_gram17_right.bind (run row13218Orientation.signs 32 0x6021216021306120321021b960989086b176b1837183b673b392b652603287a176a165802130321021b961a861986098b1837183b392509287a1938190818031)) = box13218_7_gram19_run0 := by decide +kernel

private theorem box13218_7_gram19_run : box13218_7_gram17_right.bind (run row13218Orientation.signs 32 0x6021216021306120321021b960989086b176b1837183b673b392b652603287a176a165802130321021b961a861986098b1837183b392509287a1938190818031) = box13218_7_gram19_run0 :=
  box13218_7_gram19_run0_eq

def box13218_7_gram19 : Tree 12 := .close 32 0x6021216021306120321021b960989086b176b1837183b673b392b652603287a176a165802130321021b961a861986098b1837183b392509287a1938190818031
private theorem box13218_7_gram19_checked : box13218_7_gram19.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box13218_7_gram19_run (by decide +kernel)

def box13218_7_gram17 : Tree 12 := .split 12 0x2130b0526032326050925062908190316031619893819341 1 8 (138790687257739) box13218_7_gram18 box13218_7_gram19
private theorem box13218_7_gram17_checked : box13218_7_gram17.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box13218_7_gram17_run box13218_7_gram17_left_eq box13218_7_gram17_right_eq box13218_7_gram18_checked box13218_7_gram19_checked

def box13218_7_gram15 : Tree 12 := .split 6 0x213032606032603161a86198 1 9 (170486164429303) box13218_7_gram16 box13218_7_gram17
private theorem box13218_7_gram15_checked : box13218_7_gram15.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box13218_7_gram15_run box13218_7_gram15_left_eq box13218_7_gram15_right_eq box13218_7_gram16_checked box13218_7_gram17_checked

private def box13218_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram14_right.bind (run row13218Orientation.signs 32 0x31203276217661946384726376a14361326072b961a86498a896849697a461946384a184a96481436032746143616031326064a861a86498a89684966194a964603276a1603164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a864988431))).map Grid.toRows)
private def box13218_7_gram20_run0 : Option (Grid 12) := box13218_7_gram20_run0Rows.map Grid.ofRows
private theorem box13218_7_gram20_run0_eq : (box13218_7_gram14_right.bind (run row13218Orientation.signs 32 0x31203276217661946384726376a14361326072b961a86498a896849697a461946384a184a96481436032746143616031326064a861a86498a89684966194a964603276a1603164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a864988431)) = box13218_7_gram20_run0 := by decide +kernel

private def box13218_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_7_gram20_run0.bind (run row13218Orientation.signs 30 0x31203276217661946384726376a14361326072b961a86498a896849697a461946384a184a96481436032746143616031326064a861a86498a8968496))).map Grid.toRows)
private def box13218_7_gram20_run32 : Option (Grid 12) := box13218_7_gram20_run32Rows.map Grid.ofRows
private theorem box13218_7_gram20_run32_eq : (box13218_7_gram20_run0.bind (run row13218Orientation.signs 30 0x31203276217661946384726376a14361326072b961a86498a896849697a461946384a184a96481436032746143616031326064a861a86498a8968496)) = box13218_7_gram20_run32 := by decide +kernel

private theorem box13218_7_gram20_run : box13218_7_gram14_right.bind (run row13218Orientation.signs 62 0x31203276217661946384726376a14361326072b961a86498a896849697a461946384a184a96481436032746143616031326064a861a86498a89684966194a964603276a1603164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a864988431) = box13218_7_gram20_run32 :=
  run_from_eq row13218Orientation.signs 32 30 0x31203276217661946384726376a14361326072b961a86498a896849697a461946384a184a96481436032746143616031326064a861a86498a89684966194a964603276a1603164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a864988431 box13218_7_gram20_run0_eq (box13218_7_gram20_run32_eq)

def box13218_7_gram20 : Tree 12 := .close 62 0x31203276217661946384726376a14361326072b961a86498a896849697a461946384a184a96481436032746143616031326064a861a86498a89684966194a964603276a1603164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a864988431
private theorem box13218_7_gram20_checked : box13218_7_gram20.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box13218_7_gram20_run (by decide +kernel)

def box13218_7_gram14 : Tree 12 := .split 0 0x0 1 8 (161441581636485) box13218_7_gram15 box13218_7_gram20
private theorem box13218_7_gram14_checked : box13218_7_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box13218_7_gram14_run box13218_7_gram14_left_eq box13218_7_gram14_right_eq box13218_7_gram15_checked box13218_7_gram20_checked

def box13218_7_gram12 : Tree 12 := .split 0 0x0 1 9 (134228958464630) box13218_7_gram13 box13218_7_gram14
private theorem box13218_7_gram12_checked : box13218_7_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_7_gram12_run box13218_7_gram12_left_eq box13218_7_gram12_right_eq box13218_7_gram13_checked box13218_7_gram14_checked

def box13218_7_gram0 : Tree 12 := .split 8 0x21308496b29564a37263a06365803260 1 8 (116139792878994) box13218_7_gram1 box13218_7_gram12
private theorem box13218_7_gram0_checked : box13218_7_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_7_start = true :=
  Tree.checkToFrom_split_eq box13218_7_gram0_run box13218_7_gram0_left_eq box13218_7_gram0_right_eq box13218_7_gram1_checked box13218_7_gram12_checked

def box13218_7 : CoherenceTree 12 := .box box13218_7_gram0

theorem box13218_7_checked : box13218_7.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13218_7_gram0)
    box13218_7_start_eq box13218_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
