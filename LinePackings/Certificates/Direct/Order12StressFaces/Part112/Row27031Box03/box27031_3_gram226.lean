module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

/-! # Gram checks for row 27031 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_3_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram225_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_3_gram226_run0 : Option (Grid 12) := box27031_3_gram226_run0Rows.map Grid.ofRows
private theorem box27031_3_gram226_run0_eq : (box27031_3_gram225_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_3_gram226_run0 := by decide +kernel

private theorem box27031_3_gram226_run : box27031_3_gram225_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_3_gram226_run0 :=
  box27031_3_gram226_run0_eq

private def box27031_3_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram226_run0 0 0 0 10 (-62473175381809) false).map Grid.toRows)
private def box27031_3_gram226_left : Option (Grid 12) := box27031_3_gram226_leftRows.map Grid.ofRows
private theorem box27031_3_gram226_left_eq : splitChild? row27031Orientation.signs box27031_3_gram226_run0 0 0 0 10 (-62473175381809) false = box27031_3_gram226_left := by decide +kernel

private def box27031_3_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram226_run0 0 0 0 10 (-62473175381809) true).map Grid.toRows)
private def box27031_3_gram226_right : Option (Grid 12) := box27031_3_gram226_rightRows.map Grid.ofRows
private theorem box27031_3_gram226_right_eq : splitChild? row27031Orientation.signs box27031_3_gram226_run0 0 0 0 10 (-62473175381809) true = box27031_3_gram226_right := by decide +kernel

private theorem box27031_3_gram227_run : box27031_3_gram226_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram226_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram226_left

private def box27031_3_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram226_left 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27031_3_gram227_left : Option (Grid 12) := box27031_3_gram227_leftRows.map Grid.ofRows
private theorem box27031_3_gram227_left_eq : splitChild? row27031Orientation.signs box27031_3_gram226_left 0 0 0 7 (158156286363844) false = box27031_3_gram227_left := by decide +kernel

private def box27031_3_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram226_left 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27031_3_gram227_right : Option (Grid 12) := box27031_3_gram227_rightRows.map Grid.ofRows
private theorem box27031_3_gram227_right_eq : splitChild? row27031Orientation.signs box27031_3_gram226_left 0 0 0 7 (158156286363844) true = box27031_3_gram227_right := by decide +kernel

private def box27031_3_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram227_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_3_gram228_run0 : Option (Grid 12) := box27031_3_gram228_run0Rows.map Grid.ofRows
private theorem box27031_3_gram228_run0_eq : (box27031_3_gram227_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_3_gram228_run0 := by decide +kernel

private theorem box27031_3_gram228_run : box27031_3_gram227_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_3_gram228_run0 :=
  box27031_3_gram228_run0_eq

private def box27031_3_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram228_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram228_left : Option (Grid 12) := box27031_3_gram228_leftRows.map Grid.ofRows
private theorem box27031_3_gram228_left_eq : splitChild? row27031Orientation.signs box27031_3_gram228_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram228_left := by decide +kernel

private def box27031_3_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram228_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram228_right : Option (Grid 12) := box27031_3_gram228_rightRows.map Grid.ofRows
private theorem box27031_3_gram228_right_eq : splitChild? row27031Orientation.signs box27031_3_gram228_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram228_right := by decide +kernel

private def box27031_3_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram228_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_3_gram229_run0 : Option (Grid 12) := box27031_3_gram229_run0Rows.map Grid.ofRows
private theorem box27031_3_gram229_run0_eq : (box27031_3_gram228_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_3_gram229_run0 := by decide +kernel

private theorem box27031_3_gram229_run : box27031_3_gram228_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_3_gram229_run0 :=
  box27031_3_gram229_run0_eq

private def box27031_3_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram229_run0 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram229_left : Option (Grid 12) := box27031_3_gram229_leftRows.map Grid.ofRows
private theorem box27031_3_gram229_left_eq : splitChild? row27031Orientation.signs box27031_3_gram229_run0 0 0 0 10 (-86271917279215) false = box27031_3_gram229_left := by decide +kernel

private def box27031_3_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram229_run0 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram229_right : Option (Grid 12) := box27031_3_gram229_rightRows.map Grid.ofRows
private theorem box27031_3_gram229_right_eq : splitChild? row27031Orientation.signs box27031_3_gram229_run0 0 0 0 10 (-86271917279215) true = box27031_3_gram229_right := by decide +kernel

private def box27031_3_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram229_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_3_gram230_run0 : Option (Grid 12) := box27031_3_gram230_run0Rows.map Grid.ofRows
private theorem box27031_3_gram230_run0_eq : (box27031_3_gram229_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_3_gram230_run0 := by decide +kernel

private theorem box27031_3_gram230_run : box27031_3_gram229_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_3_gram230_run0 :=
  box27031_3_gram230_run0_eq

private def box27031_3_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram230_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram230_left : Option (Grid 12) := box27031_3_gram230_leftRows.map Grid.ofRows
private theorem box27031_3_gram230_left_eq : splitChild? row27031Orientation.signs box27031_3_gram230_run0 0 0 0 7 (134601616162643) false = box27031_3_gram230_left := by decide +kernel

private def box27031_3_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram230_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram230_right : Option (Grid 12) := box27031_3_gram230_rightRows.map Grid.ofRows
private theorem box27031_3_gram230_right_eq : splitChild? row27031Orientation.signs box27031_3_gram230_run0 0 0 0 7 (134601616162643) true = box27031_3_gram230_right := by decide +kernel

private def box27031_3_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram230_left.bind (run row27031Orientation.signs 7 0xa1302130a320917432a0a2707140))).map Grid.toRows)
private def box27031_3_gram231_run0 : Option (Grid 12) := box27031_3_gram231_run0Rows.map Grid.ofRows
private theorem box27031_3_gram231_run0_eq : (box27031_3_gram230_left.bind (run row27031Orientation.signs 7 0xa1302130a320917432a0a2707140)) = box27031_3_gram231_run0 := by decide +kernel

private theorem box27031_3_gram231_run : box27031_3_gram230_left.bind (run row27031Orientation.signs 7 0xa1302130a320917432a0a2707140) = box27031_3_gram231_run0 :=
  box27031_3_gram231_run0_eq

private def box27031_3_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram231_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram231_left : Option (Grid 12) := box27031_3_gram231_leftRows.map Grid.ofRows
private theorem box27031_3_gram231_left_eq : splitChild? row27031Orientation.signs box27031_3_gram231_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram231_left := by decide +kernel

private def box27031_3_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram231_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram231_right : Option (Grid 12) := box27031_3_gram231_rightRows.map Grid.ofRows
private theorem box27031_3_gram231_right_eq : splitChild? row27031Orientation.signs box27031_3_gram231_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram231_right := by decide +kernel

private def box27031_3_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram231_left.bind (run row27031Orientation.signs 10 0x43212140429792a1a97142314297719491747140))).map Grid.toRows)
private def box27031_3_gram232_run0 : Option (Grid 12) := box27031_3_gram232_run0Rows.map Grid.ofRows
private theorem box27031_3_gram232_run0_eq : (box27031_3_gram231_left.bind (run row27031Orientation.signs 10 0x43212140429792a1a97142314297719491747140)) = box27031_3_gram232_run0 := by decide +kernel

private theorem box27031_3_gram232_run : box27031_3_gram231_left.bind (run row27031Orientation.signs 10 0x43212140429792a1a97142314297719491747140) = box27031_3_gram232_run0 :=
  box27031_3_gram232_run0_eq

def box27031_3_gram232 : Tree 12 := .close 10 0x43212140429792a1a97142314297719491747140
private theorem box27031_3_gram232_checked : box27031_3_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram231_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram232_run (by decide +kernel)

private def box27031_3_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram231_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140))).map Grid.toRows)
private def box27031_3_gram233_run0 : Option (Grid 12) := box27031_3_gram233_run0Rows.map Grid.ofRows
private theorem box27031_3_gram233_run0_eq : (box27031_3_gram231_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140)) = box27031_3_gram233_run0 := by decide +kernel

private theorem box27031_3_gram233_run : box27031_3_gram231_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140) = box27031_3_gram233_run0 :=
  box27031_3_gram233_run0_eq

def box27031_3_gram233 : Tree 12 := .close 9 0x109790a491749074907292a1a971a4717140
private theorem box27031_3_gram233_checked : box27031_3_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram231_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram233_run (by decide +kernel)

def box27031_3_gram231 : Tree 12 := .split 7 0xa1302130a320917432a0a2707140 4 7 (-181710956565045) box27031_3_gram232 box27031_3_gram233
private theorem box27031_3_gram231_checked : box27031_3_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram230_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram231_run box27031_3_gram231_left_eq box27031_3_gram231_right_eq box27031_3_gram232_checked box27031_3_gram233_checked

private def box27031_3_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram230_right.bind (run row27031Orientation.signs 17 0x2140429792a42143429792a1a9714231a430a1302130a3204297917432a0a2707140))).map Grid.toRows)
private def box27031_3_gram234_run0 : Option (Grid 12) := box27031_3_gram234_run0Rows.map Grid.ofRows
private theorem box27031_3_gram234_run0_eq : (box27031_3_gram230_right.bind (run row27031Orientation.signs 17 0x2140429792a42143429792a1a9714231a430a1302130a3204297917432a0a2707140)) = box27031_3_gram234_run0 := by decide +kernel

private theorem box27031_3_gram234_run : box27031_3_gram230_right.bind (run row27031Orientation.signs 17 0x2140429792a42143429792a1a9714231a430a1302130a3204297917432a0a2707140) = box27031_3_gram234_run0 :=
  box27031_3_gram234_run0_eq

def box27031_3_gram234 : Tree 12 := .close 17 0x2140429792a42143429792a1a9714231a430a1302130a3204297917432a0a2707140
private theorem box27031_3_gram234_checked : box27031_3_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram230_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram234_run (by decide +kernel)

def box27031_3_gram230 : Tree 12 := .split 1 0xa340 0 7 (134601616162643) box27031_3_gram231 box27031_3_gram234
private theorem box27031_3_gram230_checked : box27031_3_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram229_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram230_run box27031_3_gram230_left_eq box27031_3_gram230_right_eq box27031_3_gram231_checked box27031_3_gram234_checked

private def box27031_3_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram229_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_3_gram235_run0 : Option (Grid 12) := box27031_3_gram235_run0Rows.map Grid.ofRows
private theorem box27031_3_gram235_run0_eq : (box27031_3_gram229_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_3_gram235_run0 := by decide +kernel

private theorem box27031_3_gram235_run : box27031_3_gram229_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_3_gram235_run0 :=
  box27031_3_gram235_run0_eq

private def box27031_3_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram235_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram235_left : Option (Grid 12) := box27031_3_gram235_leftRows.map Grid.ofRows
private theorem box27031_3_gram235_left_eq : splitChild? row27031Orientation.signs box27031_3_gram235_run0 0 0 0 7 (134601616162643) false = box27031_3_gram235_left := by decide +kernel

private def box27031_3_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram235_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram235_right : Option (Grid 12) := box27031_3_gram235_rightRows.map Grid.ofRows
private theorem box27031_3_gram235_right_eq : splitChild? row27031Orientation.signs box27031_3_gram235_run0 0 0 0 7 (134601616162643) true = box27031_3_gram235_right := by decide +kernel

private def box27031_3_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram235_left.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_3_gram236_run0 : Option (Grid 12) := box27031_3_gram236_run0Rows.map Grid.ofRows
private theorem box27031_3_gram236_run0_eq : (box27031_3_gram235_left.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_3_gram236_run0 := by decide +kernel

private theorem box27031_3_gram236_run : box27031_3_gram235_left.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_3_gram236_run0 :=
  box27031_3_gram236_run0_eq

private def box27031_3_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram236_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram236_left : Option (Grid 12) := box27031_3_gram236_leftRows.map Grid.ofRows
private theorem box27031_3_gram236_left_eq : splitChild? row27031Orientation.signs box27031_3_gram236_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram236_left := by decide +kernel

private def box27031_3_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram236_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram236_right : Option (Grid 12) := box27031_3_gram236_rightRows.map Grid.ofRows
private theorem box27031_3_gram236_right_eq : splitChild? row27031Orientation.signs box27031_3_gram236_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram236_right := by decide +kernel

private def box27031_3_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram236_left.bind (run row27031Orientation.signs 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140))).map Grid.toRows)
private def box27031_3_gram237_run0 : Option (Grid 12) := box27031_3_gram237_run0Rows.map Grid.ofRows
private theorem box27031_3_gram237_run0_eq : (box27031_3_gram236_left.bind (run row27031Orientation.signs 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140)) = box27031_3_gram237_run0 := by decide +kernel

private theorem box27031_3_gram237_run : box27031_3_gram236_left.bind (run row27031Orientation.signs 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140) = box27031_3_gram237_run0 :=
  box27031_3_gram237_run0_eq

def box27031_3_gram237 : Tree 12 := .close 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140
private theorem box27031_3_gram237_checked : box27031_3_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram236_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram237_run (by decide +kernel)

private def box27031_3_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram236_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140))).map Grid.toRows)
private def box27031_3_gram238_run0 : Option (Grid 12) := box27031_3_gram238_run0Rows.map Grid.ofRows
private theorem box27031_3_gram238_run0_eq : (box27031_3_gram236_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140)) = box27031_3_gram238_run0 := by decide +kernel

private theorem box27031_3_gram238_run : box27031_3_gram236_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140) = box27031_3_gram238_run0 :=
  box27031_3_gram238_run0_eq

def box27031_3_gram238 : Tree 12 := .close 12 0x90439372907292a1a97190719341a1309174a37073407140
private theorem box27031_3_gram238_checked : box27031_3_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram236_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram238_run (by decide +kernel)

def box27031_3_gram236 : Tree 12 := .split 3 0x213032a0a270 4 7 (-181710956565045) box27031_3_gram237 box27031_3_gram238
private theorem box27031_3_gram236_checked : box27031_3_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram235_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram236_run box27031_3_gram236_left_eq box27031_3_gram236_right_eq box27031_3_gram237_checked box27031_3_gram238_checked

private def box27031_3_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram235_right.bind (run row27031Orientation.signs 8 0x9341a1302130a320917432a0a2707140))).map Grid.toRows)
private def box27031_3_gram239_run0 : Option (Grid 12) := box27031_3_gram239_run0Rows.map Grid.ofRows
private theorem box27031_3_gram239_run0_eq : (box27031_3_gram235_right.bind (run row27031Orientation.signs 8 0x9341a1302130a320917432a0a2707140)) = box27031_3_gram239_run0 := by decide +kernel

private theorem box27031_3_gram239_run : box27031_3_gram235_right.bind (run row27031Orientation.signs 8 0x9341a1302130a320917432a0a2707140) = box27031_3_gram239_run0 :=
  box27031_3_gram239_run0_eq

private def box27031_3_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram239_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram239_left : Option (Grid 12) := box27031_3_gram239_leftRows.map Grid.ofRows
private theorem box27031_3_gram239_left_eq : splitChild? row27031Orientation.signs box27031_3_gram239_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram239_left := by decide +kernel

private def box27031_3_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram239_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram239_right : Option (Grid 12) := box27031_3_gram239_rightRows.map Grid.ofRows
private theorem box27031_3_gram239_right_eq : splitChild? row27031Orientation.signs box27031_3_gram239_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram239_right := by decide +kernel

private def box27031_3_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram239_left.bind (run row27031Orientation.signs 19 0x42104297219792439143937292a1a971423132a0a340a49742977194917492a1a97173407140))).map Grid.toRows)
private def box27031_3_gram240_run0 : Option (Grid 12) := box27031_3_gram240_run0Rows.map Grid.ofRows
private theorem box27031_3_gram240_run0_eq : (box27031_3_gram239_left.bind (run row27031Orientation.signs 19 0x42104297219792439143937292a1a971423132a0a340a49742977194917492a1a97173407140)) = box27031_3_gram240_run0 := by decide +kernel

private theorem box27031_3_gram240_run : box27031_3_gram239_left.bind (run row27031Orientation.signs 19 0x42104297219792439143937292a1a971423132a0a340a49742977194917492a1a97173407140) = box27031_3_gram240_run0 :=
  box27031_3_gram240_run0_eq

def box27031_3_gram240 : Tree 12 := .close 19 0x42104297219792439143937292a1a971423132a0a340a49742977194917492a1a97173407140
private theorem box27031_3_gram240_checked : box27031_3_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram239_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram240_run (by decide +kernel)

private def box27031_3_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram239_right.bind (run row27031Orientation.signs 17 0x90439372907292a1a9719341903132a0a340a42090a74297917492a1a97173407140))).map Grid.toRows)
private def box27031_3_gram241_run0 : Option (Grid 12) := box27031_3_gram241_run0Rows.map Grid.ofRows
private theorem box27031_3_gram241_run0_eq : (box27031_3_gram239_right.bind (run row27031Orientation.signs 17 0x90439372907292a1a9719341903132a0a340a42090a74297917492a1a97173407140)) = box27031_3_gram241_run0 := by decide +kernel

private theorem box27031_3_gram241_run : box27031_3_gram239_right.bind (run row27031Orientation.signs 17 0x90439372907292a1a9719341903132a0a340a42090a74297917492a1a97173407140) = box27031_3_gram241_run0 :=
  box27031_3_gram241_run0_eq

def box27031_3_gram241 : Tree 12 := .close 17 0x90439372907292a1a9719341903132a0a340a42090a74297917492a1a97173407140
private theorem box27031_3_gram241_checked : box27031_3_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram239_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram241_run (by decide +kernel)

def box27031_3_gram239 : Tree 12 := .split 8 0x9341a1302130a320917432a0a2707140 4 7 (-181710956565045) box27031_3_gram240 box27031_3_gram241
private theorem box27031_3_gram239_checked : box27031_3_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram235_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram239_run box27031_3_gram239_left_eq box27031_3_gram239_right_eq box27031_3_gram240_checked box27031_3_gram241_checked

def box27031_3_gram235 : Tree 12 := .split 1 0xa340 0 7 (134601616162643) box27031_3_gram236 box27031_3_gram239
private theorem box27031_3_gram235_checked : box27031_3_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram229_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram235_run box27031_3_gram235_left_eq box27031_3_gram235_right_eq box27031_3_gram236_checked box27031_3_gram239_checked

def box27031_3_gram229 : Tree 12 := .split 2 0xa4977194 0 10 (-86271917279215) box27031_3_gram230 box27031_3_gram235
private theorem box27031_3_gram229_checked : box27031_3_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram228_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram229_run box27031_3_gram229_left_eq box27031_3_gram229_right_eq box27031_3_gram230_checked box27031_3_gram235_checked

private theorem box27031_3_gram242_run : box27031_3_gram228_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram228_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram228_right

private def box27031_3_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram228_right 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram242_left : Option (Grid 12) := box27031_3_gram242_leftRows.map Grid.ofRows
private theorem box27031_3_gram242_left_eq : splitChild? row27031Orientation.signs box27031_3_gram228_right 0 0 0 10 (-86271917279215) false = box27031_3_gram242_left := by decide +kernel

private def box27031_3_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram228_right 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram242_right : Option (Grid 12) := box27031_3_gram242_rightRows.map Grid.ofRows
private theorem box27031_3_gram242_right_eq : splitChild? row27031Orientation.signs box27031_3_gram228_right 0 0 0 10 (-86271917279215) true = box27031_3_gram242_right := by decide +kernel

private theorem box27031_3_gram243_run : box27031_3_gram242_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram242_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram242_left

private def box27031_3_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram242_left 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram243_left : Option (Grid 12) := box27031_3_gram243_leftRows.map Grid.ofRows
private theorem box27031_3_gram243_left_eq : splitChild? row27031Orientation.signs box27031_3_gram242_left 0 0 0 7 (134601616162643) false = box27031_3_gram243_left := by decide +kernel

private def box27031_3_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram242_left 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram243_right : Option (Grid 12) := box27031_3_gram243_rightRows.map Grid.ofRows
private theorem box27031_3_gram243_right_eq : splitChild? row27031Orientation.signs box27031_3_gram242_left 0 0 0 7 (134601616162643) true = box27031_3_gram243_right := by decide +kernel

private def box27031_3_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram243_left.bind (run row27031Orientation.signs 10 0x9174a430a13071302130a32032a0a27073407140))).map Grid.toRows)
private def box27031_3_gram244_run0 : Option (Grid 12) := box27031_3_gram244_run0Rows.map Grid.ofRows
private theorem box27031_3_gram244_run0_eq : (box27031_3_gram243_left.bind (run row27031Orientation.signs 10 0x9174a430a13071302130a32032a0a27073407140)) = box27031_3_gram244_run0 := by decide +kernel

private theorem box27031_3_gram244_run : box27031_3_gram243_left.bind (run row27031Orientation.signs 10 0x9174a430a13071302130a32032a0a27073407140) = box27031_3_gram244_run0 :=
  box27031_3_gram244_run0_eq

private def box27031_3_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram244_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram244_left : Option (Grid 12) := box27031_3_gram244_leftRows.map Grid.ofRows
private theorem box27031_3_gram244_left_eq : splitChild? row27031Orientation.signs box27031_3_gram244_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram244_left := by decide +kernel

private def box27031_3_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram244_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram244_right : Option (Grid 12) := box27031_3_gram244_rightRows.map Grid.ofRows
private theorem box27031_3_gram244_right_eq : splitChild? row27031Orientation.signs box27031_3_gram244_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram244_right := by decide +kernel

private def box27031_3_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram244_left.bind (run row27031Orientation.signs 17 0x947292a1a97142a0a470a940a1407140214074a990a7a497a974917442a0a4707140))).map Grid.toRows)
private def box27031_3_gram245_run0 : Option (Grid 12) := box27031_3_gram245_run0Rows.map Grid.ofRows
private theorem box27031_3_gram245_run0_eq : (box27031_3_gram244_left.bind (run row27031Orientation.signs 17 0x947292a1a97142a0a470a940a1407140214074a990a7a497a974917442a0a4707140)) = box27031_3_gram245_run0 := by decide +kernel

private theorem box27031_3_gram245_run : box27031_3_gram244_left.bind (run row27031Orientation.signs 17 0x947292a1a97142a0a470a940a1407140214074a990a7a497a974917442a0a4707140) = box27031_3_gram245_run0 :=
  box27031_3_gram245_run0_eq

def box27031_3_gram245 : Tree 12 := .close 17 0x947292a1a97142a0a470a940a1407140214074a990a7a497a974917442a0a4707140
private theorem box27031_3_gram245_checked : box27031_3_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram244_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram245_run (by decide +kernel)

private def box27031_3_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram244_right.bind (run row27031Orientation.signs 8 0xa094a974907292a1a9719071a4707140))).map Grid.toRows)
private def box27031_3_gram246_run0 : Option (Grid 12) := box27031_3_gram246_run0Rows.map Grid.ofRows
private theorem box27031_3_gram246_run0_eq : (box27031_3_gram244_right.bind (run row27031Orientation.signs 8 0xa094a974907292a1a9719071a4707140)) = box27031_3_gram246_run0 := by decide +kernel

private theorem box27031_3_gram246_run : box27031_3_gram244_right.bind (run row27031Orientation.signs 8 0xa094a974907292a1a9719071a4707140) = box27031_3_gram246_run0 :=
  box27031_3_gram246_run0_eq

def box27031_3_gram246 : Tree 12 := .close 8 0xa094a974907292a1a9719071a4707140
private theorem box27031_3_gram246_checked : box27031_3_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram244_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram246_run (by decide +kernel)

def box27031_3_gram244 : Tree 12 := .split 10 0x9174a430a13071302130a32032a0a27073407140 4 7 (-134601616162645) box27031_3_gram245 box27031_3_gram246
private theorem box27031_3_gram244_checked : box27031_3_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram243_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram244_run box27031_3_gram244_left_eq box27031_3_gram244_right_eq box27031_3_gram245_checked box27031_3_gram246_checked

private def box27031_3_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram243_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071307320))).map Grid.toRows)
private def box27031_3_gram247_run0 : Option (Grid 12) := box27031_3_gram247_run0Rows.map Grid.ofRows
private theorem box27031_3_gram247_run0_eq : (box27031_3_gram243_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071307320)) = box27031_3_gram247_run0 := by decide +kernel

private theorem box27031_3_gram247_run : box27031_3_gram243_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071307320) = box27031_3_gram247_run0 :=
  box27031_3_gram247_run0_eq

def box27031_3_gram247 : Tree 12 := .close 17 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071307320
private theorem box27031_3_gram247_checked : box27031_3_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram243_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram247_run (by decide +kernel)

def box27031_3_gram243 : Tree 12 := .split 0 0x0 0 7 (134601616162643) box27031_3_gram244 box27031_3_gram247
private theorem box27031_3_gram243_checked : box27031_3_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram242_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram243_run box27031_3_gram243_left_eq box27031_3_gram243_right_eq box27031_3_gram244_checked box27031_3_gram247_checked

private def box27031_3_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram242_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram248_run0 : Option (Grid 12) := box27031_3_gram248_run0Rows.map Grid.ofRows
private theorem box27031_3_gram248_run0_eq : (box27031_3_gram242_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram248_run0 := by decide +kernel

private theorem box27031_3_gram248_run : box27031_3_gram242_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram248_run0 :=
  box27031_3_gram248_run0_eq

private def box27031_3_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram248_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram248_left : Option (Grid 12) := box27031_3_gram248_leftRows.map Grid.ofRows
private theorem box27031_3_gram248_left_eq : splitChild? row27031Orientation.signs box27031_3_gram248_run0 0 0 0 7 (134601616162643) false = box27031_3_gram248_left := by decide +kernel

private def box27031_3_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram248_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram248_right : Option (Grid 12) := box27031_3_gram248_rightRows.map Grid.ofRows
private theorem box27031_3_gram248_right_eq : splitChild? row27031Orientation.signs box27031_3_gram248_run0 0 0 0 7 (134601616162643) true = box27031_3_gram248_right := by decide +kernel

private def box27031_3_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram248_left.bind (run row27031Orientation.signs 3 0x91747130a270))).map Grid.toRows)
private def box27031_3_gram249_run0 : Option (Grid 12) := box27031_3_gram249_run0Rows.map Grid.ofRows
private theorem box27031_3_gram249_run0_eq : (box27031_3_gram248_left.bind (run row27031Orientation.signs 3 0x91747130a270)) = box27031_3_gram249_run0 := by decide +kernel

private theorem box27031_3_gram249_run : box27031_3_gram248_left.bind (run row27031Orientation.signs 3 0x91747130a270) = box27031_3_gram249_run0 :=
  box27031_3_gram249_run0_eq

private def box27031_3_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram249_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram249_left : Option (Grid 12) := box27031_3_gram249_leftRows.map Grid.ofRows
private theorem box27031_3_gram249_left_eq : splitChild? row27031Orientation.signs box27031_3_gram249_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram249_left := by decide +kernel

private def box27031_3_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram249_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram249_right : Option (Grid 12) := box27031_3_gram249_rightRows.map Grid.ofRows
private theorem box27031_3_gram249_right_eq : splitChild? row27031Orientation.signs box27031_3_gram249_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram249_right := by decide +kernel

private def box27031_3_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram249_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_3_gram250_run0 : Option (Grid 12) := box27031_3_gram250_run0Rows.map Grid.ofRows
private theorem box27031_3_gram250_run0_eq : (box27031_3_gram249_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_3_gram250_run0 := by decide +kernel

private theorem box27031_3_gram250_run : box27031_3_gram249_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_3_gram250_run0 :=
  box27031_3_gram250_run0_eq

def box27031_3_gram250 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_3_gram250_checked : box27031_3_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram249_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram250_run (by decide +kernel)

private def box27031_3_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram249_right.bind (run row27031Orientation.signs 9 0x209792a490a4a294a974907142a0a4707140))).map Grid.toRows)
private def box27031_3_gram251_run0 : Option (Grid 12) := box27031_3_gram251_run0Rows.map Grid.ofRows
private theorem box27031_3_gram251_run0_eq : (box27031_3_gram249_right.bind (run row27031Orientation.signs 9 0x209792a490a4a294a974907142a0a4707140)) = box27031_3_gram251_run0 := by decide +kernel

private theorem box27031_3_gram251_run : box27031_3_gram249_right.bind (run row27031Orientation.signs 9 0x209792a490a4a294a974907142a0a4707140) = box27031_3_gram251_run0 :=
  box27031_3_gram251_run0_eq

def box27031_3_gram251 : Tree 12 := .close 9 0x209792a490a4a294a974907142a0a4707140
private theorem box27031_3_gram251_checked : box27031_3_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram249_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram251_run (by decide +kernel)

def box27031_3_gram249 : Tree 12 := .split 3 0x91747130a270 4 7 (-134601616162645) box27031_3_gram250 box27031_3_gram251
private theorem box27031_3_gram249_checked : box27031_3_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram248_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram249_run box27031_3_gram249_left_eq box27031_3_gram249_right_eq box27031_3_gram250_checked box27031_3_gram251_checked

private def box27031_3_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram248_right.bind (run row27031Orientation.signs 19 0x7420429792a1a97142a0a4707140a430a130713021309174a370a27032707340714071307320))).map Grid.toRows)
private def box27031_3_gram252_run0 : Option (Grid 12) := box27031_3_gram252_run0Rows.map Grid.ofRows
private theorem box27031_3_gram252_run0_eq : (box27031_3_gram248_right.bind (run row27031Orientation.signs 19 0x7420429792a1a97142a0a4707140a430a130713021309174a370a27032707340714071307320)) = box27031_3_gram252_run0 := by decide +kernel

private theorem box27031_3_gram252_run : box27031_3_gram248_right.bind (run row27031Orientation.signs 19 0x7420429792a1a97142a0a4707140a430a130713021309174a370a27032707340714071307320) = box27031_3_gram252_run0 :=
  box27031_3_gram252_run0_eq

def box27031_3_gram252 : Tree 12 := .close 19 0x7420429792a1a97142a0a4707140a430a130713021309174a370a27032707340714071307320
private theorem box27031_3_gram252_checked : box27031_3_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram248_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram252_run (by decide +kernel)

def box27031_3_gram248 : Tree 12 := .split 1 0xa430 0 7 (134601616162643) box27031_3_gram249 box27031_3_gram252
private theorem box27031_3_gram248_checked : box27031_3_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram242_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram248_run box27031_3_gram248_left_eq box27031_3_gram248_right_eq box27031_3_gram249_checked box27031_3_gram252_checked

def box27031_3_gram242 : Tree 12 := .split 0 0x0 0 10 (-86271917279215) box27031_3_gram243 box27031_3_gram248
private theorem box27031_3_gram242_checked : box27031_3_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram228_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram242_run box27031_3_gram242_left_eq box27031_3_gram242_right_eq box27031_3_gram243_checked box27031_3_gram248_checked

def box27031_3_gram228 : Tree 12 := .split 1 0x7340 4 7 (-158156286363845) box27031_3_gram229 box27031_3_gram242
private theorem box27031_3_gram228_checked : box27031_3_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram227_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram228_run box27031_3_gram228_left_eq box27031_3_gram228_right_eq box27031_3_gram229_checked box27031_3_gram242_checked

private def box27031_3_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram227_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_3_gram253_run0 : Option (Grid 12) := box27031_3_gram253_run0Rows.map Grid.ofRows
private theorem box27031_3_gram253_run0_eq : (box27031_3_gram227_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_3_gram253_run0 := by decide +kernel

private theorem box27031_3_gram253_run : box27031_3_gram227_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_3_gram253_run0 :=
  box27031_3_gram253_run0_eq

private def box27031_3_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram253_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram253_left : Option (Grid 12) := box27031_3_gram253_leftRows.map Grid.ofRows
private theorem box27031_3_gram253_left_eq : splitChild? row27031Orientation.signs box27031_3_gram253_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram253_left := by decide +kernel

private def box27031_3_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram253_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram253_right : Option (Grid 12) := box27031_3_gram253_rightRows.map Grid.ofRows
private theorem box27031_3_gram253_right_eq : splitChild? row27031Orientation.signs box27031_3_gram253_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram253_right := by decide +kernel

private def box27031_3_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram253_left.bind (run row27031Orientation.signs 23 0x9174703232a0a27073407130703232a0a2707340703232a0a270734070327340703232a0a2707340a340a4977194))).map Grid.toRows)
private def box27031_3_gram254_run0 : Option (Grid 12) := box27031_3_gram254_run0Rows.map Grid.ofRows
private theorem box27031_3_gram254_run0_eq : (box27031_3_gram253_left.bind (run row27031Orientation.signs 23 0x9174703232a0a27073407130703232a0a2707340703232a0a270734070327340703232a0a2707340a340a4977194)) = box27031_3_gram254_run0 := by decide +kernel

private theorem box27031_3_gram254_run : box27031_3_gram253_left.bind (run row27031Orientation.signs 23 0x9174703232a0a27073407130703232a0a2707340703232a0a270734070327340703232a0a2707340a340a4977194) = box27031_3_gram254_run0 :=
  box27031_3_gram254_run0_eq

private def box27031_3_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram254_run0 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram254_left : Option (Grid 12) := box27031_3_gram254_leftRows.map Grid.ofRows
private theorem box27031_3_gram254_left_eq : splitChild? row27031Orientation.signs box27031_3_gram254_run0 0 0 0 10 (-86271917279215) false = box27031_3_gram254_left := by decide +kernel

private def box27031_3_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram254_run0 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram254_right : Option (Grid 12) := box27031_3_gram254_rightRows.map Grid.ofRows
private theorem box27031_3_gram254_right_eq : splitChild? row27031Orientation.signs box27031_3_gram254_run0 0 0 0 10 (-86271917279215) true = box27031_3_gram254_right := by decide +kernel

private def box27031_3_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram254_left.bind (run row27031Orientation.signs 23 0x2140213042103210429792a42143a430a420a320429792a1a971423132a0a270a1302130a3204297703232a0a270))).map Grid.toRows)
private def box27031_3_gram255_run0 : Option (Grid 12) := box27031_3_gram255_run0Rows.map Grid.ofRows
private theorem box27031_3_gram255_run0_eq : (box27031_3_gram254_left.bind (run row27031Orientation.signs 23 0x2140213042103210429792a42143a430a420a320429792a1a971423132a0a270a1302130a3204297703232a0a270)) = box27031_3_gram255_run0 := by decide +kernel

private theorem box27031_3_gram255_run : box27031_3_gram254_left.bind (run row27031Orientation.signs 23 0x2140213042103210429792a42143a430a420a320429792a1a971423132a0a270a1302130a3204297703232a0a270) = box27031_3_gram255_run0 :=
  box27031_3_gram255_run0_eq

def box27031_3_gram255 : Tree 12 := .close 23 0x2140213042103210429792a42143a430a420a320429792a1a971423132a0a270a1302130a3204297703232a0a270
private theorem box27031_3_gram255_checked : box27031_3_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram254_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram255_run (by decide +kernel)

private def box27031_3_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram254_right.bind (run row27031Orientation.signs 32 0x432121402130429792a032a0a270a34090727032a97190719231423132a0a470a270a3407340a13071302130429791747032934132a0a470a270a34073407130))).map Grid.toRows)
private def box27031_3_gram256_run0 : Option (Grid 12) := box27031_3_gram256_run0Rows.map Grid.ofRows
private theorem box27031_3_gram256_run0_eq : (box27031_3_gram254_right.bind (run row27031Orientation.signs 32 0x432121402130429792a032a0a270a34090727032a97190719231423132a0a470a270a3407340a13071302130429791747032934132a0a470a270a34073407130)) = box27031_3_gram256_run0 := by decide +kernel

private theorem box27031_3_gram256_run : box27031_3_gram254_right.bind (run row27031Orientation.signs 32 0x432121402130429792a032a0a270a34090727032a97190719231423132a0a470a270a3407340a13071302130429791747032934132a0a470a270a34073407130) = box27031_3_gram256_run0 :=
  box27031_3_gram256_run0_eq

def box27031_3_gram256 : Tree 12 := .close 32 0x432121402130429792a032a0a270a34090727032a97190719231423132a0a470a270a3407340a13071302130429791747032934132a0a470a270a34073407130
private theorem box27031_3_gram256_checked : box27031_3_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram254_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram256_run (by decide +kernel)

def box27031_3_gram254 : Tree 12 := .split 23 0x9174703232a0a27073407130703232a0a2707340703232a0a270734070327340703232a0a2707340a340a4977194 0 10 (-86271917279215) box27031_3_gram255 box27031_3_gram256
private theorem box27031_3_gram254_checked : box27031_3_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram253_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram254_run box27031_3_gram254_left_eq box27031_3_gram254_right_eq box27031_3_gram255_checked box27031_3_gram256_checked

private theorem box27031_3_gram257_run : box27031_3_gram253_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram253_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram253_right

private def box27031_3_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram253_right 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram257_left : Option (Grid 12) := box27031_3_gram257_leftRows.map Grid.ofRows
private theorem box27031_3_gram257_left_eq : splitChild? row27031Orientation.signs box27031_3_gram253_right 0 0 0 10 (-86271917279215) false = box27031_3_gram257_left := by decide +kernel

private def box27031_3_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram253_right 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram257_right : Option (Grid 12) := box27031_3_gram257_rightRows.map Grid.ofRows
private theorem box27031_3_gram257_right_eq : splitChild? row27031Orientation.signs box27031_3_gram253_right 0 0 0 10 (-86271917279215) true = box27031_3_gram257_right := by decide +kernel

private theorem box27031_3_gram258_run : box27031_3_gram257_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram257_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram257_left

private def box27031_3_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram257_left 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram258_left : Option (Grid 12) := box27031_3_gram258_leftRows.map Grid.ofRows
private theorem box27031_3_gram258_left_eq : splitChild? row27031Orientation.signs box27031_3_gram257_left 0 0 0 7 (181710956565044) false = box27031_3_gram258_left := by decide +kernel

private def box27031_3_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram257_left 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram258_right : Option (Grid 12) := box27031_3_gram258_rightRows.map Grid.ofRows
private theorem box27031_3_gram258_right_eq : splitChild? row27031Orientation.signs box27031_3_gram257_left 0 0 0 7 (181710956565044) true = box27031_3_gram258_right := by decide +kernel

private def box27031_3_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram258_left.bind (run row27031Orientation.signs 9 0x21309174a430a1307130a320a27032707340))).map Grid.toRows)
private def box27031_3_gram259_run0 : Option (Grid 12) := box27031_3_gram259_run0Rows.map Grid.ofRows
private theorem box27031_3_gram259_run0_eq : (box27031_3_gram258_left.bind (run row27031Orientation.signs 9 0x21309174a430a1307130a320a27032707340)) = box27031_3_gram259_run0 := by decide +kernel

private theorem box27031_3_gram259_run : box27031_3_gram258_left.bind (run row27031Orientation.signs 9 0x21309174a430a1307130a320a27032707340) = box27031_3_gram259_run0 :=
  box27031_3_gram259_run0_eq

private def box27031_3_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram259_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram259_left : Option (Grid 12) := box27031_3_gram259_leftRows.map Grid.ofRows
private theorem box27031_3_gram259_left_eq : splitChild? row27031Orientation.signs box27031_3_gram259_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram259_left := by decide +kernel

private def box27031_3_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram259_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram259_right : Option (Grid 12) := box27031_3_gram259_rightRows.map Grid.ofRows
private theorem box27031_3_gram259_right_eq : splitChild? row27031Orientation.signs box27031_3_gram259_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram259_right := by decide +kernel

private def box27031_3_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram259_left.bind (run row27031Orientation.signs 12 0x7420421042972197917492a1a97142a07140719491747140))).map Grid.toRows)
private def box27031_3_gram260_run0 : Option (Grid 12) := box27031_3_gram260_run0Rows.map Grid.ofRows
private theorem box27031_3_gram260_run0_eq : (box27031_3_gram259_left.bind (run row27031Orientation.signs 12 0x7420421042972197917492a1a97142a07140719491747140)) = box27031_3_gram260_run0 := by decide +kernel

private theorem box27031_3_gram260_run : box27031_3_gram259_left.bind (run row27031Orientation.signs 12 0x7420421042972197917492a1a97142a07140719491747140) = box27031_3_gram260_run0 :=
  box27031_3_gram260_run0_eq

def box27031_3_gram260 : Tree 12 := .close 12 0x7420421042972197917492a1a97142a07140719491747140
private theorem box27031_3_gram260_checked : box27031_3_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram259_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram260_run (by decide +kernel)

private def box27031_3_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram259_right.bind (run row27031Orientation.signs 6 0x429792a1a97142a0a4707140))).map Grid.toRows)
private def box27031_3_gram261_run0 : Option (Grid 12) := box27031_3_gram261_run0Rows.map Grid.ofRows
private theorem box27031_3_gram261_run0_eq : (box27031_3_gram259_right.bind (run row27031Orientation.signs 6 0x429792a1a97142a0a4707140)) = box27031_3_gram261_run0 := by decide +kernel

private theorem box27031_3_gram261_run : box27031_3_gram259_right.bind (run row27031Orientation.signs 6 0x429792a1a97142a0a4707140) = box27031_3_gram261_run0 :=
  box27031_3_gram261_run0_eq

def box27031_3_gram261 : Tree 12 := .close 6 0x429792a1a97142a0a4707140
private theorem box27031_3_gram261_checked : box27031_3_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram259_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram261_run (by decide +kernel)

def box27031_3_gram259 : Tree 12 := .split 9 0x21309174a430a1307130a320a27032707340 4 7 (-134601616162645) box27031_3_gram260 box27031_3_gram261
private theorem box27031_3_gram259_checked : box27031_3_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram258_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram259_run box27031_3_gram259_left_eq box27031_3_gram259_right_eq box27031_3_gram260_checked box27031_3_gram261_checked

private def box27031_3_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram258_right.bind (run row27031Orientation.signs 9 0x42a032a0a430a1302130a320a27032707340))).map Grid.toRows)
private def box27031_3_gram262_run0 : Option (Grid 12) := box27031_3_gram262_run0Rows.map Grid.ofRows
private theorem box27031_3_gram262_run0_eq : (box27031_3_gram258_right.bind (run row27031Orientation.signs 9 0x42a032a0a430a1302130a320a27032707340)) = box27031_3_gram262_run0 := by decide +kernel

private theorem box27031_3_gram262_run : box27031_3_gram258_right.bind (run row27031Orientation.signs 9 0x42a032a0a430a1302130a320a27032707340) = box27031_3_gram262_run0 :=
  box27031_3_gram262_run0_eq

private def box27031_3_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram262_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram262_left : Option (Grid 12) := box27031_3_gram262_leftRows.map Grid.ofRows
private theorem box27031_3_gram262_left_eq : splitChild? row27031Orientation.signs box27031_3_gram262_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram262_left := by decide +kernel

private def box27031_3_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram262_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram262_right : Option (Grid 12) := box27031_3_gram262_rightRows.map Grid.ofRows
private theorem box27031_3_gram262_right_eq : splitChild? row27031Orientation.signs box27031_3_gram262_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram262_right := by decide +kernel

private def box27031_3_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram262_left.bind (run row27031Orientation.signs 10 0x421042972197917492a1a9712130719491747140))).map Grid.toRows)
private def box27031_3_gram263_run0 : Option (Grid 12) := box27031_3_gram263_run0Rows.map Grid.ofRows
private theorem box27031_3_gram263_run0_eq : (box27031_3_gram262_left.bind (run row27031Orientation.signs 10 0x421042972197917492a1a9712130719491747140)) = box27031_3_gram263_run0 := by decide +kernel

private theorem box27031_3_gram263_run : box27031_3_gram262_left.bind (run row27031Orientation.signs 10 0x421042972197917492a1a9712130719491747140) = box27031_3_gram263_run0 :=
  box27031_3_gram263_run0_eq

def box27031_3_gram263 : Tree 12 := .close 10 0x421042972197917492a1a9712130719491747140
private theorem box27031_3_gram263_checked : box27031_3_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram262_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram263_run (by decide +kernel)

private def box27031_3_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram262_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140))).map Grid.toRows)
private def box27031_3_gram264_run0 : Option (Grid 12) := box27031_3_gram264_run0Rows.map Grid.ofRows
private theorem box27031_3_gram264_run0_eq : (box27031_3_gram262_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140)) = box27031_3_gram264_run0 := by decide +kernel

private theorem box27031_3_gram264_run : box27031_3_gram262_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140) = box27031_3_gram264_run0 :=
  box27031_3_gram264_run0_eq

def box27031_3_gram264 : Tree 12 := .close 7 0x42104297219792a1a97191747140
private theorem box27031_3_gram264_checked : box27031_3_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram262_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram264_run (by decide +kernel)

def box27031_3_gram262 : Tree 12 := .split 9 0x42a032a0a430a1302130a320a27032707340 4 7 (-134601616162645) box27031_3_gram263 box27031_3_gram264
private theorem box27031_3_gram262_checked : box27031_3_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram258_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram262_run box27031_3_gram262_left_eq box27031_3_gram262_right_eq box27031_3_gram263_checked box27031_3_gram264_checked

def box27031_3_gram258 : Tree 12 := .split 0 0x0 0 7 (181710956565044) box27031_3_gram259 box27031_3_gram262
private theorem box27031_3_gram258_checked : box27031_3_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram257_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram258_run box27031_3_gram258_left_eq box27031_3_gram258_right_eq box27031_3_gram259_checked box27031_3_gram262_checked

private def box27031_3_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram257_right.bind (run row27031Orientation.signs 3 0x423032a0a270))).map Grid.toRows)
private def box27031_3_gram265_run0 : Option (Grid 12) := box27031_3_gram265_run0Rows.map Grid.ofRows
private theorem box27031_3_gram265_run0_eq : (box27031_3_gram257_right.bind (run row27031Orientation.signs 3 0x423032a0a270)) = box27031_3_gram265_run0 := by decide +kernel

private theorem box27031_3_gram265_run : box27031_3_gram257_right.bind (run row27031Orientation.signs 3 0x423032a0a270) = box27031_3_gram265_run0 :=
  box27031_3_gram265_run0_eq

private def box27031_3_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram265_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram265_left : Option (Grid 12) := box27031_3_gram265_leftRows.map Grid.ofRows
private theorem box27031_3_gram265_left_eq : splitChild? row27031Orientation.signs box27031_3_gram265_run0 0 0 0 7 (181710956565044) false = box27031_3_gram265_left := by decide +kernel

private def box27031_3_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram265_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram265_right : Option (Grid 12) := box27031_3_gram265_rightRows.map Grid.ofRows
private theorem box27031_3_gram265_right_eq : splitChild? row27031Orientation.signs box27031_3_gram265_run0 0 0 0 7 (181710956565044) true = box27031_3_gram265_right := by decide +kernel

private def box27031_3_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram265_left.bind (run row27031Orientation.signs 4 0x42a0a430a130a270))).map Grid.toRows)
private def box27031_3_gram266_run0 : Option (Grid 12) := box27031_3_gram266_run0Rows.map Grid.ofRows
private theorem box27031_3_gram266_run0_eq : (box27031_3_gram265_left.bind (run row27031Orientation.signs 4 0x42a0a430a130a270)) = box27031_3_gram266_run0 := by decide +kernel

private theorem box27031_3_gram266_run : box27031_3_gram265_left.bind (run row27031Orientation.signs 4 0x42a0a430a130a270) = box27031_3_gram266_run0 :=
  box27031_3_gram266_run0_eq

private def box27031_3_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram266_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram266_left : Option (Grid 12) := box27031_3_gram266_leftRows.map Grid.ofRows
private theorem box27031_3_gram266_left_eq : splitChild? row27031Orientation.signs box27031_3_gram266_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram266_left := by decide +kernel

private def box27031_3_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram266_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram266_right : Option (Grid 12) := box27031_3_gram266_rightRows.map Grid.ofRows
private theorem box27031_3_gram266_right_eq : splitChild? row27031Orientation.signs box27031_3_gram266_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram266_right := by decide +kernel

private def box27031_3_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram266_left.bind (run row27031Orientation.signs 10 0x429792a1a9712130917432a0a340714071944270))).map Grid.toRows)
private def box27031_3_gram267_run0 : Option (Grid 12) := box27031_3_gram267_run0Rows.map Grid.ofRows
private theorem box27031_3_gram267_run0_eq : (box27031_3_gram266_left.bind (run row27031Orientation.signs 10 0x429792a1a9712130917432a0a340714071944270)) = box27031_3_gram267_run0 := by decide +kernel

private theorem box27031_3_gram267_run : box27031_3_gram266_left.bind (run row27031Orientation.signs 10 0x429792a1a9712130917432a0a340714071944270) = box27031_3_gram267_run0 :=
  box27031_3_gram267_run0_eq

def box27031_3_gram267 : Tree 12 := .close 10 0x429792a1a9712130917432a0a340714071944270
private theorem box27031_3_gram267_checked : box27031_3_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram266_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram267_run (by decide +kernel)

private def box27031_3_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram266_right.bind (run row27031Orientation.signs 11 0xa0949074907292a1a971a430a1309174a37073407140))).map Grid.toRows)
private def box27031_3_gram268_run0 : Option (Grid 12) := box27031_3_gram268_run0Rows.map Grid.ofRows
private theorem box27031_3_gram268_run0_eq : (box27031_3_gram266_right.bind (run row27031Orientation.signs 11 0xa0949074907292a1a971a430a1309174a37073407140)) = box27031_3_gram268_run0 := by decide +kernel

private theorem box27031_3_gram268_run : box27031_3_gram266_right.bind (run row27031Orientation.signs 11 0xa0949074907292a1a971a430a1309174a37073407140) = box27031_3_gram268_run0 :=
  box27031_3_gram268_run0_eq

def box27031_3_gram268 : Tree 12 := .close 11 0xa0949074907292a1a971a430a1309174a37073407140
private theorem box27031_3_gram268_checked : box27031_3_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram266_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram268_run (by decide +kernel)

def box27031_3_gram266 : Tree 12 := .split 4 0x42a0a430a130a270 4 7 (-134601616162645) box27031_3_gram267 box27031_3_gram268
private theorem box27031_3_gram266_checked : box27031_3_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram265_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram266_run box27031_3_gram266_left_eq box27031_3_gram266_right_eq box27031_3_gram267_checked box27031_3_gram268_checked

private def box27031_3_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram265_right.bind (run row27031Orientation.signs 9 0x4231213032a0a270a34070a2a470a2707320))).map Grid.toRows)
private def box27031_3_gram269_run0 : Option (Grid 12) := box27031_3_gram269_run0Rows.map Grid.ofRows
private theorem box27031_3_gram269_run0_eq : (box27031_3_gram265_right.bind (run row27031Orientation.signs 9 0x4231213032a0a270a34070a2a470a2707320)) = box27031_3_gram269_run0 := by decide +kernel

private theorem box27031_3_gram269_run : box27031_3_gram265_right.bind (run row27031Orientation.signs 9 0x4231213032a0a270a34070a2a470a2707320) = box27031_3_gram269_run0 :=
  box27031_3_gram269_run0_eq

private def box27031_3_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram269_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram269_left : Option (Grid 12) := box27031_3_gram269_leftRows.map Grid.ofRows
private theorem box27031_3_gram269_left_eq : splitChild? row27031Orientation.signs box27031_3_gram269_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram269_left := by decide +kernel

private def box27031_3_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram269_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram269_right : Option (Grid 12) := box27031_3_gram269_rightRows.map Grid.ofRows
private theorem box27031_3_gram269_right_eq : splitChild? row27031Orientation.signs box27031_3_gram269_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram269_right := by decide +kernel

private def box27031_3_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram269_left.bind (run row27031Orientation.signs 9 0x421042972197917492317194937491747140))).map Grid.toRows)
private def box27031_3_gram270_run0 : Option (Grid 12) := box27031_3_gram270_run0Rows.map Grid.ofRows
private theorem box27031_3_gram270_run0_eq : (box27031_3_gram269_left.bind (run row27031Orientation.signs 9 0x421042972197917492317194937491747140)) = box27031_3_gram270_run0 := by decide +kernel

private theorem box27031_3_gram270_run : box27031_3_gram269_left.bind (run row27031Orientation.signs 9 0x421042972197917492317194937491747140) = box27031_3_gram270_run0 :=
  box27031_3_gram270_run0_eq

def box27031_3_gram270 : Tree 12 := .close 9 0x421042972197917492317194937491747140
private theorem box27031_3_gram270_checked : box27031_3_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram269_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram270_run (by decide +kernel)

private def box27031_3_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram269_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140))).map Grid.toRows)
private def box27031_3_gram271_run0 : Option (Grid 12) := box27031_3_gram271_run0Rows.map Grid.ofRows
private theorem box27031_3_gram271_run0_eq : (box27031_3_gram269_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140)) = box27031_3_gram271_run0 := by decide +kernel

private theorem box27031_3_gram271_run : box27031_3_gram269_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140) = box27031_3_gram271_run0 :=
  box27031_3_gram271_run0_eq

def box27031_3_gram271 : Tree 12 := .close 7 0x4210429721979231937491747140
private theorem box27031_3_gram271_checked : box27031_3_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram269_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram271_run (by decide +kernel)

def box27031_3_gram269 : Tree 12 := .split 9 0x4231213032a0a270a34070a2a470a2707320 4 7 (-134601616162645) box27031_3_gram270 box27031_3_gram271
private theorem box27031_3_gram269_checked : box27031_3_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram265_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram269_run box27031_3_gram269_left_eq box27031_3_gram269_right_eq box27031_3_gram270_checked box27031_3_gram271_checked

def box27031_3_gram265 : Tree 12 := .split 3 0x423032a0a270 0 7 (181710956565044) box27031_3_gram266 box27031_3_gram269
private theorem box27031_3_gram265_checked : box27031_3_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram257_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram265_run box27031_3_gram265_left_eq box27031_3_gram265_right_eq box27031_3_gram266_checked box27031_3_gram269_checked

def box27031_3_gram257 : Tree 12 := .split 0 0x0 0 10 (-86271917279215) box27031_3_gram258 box27031_3_gram265
private theorem box27031_3_gram257_checked : box27031_3_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram253_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram257_run box27031_3_gram257_left_eq box27031_3_gram257_right_eq box27031_3_gram258_checked box27031_3_gram265_checked

def box27031_3_gram253 : Tree 12 := .split 1 0x7320 4 7 (-158156286363845) box27031_3_gram254 box27031_3_gram257
private theorem box27031_3_gram253_checked : box27031_3_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram227_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram253_run box27031_3_gram253_left_eq box27031_3_gram253_right_eq box27031_3_gram254_checked box27031_3_gram257_checked

def box27031_3_gram227 : Tree 12 := .split 0 0x0 0 7 (158156286363844) box27031_3_gram228 box27031_3_gram253
private theorem box27031_3_gram227_checked : box27031_3_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram226_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram227_run box27031_3_gram227_left_eq box27031_3_gram227_right_eq box27031_3_gram228_checked box27031_3_gram253_checked

private theorem box27031_3_gram272_run : box27031_3_gram226_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram226_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram226_right

private def box27031_3_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram226_right 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27031_3_gram272_left : Option (Grid 12) := box27031_3_gram272_leftRows.map Grid.ofRows
private theorem box27031_3_gram272_left_eq : splitChild? row27031Orientation.signs box27031_3_gram226_right 0 0 0 7 (158156286363844) false = box27031_3_gram272_left := by decide +kernel

private def box27031_3_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram226_right 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27031_3_gram272_right : Option (Grid 12) := box27031_3_gram272_rightRows.map Grid.ofRows
private theorem box27031_3_gram272_right_eq : splitChild? row27031Orientation.signs box27031_3_gram226_right 0 0 0 7 (158156286363844) true = box27031_3_gram272_right := by decide +kernel

private def box27031_3_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram272_left.bind (run row27031Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27031_3_gram273_run0 : Option (Grid 12) := box27031_3_gram273_run0Rows.map Grid.ofRows
private theorem box27031_3_gram273_run0_eq : (box27031_3_gram272_left.bind (run row27031Orientation.signs 1 0x9072)) = box27031_3_gram273_run0 := by decide +kernel

private theorem box27031_3_gram273_run : box27031_3_gram272_left.bind (run row27031Orientation.signs 1 0x9072) = box27031_3_gram273_run0 :=
  box27031_3_gram273_run0_eq

private def box27031_3_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram273_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram273_left : Option (Grid 12) := box27031_3_gram273_leftRows.map Grid.ofRows
private theorem box27031_3_gram273_left_eq : splitChild? row27031Orientation.signs box27031_3_gram273_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram273_left := by decide +kernel

private def box27031_3_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram273_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram273_right : Option (Grid 12) := box27031_3_gram273_rightRows.map Grid.ofRows
private theorem box27031_3_gram273_right_eq : splitChild? row27031Orientation.signs box27031_3_gram273_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram273_right := by decide +kernel

private def box27031_3_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram273_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_3_gram274_run0 : Option (Grid 12) := box27031_3_gram274_run0Rows.map Grid.ofRows
private theorem box27031_3_gram274_run0_eq : (box27031_3_gram273_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_3_gram274_run0 := by decide +kernel

private theorem box27031_3_gram274_run : box27031_3_gram273_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_3_gram274_run0 :=
  box27031_3_gram274_run0_eq

private def box27031_3_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram274_run0 0 0 0 10 (-38674433484403) false).map Grid.toRows)
private def box27031_3_gram274_left : Option (Grid 12) := box27031_3_gram274_leftRows.map Grid.ofRows
private theorem box27031_3_gram274_left_eq : splitChild? row27031Orientation.signs box27031_3_gram274_run0 0 0 0 10 (-38674433484403) false = box27031_3_gram274_left := by decide +kernel

private def box27031_3_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram274_run0 0 0 0 10 (-38674433484403) true).map Grid.toRows)
private def box27031_3_gram274_right : Option (Grid 12) := box27031_3_gram274_rightRows.map Grid.ofRows
private theorem box27031_3_gram274_right_eq : splitChild? row27031Orientation.signs box27031_3_gram274_run0 0 0 0 10 (-38674433484403) true = box27031_3_gram274_right := by decide +kernel

private def box27031_3_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram274_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_3_gram275_run0 : Option (Grid 12) := box27031_3_gram275_run0Rows.map Grid.ofRows
private theorem box27031_3_gram275_run0_eq : (box27031_3_gram274_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_3_gram275_run0 := by decide +kernel

private theorem box27031_3_gram275_run : box27031_3_gram274_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_3_gram275_run0 :=
  box27031_3_gram275_run0_eq

private def box27031_3_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram275_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram275_left : Option (Grid 12) := box27031_3_gram275_leftRows.map Grid.ofRows
private theorem box27031_3_gram275_left_eq : splitChild? row27031Orientation.signs box27031_3_gram275_run0 0 0 0 7 (134601616162643) false = box27031_3_gram275_left := by decide +kernel

private def box27031_3_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram275_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram275_right : Option (Grid 12) := box27031_3_gram275_rightRows.map Grid.ofRows
private theorem box27031_3_gram275_right_eq : splitChild? row27031Orientation.signs box27031_3_gram275_run0 0 0 0 7 (134601616162643) true = box27031_3_gram275_right := by decide +kernel

private def box27031_3_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram275_left.bind (run row27031Orientation.signs 3 0x90a79072a270))).map Grid.toRows)
private def box27031_3_gram276_run0 : Option (Grid 12) := box27031_3_gram276_run0Rows.map Grid.ofRows
private theorem box27031_3_gram276_run0_eq : (box27031_3_gram275_left.bind (run row27031Orientation.signs 3 0x90a79072a270)) = box27031_3_gram276_run0 := by decide +kernel

private theorem box27031_3_gram276_run : box27031_3_gram275_left.bind (run row27031Orientation.signs 3 0x90a79072a270) = box27031_3_gram276_run0 :=
  box27031_3_gram276_run0_eq

private def box27031_3_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram276_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram276_left : Option (Grid 12) := box27031_3_gram276_leftRows.map Grid.ofRows
private theorem box27031_3_gram276_left_eq : splitChild? row27031Orientation.signs box27031_3_gram276_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram276_left := by decide +kernel

private def box27031_3_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram276_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram276_right : Option (Grid 12) := box27031_3_gram276_rightRows.map Grid.ofRows
private theorem box27031_3_gram276_right_eq : splitChild? row27031Orientation.signs box27031_3_gram276_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram276_right := by decide +kernel

private def box27031_3_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram276_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a4a9749174907132a0a4977194917473407140))).map Grid.toRows)
private def box27031_3_gram277_run0 : Option (Grid 12) := box27031_3_gram277_run0Rows.map Grid.ofRows
private theorem box27031_3_gram277_run0_eq : (box27031_3_gram276_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a4a9749174907132a0a4977194917473407140)) = box27031_3_gram277_run0 := by decide +kernel

private theorem box27031_3_gram277_run : box27031_3_gram276_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a4a9749174907132a0a4977194917473407140) = box27031_3_gram277_run0 :=
  box27031_3_gram277_run0_eq

def box27031_3_gram277 : Tree 12 := .close 15 0x904393729072934192a090a4a9749174907132a0a4977194917473407140
private theorem box27031_3_gram277_checked : box27031_3_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram276_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram277_run (by decide +kernel)

private def box27031_3_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram276_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470))).map Grid.toRows)
private def box27031_3_gram278_run0 : Option (Grid 12) := box27031_3_gram278_run0Rows.map Grid.ofRows
private theorem box27031_3_gram278_run0_eq : (box27031_3_gram276_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470)) = box27031_3_gram278_run0 := by decide +kernel

private theorem box27031_3_gram278_run : box27031_3_gram276_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470) = box27031_3_gram278_run0 :=
  box27031_3_gram278_run0_eq

def box27031_3_gram278 : Tree 12 := .close 5 0xa92092a790a4a974a470
private theorem box27031_3_gram278_checked : box27031_3_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram276_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram278_run (by decide +kernel)

def box27031_3_gram276 : Tree 12 := .split 3 0x90a79072a270 4 7 (-181710956565045) box27031_3_gram277 box27031_3_gram278
private theorem box27031_3_gram276_checked : box27031_3_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram275_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram276_run box27031_3_gram276_left_eq box27031_3_gram276_right_eq box27031_3_gram277_checked box27031_3_gram278_checked

private def box27031_3_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram275_right.bind (run row27031Orientation.signs 25 0x2140429792a4a974a4204297923142312130214332a0a340a420429792a0907292a0907292a790a7a97193419174a2707140))).map Grid.toRows)
private def box27031_3_gram279_run0 : Option (Grid 12) := box27031_3_gram279_run0Rows.map Grid.ofRows
private theorem box27031_3_gram279_run0_eq : (box27031_3_gram275_right.bind (run row27031Orientation.signs 25 0x2140429792a4a974a4204297923142312130214332a0a340a420429792a0907292a0907292a790a7a97193419174a2707140)) = box27031_3_gram279_run0 := by decide +kernel

private theorem box27031_3_gram279_run : box27031_3_gram275_right.bind (run row27031Orientation.signs 25 0x2140429792a4a974a4204297923142312130214332a0a340a420429792a0907292a0907292a790a7a97193419174a2707140) = box27031_3_gram279_run0 :=
  box27031_3_gram279_run0_eq

def box27031_3_gram279 : Tree 12 := .close 25 0x2140429792a4a974a4204297923142312130214332a0a340a420429792a0907292a0907292a790a7a97193419174a2707140
private theorem box27031_3_gram279_checked : box27031_3_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram275_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram279_run (by decide +kernel)

def box27031_3_gram275 : Tree 12 := .split 3 0xa130a340a430 0 7 (134601616162643) box27031_3_gram276 box27031_3_gram279
private theorem box27031_3_gram275_checked : box27031_3_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram274_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram275_run box27031_3_gram275_left_eq box27031_3_gram275_right_eq box27031_3_gram276_checked box27031_3_gram279_checked

private def box27031_3_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram274_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram280_run0 : Option (Grid 12) := box27031_3_gram280_run0Rows.map Grid.ofRows
private theorem box27031_3_gram280_run0_eq : (box27031_3_gram274_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram280_run0 := by decide +kernel

private theorem box27031_3_gram280_run : box27031_3_gram274_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram280_run0 :=
  box27031_3_gram280_run0_eq

private def box27031_3_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram280_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram280_left : Option (Grid 12) := box27031_3_gram280_leftRows.map Grid.ofRows
private theorem box27031_3_gram280_left_eq : splitChild? row27031Orientation.signs box27031_3_gram280_run0 0 0 0 7 (134601616162643) false = box27031_3_gram280_left := by decide +kernel

private def box27031_3_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram280_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram280_right : Option (Grid 12) := box27031_3_gram280_rightRows.map Grid.ofRows
private theorem box27031_3_gram280_right_eq : splitChild? row27031Orientation.signs box27031_3_gram280_run0 0 0 0 7 (134601616162643) true = box27031_3_gram280_right := by decide +kernel

private def box27031_3_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram280_left.bind (run row27031Orientation.signs 3 0x90a79072a270))).map Grid.toRows)
private def box27031_3_gram281_run0 : Option (Grid 12) := box27031_3_gram281_run0Rows.map Grid.ofRows
private theorem box27031_3_gram281_run0_eq : (box27031_3_gram280_left.bind (run row27031Orientation.signs 3 0x90a79072a270)) = box27031_3_gram281_run0 := by decide +kernel

private theorem box27031_3_gram281_run : box27031_3_gram280_left.bind (run row27031Orientation.signs 3 0x90a79072a270) = box27031_3_gram281_run0 :=
  box27031_3_gram281_run0_eq

private def box27031_3_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram281_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram281_left : Option (Grid 12) := box27031_3_gram281_leftRows.map Grid.ofRows
private theorem box27031_3_gram281_left_eq : splitChild? row27031Orientation.signs box27031_3_gram281_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram281_left := by decide +kernel

private def box27031_3_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram281_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram281_right : Option (Grid 12) := box27031_3_gram281_rightRows.map Grid.ofRows
private theorem box27031_3_gram281_right_eq : splitChild? row27031Orientation.signs box27031_3_gram281_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram281_right := by decide +kernel

private def box27031_3_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram281_left.bind (run row27031Orientation.signs 9 0xa940a430a094907292a090a7a497a974a470))).map Grid.toRows)
private def box27031_3_gram282_run0 : Option (Grid 12) := box27031_3_gram282_run0Rows.map Grid.ofRows
private theorem box27031_3_gram282_run0_eq : (box27031_3_gram281_left.bind (run row27031Orientation.signs 9 0xa940a430a094907292a090a7a497a974a470)) = box27031_3_gram282_run0 := by decide +kernel

private theorem box27031_3_gram282_run : box27031_3_gram281_left.bind (run row27031Orientation.signs 9 0xa940a430a094907292a090a7a497a974a470) = box27031_3_gram282_run0 :=
  box27031_3_gram282_run0_eq

def box27031_3_gram282 : Tree 12 := .close 9 0xa940a430a094907292a090a7a497a974a470
private theorem box27031_3_gram282_checked : box27031_3_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram281_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram282_run (by decide +kernel)

private def box27031_3_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram281_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_3_gram283_run0 : Option (Grid 12) := box27031_3_gram283_run0Rows.map Grid.ofRows
private theorem box27031_3_gram283_run0_eq : (box27031_3_gram281_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_3_gram283_run0 := by decide +kernel

private theorem box27031_3_gram283_run : box27031_3_gram281_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_3_gram283_run0 :=
  box27031_3_gram283_run0_eq

def box27031_3_gram283 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_3_gram283_checked : box27031_3_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram281_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram283_run (by decide +kernel)

def box27031_3_gram281 : Tree 12 := .split 3 0x90a79072a270 4 7 (-181710956565045) box27031_3_gram282 box27031_3_gram283
private theorem box27031_3_gram281_checked : box27031_3_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram280_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram281_run box27031_3_gram281_left_eq box27031_3_gram281_right_eq box27031_3_gram282_checked box27031_3_gram283_checked

private def box27031_3_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram280_right.bind (run row27031Orientation.signs 6 0x32a0a34090a7a470a2707320))).map Grid.toRows)
private def box27031_3_gram284_run0 : Option (Grid 12) := box27031_3_gram284_run0Rows.map Grid.ofRows
private theorem box27031_3_gram284_run0_eq : (box27031_3_gram280_right.bind (run row27031Orientation.signs 6 0x32a0a34090a7a470a2707320)) = box27031_3_gram284_run0 := by decide +kernel

private theorem box27031_3_gram284_run : box27031_3_gram280_right.bind (run row27031Orientation.signs 6 0x32a0a34090a7a470a2707320) = box27031_3_gram284_run0 :=
  box27031_3_gram284_run0_eq

private def box27031_3_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram284_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram284_left : Option (Grid 12) := box27031_3_gram284_leftRows.map Grid.ofRows
private theorem box27031_3_gram284_left_eq : splitChild? row27031Orientation.signs box27031_3_gram284_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram284_left := by decide +kernel

private def box27031_3_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram284_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram284_right : Option (Grid 12) := box27031_3_gram284_rightRows.map Grid.ofRows
private theorem box27031_3_gram284_right_eq : splitChild? row27031Orientation.signs box27031_3_gram284_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram284_right := by decide +kernel

private def box27031_3_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram284_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470))).map Grid.toRows)
private def box27031_3_gram285_run0 : Option (Grid 12) := box27031_3_gram285_run0Rows.map Grid.ofRows
private theorem box27031_3_gram285_run0_eq : (box27031_3_gram284_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470)) = box27031_3_gram285_run0 := by decide +kernel

private theorem box27031_3_gram285_run : box27031_3_gram284_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470) = box27031_3_gram285_run0 :=
  box27031_3_gram285_run0_eq

def box27031_3_gram285 : Tree 12 := .close 5 0xa094907292a7a974a470
private theorem box27031_3_gram285_checked : box27031_3_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram284_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram285_run (by decide +kernel)

private def box27031_3_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram284_right.bind (run row27031Orientation.signs 11 0x904393729072934192a092a790a4a974917473407140))).map Grid.toRows)
private def box27031_3_gram286_run0 : Option (Grid 12) := box27031_3_gram286_run0Rows.map Grid.ofRows
private theorem box27031_3_gram286_run0_eq : (box27031_3_gram284_right.bind (run row27031Orientation.signs 11 0x904393729072934192a092a790a4a974917473407140)) = box27031_3_gram286_run0 := by decide +kernel

private theorem box27031_3_gram286_run : box27031_3_gram284_right.bind (run row27031Orientation.signs 11 0x904393729072934192a092a790a4a974917473407140) = box27031_3_gram286_run0 :=
  box27031_3_gram286_run0_eq

def box27031_3_gram286 : Tree 12 := .close 11 0x904393729072934192a092a790a4a974917473407140
private theorem box27031_3_gram286_checked : box27031_3_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram284_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram286_run (by decide +kernel)

def box27031_3_gram284 : Tree 12 := .split 6 0x32a0a34090a7a470a2707320 4 7 (-181710956565045) box27031_3_gram285 box27031_3_gram286
private theorem box27031_3_gram284_checked : box27031_3_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram280_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram284_run box27031_3_gram284_left_eq box27031_3_gram284_right_eq box27031_3_gram285_checked box27031_3_gram286_checked

def box27031_3_gram280 : Tree 12 := .split 1 0xa430 0 7 (134601616162643) box27031_3_gram281 box27031_3_gram284
private theorem box27031_3_gram280_checked : box27031_3_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram274_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram280_run box27031_3_gram280_left_eq box27031_3_gram280_right_eq box27031_3_gram281_checked box27031_3_gram284_checked

def box27031_3_gram274 : Tree 12 := .split 2 0xa4977194 0 10 (-38674433484403) box27031_3_gram275 box27031_3_gram280
private theorem box27031_3_gram274_checked : box27031_3_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram273_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram274_run box27031_3_gram274_left_eq box27031_3_gram274_right_eq box27031_3_gram275_checked box27031_3_gram280_checked

private theorem box27031_3_gram287_run : box27031_3_gram273_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram273_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram273_right

private def box27031_3_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram273_right 0 0 0 10 (-38674433484403) false).map Grid.toRows)
private def box27031_3_gram287_left : Option (Grid 12) := box27031_3_gram287_leftRows.map Grid.ofRows
private theorem box27031_3_gram287_left_eq : splitChild? row27031Orientation.signs box27031_3_gram273_right 0 0 0 10 (-38674433484403) false = box27031_3_gram287_left := by decide +kernel

private def box27031_3_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram273_right 0 0 0 10 (-38674433484403) true).map Grid.toRows)
private def box27031_3_gram287_right : Option (Grid 12) := box27031_3_gram287_rightRows.map Grid.ofRows
private theorem box27031_3_gram287_right_eq : splitChild? row27031Orientation.signs box27031_3_gram273_right 0 0 0 10 (-38674433484403) true = box27031_3_gram287_right := by decide +kernel

private def box27031_3_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram287_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram288_run0 : Option (Grid 12) := box27031_3_gram288_run0Rows.map Grid.ofRows
private theorem box27031_3_gram288_run0_eq : (box27031_3_gram287_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram288_run0 := by decide +kernel

private theorem box27031_3_gram288_run : box27031_3_gram287_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram288_run0 :=
  box27031_3_gram288_run0_eq

private def box27031_3_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram288_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram288_left : Option (Grid 12) := box27031_3_gram288_leftRows.map Grid.ofRows
private theorem box27031_3_gram288_left_eq : splitChild? row27031Orientation.signs box27031_3_gram288_run0 0 0 0 7 (134601616162643) false = box27031_3_gram288_left := by decide +kernel

private def box27031_3_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram288_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram288_right : Option (Grid 12) := box27031_3_gram288_rightRows.map Grid.ofRows
private theorem box27031_3_gram288_right_eq : splitChild? row27031Orientation.signs box27031_3_gram288_run0 0 0 0 7 (134601616162643) true = box27031_3_gram288_right := by decide +kernel

private def box27031_3_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram288_left.bind (run row27031Orientation.signs 9 0xa094a97490a7a497a974a94242a0a470a270))).map Grid.toRows)
private def box27031_3_gram289_run0 : Option (Grid 12) := box27031_3_gram289_run0Rows.map Grid.ofRows
private theorem box27031_3_gram289_run0_eq : (box27031_3_gram288_left.bind (run row27031Orientation.signs 9 0xa094a97490a7a497a974a94242a0a470a270)) = box27031_3_gram289_run0 := by decide +kernel

private theorem box27031_3_gram289_run : box27031_3_gram288_left.bind (run row27031Orientation.signs 9 0xa094a97490a7a497a974a94242a0a470a270) = box27031_3_gram289_run0 :=
  box27031_3_gram289_run0_eq

def box27031_3_gram289 : Tree 12 := .close 9 0xa094a97490a7a497a974a94242a0a470a270
private theorem box27031_3_gram289_checked : box27031_3_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram288_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram289_run (by decide +kernel)

private def box27031_3_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram288_right.bind (run row27031Orientation.signs 16 0x429792a1a971917442a0a4707140a430a13071302130a370a270327073407320))).map Grid.toRows)
private def box27031_3_gram290_run0 : Option (Grid 12) := box27031_3_gram290_run0Rows.map Grid.ofRows
private theorem box27031_3_gram290_run0_eq : (box27031_3_gram288_right.bind (run row27031Orientation.signs 16 0x429792a1a971917442a0a4707140a430a13071302130a370a270327073407320)) = box27031_3_gram290_run0 := by decide +kernel

private theorem box27031_3_gram290_run : box27031_3_gram288_right.bind (run row27031Orientation.signs 16 0x429792a1a971917442a0a4707140a430a13071302130a370a270327073407320) = box27031_3_gram290_run0 :=
  box27031_3_gram290_run0_eq

def box27031_3_gram290 : Tree 12 := .close 16 0x429792a1a971917442a0a4707140a430a13071302130a370a270327073407320
private theorem box27031_3_gram290_checked : box27031_3_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram288_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram290_run (by decide +kernel)

def box27031_3_gram288 : Tree 12 := .split 1 0xa430 0 7 (134601616162643) box27031_3_gram289 box27031_3_gram290
private theorem box27031_3_gram288_checked : box27031_3_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram287_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram288_run box27031_3_gram288_left_eq box27031_3_gram288_right_eq box27031_3_gram289_checked box27031_3_gram290_checked

private def box27031_3_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram287_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram291_run0 : Option (Grid 12) := box27031_3_gram291_run0Rows.map Grid.ofRows
private theorem box27031_3_gram291_run0_eq : (box27031_3_gram287_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram291_run0 := by decide +kernel

private theorem box27031_3_gram291_run : box27031_3_gram287_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram291_run0 :=
  box27031_3_gram291_run0_eq

private def box27031_3_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram291_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram291_left : Option (Grid 12) := box27031_3_gram291_leftRows.map Grid.ofRows
private theorem box27031_3_gram291_left_eq : splitChild? row27031Orientation.signs box27031_3_gram291_run0 0 0 0 7 (134601616162643) false = box27031_3_gram291_left := by decide +kernel

private def box27031_3_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram291_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram291_right : Option (Grid 12) := box27031_3_gram291_rightRows.map Grid.ofRows
private theorem box27031_3_gram291_right_eq : splitChild? row27031Orientation.signs box27031_3_gram291_run0 0 0 0 7 (134601616162643) true = box27031_3_gram291_right := by decide +kernel

private def box27031_3_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram291_left.bind (run row27031Orientation.signs 10 0xa09790a4a974a94290a7a497a94242a0a470a270))).map Grid.toRows)
private def box27031_3_gram292_run0 : Option (Grid 12) := box27031_3_gram292_run0Rows.map Grid.ofRows
private theorem box27031_3_gram292_run0_eq : (box27031_3_gram291_left.bind (run row27031Orientation.signs 10 0xa09790a4a974a94290a7a497a94242a0a470a270)) = box27031_3_gram292_run0 := by decide +kernel

private theorem box27031_3_gram292_run : box27031_3_gram291_left.bind (run row27031Orientation.signs 10 0xa09790a4a974a94290a7a497a94242a0a470a270) = box27031_3_gram292_run0 :=
  box27031_3_gram292_run0_eq

def box27031_3_gram292 : Tree 12 := .close 10 0xa09790a4a974a94290a7a497a94242a0a470a270
private theorem box27031_3_gram292_checked : box27031_3_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram291_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram292_run (by decide +kernel)

private def box27031_3_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram291_right.bind (run row27031Orientation.signs 16 0x7240429792a1a971a1309174a340a14071402140713042a0a470a27073407320))).map Grid.toRows)
private def box27031_3_gram293_run0 : Option (Grid 12) := box27031_3_gram293_run0Rows.map Grid.ofRows
private theorem box27031_3_gram293_run0_eq : (box27031_3_gram291_right.bind (run row27031Orientation.signs 16 0x7240429792a1a971a1309174a340a14071402140713042a0a470a27073407320)) = box27031_3_gram293_run0 := by decide +kernel

private theorem box27031_3_gram293_run : box27031_3_gram291_right.bind (run row27031Orientation.signs 16 0x7240429792a1a971a1309174a340a14071402140713042a0a470a27073407320) = box27031_3_gram293_run0 :=
  box27031_3_gram293_run0_eq

def box27031_3_gram293 : Tree 12 := .close 16 0x7240429792a1a971a1309174a340a14071402140713042a0a470a27073407320
private theorem box27031_3_gram293_checked : box27031_3_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram291_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram293_run (by decide +kernel)

def box27031_3_gram291 : Tree 12 := .split 1 0xa430 0 7 (134601616162643) box27031_3_gram292 box27031_3_gram293
private theorem box27031_3_gram291_checked : box27031_3_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram287_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram291_run box27031_3_gram291_left_eq box27031_3_gram291_right_eq box27031_3_gram292_checked box27031_3_gram293_checked

def box27031_3_gram287 : Tree 12 := .split 0 0x0 0 10 (-38674433484403) box27031_3_gram288 box27031_3_gram291
private theorem box27031_3_gram287_checked : box27031_3_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram273_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram287_run box27031_3_gram287_left_eq box27031_3_gram287_right_eq box27031_3_gram288_checked box27031_3_gram291_checked

def box27031_3_gram273 : Tree 12 := .split 1 0x9072 4 7 (-158156286363845) box27031_3_gram274 box27031_3_gram287
private theorem box27031_3_gram273_checked : box27031_3_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram272_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram273_run box27031_3_gram273_left_eq box27031_3_gram273_right_eq box27031_3_gram274_checked box27031_3_gram287_checked

private def box27031_3_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram272_right.bind (run row27031Orientation.signs 3 0xa072a2707320))).map Grid.toRows)
private def box27031_3_gram294_run0 : Option (Grid 12) := box27031_3_gram294_run0Rows.map Grid.ofRows
private theorem box27031_3_gram294_run0_eq : (box27031_3_gram272_right.bind (run row27031Orientation.signs 3 0xa072a2707320)) = box27031_3_gram294_run0 := by decide +kernel

private theorem box27031_3_gram294_run : box27031_3_gram272_right.bind (run row27031Orientation.signs 3 0xa072a2707320) = box27031_3_gram294_run0 :=
  box27031_3_gram294_run0_eq

private def box27031_3_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram294_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram294_left : Option (Grid 12) := box27031_3_gram294_leftRows.map Grid.ofRows
private theorem box27031_3_gram294_left_eq : splitChild? row27031Orientation.signs box27031_3_gram294_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram294_left := by decide +kernel

private def box27031_3_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram294_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram294_right : Option (Grid 12) := box27031_3_gram294_rightRows.map Grid.ofRows
private theorem box27031_3_gram294_right_eq : splitChild? row27031Orientation.signs box27031_3_gram294_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram294_right := by decide +kernel

private def box27031_3_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram294_left.bind (run row27031Orientation.signs 32 0x319493a232a0a940a340a430a4204297907292a0a2739072a9719071923132a0a34021309174a273217370a2a072934132a0a470a3407340a13071309174a27370a2a07232a0a470a34073407130a27370a2a07232a0a470a3407340a27370a2a07232a0a470a3407340a27370a2a07232a0a273a3407194a47032707340))).map Grid.toRows)
private def box27031_3_gram295_run0 : Option (Grid 12) := box27031_3_gram295_run0Rows.map Grid.ofRows
private theorem box27031_3_gram295_run0_eq : (box27031_3_gram294_left.bind (run row27031Orientation.signs 32 0x319493a232a0a940a340a430a4204297907292a0a2739072a9719071923132a0a34021309174a273217370a2a072934132a0a470a3407340a13071309174a27370a2a07232a0a470a34073407130a27370a2a07232a0a470a3407340a27370a2a07232a0a470a3407340a27370a2a07232a0a273a3407194a47032707340)) = box27031_3_gram295_run0 := by decide +kernel

private def box27031_3_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram295_run0.bind (run row27031Orientation.signs 31 0x319493a232a0a940a340a430a4204297907292a0a2739072a9719071923132a0a34021309174a273217370a2a072934132a0a470a3407340a13071309174))).map Grid.toRows)
private def box27031_3_gram295_run32 : Option (Grid 12) := box27031_3_gram295_run32Rows.map Grid.ofRows
private theorem box27031_3_gram295_run32_eq : (box27031_3_gram295_run0.bind (run row27031Orientation.signs 31 0x319493a232a0a940a340a430a4204297907292a0a2739072a9719071923132a0a34021309174a273217370a2a072934132a0a470a3407340a13071309174)) = box27031_3_gram295_run32 := by decide +kernel

private theorem box27031_3_gram295_run : box27031_3_gram294_left.bind (run row27031Orientation.signs 63 0x319493a232a0a940a340a430a4204297907292a0a2739072a9719071923132a0a34021309174a273217370a2a072934132a0a470a3407340a13071309174a27370a2a07232a0a470a34073407130a27370a2a07232a0a470a3407340a27370a2a07232a0a470a3407340a27370a2a07232a0a273a3407194a47032707340) = box27031_3_gram295_run32 :=
  run_from_eq row27031Orientation.signs 32 31 0x319493a232a0a940a340a430a4204297907292a0a2739072a9719071923132a0a34021309174a273217370a2a072934132a0a470a3407340a13071309174a27370a2a07232a0a470a34073407130a27370a2a07232a0a470a3407340a27370a2a07232a0a470a3407340a27370a2a07232a0a273a3407194a47032707340 box27031_3_gram295_run0_eq (box27031_3_gram295_run32_eq)

def box27031_3_gram295 : Tree 12 := .close 63 0x319493a232a0a940a340a430a4204297907292a0a2739072a9719071923132a0a34021309174a273217370a2a072934132a0a470a3407340a13071309174a27370a2a07232a0a470a34073407130a27370a2a07232a0a470a3407340a27370a2a07232a0a470a3407340a27370a2a07232a0a273a3407194a47032707340
private theorem box27031_3_gram295_checked : box27031_3_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram294_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram295_run (by decide +kernel)

private theorem box27031_3_gram296_run : box27031_3_gram294_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram294_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram294_right

private def box27031_3_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram294_right 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram296_left : Option (Grid 12) := box27031_3_gram296_leftRows.map Grid.ofRows
private theorem box27031_3_gram296_left_eq : splitChild? row27031Orientation.signs box27031_3_gram294_right 0 0 0 7 (181710956565044) false = box27031_3_gram296_left := by decide +kernel

private def box27031_3_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram294_right 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram296_right : Option (Grid 12) := box27031_3_gram296_rightRows.map Grid.ofRows
private theorem box27031_3_gram296_right_eq : splitChild? row27031Orientation.signs box27031_3_gram294_right 0 0 0 7 (181710956565044) true = box27031_3_gram296_right := by decide +kernel

private def box27031_3_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram296_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340))).map Grid.toRows)
private def box27031_3_gram297_run0 : Option (Grid 12) := box27031_3_gram297_run0Rows.map Grid.ofRows
private theorem box27031_3_gram297_run0_eq : (box27031_3_gram296_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340)) = box27031_3_gram297_run0 := by decide +kernel

private theorem box27031_3_gram297_run : box27031_3_gram296_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340) = box27031_3_gram297_run0 :=
  box27031_3_gram297_run0_eq

private def box27031_3_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram297_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram297_left : Option (Grid 12) := box27031_3_gram297_leftRows.map Grid.ofRows
private theorem box27031_3_gram297_left_eq : splitChild? row27031Orientation.signs box27031_3_gram297_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram297_left := by decide +kernel

private def box27031_3_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram297_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram297_right : Option (Grid 12) := box27031_3_gram297_rightRows.map Grid.ofRows
private theorem box27031_3_gram297_right_eq : splitChild? row27031Orientation.signs box27031_3_gram297_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram297_right := by decide +kernel

private def box27031_3_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram297_left.bind (run row27031Orientation.signs 12 0x742042104297219792319341917471402130719432707340))).map Grid.toRows)
private def box27031_3_gram298_run0 : Option (Grid 12) := box27031_3_gram298_run0Rows.map Grid.ofRows
private theorem box27031_3_gram298_run0_eq : (box27031_3_gram297_left.bind (run row27031Orientation.signs 12 0x742042104297219792319341917471402130719432707340)) = box27031_3_gram298_run0 := by decide +kernel

private theorem box27031_3_gram298_run : box27031_3_gram297_left.bind (run row27031Orientation.signs 12 0x742042104297219792319341917471402130719432707340) = box27031_3_gram298_run0 :=
  box27031_3_gram298_run0_eq

def box27031_3_gram298 : Tree 12 := .close 12 0x742042104297219792319341917471402130719432707340
private theorem box27031_3_gram298_checked : box27031_3_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram297_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram298_run (by decide +kernel)

private def box27031_3_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram297_right.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140))).map Grid.toRows)
private def box27031_3_gram299_run0 : Option (Grid 12) := box27031_3_gram299_run0Rows.map Grid.ofRows
private theorem box27031_3_gram299_run0_eq : (box27031_3_gram297_right.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140)) = box27031_3_gram299_run0 := by decide +kernel

private theorem box27031_3_gram299_run : box27031_3_gram297_right.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140) = box27031_3_gram299_run0 :=
  box27031_3_gram299_run0_eq

def box27031_3_gram299 : Tree 12 := .close 9 0x429792312130937491744270327073407140
private theorem box27031_3_gram299_checked : box27031_3_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram297_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram299_run (by decide +kernel)

def box27031_3_gram297 : Tree 12 := .split 5 0x42a0a270423032707340 4 7 (-134601616162645) box27031_3_gram298 box27031_3_gram299
private theorem box27031_3_gram297_checked : box27031_3_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram296_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram297_run box27031_3_gram297_left_eq box27031_3_gram297_right_eq box27031_3_gram298_checked box27031_3_gram299_checked

private def box27031_3_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram296_right.bind (run row27031Orientation.signs 28 0x21a0a14021402130a4204297923142a032a0a370a2702130917470a2a072a2703270a3407340a4307130937470a2a072a470a27073407320))).map Grid.toRows)
private def box27031_3_gram300_run0 : Option (Grid 12) := box27031_3_gram300_run0Rows.map Grid.ofRows
private theorem box27031_3_gram300_run0_eq : (box27031_3_gram296_right.bind (run row27031Orientation.signs 28 0x21a0a14021402130a4204297923142a032a0a370a2702130917470a2a072a2703270a3407340a4307130937470a2a072a470a27073407320)) = box27031_3_gram300_run0 := by decide +kernel

private theorem box27031_3_gram300_run : box27031_3_gram296_right.bind (run row27031Orientation.signs 28 0x21a0a14021402130a4204297923142a032a0a370a2702130917470a2a072a2703270a3407340a4307130937470a2a072a470a27073407320) = box27031_3_gram300_run0 :=
  box27031_3_gram300_run0_eq

def box27031_3_gram300 : Tree 12 := .close 28 0x21a0a14021402130a4204297923142a032a0a370a2702130917470a2a072a2703270a3407340a4307130937470a2a072a470a27073407320
private theorem box27031_3_gram300_checked : box27031_3_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram296_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram300_run (by decide +kernel)

def box27031_3_gram296 : Tree 12 := .split 0 0x0 0 7 (181710956565044) box27031_3_gram297 box27031_3_gram300
private theorem box27031_3_gram296_checked : box27031_3_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram294_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram296_run box27031_3_gram296_left_eq box27031_3_gram296_right_eq box27031_3_gram297_checked box27031_3_gram300_checked

def box27031_3_gram294 : Tree 12 := .split 3 0xa072a2707320 4 7 (-158156286363845) box27031_3_gram295 box27031_3_gram296
private theorem box27031_3_gram294_checked : box27031_3_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram272_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram294_run box27031_3_gram294_left_eq box27031_3_gram294_right_eq box27031_3_gram295_checked box27031_3_gram296_checked

def box27031_3_gram272 : Tree 12 := .split 0 0x0 0 7 (158156286363844) box27031_3_gram273 box27031_3_gram294
private theorem box27031_3_gram272_checked : box27031_3_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram226_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram272_run box27031_3_gram272_left_eq box27031_3_gram272_right_eq box27031_3_gram273_checked box27031_3_gram294_checked

def box27031_3_gram226 : Tree 12 := .split 2 0xa4977194 0 10 (-62473175381809) box27031_3_gram227 box27031_3_gram272
theorem box27031_3_gram226_checked : box27031_3_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram225_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram226_run box27031_3_gram226_left_eq box27031_3_gram226_right_eq box27031_3_gram227_checked box27031_3_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
