module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

/-! # Gram checks for row 27031 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_6_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram223_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_6_gram224_run0 : Option (Grid 12) := box27031_6_gram224_run0Rows.map Grid.ofRows
private theorem box27031_6_gram224_run0_eq : (box27031_6_gram223_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_6_gram224_run0 := by decide +kernel

private theorem box27031_6_gram224_run : box27031_6_gram223_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_6_gram224_run0 :=
  box27031_6_gram224_run0_eq

private def box27031_6_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram224_run0 0 0 0 10 (-64470224410969) false).map Grid.toRows)
private def box27031_6_gram224_left : Option (Grid 12) := box27031_6_gram224_leftRows.map Grid.ofRows
private theorem box27031_6_gram224_left_eq : splitChild? row27031Orientation.signs box27031_6_gram224_run0 0 0 0 10 (-64470224410969) false = box27031_6_gram224_left := by decide +kernel

private def box27031_6_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram224_run0 0 0 0 10 (-64470224410969) true).map Grid.toRows)
private def box27031_6_gram224_right : Option (Grid 12) := box27031_6_gram224_rightRows.map Grid.ofRows
private theorem box27031_6_gram224_right_eq : splitChild? row27031Orientation.signs box27031_6_gram224_run0 0 0 0 10 (-64470224410969) true = box27031_6_gram224_right := by decide +kernel

private def box27031_6_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram224_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_6_gram225_run0 : Option (Grid 12) := box27031_6_gram225_run0Rows.map Grid.ofRows
private theorem box27031_6_gram225_run0_eq : (box27031_6_gram224_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_6_gram225_run0 := by decide +kernel

private theorem box27031_6_gram225_run : box27031_6_gram224_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_6_gram225_run0 :=
  box27031_6_gram225_run0_eq

private def box27031_6_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram225_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27031_6_gram225_left : Option (Grid 12) := box27031_6_gram225_leftRows.map Grid.ofRows
private theorem box27031_6_gram225_left_eq : splitChild? row27031Orientation.signs box27031_6_gram225_run0 0 0 0 7 (159796477886776) false = box27031_6_gram225_left := by decide +kernel

private def box27031_6_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram225_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27031_6_gram225_right : Option (Grid 12) := box27031_6_gram225_rightRows.map Grid.ofRows
private theorem box27031_6_gram225_right_eq : splitChild? row27031Orientation.signs box27031_6_gram225_run0 0 0 0 7 (159796477886776) true = box27031_6_gram225_right := by decide +kernel

private def box27031_6_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram225_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_6_gram226_run0 : Option (Grid 12) := box27031_6_gram226_run0Rows.map Grid.ofRows
private theorem box27031_6_gram226_run0_eq : (box27031_6_gram225_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_6_gram226_run0 := by decide +kernel

private theorem box27031_6_gram226_run : box27031_6_gram225_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_6_gram226_run0 :=
  box27031_6_gram226_run0_eq

private def box27031_6_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram226_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram226_left : Option (Grid 12) := box27031_6_gram226_leftRows.map Grid.ofRows
private theorem box27031_6_gram226_left_eq : splitChild? row27031Orientation.signs box27031_6_gram226_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram226_left := by decide +kernel

private def box27031_6_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram226_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram226_right : Option (Grid 12) := box27031_6_gram226_rightRows.map Grid.ofRows
private theorem box27031_6_gram226_right_eq : splitChild? row27031Orientation.signs box27031_6_gram226_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram226_right := by decide +kernel

private def box27031_6_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram226_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_6_gram227_run0 : Option (Grid 12) := box27031_6_gram227_run0Rows.map Grid.ofRows
private theorem box27031_6_gram227_run0_eq : (box27031_6_gram226_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_6_gram227_run0 := by decide +kernel

private theorem box27031_6_gram227_run : box27031_6_gram226_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_6_gram227_run0 :=
  box27031_6_gram227_run0_eq

private def box27031_6_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram227_run0 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram227_left : Option (Grid 12) := box27031_6_gram227_leftRows.map Grid.ofRows
private theorem box27031_6_gram227_left_eq : splitChild? row27031Orientation.signs box27031_6_gram227_run0 0 0 0 10 (-88120842756982) false = box27031_6_gram227_left := by decide +kernel

private def box27031_6_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram227_run0 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram227_right : Option (Grid 12) := box27031_6_gram227_rightRows.map Grid.ofRows
private theorem box27031_6_gram227_right_eq : splitChild? row27031Orientation.signs box27031_6_gram227_run0 0 0 0 10 (-88120842756982) true = box27031_6_gram227_right := by decide +kernel

private def box27031_6_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram227_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_6_gram228_run0 : Option (Grid 12) := box27031_6_gram228_run0Rows.map Grid.ofRows
private theorem box27031_6_gram228_run0_eq : (box27031_6_gram227_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_6_gram228_run0 := by decide +kernel

private theorem box27031_6_gram228_run : box27031_6_gram227_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_6_gram228_run0 :=
  box27031_6_gram228_run0_eq

private def box27031_6_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram228_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram228_left : Option (Grid 12) := box27031_6_gram228_leftRows.map Grid.ofRows
private theorem box27031_6_gram228_left_eq : splitChild? row27031Orientation.signs box27031_6_gram228_run0 0 0 0 7 (136507749586643) false = box27031_6_gram228_left := by decide +kernel

private def box27031_6_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram228_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram228_right : Option (Grid 12) := box27031_6_gram228_rightRows.map Grid.ofRows
private theorem box27031_6_gram228_right_eq : splitChild? row27031Orientation.signs box27031_6_gram228_run0 0 0 0 7 (136507749586643) true = box27031_6_gram228_right := by decide +kernel

private def box27031_6_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram228_left.bind (run row27031Orientation.signs 9 0x423121304297a130a320917432a0a2707140))).map Grid.toRows)
private def box27031_6_gram229_run0 : Option (Grid 12) := box27031_6_gram229_run0Rows.map Grid.ofRows
private theorem box27031_6_gram229_run0_eq : (box27031_6_gram228_left.bind (run row27031Orientation.signs 9 0x423121304297a130a320917432a0a2707140)) = box27031_6_gram229_run0 := by decide +kernel

private theorem box27031_6_gram229_run : box27031_6_gram228_left.bind (run row27031Orientation.signs 9 0x423121304297a130a320917432a0a2707140) = box27031_6_gram229_run0 :=
  box27031_6_gram229_run0_eq

private def box27031_6_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram229_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram229_left : Option (Grid 12) := box27031_6_gram229_leftRows.map Grid.ofRows
private theorem box27031_6_gram229_left_eq : splitChild? row27031Orientation.signs box27031_6_gram229_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram229_left := by decide +kernel

private def box27031_6_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram229_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram229_right : Option (Grid 12) := box27031_6_gram229_rightRows.map Grid.ofRows
private theorem box27031_6_gram229_right_eq : splitChild? row27031Orientation.signs box27031_6_gram229_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram229_right := by decide +kernel

private def box27031_6_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram229_left.bind (run row27031Orientation.signs 13 0x90439372907292a1a97193419031917490719341719473407140))).map Grid.toRows)
private def box27031_6_gram230_run0 : Option (Grid 12) := box27031_6_gram230_run0Rows.map Grid.ofRows
private theorem box27031_6_gram230_run0_eq : (box27031_6_gram229_left.bind (run row27031Orientation.signs 13 0x90439372907292a1a97193419031917490719341719473407140)) = box27031_6_gram230_run0 := by decide +kernel

private theorem box27031_6_gram230_run : box27031_6_gram229_left.bind (run row27031Orientation.signs 13 0x90439372907292a1a97193419031917490719341719473407140) = box27031_6_gram230_run0 :=
  box27031_6_gram230_run0_eq

def box27031_6_gram230 : Tree 12 := .close 13 0x90439372907292a1a97193419031917490719341719473407140
private theorem box27031_6_gram230_checked : box27031_6_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram229_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram230_run (by decide +kernel)

private def box27031_6_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram229_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140))).map Grid.toRows)
private def box27031_6_gram231_run0 : Option (Grid 12) := box27031_6_gram231_run0Rows.map Grid.ofRows
private theorem box27031_6_gram231_run0_eq : (box27031_6_gram229_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140)) = box27031_6_gram231_run0 := by decide +kernel

private theorem box27031_6_gram231_run : box27031_6_gram229_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140) = box27031_6_gram231_run0 :=
  box27031_6_gram231_run0_eq

def box27031_6_gram231 : Tree 12 := .close 6 0x7240429792a1a97142707140
private theorem box27031_6_gram231_checked : box27031_6_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram229_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram231_run (by decide +kernel)

def box27031_6_gram229 : Tree 12 := .split 9 0x423121304297a130a320917432a0a2707140 4 7 (-183085206186910) box27031_6_gram230 box27031_6_gram231
private theorem box27031_6_gram229_checked : box27031_6_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram228_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram229_run box27031_6_gram229_left_eq box27031_6_gram229_right_eq box27031_6_gram230_checked box27031_6_gram231_checked

private def box27031_6_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram228_right.bind (run row27031Orientation.signs 20 0x214021303210429792a42143429792a1a971423132a0a430a1302130a3204297917432a0a2707140))).map Grid.toRows)
private def box27031_6_gram232_run0 : Option (Grid 12) := box27031_6_gram232_run0Rows.map Grid.ofRows
private theorem box27031_6_gram232_run0_eq : (box27031_6_gram228_right.bind (run row27031Orientation.signs 20 0x214021303210429792a42143429792a1a971423132a0a430a1302130a3204297917432a0a2707140)) = box27031_6_gram232_run0 := by decide +kernel

private theorem box27031_6_gram232_run : box27031_6_gram228_right.bind (run row27031Orientation.signs 20 0x214021303210429792a42143429792a1a971423132a0a430a1302130a3204297917432a0a2707140) = box27031_6_gram232_run0 :=
  box27031_6_gram232_run0_eq

def box27031_6_gram232 : Tree 12 := .close 20 0x214021303210429792a42143429792a1a971423132a0a430a1302130a3204297917432a0a2707140
private theorem box27031_6_gram232_checked : box27031_6_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram228_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram232_run (by decide +kernel)

def box27031_6_gram228 : Tree 12 := .split 1 0xa340 0 7 (136507749586643) box27031_6_gram229 box27031_6_gram232
private theorem box27031_6_gram228_checked : box27031_6_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram227_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram228_run box27031_6_gram228_left_eq box27031_6_gram228_right_eq box27031_6_gram229_checked box27031_6_gram232_checked

private def box27031_6_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram227_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_6_gram233_run0 : Option (Grid 12) := box27031_6_gram233_run0Rows.map Grid.ofRows
private theorem box27031_6_gram233_run0_eq : (box27031_6_gram227_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_6_gram233_run0 := by decide +kernel

private theorem box27031_6_gram233_run : box27031_6_gram227_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_6_gram233_run0 :=
  box27031_6_gram233_run0_eq

private def box27031_6_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram233_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram233_left : Option (Grid 12) := box27031_6_gram233_leftRows.map Grid.ofRows
private theorem box27031_6_gram233_left_eq : splitChild? row27031Orientation.signs box27031_6_gram233_run0 0 0 0 7 (136507749586643) false = box27031_6_gram233_left := by decide +kernel

private def box27031_6_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram233_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram233_right : Option (Grid 12) := box27031_6_gram233_rightRows.map Grid.ofRows
private theorem box27031_6_gram233_right_eq : splitChild? row27031Orientation.signs box27031_6_gram233_run0 0 0 0 7 (136507749586643) true = box27031_6_gram233_right := by decide +kernel

private def box27031_6_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram233_left.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_6_gram234_run0 : Option (Grid 12) := box27031_6_gram234_run0Rows.map Grid.ofRows
private theorem box27031_6_gram234_run0_eq : (box27031_6_gram233_left.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_6_gram234_run0 := by decide +kernel

private theorem box27031_6_gram234_run : box27031_6_gram233_left.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_6_gram234_run0 :=
  box27031_6_gram234_run0_eq

private def box27031_6_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram234_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram234_left : Option (Grid 12) := box27031_6_gram234_leftRows.map Grid.ofRows
private theorem box27031_6_gram234_left_eq : splitChild? row27031Orientation.signs box27031_6_gram234_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram234_left := by decide +kernel

private def box27031_6_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram234_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram234_right : Option (Grid 12) := box27031_6_gram234_rightRows.map Grid.ofRows
private theorem box27031_6_gram234_right_eq : splitChild? row27031Orientation.signs box27031_6_gram234_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram234_right := by decide +kernel

private def box27031_6_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram234_left.bind (run row27031Orientation.signs 15 0x90439372907292a1a97193419031a1309174907193417194917473407140))).map Grid.toRows)
private def box27031_6_gram235_run0 : Option (Grid 12) := box27031_6_gram235_run0Rows.map Grid.ofRows
private theorem box27031_6_gram235_run0_eq : (box27031_6_gram234_left.bind (run row27031Orientation.signs 15 0x90439372907292a1a97193419031a1309174907193417194917473407140)) = box27031_6_gram235_run0 := by decide +kernel

private theorem box27031_6_gram235_run : box27031_6_gram234_left.bind (run row27031Orientation.signs 15 0x90439372907292a1a97193419031a1309174907193417194917473407140) = box27031_6_gram235_run0 :=
  box27031_6_gram235_run0_eq

def box27031_6_gram235 : Tree 12 := .close 15 0x90439372907292a1a97193419031a1309174907193417194917473407140
private theorem box27031_6_gram235_checked : box27031_6_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram234_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram235_run (by decide +kernel)

private def box27031_6_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram234_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140))).map Grid.toRows)
private def box27031_6_gram236_run0 : Option (Grid 12) := box27031_6_gram236_run0Rows.map Grid.ofRows
private theorem box27031_6_gram236_run0_eq : (box27031_6_gram234_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140)) = box27031_6_gram236_run0 := by decide +kernel

private theorem box27031_6_gram236_run : box27031_6_gram234_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140) = box27031_6_gram236_run0 :=
  box27031_6_gram236_run0_eq

def box27031_6_gram236 : Tree 12 := .close 12 0x90439372907292a1a97190719341a1309174a37073407140
private theorem box27031_6_gram236_checked : box27031_6_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram234_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram236_run (by decide +kernel)

def box27031_6_gram234 : Tree 12 := .split 3 0x213032a0a270 4 7 (-183085206186910) box27031_6_gram235 box27031_6_gram236
private theorem box27031_6_gram234_checked : box27031_6_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram233_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram234_run box27031_6_gram234_left_eq box27031_6_gram234_right_eq box27031_6_gram235_checked box27031_6_gram236_checked

private def box27031_6_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram233_right.bind (run row27031Orientation.signs 11 0x92a7a971a1302130a320917432a0a270734071407320))).map Grid.toRows)
private def box27031_6_gram237_run0 : Option (Grid 12) := box27031_6_gram237_run0Rows.map Grid.ofRows
private theorem box27031_6_gram237_run0_eq : (box27031_6_gram233_right.bind (run row27031Orientation.signs 11 0x92a7a971a1302130a320917432a0a270734071407320)) = box27031_6_gram237_run0 := by decide +kernel

private theorem box27031_6_gram237_run : box27031_6_gram233_right.bind (run row27031Orientation.signs 11 0x92a7a971a1302130a320917432a0a270734071407320) = box27031_6_gram237_run0 :=
  box27031_6_gram237_run0_eq

private def box27031_6_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram237_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram237_left : Option (Grid 12) := box27031_6_gram237_leftRows.map Grid.ofRows
private theorem box27031_6_gram237_left_eq : splitChild? row27031Orientation.signs box27031_6_gram237_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram237_left := by decide +kernel

private def box27031_6_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram237_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram237_right : Option (Grid 12) := box27031_6_gram237_rightRows.map Grid.ofRows
private theorem box27031_6_gram237_right_eq : splitChild? row27031Orientation.signs box27031_6_gram237_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram237_right := by decide +kernel

private def box27031_6_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram237_left.bind (run row27031Orientation.signs 18 0x42104297219791749243937292a1a9719371423132a0a340a49742977194917473407140))).map Grid.toRows)
private def box27031_6_gram238_run0 : Option (Grid 12) := box27031_6_gram238_run0Rows.map Grid.ofRows
private theorem box27031_6_gram238_run0_eq : (box27031_6_gram237_left.bind (run row27031Orientation.signs 18 0x42104297219791749243937292a1a9719371423132a0a340a49742977194917473407140)) = box27031_6_gram238_run0 := by decide +kernel

private theorem box27031_6_gram238_run : box27031_6_gram237_left.bind (run row27031Orientation.signs 18 0x42104297219791749243937292a1a9719371423132a0a340a49742977194917473407140) = box27031_6_gram238_run0 :=
  box27031_6_gram238_run0_eq

def box27031_6_gram238 : Tree 12 := .close 18 0x42104297219791749243937292a1a9719371423132a0a340a49742977194917473407140
private theorem box27031_6_gram238_checked : box27031_6_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram237_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram238_run (by decide +kernel)

private def box27031_6_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram237_right.bind (run row27031Orientation.signs 13 0x90439372907292a1a9719071934132a0a340a420429791747140))).map Grid.toRows)
private def box27031_6_gram239_run0 : Option (Grid 12) := box27031_6_gram239_run0Rows.map Grid.ofRows
private theorem box27031_6_gram239_run0_eq : (box27031_6_gram237_right.bind (run row27031Orientation.signs 13 0x90439372907292a1a9719071934132a0a340a420429791747140)) = box27031_6_gram239_run0 := by decide +kernel

private theorem box27031_6_gram239_run : box27031_6_gram237_right.bind (run row27031Orientation.signs 13 0x90439372907292a1a9719071934132a0a340a420429791747140) = box27031_6_gram239_run0 :=
  box27031_6_gram239_run0_eq

def box27031_6_gram239 : Tree 12 := .close 13 0x90439372907292a1a9719071934132a0a340a420429791747140
private theorem box27031_6_gram239_checked : box27031_6_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram237_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram239_run (by decide +kernel)

def box27031_6_gram237 : Tree 12 := .split 11 0x92a7a971a1302130a320917432a0a270734071407320 4 7 (-183085206186910) box27031_6_gram238 box27031_6_gram239
private theorem box27031_6_gram237_checked : box27031_6_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram233_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram237_run box27031_6_gram237_left_eq box27031_6_gram237_right_eq box27031_6_gram238_checked box27031_6_gram239_checked

def box27031_6_gram233 : Tree 12 := .split 1 0xa340 0 7 (136507749586643) box27031_6_gram234 box27031_6_gram237
private theorem box27031_6_gram233_checked : box27031_6_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram227_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram233_run box27031_6_gram233_left_eq box27031_6_gram233_right_eq box27031_6_gram234_checked box27031_6_gram237_checked

def box27031_6_gram227 : Tree 12 := .split 2 0xa4977194 0 10 (-88120842756982) box27031_6_gram228 box27031_6_gram233
private theorem box27031_6_gram227_checked : box27031_6_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram226_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram227_run box27031_6_gram227_left_eq box27031_6_gram227_right_eq box27031_6_gram228_checked box27031_6_gram233_checked

private theorem box27031_6_gram240_run : box27031_6_gram226_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram226_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram226_right

private def box27031_6_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram226_right 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram240_left : Option (Grid 12) := box27031_6_gram240_leftRows.map Grid.ofRows
private theorem box27031_6_gram240_left_eq : splitChild? row27031Orientation.signs box27031_6_gram226_right 0 0 0 10 (-88120842756982) false = box27031_6_gram240_left := by decide +kernel

private def box27031_6_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram226_right 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram240_right : Option (Grid 12) := box27031_6_gram240_rightRows.map Grid.ofRows
private theorem box27031_6_gram240_right_eq : splitChild? row27031Orientation.signs box27031_6_gram226_right 0 0 0 10 (-88120842756982) true = box27031_6_gram240_right := by decide +kernel

private theorem box27031_6_gram241_run : box27031_6_gram240_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram240_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram240_left

private def box27031_6_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram240_left 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram241_left : Option (Grid 12) := box27031_6_gram241_leftRows.map Grid.ofRows
private theorem box27031_6_gram241_left_eq : splitChild? row27031Orientation.signs box27031_6_gram240_left 0 0 0 7 (136507749586643) false = box27031_6_gram241_left := by decide +kernel

private def box27031_6_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram240_left 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram241_right : Option (Grid 12) := box27031_6_gram241_rightRows.map Grid.ofRows
private theorem box27031_6_gram241_right_eq : splitChild? row27031Orientation.signs box27031_6_gram240_left 0 0 0 7 (136507749586643) true = box27031_6_gram241_right := by decide +kernel

private def box27031_6_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram241_left.bind (run row27031Orientation.signs 5 0xa4307130a32090a7a270))).map Grid.toRows)
private def box27031_6_gram242_run0 : Option (Grid 12) := box27031_6_gram242_run0Rows.map Grid.ofRows
private theorem box27031_6_gram242_run0_eq : (box27031_6_gram241_left.bind (run row27031Orientation.signs 5 0xa4307130a32090a7a270)) = box27031_6_gram242_run0 := by decide +kernel

private theorem box27031_6_gram242_run : box27031_6_gram241_left.bind (run row27031Orientation.signs 5 0xa4307130a32090a7a270) = box27031_6_gram242_run0 :=
  box27031_6_gram242_run0_eq

private def box27031_6_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram242_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram242_left : Option (Grid 12) := box27031_6_gram242_leftRows.map Grid.ofRows
private theorem box27031_6_gram242_left_eq : splitChild? row27031Orientation.signs box27031_6_gram242_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram242_left := by decide +kernel

private def box27031_6_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram242_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram242_right : Option (Grid 12) := box27031_6_gram242_rightRows.map Grid.ofRows
private theorem box27031_6_gram242_right_eq : splitChild? row27031Orientation.signs box27031_6_gram242_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram242_right := by decide +kernel

private def box27031_6_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram242_left.bind (run row27031Orientation.signs 19 0x908490748043907298a192a1a97184a0a14071402140719491748043804184a042a0a4707140))).map Grid.toRows)
private def box27031_6_gram243_run0 : Option (Grid 12) := box27031_6_gram243_run0Rows.map Grid.ofRows
private theorem box27031_6_gram243_run0_eq : (box27031_6_gram242_left.bind (run row27031Orientation.signs 19 0x908490748043907298a192a1a97184a0a14071402140719491748043804184a042a0a4707140)) = box27031_6_gram243_run0 := by decide +kernel

private theorem box27031_6_gram243_run : box27031_6_gram242_left.bind (run row27031Orientation.signs 19 0x908490748043907298a192a1a97184a0a14071402140719491748043804184a042a0a4707140) = box27031_6_gram243_run0 :=
  box27031_6_gram243_run0_eq

def box27031_6_gram243 : Tree 12 := .close 19 0x908490748043907298a192a1a97184a0a14071402140719491748043804184a042a0a4707140
private theorem box27031_6_gram243_checked : box27031_6_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram242_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram243_run (by decide +kernel)

private def box27031_6_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram242_right.bind (run row27031Orientation.signs 7 0x209792a490a4a974927442a0a470))).map Grid.toRows)
private def box27031_6_gram244_run0 : Option (Grid 12) := box27031_6_gram244_run0Rows.map Grid.ofRows
private theorem box27031_6_gram244_run0_eq : (box27031_6_gram242_right.bind (run row27031Orientation.signs 7 0x209792a490a4a974927442a0a470)) = box27031_6_gram244_run0 := by decide +kernel

private theorem box27031_6_gram244_run : box27031_6_gram242_right.bind (run row27031Orientation.signs 7 0x209792a490a4a974927442a0a470) = box27031_6_gram244_run0 :=
  box27031_6_gram244_run0_eq

def box27031_6_gram244 : Tree 12 := .close 7 0x209792a490a4a974927442a0a470
private theorem box27031_6_gram244_checked : box27031_6_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram242_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram244_run (by decide +kernel)

def box27031_6_gram242 : Tree 12 := .split 5 0xa4307130a32090a7a270 4 7 (-136507749586644) box27031_6_gram243 box27031_6_gram244
private theorem box27031_6_gram242_checked : box27031_6_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram241_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram242_run box27031_6_gram242_left_eq box27031_6_gram242_right_eq box27031_6_gram243_checked box27031_6_gram244_checked

private def box27031_6_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram241_right.bind (run row27031Orientation.signs 19 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320))).map Grid.toRows)
private def box27031_6_gram245_run0 : Option (Grid 12) := box27031_6_gram245_run0Rows.map Grid.ofRows
private theorem box27031_6_gram245_run0_eq : (box27031_6_gram241_right.bind (run row27031Orientation.signs 19 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320)) = box27031_6_gram245_run0 := by decide +kernel

private theorem box27031_6_gram245_run : box27031_6_gram241_right.bind (run row27031Orientation.signs 19 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320) = box27031_6_gram245_run0 :=
  box27031_6_gram245_run0_eq

def box27031_6_gram245 : Tree 12 := .close 19 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320
private theorem box27031_6_gram245_checked : box27031_6_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram241_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram245_run (by decide +kernel)

def box27031_6_gram241 : Tree 12 := .split 0 0x0 0 7 (136507749586643) box27031_6_gram242 box27031_6_gram245
private theorem box27031_6_gram241_checked : box27031_6_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram240_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram241_run box27031_6_gram241_left_eq box27031_6_gram241_right_eq box27031_6_gram242_checked box27031_6_gram245_checked

private def box27031_6_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram240_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram246_run0 : Option (Grid 12) := box27031_6_gram246_run0Rows.map Grid.ofRows
private theorem box27031_6_gram246_run0_eq : (box27031_6_gram240_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram246_run0 := by decide +kernel

private theorem box27031_6_gram246_run : box27031_6_gram240_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram246_run0 :=
  box27031_6_gram246_run0_eq

private def box27031_6_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram246_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram246_left : Option (Grid 12) := box27031_6_gram246_leftRows.map Grid.ofRows
private theorem box27031_6_gram246_left_eq : splitChild? row27031Orientation.signs box27031_6_gram246_run0 0 0 0 7 (136507749586643) false = box27031_6_gram246_left := by decide +kernel

private def box27031_6_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram246_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram246_right : Option (Grid 12) := box27031_6_gram246_rightRows.map Grid.ofRows
private theorem box27031_6_gram246_right_eq : splitChild? row27031Orientation.signs box27031_6_gram246_run0 0 0 0 7 (136507749586643) true = box27031_6_gram246_right := by decide +kernel

private def box27031_6_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram246_left.bind (run row27031Orientation.signs 3 0x91747130a270))).map Grid.toRows)
private def box27031_6_gram247_run0 : Option (Grid 12) := box27031_6_gram247_run0Rows.map Grid.ofRows
private theorem box27031_6_gram247_run0_eq : (box27031_6_gram246_left.bind (run row27031Orientation.signs 3 0x91747130a270)) = box27031_6_gram247_run0 := by decide +kernel

private theorem box27031_6_gram247_run : box27031_6_gram246_left.bind (run row27031Orientation.signs 3 0x91747130a270) = box27031_6_gram247_run0 :=
  box27031_6_gram247_run0_eq

private def box27031_6_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram247_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram247_left : Option (Grid 12) := box27031_6_gram247_leftRows.map Grid.ofRows
private theorem box27031_6_gram247_left_eq : splitChild? row27031Orientation.signs box27031_6_gram247_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram247_left := by decide +kernel

private def box27031_6_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram247_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram247_right : Option (Grid 12) := box27031_6_gram247_rightRows.map Grid.ofRows
private theorem box27031_6_gram247_right_eq : splitChild? row27031Orientation.signs box27031_6_gram247_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram247_right := by decide +kernel

private def box27031_6_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram247_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_6_gram248_run0 : Option (Grid 12) := box27031_6_gram248_run0Rows.map Grid.ofRows
private theorem box27031_6_gram248_run0_eq : (box27031_6_gram247_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_6_gram248_run0 := by decide +kernel

private theorem box27031_6_gram248_run : box27031_6_gram247_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_6_gram248_run0 :=
  box27031_6_gram248_run0_eq

def box27031_6_gram248 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_6_gram248_checked : box27031_6_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram247_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram248_run (by decide +kernel)

private def box27031_6_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram247_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140))).map Grid.toRows)
private def box27031_6_gram249_run0 : Option (Grid 12) := box27031_6_gram249_run0Rows.map Grid.ofRows
private theorem box27031_6_gram249_run0_eq : (box27031_6_gram247_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140)) = box27031_6_gram249_run0 := by decide +kernel

private theorem box27031_6_gram249_run : box27031_6_gram247_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140) = box27031_6_gram249_run0 :=
  box27031_6_gram249_run0_eq

def box27031_6_gram249 : Tree 12 := .close 9 0x209792a490a4a9749274907142a0a4707140
private theorem box27031_6_gram249_checked : box27031_6_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram247_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram249_run (by decide +kernel)

def box27031_6_gram247 : Tree 12 := .split 3 0x91747130a270 4 7 (-136507749586644) box27031_6_gram248 box27031_6_gram249
private theorem box27031_6_gram247_checked : box27031_6_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram246_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram247_run box27031_6_gram247_left_eq box27031_6_gram247_right_eq box27031_6_gram248_checked box27031_6_gram249_checked

private def box27031_6_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram246_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1402140917442a0a470a4307130a370a27073407320))).map Grid.toRows)
private def box27031_6_gram250_run0 : Option (Grid 12) := box27031_6_gram250_run0Rows.map Grid.ofRows
private theorem box27031_6_gram250_run0_eq : (box27031_6_gram246_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1402140917442a0a470a4307130a370a27073407320)) = box27031_6_gram250_run0 := by decide +kernel

private theorem box27031_6_gram250_run : box27031_6_gram246_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1402140917442a0a470a4307130a370a27073407320) = box27031_6_gram250_run0 :=
  box27031_6_gram250_run0_eq

def box27031_6_gram250 : Tree 12 := .close 14 0x429792a1a971a1402140917442a0a470a4307130a370a27073407320
private theorem box27031_6_gram250_checked : box27031_6_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram246_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram250_run (by decide +kernel)

def box27031_6_gram246 : Tree 12 := .split 1 0xa430 0 7 (136507749586643) box27031_6_gram247 box27031_6_gram250
private theorem box27031_6_gram246_checked : box27031_6_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram240_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram246_run box27031_6_gram246_left_eq box27031_6_gram246_right_eq box27031_6_gram247_checked box27031_6_gram250_checked

def box27031_6_gram240 : Tree 12 := .split 0 0x0 0 10 (-88120842756982) box27031_6_gram241 box27031_6_gram246
private theorem box27031_6_gram240_checked : box27031_6_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram226_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram240_run box27031_6_gram240_left_eq box27031_6_gram240_right_eq box27031_6_gram241_checked box27031_6_gram246_checked

def box27031_6_gram226 : Tree 12 := .split 1 0x7340 4 7 (-159796477886777) box27031_6_gram227 box27031_6_gram240
private theorem box27031_6_gram226_checked : box27031_6_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram225_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram226_run box27031_6_gram226_left_eq box27031_6_gram226_right_eq box27031_6_gram227_checked box27031_6_gram240_checked

private def box27031_6_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram225_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_6_gram251_run0 : Option (Grid 12) := box27031_6_gram251_run0Rows.map Grid.ofRows
private theorem box27031_6_gram251_run0_eq : (box27031_6_gram225_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_6_gram251_run0 := by decide +kernel

private theorem box27031_6_gram251_run : box27031_6_gram225_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_6_gram251_run0 :=
  box27031_6_gram251_run0_eq

private def box27031_6_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram251_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram251_left : Option (Grid 12) := box27031_6_gram251_leftRows.map Grid.ofRows
private theorem box27031_6_gram251_left_eq : splitChild? row27031Orientation.signs box27031_6_gram251_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram251_left := by decide +kernel

private def box27031_6_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram251_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram251_right : Option (Grid 12) := box27031_6_gram251_rightRows.map Grid.ofRows
private theorem box27031_6_gram251_right_eq : splitChild? row27031Orientation.signs box27031_6_gram251_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram251_right := by decide +kernel

private def box27031_6_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram251_left.bind (run row27031Orientation.signs 32 0x21402130421032104297219791747431423192a0713090727032a9719071327073407130213092a7429791747032a971743132a0a2707340713091747032743132707340713070323270a3407340a4977194703232707340))).map Grid.toRows)
private def box27031_6_gram252_run0 : Option (Grid 12) := box27031_6_gram252_run0Rows.map Grid.ofRows
private theorem box27031_6_gram252_run0_eq : (box27031_6_gram251_left.bind (run row27031Orientation.signs 32 0x21402130421032104297219791747431423192a0713090727032a9719071327073407130213092a7429791747032a971743132a0a2707340713091747032743132707340713070323270a3407340a4977194703232707340)) = box27031_6_gram252_run0 := by decide +kernel

private def box27031_6_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram252_run0.bind (run row27031Orientation.signs 12 0x21402130421032104297219791747431423192a071309072))).map Grid.toRows)
private def box27031_6_gram252_run32 : Option (Grid 12) := box27031_6_gram252_run32Rows.map Grid.ofRows
private theorem box27031_6_gram252_run32_eq : (box27031_6_gram252_run0.bind (run row27031Orientation.signs 12 0x21402130421032104297219791747431423192a071309072)) = box27031_6_gram252_run32 := by decide +kernel

private theorem box27031_6_gram252_run : box27031_6_gram251_left.bind (run row27031Orientation.signs 44 0x21402130421032104297219791747431423192a0713090727032a9719071327073407130213092a7429791747032a971743132a0a2707340713091747032743132707340713070323270a3407340a4977194703232707340) = box27031_6_gram252_run32 :=
  run_from_eq row27031Orientation.signs 32 12 0x21402130421032104297219791747431423192a0713090727032a9719071327073407130213092a7429791747032a971743132a0a2707340713091747032743132707340713070323270a3407340a4977194703232707340 box27031_6_gram252_run0_eq (box27031_6_gram252_run32_eq)

def box27031_6_gram252 : Tree 12 := .close 44 0x21402130421032104297219791747431423192a0713090727032a9719071327073407130213092a7429791747032a971743132a0a2707340713091747032743132707340713070323270a3407340a4977194703232707340
private theorem box27031_6_gram252_checked : box27031_6_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram251_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram252_run (by decide +kernel)

private theorem box27031_6_gram253_run : box27031_6_gram251_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram251_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram251_right

private def box27031_6_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram251_right 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram253_left : Option (Grid 12) := box27031_6_gram253_leftRows.map Grid.ofRows
private theorem box27031_6_gram253_left_eq : splitChild? row27031Orientation.signs box27031_6_gram251_right 0 0 0 10 (-88120842756982) false = box27031_6_gram253_left := by decide +kernel

private def box27031_6_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram251_right 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram253_right : Option (Grid 12) := box27031_6_gram253_rightRows.map Grid.ofRows
private theorem box27031_6_gram253_right_eq : splitChild? row27031Orientation.signs box27031_6_gram251_right 0 0 0 10 (-88120842756982) true = box27031_6_gram253_right := by decide +kernel

private def box27031_6_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram253_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_6_gram254_run0 : Option (Grid 12) := box27031_6_gram254_run0Rows.map Grid.ofRows
private theorem box27031_6_gram254_run0_eq : (box27031_6_gram253_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_6_gram254_run0 := by decide +kernel

private theorem box27031_6_gram254_run : box27031_6_gram253_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_6_gram254_run0 :=
  box27031_6_gram254_run0_eq

private def box27031_6_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram254_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram254_left : Option (Grid 12) := box27031_6_gram254_leftRows.map Grid.ofRows
private theorem box27031_6_gram254_left_eq : splitChild? row27031Orientation.signs box27031_6_gram254_run0 0 0 0 7 (183085206186909) false = box27031_6_gram254_left := by decide +kernel

private def box27031_6_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram254_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram254_right : Option (Grid 12) := box27031_6_gram254_rightRows.map Grid.ofRows
private theorem box27031_6_gram254_right_eq : splitChild? row27031Orientation.signs box27031_6_gram254_run0 0 0 0 7 (183085206186909) true = box27031_6_gram254_right := by decide +kernel

private def box27031_6_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram254_left.bind (run row27031Orientation.signs 9 0xa430a1302130a320917432a0a370a2707140))).map Grid.toRows)
private def box27031_6_gram255_run0 : Option (Grid 12) := box27031_6_gram255_run0Rows.map Grid.ofRows
private theorem box27031_6_gram255_run0_eq : (box27031_6_gram254_left.bind (run row27031Orientation.signs 9 0xa430a1302130a320917432a0a370a2707140)) = box27031_6_gram255_run0 := by decide +kernel

private theorem box27031_6_gram255_run : box27031_6_gram254_left.bind (run row27031Orientation.signs 9 0xa430a1302130a320917432a0a370a2707140) = box27031_6_gram255_run0 :=
  box27031_6_gram255_run0_eq

private def box27031_6_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram255_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram255_left : Option (Grid 12) := box27031_6_gram255_leftRows.map Grid.ofRows
private theorem box27031_6_gram255_left_eq : splitChild? row27031Orientation.signs box27031_6_gram255_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram255_left := by decide +kernel

private def box27031_6_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram255_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram255_right : Option (Grid 12) := box27031_6_gram255_rightRows.map Grid.ofRows
private theorem box27031_6_gram255_right_eq : splitChild? row27031Orientation.signs box27031_6_gram255_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram255_right := by decide +kernel

private def box27031_6_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram255_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140))).map Grid.toRows)
private def box27031_6_gram256_run0 : Option (Grid 12) := box27031_6_gram256_run0Rows.map Grid.ofRows
private theorem box27031_6_gram256_run0_eq : (box27031_6_gram255_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140)) = box27031_6_gram256_run0 := by decide +kernel

private theorem box27031_6_gram256_run : box27031_6_gram255_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140) = box27031_6_gram256_run0 :=
  box27031_6_gram256_run0_eq

def box27031_6_gram256 : Tree 12 := .close 13 0x432121402130429792a1a97142a032a0a340a497719491747140
private theorem box27031_6_gram256_checked : box27031_6_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram255_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram256_run (by decide +kernel)

private def box27031_6_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram255_right.bind (run row27031Orientation.signs 7 0x7240429792a1a97142a0a4707140))).map Grid.toRows)
private def box27031_6_gram257_run0 : Option (Grid 12) := box27031_6_gram257_run0Rows.map Grid.ofRows
private theorem box27031_6_gram257_run0_eq : (box27031_6_gram255_right.bind (run row27031Orientation.signs 7 0x7240429792a1a97142a0a4707140)) = box27031_6_gram257_run0 := by decide +kernel

private theorem box27031_6_gram257_run : box27031_6_gram255_right.bind (run row27031Orientation.signs 7 0x7240429792a1a97142a0a4707140) = box27031_6_gram257_run0 :=
  box27031_6_gram257_run0_eq

def box27031_6_gram257 : Tree 12 := .close 7 0x7240429792a1a97142a0a4707140
private theorem box27031_6_gram257_checked : box27031_6_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram255_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram257_run (by decide +kernel)

def box27031_6_gram255 : Tree 12 := .split 9 0xa430a1302130a320917432a0a370a2707140 4 7 (-136507749586644) box27031_6_gram256 box27031_6_gram257
private theorem box27031_6_gram255_checked : box27031_6_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram254_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram255_run box27031_6_gram255_left_eq box27031_6_gram255_right_eq box27031_6_gram256_checked box27031_6_gram257_checked

private def box27031_6_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram254_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320))).map Grid.toRows)
private def box27031_6_gram258_run0 : Option (Grid 12) := box27031_6_gram258_run0Rows.map Grid.ofRows
private theorem box27031_6_gram258_run0_eq : (box27031_6_gram254_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320)) = box27031_6_gram258_run0 := by decide +kernel

private theorem box27031_6_gram258_run : box27031_6_gram254_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320) = box27031_6_gram258_run0 :=
  box27031_6_gram258_run0_eq

private def box27031_6_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram258_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram258_left : Option (Grid 12) := box27031_6_gram258_leftRows.map Grid.ofRows
private theorem box27031_6_gram258_left_eq : splitChild? row27031Orientation.signs box27031_6_gram258_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram258_left := by decide +kernel

private def box27031_6_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram258_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram258_right : Option (Grid 12) := box27031_6_gram258_rightRows.map Grid.ofRows
private theorem box27031_6_gram258_right_eq : splitChild? row27031Orientation.signs box27031_6_gram258_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram258_right := by decide +kernel

private def box27031_6_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram258_left.bind (run row27031Orientation.signs 18 0x904393729072703292719231327073407130213071949374917471437032327073407140))).map Grid.toRows)
private def box27031_6_gram259_run0 : Option (Grid 12) := box27031_6_gram259_run0Rows.map Grid.ofRows
private theorem box27031_6_gram259_run0_eq : (box27031_6_gram258_left.bind (run row27031Orientation.signs 18 0x904393729072703292719231327073407130213071949374917471437032327073407140)) = box27031_6_gram259_run0 := by decide +kernel

private theorem box27031_6_gram259_run : box27031_6_gram258_left.bind (run row27031Orientation.signs 18 0x904393729072703292719231327073407130213071949374917471437032327073407140) = box27031_6_gram259_run0 :=
  box27031_6_gram259_run0_eq

def box27031_6_gram259 : Tree 12 := .close 18 0x904393729072703292719231327073407130213071949374917471437032327073407140
private theorem box27031_6_gram259_checked : box27031_6_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram258_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram259_run (by decide +kernel)

private def box27031_6_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram258_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140))).map Grid.toRows)
private def box27031_6_gram260_run0 : Option (Grid 12) := box27031_6_gram260_run0Rows.map Grid.ofRows
private theorem box27031_6_gram260_run0_eq : (box27031_6_gram258_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140)) = box27031_6_gram260_run0 := by decide +kernel

private theorem box27031_6_gram260_run : box27031_6_gram258_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140) = box27031_6_gram260_run0 :=
  box27031_6_gram260_run0_eq

def box27031_6_gram260 : Tree 12 := .close 7 0x42104297219792a1a97191747140
private theorem box27031_6_gram260_checked : box27031_6_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram258_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram260_run (by decide +kernel)

def box27031_6_gram258 : Tree 12 := .split 9 0x42a0a430a1302130a320a270327073407320 4 7 (-136507749586644) box27031_6_gram259 box27031_6_gram260
private theorem box27031_6_gram258_checked : box27031_6_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram254_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram258_run box27031_6_gram258_left_eq box27031_6_gram258_right_eq box27031_6_gram259_checked box27031_6_gram260_checked

def box27031_6_gram254 : Tree 12 := .split 1 0xa310 0 7 (183085206186909) box27031_6_gram255 box27031_6_gram258
private theorem box27031_6_gram254_checked : box27031_6_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram253_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram254_run box27031_6_gram254_left_eq box27031_6_gram254_right_eq box27031_6_gram255_checked box27031_6_gram258_checked

private def box27031_6_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram253_right.bind (run row27031Orientation.signs 3 0x423032a0a270))).map Grid.toRows)
private def box27031_6_gram261_run0 : Option (Grid 12) := box27031_6_gram261_run0Rows.map Grid.ofRows
private theorem box27031_6_gram261_run0_eq : (box27031_6_gram253_right.bind (run row27031Orientation.signs 3 0x423032a0a270)) = box27031_6_gram261_run0 := by decide +kernel

private theorem box27031_6_gram261_run : box27031_6_gram253_right.bind (run row27031Orientation.signs 3 0x423032a0a270) = box27031_6_gram261_run0 :=
  box27031_6_gram261_run0_eq

private def box27031_6_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram261_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram261_left : Option (Grid 12) := box27031_6_gram261_leftRows.map Grid.ofRows
private theorem box27031_6_gram261_left_eq : splitChild? row27031Orientation.signs box27031_6_gram261_run0 0 0 0 7 (183085206186909) false = box27031_6_gram261_left := by decide +kernel

private def box27031_6_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram261_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram261_right : Option (Grid 12) := box27031_6_gram261_rightRows.map Grid.ofRows
private theorem box27031_6_gram261_right_eq : splitChild? row27031Orientation.signs box27031_6_gram261_run0 0 0 0 7 (183085206186909) true = box27031_6_gram261_right := by decide +kernel

private def box27031_6_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram261_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_6_gram262_run0 : Option (Grid 12) := box27031_6_gram262_run0Rows.map Grid.ofRows
private theorem box27031_6_gram262_run0_eq : (box27031_6_gram261_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_6_gram262_run0 := by decide +kernel

private theorem box27031_6_gram262_run : box27031_6_gram261_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_6_gram262_run0 :=
  box27031_6_gram262_run0_eq

private def box27031_6_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram262_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram262_left : Option (Grid 12) := box27031_6_gram262_leftRows.map Grid.ofRows
private theorem box27031_6_gram262_left_eq : splitChild? row27031Orientation.signs box27031_6_gram262_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram262_left := by decide +kernel

private def box27031_6_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram262_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram262_right : Option (Grid 12) := box27031_6_gram262_rightRows.map Grid.ofRows
private theorem box27031_6_gram262_right_eq : splitChild? row27031Orientation.signs box27031_6_gram262_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram262_right := by decide +kernel

private def box27031_6_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram262_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a97142312130917432a0a3407194a4707140))).map Grid.toRows)
private def box27031_6_gram263_run0 : Option (Grid 12) := box27031_6_gram263_run0Rows.map Grid.ofRows
private theorem box27031_6_gram263_run0_eq : (box27031_6_gram262_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a97142312130917432a0a3407194a4707140)) = box27031_6_gram263_run0 := by decide +kernel

private theorem box27031_6_gram263_run : box27031_6_gram262_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a97142312130917432a0a3407194a4707140) = box27031_6_gram263_run0 :=
  box27031_6_gram263_run0_eq

def box27031_6_gram263 : Tree 12 := .close 13 0x42104297219792a1a97142312130917432a0a3407194a4707140
private theorem box27031_6_gram263_checked : box27031_6_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram262_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram263_run (by decide +kernel)

private def box27031_6_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram262_right.bind (run row27031Orientation.signs 13 0xa0949074907292a1a971a470a430a13021309174a37073407140))).map Grid.toRows)
private def box27031_6_gram264_run0 : Option (Grid 12) := box27031_6_gram264_run0Rows.map Grid.ofRows
private theorem box27031_6_gram264_run0_eq : (box27031_6_gram262_right.bind (run row27031Orientation.signs 13 0xa0949074907292a1a971a470a430a13021309174a37073407140)) = box27031_6_gram264_run0 := by decide +kernel

private theorem box27031_6_gram264_run : box27031_6_gram262_right.bind (run row27031Orientation.signs 13 0xa0949074907292a1a971a470a430a13021309174a37073407140) = box27031_6_gram264_run0 :=
  box27031_6_gram264_run0_eq

def box27031_6_gram264 : Tree 12 := .close 13 0xa0949074907292a1a971a470a430a13021309174a37073407140
private theorem box27031_6_gram264_checked : box27031_6_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram262_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram264_run (by decide +kernel)

def box27031_6_gram262 : Tree 12 := .split 1 0xa270 4 7 (-136507749586644) box27031_6_gram263 box27031_6_gram264
private theorem box27031_6_gram262_checked : box27031_6_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram261_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram262_run box27031_6_gram262_left_eq box27031_6_gram262_right_eq box27031_6_gram263_checked box27031_6_gram264_checked

private def box27031_6_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram261_right.bind (run row27031Orientation.signs 7 0x4231213032a0a270a340a4707320))).map Grid.toRows)
private def box27031_6_gram265_run0 : Option (Grid 12) := box27031_6_gram265_run0Rows.map Grid.ofRows
private theorem box27031_6_gram265_run0_eq : (box27031_6_gram261_right.bind (run row27031Orientation.signs 7 0x4231213032a0a270a340a4707320)) = box27031_6_gram265_run0 := by decide +kernel

private theorem box27031_6_gram265_run : box27031_6_gram261_right.bind (run row27031Orientation.signs 7 0x4231213032a0a270a340a4707320) = box27031_6_gram265_run0 :=
  box27031_6_gram265_run0_eq

private def box27031_6_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram265_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram265_left : Option (Grid 12) := box27031_6_gram265_leftRows.map Grid.ofRows
private theorem box27031_6_gram265_left_eq : splitChild? row27031Orientation.signs box27031_6_gram265_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram265_left := by decide +kernel

private def box27031_6_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram265_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram265_right : Option (Grid 12) := box27031_6_gram265_rightRows.map Grid.ofRows
private theorem box27031_6_gram265_right_eq : splitChild? row27031Orientation.signs box27031_6_gram265_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram265_right := by decide +kernel

private def box27031_6_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram265_left.bind (run row27031Orientation.signs 16 0x90439372907270329271923132a0a34073409374917471437032a47073407140))).map Grid.toRows)
private def box27031_6_gram266_run0 : Option (Grid 12) := box27031_6_gram266_run0Rows.map Grid.ofRows
private theorem box27031_6_gram266_run0_eq : (box27031_6_gram265_left.bind (run row27031Orientation.signs 16 0x90439372907270329271923132a0a34073409374917471437032a47073407140)) = box27031_6_gram266_run0 := by decide +kernel

private theorem box27031_6_gram266_run : box27031_6_gram265_left.bind (run row27031Orientation.signs 16 0x90439372907270329271923132a0a34073409374917471437032a47073407140) = box27031_6_gram266_run0 :=
  box27031_6_gram266_run0_eq

def box27031_6_gram266 : Tree 12 := .close 16 0x90439372907270329271923132a0a34073409374917471437032a47073407140
private theorem box27031_6_gram266_checked : box27031_6_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram265_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram266_run (by decide +kernel)

private def box27031_6_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram265_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140))).map Grid.toRows)
private def box27031_6_gram267_run0 : Option (Grid 12) := box27031_6_gram267_run0Rows.map Grid.ofRows
private theorem box27031_6_gram267_run0_eq : (box27031_6_gram265_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140)) = box27031_6_gram267_run0 := by decide +kernel

private theorem box27031_6_gram267_run : box27031_6_gram265_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140) = box27031_6_gram267_run0 :=
  box27031_6_gram267_run0_eq

def box27031_6_gram267 : Tree 12 := .close 7 0x4210429721979231937491747140
private theorem box27031_6_gram267_checked : box27031_6_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram265_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram267_run (by decide +kernel)

def box27031_6_gram265 : Tree 12 := .split 7 0x4231213032a0a270a340a4707320 4 7 (-136507749586644) box27031_6_gram266 box27031_6_gram267
private theorem box27031_6_gram265_checked : box27031_6_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram261_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram265_run box27031_6_gram265_left_eq box27031_6_gram265_right_eq box27031_6_gram266_checked box27031_6_gram267_checked

def box27031_6_gram261 : Tree 12 := .split 3 0x423032a0a270 0 7 (183085206186909) box27031_6_gram262 box27031_6_gram265
private theorem box27031_6_gram261_checked : box27031_6_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram253_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram261_run box27031_6_gram261_left_eq box27031_6_gram261_right_eq box27031_6_gram262_checked box27031_6_gram265_checked

def box27031_6_gram253 : Tree 12 := .split 0 0x0 0 10 (-88120842756982) box27031_6_gram254 box27031_6_gram261
private theorem box27031_6_gram253_checked : box27031_6_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram251_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram253_run box27031_6_gram253_left_eq box27031_6_gram253_right_eq box27031_6_gram254_checked box27031_6_gram261_checked

def box27031_6_gram251 : Tree 12 := .split 1 0x7320 4 7 (-159796477886777) box27031_6_gram252 box27031_6_gram253
private theorem box27031_6_gram251_checked : box27031_6_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram225_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram251_run box27031_6_gram251_left_eq box27031_6_gram251_right_eq box27031_6_gram252_checked box27031_6_gram253_checked

def box27031_6_gram225 : Tree 12 := .split 1 0xa130 0 7 (159796477886776) box27031_6_gram226 box27031_6_gram251
private theorem box27031_6_gram225_checked : box27031_6_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram224_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram225_run box27031_6_gram225_left_eq box27031_6_gram225_right_eq box27031_6_gram226_checked box27031_6_gram251_checked

private theorem box27031_6_gram268_run : box27031_6_gram224_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram224_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram224_right

private def box27031_6_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram224_right 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27031_6_gram268_left : Option (Grid 12) := box27031_6_gram268_leftRows.map Grid.ofRows
private theorem box27031_6_gram268_left_eq : splitChild? row27031Orientation.signs box27031_6_gram224_right 0 0 0 7 (159796477886776) false = box27031_6_gram268_left := by decide +kernel

private def box27031_6_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram224_right 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27031_6_gram268_right : Option (Grid 12) := box27031_6_gram268_rightRows.map Grid.ofRows
private theorem box27031_6_gram268_right_eq : splitChild? row27031Orientation.signs box27031_6_gram224_right 0 0 0 7 (159796477886776) true = box27031_6_gram268_right := by decide +kernel

private theorem box27031_6_gram269_run : box27031_6_gram268_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram268_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram268_left

private def box27031_6_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram268_left 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram269_left : Option (Grid 12) := box27031_6_gram269_leftRows.map Grid.ofRows
private theorem box27031_6_gram269_left_eq : splitChild? row27031Orientation.signs box27031_6_gram268_left 0 0 4 7 (-159796477886777) false = box27031_6_gram269_left := by decide +kernel

private def box27031_6_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram268_left 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram269_right : Option (Grid 12) := box27031_6_gram269_rightRows.map Grid.ofRows
private theorem box27031_6_gram269_right_eq : splitChild? row27031Orientation.signs box27031_6_gram268_left 0 0 4 7 (-159796477886777) true = box27031_6_gram269_right := by decide +kernel

private def box27031_6_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram269_left.bind (run row27031Orientation.signs 3 0xa49742977194))).map Grid.toRows)
private def box27031_6_gram270_run0 : Option (Grid 12) := box27031_6_gram270_run0Rows.map Grid.ofRows
private theorem box27031_6_gram270_run0_eq : (box27031_6_gram269_left.bind (run row27031Orientation.signs 3 0xa49742977194)) = box27031_6_gram270_run0 := by decide +kernel

private theorem box27031_6_gram270_run : box27031_6_gram269_left.bind (run row27031Orientation.signs 3 0xa49742977194) = box27031_6_gram270_run0 :=
  box27031_6_gram270_run0_eq

private def box27031_6_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram270_run0 0 0 0 10 (-40819606064957) false).map Grid.toRows)
private def box27031_6_gram270_left : Option (Grid 12) := box27031_6_gram270_leftRows.map Grid.ofRows
private theorem box27031_6_gram270_left_eq : splitChild? row27031Orientation.signs box27031_6_gram270_run0 0 0 0 10 (-40819606064957) false = box27031_6_gram270_left := by decide +kernel

private def box27031_6_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram270_run0 0 0 0 10 (-40819606064957) true).map Grid.toRows)
private def box27031_6_gram270_right : Option (Grid 12) := box27031_6_gram270_rightRows.map Grid.ofRows
private theorem box27031_6_gram270_right_eq : splitChild? row27031Orientation.signs box27031_6_gram270_run0 0 0 0 10 (-40819606064957) true = box27031_6_gram270_right := by decide +kernel

private def box27031_6_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram270_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_6_gram271_run0 : Option (Grid 12) := box27031_6_gram271_run0Rows.map Grid.ofRows
private theorem box27031_6_gram271_run0_eq : (box27031_6_gram270_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_6_gram271_run0 := by decide +kernel

private theorem box27031_6_gram271_run : box27031_6_gram270_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_6_gram271_run0 :=
  box27031_6_gram271_run0_eq

private def box27031_6_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram271_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram271_left : Option (Grid 12) := box27031_6_gram271_leftRows.map Grid.ofRows
private theorem box27031_6_gram271_left_eq : splitChild? row27031Orientation.signs box27031_6_gram271_run0 0 0 0 7 (136507749586643) false = box27031_6_gram271_left := by decide +kernel

private def box27031_6_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram271_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram271_right : Option (Grid 12) := box27031_6_gram271_rightRows.map Grid.ofRows
private theorem box27031_6_gram271_right_eq : splitChild? row27031Orientation.signs box27031_6_gram271_run0 0 0 0 7 (136507749586643) true = box27031_6_gram271_right := by decide +kernel

private def box27031_6_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram271_left.bind (run row27031Orientation.signs 3 0x90a79072a270))).map Grid.toRows)
private def box27031_6_gram272_run0 : Option (Grid 12) := box27031_6_gram272_run0Rows.map Grid.ofRows
private theorem box27031_6_gram272_run0_eq : (box27031_6_gram271_left.bind (run row27031Orientation.signs 3 0x90a79072a270)) = box27031_6_gram272_run0 := by decide +kernel

private theorem box27031_6_gram272_run : box27031_6_gram271_left.bind (run row27031Orientation.signs 3 0x90a79072a270) = box27031_6_gram272_run0 :=
  box27031_6_gram272_run0_eq

private def box27031_6_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram272_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram272_left : Option (Grid 12) := box27031_6_gram272_leftRows.map Grid.ofRows
private theorem box27031_6_gram272_left_eq : splitChild? row27031Orientation.signs box27031_6_gram272_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram272_left := by decide +kernel

private def box27031_6_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram272_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram272_right : Option (Grid 12) := box27031_6_gram272_rightRows.map Grid.ofRows
private theorem box27031_6_gram272_right_eq : splitChild? row27031Orientation.signs box27031_6_gram272_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram272_right := by decide +kernel

private def box27031_6_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram272_left.bind (run row27031Orientation.signs 14 0x904393729072934192a090a49174a971907132a07194917473407140))).map Grid.toRows)
private def box27031_6_gram273_run0 : Option (Grid 12) := box27031_6_gram273_run0Rows.map Grid.ofRows
private theorem box27031_6_gram273_run0_eq : (box27031_6_gram272_left.bind (run row27031Orientation.signs 14 0x904393729072934192a090a49174a971907132a07194917473407140)) = box27031_6_gram273_run0 := by decide +kernel

private theorem box27031_6_gram273_run : box27031_6_gram272_left.bind (run row27031Orientation.signs 14 0x904393729072934192a090a49174a971907132a07194917473407140) = box27031_6_gram273_run0 :=
  box27031_6_gram273_run0_eq

def box27031_6_gram273 : Tree 12 := .close 14 0x904393729072934192a090a49174a971907132a07194917473407140
private theorem box27031_6_gram273_checked : box27031_6_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram272_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram273_run (by decide +kernel)

private def box27031_6_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram272_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_6_gram274_run0 : Option (Grid 12) := box27031_6_gram274_run0Rows.map Grid.ofRows
private theorem box27031_6_gram274_run0_eq : (box27031_6_gram272_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_6_gram274_run0 := by decide +kernel

private theorem box27031_6_gram274_run : box27031_6_gram272_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_6_gram274_run0 :=
  box27031_6_gram274_run0_eq

def box27031_6_gram274 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_6_gram274_checked : box27031_6_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram272_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram274_run (by decide +kernel)

def box27031_6_gram272 : Tree 12 := .split 3 0x90a79072a270 4 7 (-183085206186910) box27031_6_gram273 box27031_6_gram274
private theorem box27031_6_gram272_checked : box27031_6_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram271_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram272_run box27031_6_gram272_left_eq box27031_6_gram272_right_eq box27031_6_gram273_checked box27031_6_gram274_checked

private def box27031_6_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram271_right.bind (run row27031Orientation.signs 18 0x21402130429792a4214332a0a340a420429792a090a7907292a7a971917442a0a2707140))).map Grid.toRows)
private def box27031_6_gram275_run0 : Option (Grid 12) := box27031_6_gram275_run0Rows.map Grid.ofRows
private theorem box27031_6_gram275_run0_eq : (box27031_6_gram271_right.bind (run row27031Orientation.signs 18 0x21402130429792a4214332a0a340a420429792a090a7907292a7a971917442a0a2707140)) = box27031_6_gram275_run0 := by decide +kernel

private theorem box27031_6_gram275_run : box27031_6_gram271_right.bind (run row27031Orientation.signs 18 0x21402130429792a4214332a0a340a420429792a090a7907292a7a971917442a0a2707140) = box27031_6_gram275_run0 :=
  box27031_6_gram275_run0_eq

def box27031_6_gram275 : Tree 12 := .close 18 0x21402130429792a4214332a0a340a420429792a090a7907292a7a971917442a0a2707140
private theorem box27031_6_gram275_checked : box27031_6_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram271_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram275_run (by decide +kernel)

def box27031_6_gram271 : Tree 12 := .split 3 0xa130a340a430 0 7 (136507749586643) box27031_6_gram272 box27031_6_gram275
private theorem box27031_6_gram271_checked : box27031_6_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram270_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram271_run box27031_6_gram271_left_eq box27031_6_gram271_right_eq box27031_6_gram272_checked box27031_6_gram275_checked

private def box27031_6_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram270_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram276_run0 : Option (Grid 12) := box27031_6_gram276_run0Rows.map Grid.ofRows
private theorem box27031_6_gram276_run0_eq : (box27031_6_gram270_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram276_run0 := by decide +kernel

private theorem box27031_6_gram276_run : box27031_6_gram270_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram276_run0 :=
  box27031_6_gram276_run0_eq

private def box27031_6_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram276_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram276_left : Option (Grid 12) := box27031_6_gram276_leftRows.map Grid.ofRows
private theorem box27031_6_gram276_left_eq : splitChild? row27031Orientation.signs box27031_6_gram276_run0 0 0 0 7 (136507749586643) false = box27031_6_gram276_left := by decide +kernel

private def box27031_6_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram276_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram276_right : Option (Grid 12) := box27031_6_gram276_rightRows.map Grid.ofRows
private theorem box27031_6_gram276_right_eq : splitChild? row27031Orientation.signs box27031_6_gram276_run0 0 0 0 7 (136507749586643) true = box27031_6_gram276_right := by decide +kernel

private def box27031_6_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram276_left.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_6_gram277_run0 : Option (Grid 12) := box27031_6_gram277_run0Rows.map Grid.ofRows
private theorem box27031_6_gram277_run0_eq : (box27031_6_gram276_left.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_6_gram277_run0 := by decide +kernel

private theorem box27031_6_gram277_run : box27031_6_gram276_left.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_6_gram277_run0 :=
  box27031_6_gram277_run0_eq

private def box27031_6_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram277_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram277_left : Option (Grid 12) := box27031_6_gram277_leftRows.map Grid.ofRows
private theorem box27031_6_gram277_left_eq : splitChild? row27031Orientation.signs box27031_6_gram277_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram277_left := by decide +kernel

private def box27031_6_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram277_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram277_right : Option (Grid 12) := box27031_6_gram277_rightRows.map Grid.ofRows
private theorem box27031_6_gram277_right_eq : splitChild? row27031Orientation.signs box27031_6_gram277_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram277_right := by decide +kernel

private def box27031_6_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram277_left.bind (run row27031Orientation.signs 7 0xa940a430a094907292a7a974a470))).map Grid.toRows)
private def box27031_6_gram278_run0 : Option (Grid 12) := box27031_6_gram278_run0Rows.map Grid.ofRows
private theorem box27031_6_gram278_run0_eq : (box27031_6_gram277_left.bind (run row27031Orientation.signs 7 0xa940a430a094907292a7a974a470)) = box27031_6_gram278_run0 := by decide +kernel

private theorem box27031_6_gram278_run : box27031_6_gram277_left.bind (run row27031Orientation.signs 7 0xa940a430a094907292a7a974a470) = box27031_6_gram278_run0 :=
  box27031_6_gram278_run0_eq

def box27031_6_gram278 : Tree 12 := .close 7 0xa940a430a094907292a7a974a470
private theorem box27031_6_gram278_checked : box27031_6_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram277_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram278_run (by decide +kernel)

private def box27031_6_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram277_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_6_gram279_run0 : Option (Grid 12) := box27031_6_gram279_run0Rows.map Grid.ofRows
private theorem box27031_6_gram279_run0_eq : (box27031_6_gram277_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470)) = box27031_6_gram279_run0 := by decide +kernel

private theorem box27031_6_gram279_run : box27031_6_gram277_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470) = box27031_6_gram279_run0 :=
  box27031_6_gram279_run0_eq

def box27031_6_gram279 : Tree 12 := .close 6 0x907292a092a790a4a974a470
private theorem box27031_6_gram279_checked : box27031_6_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram277_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram279_run (by decide +kernel)

def box27031_6_gram277 : Tree 12 := .split 2 0x90a7a270 4 7 (-183085206186910) box27031_6_gram278 box27031_6_gram279
private theorem box27031_6_gram277_checked : box27031_6_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram276_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram277_run box27031_6_gram277_left_eq box27031_6_gram277_right_eq box27031_6_gram278_checked box27031_6_gram279_checked

private def box27031_6_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram276_right.bind (run row27031Orientation.signs 9 0xa130907232a0a34090a7a470a27073407320))).map Grid.toRows)
private def box27031_6_gram280_run0 : Option (Grid 12) := box27031_6_gram280_run0Rows.map Grid.ofRows
private theorem box27031_6_gram280_run0_eq : (box27031_6_gram276_right.bind (run row27031Orientation.signs 9 0xa130907232a0a34090a7a470a27073407320)) = box27031_6_gram280_run0 := by decide +kernel

private theorem box27031_6_gram280_run : box27031_6_gram276_right.bind (run row27031Orientation.signs 9 0xa130907232a0a34090a7a470a27073407320) = box27031_6_gram280_run0 :=
  box27031_6_gram280_run0_eq

private def box27031_6_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram280_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram280_left : Option (Grid 12) := box27031_6_gram280_leftRows.map Grid.ofRows
private theorem box27031_6_gram280_left_eq : splitChild? row27031Orientation.signs box27031_6_gram280_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram280_left := by decide +kernel

private def box27031_6_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram280_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram280_right : Option (Grid 12) := box27031_6_gram280_rightRows.map Grid.ofRows
private theorem box27031_6_gram280_right_eq : splitChild? row27031Orientation.signs box27031_6_gram280_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram280_right := by decide +kernel

private def box27031_6_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram280_left.bind (run row27031Orientation.signs 12 0x904393729072934192a032a0a34091a490a4a974a4707340))).map Grid.toRows)
private def box27031_6_gram281_run0 : Option (Grid 12) := box27031_6_gram281_run0Rows.map Grid.ofRows
private theorem box27031_6_gram281_run0_eq : (box27031_6_gram280_left.bind (run row27031Orientation.signs 12 0x904393729072934192a032a0a34091a490a4a974a4707340)) = box27031_6_gram281_run0 := by decide +kernel

private theorem box27031_6_gram281_run : box27031_6_gram280_left.bind (run row27031Orientation.signs 12 0x904393729072934192a032a0a34091a490a4a974a4707340) = box27031_6_gram281_run0 :=
  box27031_6_gram281_run0_eq

def box27031_6_gram281 : Tree 12 := .close 12 0x904393729072934192a032a0a34091a490a4a974a4707340
private theorem box27031_6_gram281_checked : box27031_6_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram280_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram281_run (by decide +kernel)

private def box27031_6_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram280_right.bind (run row27031Orientation.signs 10 0x904393729072934192a092a790a4a97491747140))).map Grid.toRows)
private def box27031_6_gram282_run0 : Option (Grid 12) := box27031_6_gram282_run0Rows.map Grid.ofRows
private theorem box27031_6_gram282_run0_eq : (box27031_6_gram280_right.bind (run row27031Orientation.signs 10 0x904393729072934192a092a790a4a97491747140)) = box27031_6_gram282_run0 := by decide +kernel

private theorem box27031_6_gram282_run : box27031_6_gram280_right.bind (run row27031Orientation.signs 10 0x904393729072934192a092a790a4a97491747140) = box27031_6_gram282_run0 :=
  box27031_6_gram282_run0_eq

def box27031_6_gram282 : Tree 12 := .close 10 0x904393729072934192a092a790a4a97491747140
private theorem box27031_6_gram282_checked : box27031_6_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram280_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram282_run (by decide +kernel)

def box27031_6_gram280 : Tree 12 := .split 9 0xa130907232a0a34090a7a470a27073407320 4 7 (-183085206186910) box27031_6_gram281 box27031_6_gram282
private theorem box27031_6_gram280_checked : box27031_6_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram276_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram280_run box27031_6_gram280_left_eq box27031_6_gram280_right_eq box27031_6_gram281_checked box27031_6_gram282_checked

def box27031_6_gram276 : Tree 12 := .split 1 0xa430 0 7 (136507749586643) box27031_6_gram277 box27031_6_gram280
private theorem box27031_6_gram276_checked : box27031_6_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram270_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram276_run box27031_6_gram276_left_eq box27031_6_gram276_right_eq box27031_6_gram277_checked box27031_6_gram280_checked

def box27031_6_gram270 : Tree 12 := .split 3 0xa49742977194 0 10 (-40819606064957) box27031_6_gram271 box27031_6_gram276
private theorem box27031_6_gram270_checked : box27031_6_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram269_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram270_run box27031_6_gram270_left_eq box27031_6_gram270_right_eq box27031_6_gram271_checked box27031_6_gram276_checked

private theorem box27031_6_gram283_run : box27031_6_gram269_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram269_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram269_right

private def box27031_6_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram269_right 0 0 0 10 (-40819606064957) false).map Grid.toRows)
private def box27031_6_gram283_left : Option (Grid 12) := box27031_6_gram283_leftRows.map Grid.ofRows
private theorem box27031_6_gram283_left_eq : splitChild? row27031Orientation.signs box27031_6_gram269_right 0 0 0 10 (-40819606064957) false = box27031_6_gram283_left := by decide +kernel

private def box27031_6_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram269_right 0 0 0 10 (-40819606064957) true).map Grid.toRows)
private def box27031_6_gram283_right : Option (Grid 12) := box27031_6_gram283_rightRows.map Grid.ofRows
private theorem box27031_6_gram283_right_eq : splitChild? row27031Orientation.signs box27031_6_gram269_right 0 0 0 10 (-40819606064957) true = box27031_6_gram283_right := by decide +kernel

private def box27031_6_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram283_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram284_run0 : Option (Grid 12) := box27031_6_gram284_run0Rows.map Grid.ofRows
private theorem box27031_6_gram284_run0_eq : (box27031_6_gram283_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram284_run0 := by decide +kernel

private theorem box27031_6_gram284_run : box27031_6_gram283_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram284_run0 :=
  box27031_6_gram284_run0_eq

private def box27031_6_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram284_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram284_left : Option (Grid 12) := box27031_6_gram284_leftRows.map Grid.ofRows
private theorem box27031_6_gram284_left_eq : splitChild? row27031Orientation.signs box27031_6_gram284_run0 0 0 0 7 (136507749586643) false = box27031_6_gram284_left := by decide +kernel

private def box27031_6_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram284_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram284_right : Option (Grid 12) := box27031_6_gram284_rightRows.map Grid.ofRows
private theorem box27031_6_gram284_right_eq : splitChild? row27031Orientation.signs box27031_6_gram284_run0 0 0 0 7 (136507749586643) true = box27031_6_gram284_right := by decide +kernel

private def box27031_6_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram284_left.bind (run row27031Orientation.signs 12 0x429792a19174a14021407130a97442a0a470a27073407140))).map Grid.toRows)
private def box27031_6_gram285_run0 : Option (Grid 12) := box27031_6_gram285_run0Rows.map Grid.ofRows
private theorem box27031_6_gram285_run0_eq : (box27031_6_gram284_left.bind (run row27031Orientation.signs 12 0x429792a19174a14021407130a97442a0a470a27073407140)) = box27031_6_gram285_run0 := by decide +kernel

private theorem box27031_6_gram285_run : box27031_6_gram284_left.bind (run row27031Orientation.signs 12 0x429792a19174a14021407130a97442a0a470a27073407140) = box27031_6_gram285_run0 :=
  box27031_6_gram285_run0_eq

def box27031_6_gram285 : Tree 12 := .close 12 0x429792a19174a14021407130a97442a0a470a27073407140
private theorem box27031_6_gram285_checked : box27031_6_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram284_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram285_run (by decide +kernel)

private def box27031_6_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram284_right.bind (run row27031Orientation.signs 15 0x429792a1a971a1402140917442a0a4707140a4307130a370a27073407320))).map Grid.toRows)
private def box27031_6_gram286_run0 : Option (Grid 12) := box27031_6_gram286_run0Rows.map Grid.ofRows
private theorem box27031_6_gram286_run0_eq : (box27031_6_gram284_right.bind (run row27031Orientation.signs 15 0x429792a1a971a1402140917442a0a4707140a4307130a370a27073407320)) = box27031_6_gram286_run0 := by decide +kernel

private theorem box27031_6_gram286_run : box27031_6_gram284_right.bind (run row27031Orientation.signs 15 0x429792a1a971a1402140917442a0a4707140a4307130a370a27073407320) = box27031_6_gram286_run0 :=
  box27031_6_gram286_run0_eq

def box27031_6_gram286 : Tree 12 := .close 15 0x429792a1a971a1402140917442a0a4707140a4307130a370a27073407320
private theorem box27031_6_gram286_checked : box27031_6_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram284_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram286_run (by decide +kernel)

def box27031_6_gram284 : Tree 12 := .split 1 0xa430 0 7 (136507749586643) box27031_6_gram285 box27031_6_gram286
private theorem box27031_6_gram284_checked : box27031_6_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram283_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram284_run box27031_6_gram284_left_eq box27031_6_gram284_right_eq box27031_6_gram285_checked box27031_6_gram286_checked

private def box27031_6_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram283_right.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_6_gram287_run0 : Option (Grid 12) := box27031_6_gram287_run0Rows.map Grid.ofRows
private theorem box27031_6_gram287_run0_eq : (box27031_6_gram283_right.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_6_gram287_run0 := by decide +kernel

private theorem box27031_6_gram287_run : box27031_6_gram283_right.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_6_gram287_run0 :=
  box27031_6_gram287_run0_eq

private def box27031_6_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram287_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram287_left : Option (Grid 12) := box27031_6_gram287_leftRows.map Grid.ofRows
private theorem box27031_6_gram287_left_eq : splitChild? row27031Orientation.signs box27031_6_gram287_run0 0 0 0 7 (136507749586643) false = box27031_6_gram287_left := by decide +kernel

private def box27031_6_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram287_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram287_right : Option (Grid 12) := box27031_6_gram287_rightRows.map Grid.ofRows
private theorem box27031_6_gram287_right_eq : splitChild? row27031Orientation.signs box27031_6_gram287_run0 0 0 0 7 (136507749586643) true = box27031_6_gram287_right := by decide +kernel

private def box27031_6_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram287_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a0a340a140214042a0a470a270))).map Grid.toRows)
private def box27031_6_gram288_run0 : Option (Grid 12) := box27031_6_gram288_run0Rows.map Grid.ofRows
private theorem box27031_6_gram288_run0_eq : (box27031_6_gram287_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a0a340a140214042a0a470a270)) = box27031_6_gram288_run0 := by decide +kernel

private theorem box27031_6_gram288_run : box27031_6_gram287_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a0a340a140214042a0a470a270) = box27031_6_gram288_run0 :=
  box27031_6_gram288_run0_eq

def box27031_6_gram288 : Tree 12 := .close 13 0x429792a1a97191747140713073a0a340a140214042a0a470a270
private theorem box27031_6_gram288_checked : box27031_6_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram287_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram288_run (by decide +kernel)

private def box27031_6_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram287_right.bind (run row27031Orientation.signs 18 0x429792a0907292319031a97190719341917471402140713042a0a470a270327073407320))).map Grid.toRows)
private def box27031_6_gram289_run0 : Option (Grid 12) := box27031_6_gram289_run0Rows.map Grid.ofRows
private theorem box27031_6_gram289_run0_eq : (box27031_6_gram287_right.bind (run row27031Orientation.signs 18 0x429792a0907292319031a97190719341917471402140713042a0a470a270327073407320)) = box27031_6_gram289_run0 := by decide +kernel

private theorem box27031_6_gram289_run : box27031_6_gram287_right.bind (run row27031Orientation.signs 18 0x429792a0907292319031a97190719341917471402140713042a0a470a270327073407320) = box27031_6_gram289_run0 :=
  box27031_6_gram289_run0_eq

def box27031_6_gram289 : Tree 12 := .close 18 0x429792a0907292319031a97190719341917471402140713042a0a470a270327073407320
private theorem box27031_6_gram289_checked : box27031_6_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram287_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram289_run (by decide +kernel)

def box27031_6_gram287 : Tree 12 := .split 2 0xa430a130 0 7 (136507749586643) box27031_6_gram288 box27031_6_gram289
private theorem box27031_6_gram287_checked : box27031_6_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram283_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram287_run box27031_6_gram287_left_eq box27031_6_gram287_right_eq box27031_6_gram288_checked box27031_6_gram289_checked

def box27031_6_gram283 : Tree 12 := .split 0 0x0 0 10 (-40819606064957) box27031_6_gram284 box27031_6_gram287
private theorem box27031_6_gram283_checked : box27031_6_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram269_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram283_run box27031_6_gram283_left_eq box27031_6_gram283_right_eq box27031_6_gram284_checked box27031_6_gram287_checked

def box27031_6_gram269 : Tree 12 := .split 0 0x0 4 7 (-159796477886777) box27031_6_gram270 box27031_6_gram283
private theorem box27031_6_gram269_checked : box27031_6_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram268_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram269_run box27031_6_gram269_left_eq box27031_6_gram269_right_eq box27031_6_gram270_checked box27031_6_gram283_checked

private def box27031_6_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram268_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_6_gram290_run0 : Option (Grid 12) := box27031_6_gram290_run0Rows.map Grid.ofRows
private theorem box27031_6_gram290_run0_eq : (box27031_6_gram268_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_6_gram290_run0 := by decide +kernel

private theorem box27031_6_gram290_run : box27031_6_gram268_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_6_gram290_run0 :=
  box27031_6_gram290_run0_eq

private def box27031_6_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram290_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram290_left : Option (Grid 12) := box27031_6_gram290_leftRows.map Grid.ofRows
private theorem box27031_6_gram290_left_eq : splitChild? row27031Orientation.signs box27031_6_gram290_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram290_left := by decide +kernel

private def box27031_6_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram290_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram290_right : Option (Grid 12) := box27031_6_gram290_rightRows.map Grid.ofRows
private theorem box27031_6_gram290_right_eq : splitChild? row27031Orientation.signs box27031_6_gram290_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram290_right := by decide +kernel

private def box27031_6_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram290_left.bind (run row27031Orientation.signs 32 0x214042972197743192a0213092a7a27390727032a9719071923142a032a0a3407340a430a13071302130429793749174a27370a2a072743132a0a3407130a273a4703270a340734071947032a47032707340))).map Grid.toRows)
private def box27031_6_gram291_run0 : Option (Grid 12) := box27031_6_gram291_run0Rows.map Grid.ofRows
private theorem box27031_6_gram291_run0_eq : (box27031_6_gram290_left.bind (run row27031Orientation.signs 32 0x214042972197743192a0213092a7a27390727032a9719071923142a032a0a3407340a430a13071302130429793749174a27370a2a072743132a0a3407130a273a4703270a340734071947032a47032707340)) = box27031_6_gram291_run0 := by decide +kernel

private def box27031_6_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram291_run0.bind (run row27031Orientation.signs 9 0x214042972197743192a0213092a7a2739072))).map Grid.toRows)
private def box27031_6_gram291_run32 : Option (Grid 12) := box27031_6_gram291_run32Rows.map Grid.ofRows
private theorem box27031_6_gram291_run32_eq : (box27031_6_gram291_run0.bind (run row27031Orientation.signs 9 0x214042972197743192a0213092a7a2739072)) = box27031_6_gram291_run32 := by decide +kernel

private theorem box27031_6_gram291_run : box27031_6_gram290_left.bind (run row27031Orientation.signs 41 0x214042972197743192a0213092a7a27390727032a9719071923142a032a0a3407340a430a13071302130429793749174a27370a2a072743132a0a3407130a273a4703270a340734071947032a47032707340) = box27031_6_gram291_run32 :=
  run_from_eq row27031Orientation.signs 32 9 0x214042972197743192a0213092a7a27390727032a9719071923142a032a0a3407340a430a13071302130429793749174a27370a2a072743132a0a3407130a273a4703270a340734071947032a47032707340 box27031_6_gram291_run0_eq (box27031_6_gram291_run32_eq)

def box27031_6_gram291 : Tree 12 := .close 41 0x214042972197743192a0213092a7a27390727032a9719071923142a032a0a3407340a430a13071302130429793749174a27370a2a072743132a0a3407130a273a4703270a340734071947032a47032707340
private theorem box27031_6_gram291_checked : box27031_6_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram290_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram291_run (by decide +kernel)

private theorem box27031_6_gram292_run : box27031_6_gram290_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram290_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram290_right

private def box27031_6_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram290_right 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram292_left : Option (Grid 12) := box27031_6_gram292_leftRows.map Grid.ofRows
private theorem box27031_6_gram292_left_eq : splitChild? row27031Orientation.signs box27031_6_gram290_right 0 0 0 7 (183085206186909) false = box27031_6_gram292_left := by decide +kernel

private def box27031_6_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram290_right 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram292_right : Option (Grid 12) := box27031_6_gram292_rightRows.map Grid.ofRows
private theorem box27031_6_gram292_right_eq : splitChild? row27031Orientation.signs box27031_6_gram290_right 0 0 0 7 (183085206186909) true = box27031_6_gram292_right := by decide +kernel

private def box27031_6_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram292_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340))).map Grid.toRows)
private def box27031_6_gram293_run0 : Option (Grid 12) := box27031_6_gram293_run0Rows.map Grid.ofRows
private theorem box27031_6_gram293_run0_eq : (box27031_6_gram292_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340)) = box27031_6_gram293_run0 := by decide +kernel

private theorem box27031_6_gram293_run : box27031_6_gram292_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340) = box27031_6_gram293_run0 :=
  box27031_6_gram293_run0_eq

private def box27031_6_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram293_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram293_left : Option (Grid 12) := box27031_6_gram293_leftRows.map Grid.ofRows
private theorem box27031_6_gram293_left_eq : splitChild? row27031Orientation.signs box27031_6_gram293_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram293_left := by decide +kernel

private def box27031_6_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram293_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram293_right : Option (Grid 12) := box27031_6_gram293_rightRows.map Grid.ofRows
private theorem box27031_6_gram293_right_eq : splitChild? row27031Orientation.signs box27031_6_gram293_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram293_right := by decide +kernel

private def box27031_6_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram293_left.bind (run row27031Orientation.signs 12 0x214042104297219792319341917421307194327073407140))).map Grid.toRows)
private def box27031_6_gram294_run0 : Option (Grid 12) := box27031_6_gram294_run0Rows.map Grid.ofRows
private theorem box27031_6_gram294_run0_eq : (box27031_6_gram293_left.bind (run row27031Orientation.signs 12 0x214042104297219792319341917421307194327073407140)) = box27031_6_gram294_run0 := by decide +kernel

private theorem box27031_6_gram294_run : box27031_6_gram293_left.bind (run row27031Orientation.signs 12 0x214042104297219792319341917421307194327073407140) = box27031_6_gram294_run0 :=
  box27031_6_gram294_run0_eq

def box27031_6_gram294 : Tree 12 := .close 12 0x214042104297219792319341917421307194327073407140
private theorem box27031_6_gram294_checked : box27031_6_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram293_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram294_run (by decide +kernel)

private def box27031_6_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram293_right.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140))).map Grid.toRows)
private def box27031_6_gram295_run0 : Option (Grid 12) := box27031_6_gram295_run0Rows.map Grid.ofRows
private theorem box27031_6_gram295_run0_eq : (box27031_6_gram293_right.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140)) = box27031_6_gram295_run0 := by decide +kernel

private theorem box27031_6_gram295_run : box27031_6_gram293_right.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140) = box27031_6_gram295_run0 :=
  box27031_6_gram295_run0_eq

def box27031_6_gram295 : Tree 12 := .close 10 0x7420429792312130937491744270327073407140
private theorem box27031_6_gram295_checked : box27031_6_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram293_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram295_run (by decide +kernel)

def box27031_6_gram293 : Tree 12 := .split 5 0x42a0a270423032707340 4 7 (-136507749586644) box27031_6_gram294 box27031_6_gram295
private theorem box27031_6_gram293_checked : box27031_6_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram292_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram293_run box27031_6_gram293_left_eq box27031_6_gram293_right_eq box27031_6_gram294_checked box27031_6_gram295_checked

private def box27031_6_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram292_right.bind (run row27031Orientation.signs 25 0x74929271923142a021a0a4307430a13071302130917470a232a0a370a270713070a2a072a2707340937470a2a072a2707320))).map Grid.toRows)
private def box27031_6_gram296_run0 : Option (Grid 12) := box27031_6_gram296_run0Rows.map Grid.ofRows
private theorem box27031_6_gram296_run0_eq : (box27031_6_gram292_right.bind (run row27031Orientation.signs 25 0x74929271923142a021a0a4307430a13071302130917470a232a0a370a270713070a2a072a2707340937470a2a072a2707320)) = box27031_6_gram296_run0 := by decide +kernel

private theorem box27031_6_gram296_run : box27031_6_gram292_right.bind (run row27031Orientation.signs 25 0x74929271923142a021a0a4307430a13071302130917470a232a0a370a270713070a2a072a2707340937470a2a072a2707320) = box27031_6_gram296_run0 :=
  box27031_6_gram296_run0_eq

def box27031_6_gram296 : Tree 12 := .close 25 0x74929271923142a021a0a4307430a13071302130917470a232a0a370a270713070a2a072a2707340937470a2a072a2707320
private theorem box27031_6_gram296_checked : box27031_6_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram292_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram296_run (by decide +kernel)

def box27031_6_gram292 : Tree 12 := .split 0 0x0 0 7 (183085206186909) box27031_6_gram293 box27031_6_gram296
private theorem box27031_6_gram292_checked : box27031_6_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram290_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram292_run box27031_6_gram292_left_eq box27031_6_gram292_right_eq box27031_6_gram293_checked box27031_6_gram296_checked

def box27031_6_gram290 : Tree 12 := .split 1 0x7320 4 7 (-159796477886777) box27031_6_gram291 box27031_6_gram292
private theorem box27031_6_gram290_checked : box27031_6_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram268_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram290_run box27031_6_gram290_left_eq box27031_6_gram290_right_eq box27031_6_gram291_checked box27031_6_gram292_checked

def box27031_6_gram268 : Tree 12 := .split 0 0x0 0 7 (159796477886776) box27031_6_gram269 box27031_6_gram290
private theorem box27031_6_gram268_checked : box27031_6_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram224_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram268_run box27031_6_gram268_left_eq box27031_6_gram268_right_eq box27031_6_gram269_checked box27031_6_gram290_checked

def box27031_6_gram224 : Tree 12 := .split 2 0xa4977194 0 10 (-64470224410969) box27031_6_gram225 box27031_6_gram268
theorem box27031_6_gram224_checked : box27031_6_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram223_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram224_run box27031_6_gram224_left_eq box27031_6_gram224_right_eq box27031_6_gram225_checked box27031_6_gram268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
