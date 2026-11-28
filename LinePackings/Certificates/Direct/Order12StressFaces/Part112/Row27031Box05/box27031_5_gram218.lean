module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

/-! # Gram checks for row 27031 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_5_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram217_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_5_gram218_run0 : Option (Grid 12) := box27031_5_gram218_run0Rows.map Grid.ofRows
private theorem box27031_5_gram218_run0_eq : (box27031_5_gram217_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_5_gram218_run0 := by decide +kernel

private theorem box27031_5_gram218_run : box27031_5_gram217_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_5_gram218_run0 :=
  box27031_5_gram218_run0_eq

private def box27031_5_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram218_run0 0 0 0 10 (-63801106971718) false).map Grid.toRows)
private def box27031_5_gram218_left : Option (Grid 12) := box27031_5_gram218_leftRows.map Grid.ofRows
private theorem box27031_5_gram218_left_eq : splitChild? row27031Orientation.signs box27031_5_gram218_run0 0 0 0 10 (-63801106971718) false = box27031_5_gram218_left := by decide +kernel

private def box27031_5_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram218_run0 0 0 0 10 (-63801106971718) true).map Grid.toRows)
private def box27031_5_gram218_right : Option (Grid 12) := box27031_5_gram218_rightRows.map Grid.ofRows
private theorem box27031_5_gram218_right_eq : splitChild? row27031Orientation.signs box27031_5_gram218_run0 0 0 0 10 (-63801106971718) true = box27031_5_gram218_right := by decide +kernel

private def box27031_5_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram218_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_5_gram219_run0 : Option (Grid 12) := box27031_5_gram219_run0Rows.map Grid.ofRows
private theorem box27031_5_gram219_run0_eq : (box27031_5_gram218_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_5_gram219_run0 := by decide +kernel

private theorem box27031_5_gram219_run : box27031_5_gram218_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_5_gram219_run0 :=
  box27031_5_gram219_run0_eq

private def box27031_5_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram219_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27031_5_gram219_left : Option (Grid 12) := box27031_5_gram219_leftRows.map Grid.ofRows
private theorem box27031_5_gram219_left_eq : splitChild? row27031Orientation.signs box27031_5_gram219_run0 0 0 0 7 (159249262494504) false = box27031_5_gram219_left := by decide +kernel

private def box27031_5_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram219_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27031_5_gram219_right : Option (Grid 12) := box27031_5_gram219_rightRows.map Grid.ofRows
private theorem box27031_5_gram219_right_eq : splitChild? row27031Orientation.signs box27031_5_gram219_run0 0 0 0 7 (159249262494504) true = box27031_5_gram219_right := by decide +kernel

private def box27031_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram219_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_5_gram220_run0 : Option (Grid 12) := box27031_5_gram220_run0Rows.map Grid.ofRows
private theorem box27031_5_gram220_run0_eq : (box27031_5_gram219_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_5_gram220_run0 := by decide +kernel

private theorem box27031_5_gram220_run : box27031_5_gram219_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_5_gram220_run0 :=
  box27031_5_gram220_run0_eq

private def box27031_5_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram220_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram220_left : Option (Grid 12) := box27031_5_gram220_leftRows.map Grid.ofRows
private theorem box27031_5_gram220_left_eq : splitChild? row27031Orientation.signs box27031_5_gram220_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram220_left := by decide +kernel

private def box27031_5_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram220_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram220_right : Option (Grid 12) := box27031_5_gram220_rightRows.map Grid.ofRows
private theorem box27031_5_gram220_right_eq : splitChild? row27031Orientation.signs box27031_5_gram220_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram220_right := by decide +kernel

private def box27031_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram220_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_5_gram221_run0 : Option (Grid 12) := box27031_5_gram221_run0Rows.map Grid.ofRows
private theorem box27031_5_gram221_run0_eq : (box27031_5_gram220_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_5_gram221_run0 := by decide +kernel

private theorem box27031_5_gram221_run : box27031_5_gram220_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_5_gram221_run0 :=
  box27031_5_gram221_run0_eq

private def box27031_5_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram221_run0 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram221_left : Option (Grid 12) := box27031_5_gram221_leftRows.map Grid.ofRows
private theorem box27031_5_gram221_left_eq : splitChild? row27031Orientation.signs box27031_5_gram221_run0 0 0 0 10 (-87501672239784) false = box27031_5_gram221_left := by decide +kernel

private def box27031_5_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram221_run0 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram221_right : Option (Grid 12) := box27031_5_gram221_rightRows.map Grid.ofRows
private theorem box27031_5_gram221_right_eq : splitChild? row27031Orientation.signs box27031_5_gram221_run0 0 0 0 10 (-87501672239784) true = box27031_5_gram221_right := by decide +kernel

private def box27031_5_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram221_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_5_gram222_run0 : Option (Grid 12) := box27031_5_gram222_run0Rows.map Grid.ofRows
private theorem box27031_5_gram222_run0_eq : (box27031_5_gram221_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_5_gram222_run0 := by decide +kernel

private theorem box27031_5_gram222_run : box27031_5_gram221_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_5_gram222_run0 :=
  box27031_5_gram222_run0_eq

private def box27031_5_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram222_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram222_left : Option (Grid 12) := box27031_5_gram222_leftRows.map Grid.ofRows
private theorem box27031_5_gram222_left_eq : splitChild? row27031Orientation.signs box27031_5_gram222_run0 0 0 0 7 (135871644451701) false = box27031_5_gram222_left := by decide +kernel

private def box27031_5_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram222_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram222_right : Option (Grid 12) := box27031_5_gram222_rightRows.map Grid.ofRows
private theorem box27031_5_gram222_right_eq : splitChild? row27031Orientation.signs box27031_5_gram222_run0 0 0 0 7 (135871644451701) true = box27031_5_gram222_right := by decide +kernel

private def box27031_5_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram222_left.bind (run row27031Orientation.signs 9 0x42312130429732a0a130a3209174a2707140))).map Grid.toRows)
private def box27031_5_gram223_run0 : Option (Grid 12) := box27031_5_gram223_run0Rows.map Grid.ofRows
private theorem box27031_5_gram223_run0_eq : (box27031_5_gram222_left.bind (run row27031Orientation.signs 9 0x42312130429732a0a130a3209174a2707140)) = box27031_5_gram223_run0 := by decide +kernel

private theorem box27031_5_gram223_run : box27031_5_gram222_left.bind (run row27031Orientation.signs 9 0x42312130429732a0a130a3209174a2707140) = box27031_5_gram223_run0 :=
  box27031_5_gram223_run0_eq

private def box27031_5_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram223_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram223_left : Option (Grid 12) := box27031_5_gram223_leftRows.map Grid.ofRows
private theorem box27031_5_gram223_left_eq : splitChild? row27031Orientation.signs box27031_5_gram223_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram223_left := by decide +kernel

private def box27031_5_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram223_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram223_right : Option (Grid 12) := box27031_5_gram223_rightRows.map Grid.ofRows
private theorem box27031_5_gram223_right_eq : splitChild? row27031Orientation.signs box27031_5_gram223_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram223_right := by decide +kernel

private def box27031_5_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram223_left.bind (run row27031Orientation.signs 12 0x432121402130429792a1a97132a0a340a497719491747140))).map Grid.toRows)
private def box27031_5_gram224_run0 : Option (Grid 12) := box27031_5_gram224_run0Rows.map Grid.ofRows
private theorem box27031_5_gram224_run0_eq : (box27031_5_gram223_left.bind (run row27031Orientation.signs 12 0x432121402130429792a1a97132a0a340a497719491747140)) = box27031_5_gram224_run0 := by decide +kernel

private theorem box27031_5_gram224_run : box27031_5_gram223_left.bind (run row27031Orientation.signs 12 0x432121402130429792a1a97132a0a340a497719491747140) = box27031_5_gram224_run0 :=
  box27031_5_gram224_run0_eq

def box27031_5_gram224 : Tree 12 := .close 12 0x432121402130429792a1a97132a0a340a497719491747140
private theorem box27031_5_gram224_checked : box27031_5_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram223_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram224_run (by decide +kernel)

private def box27031_5_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram223_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140))).map Grid.toRows)
private def box27031_5_gram225_run0 : Option (Grid 12) := box27031_5_gram225_run0Rows.map Grid.ofRows
private theorem box27031_5_gram225_run0_eq : (box27031_5_gram223_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140)) = box27031_5_gram225_run0 := by decide +kernel

private theorem box27031_5_gram225_run : box27031_5_gram223_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140) = box27031_5_gram225_run0 :=
  box27031_5_gram225_run0_eq

def box27031_5_gram225 : Tree 12 := .close 6 0x7240429792a1a97142707140
private theorem box27031_5_gram225_checked : box27031_5_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram223_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram225_run (by decide +kernel)

def box27031_5_gram223 : Tree 12 := .split 9 0x42312130429732a0a130a3209174a2707140 4 7 (-182626880537307) box27031_5_gram224 box27031_5_gram225
private theorem box27031_5_gram223_checked : box27031_5_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram222_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram223_run box27031_5_gram223_left_eq box27031_5_gram223_right_eq box27031_5_gram224_checked box27031_5_gram225_checked

private def box27031_5_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram222_right.bind (run row27031Orientation.signs 19 0x21402130429792a42143429792a1a971423132a0a430a1302130a3204297917432a0a2707140))).map Grid.toRows)
private def box27031_5_gram226_run0 : Option (Grid 12) := box27031_5_gram226_run0Rows.map Grid.ofRows
private theorem box27031_5_gram226_run0_eq : (box27031_5_gram222_right.bind (run row27031Orientation.signs 19 0x21402130429792a42143429792a1a971423132a0a430a1302130a3204297917432a0a2707140)) = box27031_5_gram226_run0 := by decide +kernel

private theorem box27031_5_gram226_run : box27031_5_gram222_right.bind (run row27031Orientation.signs 19 0x21402130429792a42143429792a1a971423132a0a430a1302130a3204297917432a0a2707140) = box27031_5_gram226_run0 :=
  box27031_5_gram226_run0_eq

def box27031_5_gram226 : Tree 12 := .close 19 0x21402130429792a42143429792a1a971423132a0a430a1302130a3204297917432a0a2707140
private theorem box27031_5_gram226_checked : box27031_5_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram222_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram226_run (by decide +kernel)

def box27031_5_gram222 : Tree 12 := .split 1 0xa340 0 7 (135871644451701) box27031_5_gram223 box27031_5_gram226
private theorem box27031_5_gram222_checked : box27031_5_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram221_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram222_run box27031_5_gram222_left_eq box27031_5_gram222_right_eq box27031_5_gram223_checked box27031_5_gram226_checked

private def box27031_5_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram221_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_5_gram227_run0 : Option (Grid 12) := box27031_5_gram227_run0Rows.map Grid.ofRows
private theorem box27031_5_gram227_run0_eq : (box27031_5_gram221_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_5_gram227_run0 := by decide +kernel

private theorem box27031_5_gram227_run : box27031_5_gram221_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_5_gram227_run0 :=
  box27031_5_gram227_run0_eq

private def box27031_5_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram227_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram227_left : Option (Grid 12) := box27031_5_gram227_leftRows.map Grid.ofRows
private theorem box27031_5_gram227_left_eq : splitChild? row27031Orientation.signs box27031_5_gram227_run0 0 0 0 7 (135871644451701) false = box27031_5_gram227_left := by decide +kernel

private def box27031_5_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram227_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram227_right : Option (Grid 12) := box27031_5_gram227_rightRows.map Grid.ofRows
private theorem box27031_5_gram227_right_eq : splitChild? row27031Orientation.signs box27031_5_gram227_run0 0 0 0 7 (135871644451701) true = box27031_5_gram227_right := by decide +kernel

private def box27031_5_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram227_left.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_5_gram228_run0 : Option (Grid 12) := box27031_5_gram228_run0Rows.map Grid.ofRows
private theorem box27031_5_gram228_run0_eq : (box27031_5_gram227_left.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_5_gram228_run0 := by decide +kernel

private theorem box27031_5_gram228_run : box27031_5_gram227_left.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_5_gram228_run0 :=
  box27031_5_gram228_run0_eq

private def box27031_5_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram228_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram228_left : Option (Grid 12) := box27031_5_gram228_leftRows.map Grid.ofRows
private theorem box27031_5_gram228_left_eq : splitChild? row27031Orientation.signs box27031_5_gram228_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram228_left := by decide +kernel

private def box27031_5_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram228_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram228_right : Option (Grid 12) := box27031_5_gram228_rightRows.map Grid.ofRows
private theorem box27031_5_gram228_right_eq : splitChild? row27031Orientation.signs box27031_5_gram228_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram228_right := by decide +kernel

private def box27031_5_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram228_left.bind (run row27031Orientation.signs 15 0x90439372907292a1a97193419031a1309174907193417194917473407140))).map Grid.toRows)
private def box27031_5_gram229_run0 : Option (Grid 12) := box27031_5_gram229_run0Rows.map Grid.ofRows
private theorem box27031_5_gram229_run0_eq : (box27031_5_gram228_left.bind (run row27031Orientation.signs 15 0x90439372907292a1a97193419031a1309174907193417194917473407140)) = box27031_5_gram229_run0 := by decide +kernel

private theorem box27031_5_gram229_run : box27031_5_gram228_left.bind (run row27031Orientation.signs 15 0x90439372907292a1a97193419031a1309174907193417194917473407140) = box27031_5_gram229_run0 :=
  box27031_5_gram229_run0_eq

def box27031_5_gram229 : Tree 12 := .close 15 0x90439372907292a1a97193419031a1309174907193417194917473407140
private theorem box27031_5_gram229_checked : box27031_5_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram228_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram229_run (by decide +kernel)

private def box27031_5_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram228_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140))).map Grid.toRows)
private def box27031_5_gram230_run0 : Option (Grid 12) := box27031_5_gram230_run0Rows.map Grid.ofRows
private theorem box27031_5_gram230_run0_eq : (box27031_5_gram228_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140)) = box27031_5_gram230_run0 := by decide +kernel

private theorem box27031_5_gram230_run : box27031_5_gram228_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140) = box27031_5_gram230_run0 :=
  box27031_5_gram230_run0_eq

def box27031_5_gram230 : Tree 12 := .close 12 0x90439372907292a1a97190719341a1309174a37073407140
private theorem box27031_5_gram230_checked : box27031_5_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram228_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram230_run (by decide +kernel)

def box27031_5_gram228 : Tree 12 := .split 3 0x213032a0a270 4 7 (-182626880537307) box27031_5_gram229 box27031_5_gram230
private theorem box27031_5_gram228_checked : box27031_5_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram227_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram228_run box27031_5_gram228_left_eq box27031_5_gram228_right_eq box27031_5_gram229_checked box27031_5_gram230_checked

private def box27031_5_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram227_right.bind (run row27031Orientation.signs 12 0x92a7a9719341a1302130a320917432a0a270734071407320))).map Grid.toRows)
private def box27031_5_gram231_run0 : Option (Grid 12) := box27031_5_gram231_run0Rows.map Grid.ofRows
private theorem box27031_5_gram231_run0_eq : (box27031_5_gram227_right.bind (run row27031Orientation.signs 12 0x92a7a9719341a1302130a320917432a0a270734071407320)) = box27031_5_gram231_run0 := by decide +kernel

private theorem box27031_5_gram231_run : box27031_5_gram227_right.bind (run row27031Orientation.signs 12 0x92a7a9719341a1302130a320917432a0a270734071407320) = box27031_5_gram231_run0 :=
  box27031_5_gram231_run0_eq

private def box27031_5_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram231_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram231_left : Option (Grid 12) := box27031_5_gram231_leftRows.map Grid.ofRows
private theorem box27031_5_gram231_left_eq : splitChild? row27031Orientation.signs box27031_5_gram231_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram231_left := by decide +kernel

private def box27031_5_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram231_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram231_right : Option (Grid 12) := box27031_5_gram231_rightRows.map Grid.ofRows
private theorem box27031_5_gram231_right_eq : splitChild? row27031Orientation.signs box27031_5_gram231_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram231_right := by decide +kernel

private def box27031_5_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram231_left.bind (run row27031Orientation.signs 17 0x42104297219791749243937292a1a971423132a0a340a49742977194917473407140))).map Grid.toRows)
private def box27031_5_gram232_run0 : Option (Grid 12) := box27031_5_gram232_run0Rows.map Grid.ofRows
private theorem box27031_5_gram232_run0_eq : (box27031_5_gram231_left.bind (run row27031Orientation.signs 17 0x42104297219791749243937292a1a971423132a0a340a49742977194917473407140)) = box27031_5_gram232_run0 := by decide +kernel

private theorem box27031_5_gram232_run : box27031_5_gram231_left.bind (run row27031Orientation.signs 17 0x42104297219791749243937292a1a971423132a0a340a49742977194917473407140) = box27031_5_gram232_run0 :=
  box27031_5_gram232_run0_eq

def box27031_5_gram232 : Tree 12 := .close 17 0x42104297219791749243937292a1a971423132a0a340a49742977194917473407140
private theorem box27031_5_gram232_checked : box27031_5_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram231_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram232_run (by decide +kernel)

private def box27031_5_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram231_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a9719341903132a0a340a42090a7429791747140))).map Grid.toRows)
private def box27031_5_gram233_run0 : Option (Grid 12) := box27031_5_gram233_run0Rows.map Grid.ofRows
private theorem box27031_5_gram233_run0_eq : (box27031_5_gram231_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a9719341903132a0a340a42090a7429791747140)) = box27031_5_gram233_run0 := by decide +kernel

private theorem box27031_5_gram233_run : box27031_5_gram231_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a9719341903132a0a340a42090a7429791747140) = box27031_5_gram233_run0 :=
  box27031_5_gram233_run0_eq

def box27031_5_gram233 : Tree 12 := .close 14 0x90439372907292a1a9719341903132a0a340a42090a7429791747140
private theorem box27031_5_gram233_checked : box27031_5_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram231_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram233_run (by decide +kernel)

def box27031_5_gram231 : Tree 12 := .split 12 0x92a7a9719341a1302130a320917432a0a270734071407320 4 7 (-182626880537307) box27031_5_gram232 box27031_5_gram233
private theorem box27031_5_gram231_checked : box27031_5_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram227_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram231_run box27031_5_gram231_left_eq box27031_5_gram231_right_eq box27031_5_gram232_checked box27031_5_gram233_checked

def box27031_5_gram227 : Tree 12 := .split 1 0xa340 0 7 (135871644451701) box27031_5_gram228 box27031_5_gram231
private theorem box27031_5_gram227_checked : box27031_5_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram221_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram227_run box27031_5_gram227_left_eq box27031_5_gram227_right_eq box27031_5_gram228_checked box27031_5_gram231_checked

def box27031_5_gram221 : Tree 12 := .split 2 0xa4977194 0 10 (-87501672239784) box27031_5_gram222 box27031_5_gram227
private theorem box27031_5_gram221_checked : box27031_5_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram220_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram221_run box27031_5_gram221_left_eq box27031_5_gram221_right_eq box27031_5_gram222_checked box27031_5_gram227_checked

private theorem box27031_5_gram234_run : box27031_5_gram220_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram220_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram220_right

private def box27031_5_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram220_right 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram234_left : Option (Grid 12) := box27031_5_gram234_leftRows.map Grid.ofRows
private theorem box27031_5_gram234_left_eq : splitChild? row27031Orientation.signs box27031_5_gram220_right 0 0 0 10 (-87501672239784) false = box27031_5_gram234_left := by decide +kernel

private def box27031_5_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram220_right 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram234_right : Option (Grid 12) := box27031_5_gram234_rightRows.map Grid.ofRows
private theorem box27031_5_gram234_right_eq : splitChild? row27031Orientation.signs box27031_5_gram220_right 0 0 0 10 (-87501672239784) true = box27031_5_gram234_right := by decide +kernel

private def box27031_5_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram234_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_5_gram235_run0 : Option (Grid 12) := box27031_5_gram235_run0Rows.map Grid.ofRows
private theorem box27031_5_gram235_run0_eq : (box27031_5_gram234_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_5_gram235_run0 := by decide +kernel

private theorem box27031_5_gram235_run : box27031_5_gram234_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_5_gram235_run0 :=
  box27031_5_gram235_run0_eq

private def box27031_5_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram235_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram235_left : Option (Grid 12) := box27031_5_gram235_leftRows.map Grid.ofRows
private theorem box27031_5_gram235_left_eq : splitChild? row27031Orientation.signs box27031_5_gram235_run0 0 0 0 7 (135871644451701) false = box27031_5_gram235_left := by decide +kernel

private def box27031_5_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram235_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram235_right : Option (Grid 12) := box27031_5_gram235_rightRows.map Grid.ofRows
private theorem box27031_5_gram235_right_eq : splitChild? row27031Orientation.signs box27031_5_gram235_run0 0 0 0 7 (135871644451701) true = box27031_5_gram235_right := by decide +kernel

private def box27031_5_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram235_left.bind (run row27031Orientation.signs 10 0x9174a430a13071302130a32032a0a27073407140))).map Grid.toRows)
private def box27031_5_gram236_run0 : Option (Grid 12) := box27031_5_gram236_run0Rows.map Grid.ofRows
private theorem box27031_5_gram236_run0_eq : (box27031_5_gram235_left.bind (run row27031Orientation.signs 10 0x9174a430a13071302130a32032a0a27073407140)) = box27031_5_gram236_run0 := by decide +kernel

private theorem box27031_5_gram236_run : box27031_5_gram235_left.bind (run row27031Orientation.signs 10 0x9174a430a13071302130a32032a0a27073407140) = box27031_5_gram236_run0 :=
  box27031_5_gram236_run0_eq

private def box27031_5_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram236_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram236_left : Option (Grid 12) := box27031_5_gram236_leftRows.map Grid.ofRows
private theorem box27031_5_gram236_left_eq : splitChild? row27031Orientation.signs box27031_5_gram236_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram236_left := by decide +kernel

private def box27031_5_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram236_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram236_right : Option (Grid 12) := box27031_5_gram236_rightRows.map Grid.ofRows
private theorem box27031_5_gram236_right_eq : splitChild? row27031Orientation.signs box27031_5_gram236_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram236_right := by decide +kernel

private def box27031_5_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram236_left.bind (run row27031Orientation.signs 18 0x908490748043907292a1a9719871907187a084a07140713091748043804184a0a4707340))).map Grid.toRows)
private def box27031_5_gram237_run0 : Option (Grid 12) := box27031_5_gram237_run0Rows.map Grid.ofRows
private theorem box27031_5_gram237_run0_eq : (box27031_5_gram236_left.bind (run row27031Orientation.signs 18 0x908490748043907292a1a9719871907187a084a07140713091748043804184a0a4707340)) = box27031_5_gram237_run0 := by decide +kernel

private theorem box27031_5_gram237_run : box27031_5_gram236_left.bind (run row27031Orientation.signs 18 0x908490748043907292a1a9719871907187a084a07140713091748043804184a0a4707340) = box27031_5_gram237_run0 :=
  box27031_5_gram237_run0_eq

def box27031_5_gram237 : Tree 12 := .close 18 0x908490748043907292a1a9719871907187a084a07140713091748043804184a0a4707340
private theorem box27031_5_gram237_checked : box27031_5_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram236_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram237_run (by decide +kernel)

private def box27031_5_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram236_right.bind (run row27031Orientation.signs 8 0x90a4a974907292a1a9719071a4707140))).map Grid.toRows)
private def box27031_5_gram238_run0 : Option (Grid 12) := box27031_5_gram238_run0Rows.map Grid.ofRows
private theorem box27031_5_gram238_run0_eq : (box27031_5_gram236_right.bind (run row27031Orientation.signs 8 0x90a4a974907292a1a9719071a4707140)) = box27031_5_gram238_run0 := by decide +kernel

private theorem box27031_5_gram238_run : box27031_5_gram236_right.bind (run row27031Orientation.signs 8 0x90a4a974907292a1a9719071a4707140) = box27031_5_gram238_run0 :=
  box27031_5_gram238_run0_eq

def box27031_5_gram238 : Tree 12 := .close 8 0x90a4a974907292a1a9719071a4707140
private theorem box27031_5_gram238_checked : box27031_5_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram236_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram238_run (by decide +kernel)

def box27031_5_gram236 : Tree 12 := .split 10 0x9174a430a13071302130a32032a0a27073407140 4 7 (-135871644451701) box27031_5_gram237 box27031_5_gram238
private theorem box27031_5_gram236_checked : box27031_5_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram235_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram236_run box27031_5_gram236_left_eq box27031_5_gram236_right_eq box27031_5_gram237_checked box27031_5_gram238_checked

private def box27031_5_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram235_right.bind (run row27031Orientation.signs 18 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320))).map Grid.toRows)
private def box27031_5_gram239_run0 : Option (Grid 12) := box27031_5_gram239_run0Rows.map Grid.ofRows
private theorem box27031_5_gram239_run0_eq : (box27031_5_gram235_right.bind (run row27031Orientation.signs 18 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320)) = box27031_5_gram239_run0 := by decide +kernel

private theorem box27031_5_gram239_run : box27031_5_gram235_right.bind (run row27031Orientation.signs 18 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320) = box27031_5_gram239_run0 :=
  box27031_5_gram239_run0_eq

def box27031_5_gram239 : Tree 12 := .close 18 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320
private theorem box27031_5_gram239_checked : box27031_5_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram235_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram239_run (by decide +kernel)

def box27031_5_gram235 : Tree 12 := .split 1 0xa340 0 7 (135871644451701) box27031_5_gram236 box27031_5_gram239
private theorem box27031_5_gram235_checked : box27031_5_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram234_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram235_run box27031_5_gram235_left_eq box27031_5_gram235_right_eq box27031_5_gram236_checked box27031_5_gram239_checked

private def box27031_5_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram234_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram240_run0 : Option (Grid 12) := box27031_5_gram240_run0Rows.map Grid.ofRows
private theorem box27031_5_gram240_run0_eq : (box27031_5_gram234_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram240_run0 := by decide +kernel

private theorem box27031_5_gram240_run : box27031_5_gram234_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram240_run0 :=
  box27031_5_gram240_run0_eq

private def box27031_5_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram240_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram240_left : Option (Grid 12) := box27031_5_gram240_leftRows.map Grid.ofRows
private theorem box27031_5_gram240_left_eq : splitChild? row27031Orientation.signs box27031_5_gram240_run0 0 0 0 7 (135871644451701) false = box27031_5_gram240_left := by decide +kernel

private def box27031_5_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram240_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram240_right : Option (Grid 12) := box27031_5_gram240_rightRows.map Grid.ofRows
private theorem box27031_5_gram240_right_eq : splitChild? row27031Orientation.signs box27031_5_gram240_run0 0 0 0 7 (135871644451701) true = box27031_5_gram240_right := by decide +kernel

private def box27031_5_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram240_left.bind (run row27031Orientation.signs 3 0x91747130a270))).map Grid.toRows)
private def box27031_5_gram241_run0 : Option (Grid 12) := box27031_5_gram241_run0Rows.map Grid.ofRows
private theorem box27031_5_gram241_run0_eq : (box27031_5_gram240_left.bind (run row27031Orientation.signs 3 0x91747130a270)) = box27031_5_gram241_run0 := by decide +kernel

private theorem box27031_5_gram241_run : box27031_5_gram240_left.bind (run row27031Orientation.signs 3 0x91747130a270) = box27031_5_gram241_run0 :=
  box27031_5_gram241_run0_eq

private def box27031_5_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram241_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram241_left : Option (Grid 12) := box27031_5_gram241_leftRows.map Grid.ofRows
private theorem box27031_5_gram241_left_eq : splitChild? row27031Orientation.signs box27031_5_gram241_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram241_left := by decide +kernel

private def box27031_5_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram241_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram241_right : Option (Grid 12) := box27031_5_gram241_rightRows.map Grid.ofRows
private theorem box27031_5_gram241_right_eq : splitChild? row27031Orientation.signs box27031_5_gram241_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram241_right := by decide +kernel

private def box27031_5_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram241_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_5_gram242_run0 : Option (Grid 12) := box27031_5_gram242_run0Rows.map Grid.ofRows
private theorem box27031_5_gram242_run0_eq : (box27031_5_gram241_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_5_gram242_run0 := by decide +kernel

private theorem box27031_5_gram242_run : box27031_5_gram241_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_5_gram242_run0 :=
  box27031_5_gram242_run0_eq

def box27031_5_gram242 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_5_gram242_checked : box27031_5_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram241_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram242_run (by decide +kernel)

private def box27031_5_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram241_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140))).map Grid.toRows)
private def box27031_5_gram243_run0 : Option (Grid 12) := box27031_5_gram243_run0Rows.map Grid.ofRows
private theorem box27031_5_gram243_run0_eq : (box27031_5_gram241_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140)) = box27031_5_gram243_run0 := by decide +kernel

private theorem box27031_5_gram243_run : box27031_5_gram241_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140) = box27031_5_gram243_run0 :=
  box27031_5_gram243_run0_eq

def box27031_5_gram243 : Tree 12 := .close 9 0x209792a490a4a9749274907142a0a4707140
private theorem box27031_5_gram243_checked : box27031_5_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram241_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram243_run (by decide +kernel)

def box27031_5_gram241 : Tree 12 := .split 3 0x91747130a270 4 7 (-135871644451701) box27031_5_gram242 box27031_5_gram243
private theorem box27031_5_gram241_checked : box27031_5_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram240_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram241_run box27031_5_gram241_left_eq box27031_5_gram241_right_eq box27031_5_gram242_checked box27031_5_gram243_checked

private def box27031_5_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram240_right.bind (run row27031Orientation.signs 22 0xa0949074907292a1a971a140214090a79174a97142a0a4707140a430a13071309174a370a270734071307320))).map Grid.toRows)
private def box27031_5_gram244_run0 : Option (Grid 12) := box27031_5_gram244_run0Rows.map Grid.ofRows
private theorem box27031_5_gram244_run0_eq : (box27031_5_gram240_right.bind (run row27031Orientation.signs 22 0xa0949074907292a1a971a140214090a79174a97142a0a4707140a430a13071309174a370a270734071307320)) = box27031_5_gram244_run0 := by decide +kernel

private theorem box27031_5_gram244_run : box27031_5_gram240_right.bind (run row27031Orientation.signs 22 0xa0949074907292a1a971a140214090a79174a97142a0a4707140a430a13071309174a370a270734071307320) = box27031_5_gram244_run0 :=
  box27031_5_gram244_run0_eq

def box27031_5_gram244 : Tree 12 := .close 22 0xa0949074907292a1a971a140214090a79174a97142a0a4707140a430a13071309174a370a270734071307320
private theorem box27031_5_gram244_checked : box27031_5_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram240_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram244_run (by decide +kernel)

def box27031_5_gram240 : Tree 12 := .split 1 0xa430 0 7 (135871644451701) box27031_5_gram241 box27031_5_gram244
private theorem box27031_5_gram240_checked : box27031_5_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram234_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram240_run box27031_5_gram240_left_eq box27031_5_gram240_right_eq box27031_5_gram241_checked box27031_5_gram244_checked

def box27031_5_gram234 : Tree 12 := .split 0 0x0 0 10 (-87501672239784) box27031_5_gram235 box27031_5_gram240
private theorem box27031_5_gram234_checked : box27031_5_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram220_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram234_run box27031_5_gram234_left_eq box27031_5_gram234_right_eq box27031_5_gram235_checked box27031_5_gram240_checked

def box27031_5_gram220 : Tree 12 := .split 1 0x7340 4 7 (-159249262494504) box27031_5_gram221 box27031_5_gram234
private theorem box27031_5_gram220_checked : box27031_5_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram219_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram220_run box27031_5_gram220_left_eq box27031_5_gram220_right_eq box27031_5_gram221_checked box27031_5_gram234_checked

private def box27031_5_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram219_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_5_gram245_run0 : Option (Grid 12) := box27031_5_gram245_run0Rows.map Grid.ofRows
private theorem box27031_5_gram245_run0_eq : (box27031_5_gram219_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_5_gram245_run0 := by decide +kernel

private theorem box27031_5_gram245_run : box27031_5_gram219_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_5_gram245_run0 :=
  box27031_5_gram245_run0_eq

private def box27031_5_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram245_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram245_left : Option (Grid 12) := box27031_5_gram245_leftRows.map Grid.ofRows
private theorem box27031_5_gram245_left_eq : splitChild? row27031Orientation.signs box27031_5_gram245_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram245_left := by decide +kernel

private def box27031_5_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram245_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram245_right : Option (Grid 12) := box27031_5_gram245_rightRows.map Grid.ofRows
private theorem box27031_5_gram245_right_eq : splitChild? row27031Orientation.signs box27031_5_gram245_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram245_right := by decide +kernel

private def box27031_5_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram245_left.bind (run row27031Orientation.signs 32 0x21402130421032104297219792a09072a971907192a0a27092a7917490727032a971907174314231a270327073407130213092a7429791747032a971a2707340713091747032743132a0a27073407130703232a0a2707340703232a0a2707340703232a0a270a3407340a4977194))).map Grid.toRows)
private def box27031_5_gram246_run0 : Option (Grid 12) := box27031_5_gram246_run0Rows.map Grid.ofRows
private theorem box27031_5_gram246_run0_eq : (box27031_5_gram245_left.bind (run row27031Orientation.signs 32 0x21402130421032104297219792a09072a971907192a0a27092a7917490727032a971907174314231a270327073407130213092a7429791747032a971a2707340713091747032743132a0a27073407130703232a0a2707340703232a0a2707340703232a0a270a3407340a4977194)) = box27031_5_gram246_run0 := by decide +kernel

private def box27031_5_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram246_run0.bind (run row27031Orientation.signs 23 0x21402130421032104297219792a09072a971907192a0a27092a7917490727032a971907174314231a27032707340))).map Grid.toRows)
private def box27031_5_gram246_run32 : Option (Grid 12) := box27031_5_gram246_run32Rows.map Grid.ofRows
private theorem box27031_5_gram246_run32_eq : (box27031_5_gram246_run0.bind (run row27031Orientation.signs 23 0x21402130421032104297219792a09072a971907192a0a27092a7917490727032a971907174314231a27032707340)) = box27031_5_gram246_run32 := by decide +kernel

private theorem box27031_5_gram246_run : box27031_5_gram245_left.bind (run row27031Orientation.signs 55 0x21402130421032104297219792a09072a971907192a0a27092a7917490727032a971907174314231a270327073407130213092a7429791747032a971a2707340713091747032743132a0a27073407130703232a0a2707340703232a0a2707340703232a0a270a3407340a4977194) = box27031_5_gram246_run32 :=
  run_from_eq row27031Orientation.signs 32 23 0x21402130421032104297219792a09072a971907192a0a27092a7917490727032a971907174314231a270327073407130213092a7429791747032a971a2707340713091747032743132a0a27073407130703232a0a2707340703232a0a2707340703232a0a270a3407340a4977194 box27031_5_gram246_run0_eq (box27031_5_gram246_run32_eq)

def box27031_5_gram246 : Tree 12 := .close 55 0x21402130421032104297219792a09072a971907192a0a27092a7917490727032a971907174314231a270327073407130213092a7429791747032a971a2707340713091747032743132a0a27073407130703232a0a2707340703232a0a2707340703232a0a270a3407340a4977194
private theorem box27031_5_gram246_checked : box27031_5_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram245_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram246_run (by decide +kernel)

private theorem box27031_5_gram247_run : box27031_5_gram245_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram245_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram245_right

private def box27031_5_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram245_right 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram247_left : Option (Grid 12) := box27031_5_gram247_leftRows.map Grid.ofRows
private theorem box27031_5_gram247_left_eq : splitChild? row27031Orientation.signs box27031_5_gram245_right 0 0 0 10 (-87501672239784) false = box27031_5_gram247_left := by decide +kernel

private def box27031_5_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram245_right 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram247_right : Option (Grid 12) := box27031_5_gram247_rightRows.map Grid.ofRows
private theorem box27031_5_gram247_right_eq : splitChild? row27031Orientation.signs box27031_5_gram245_right 0 0 0 10 (-87501672239784) true = box27031_5_gram247_right := by decide +kernel

private theorem box27031_5_gram248_run : box27031_5_gram247_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram247_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram247_left

private def box27031_5_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram247_left 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram248_left : Option (Grid 12) := box27031_5_gram248_leftRows.map Grid.ofRows
private theorem box27031_5_gram248_left_eq : splitChild? row27031Orientation.signs box27031_5_gram247_left 0 0 0 7 (182626880537307) false = box27031_5_gram248_left := by decide +kernel

private def box27031_5_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram247_left 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram248_right : Option (Grid 12) := box27031_5_gram248_rightRows.map Grid.ofRows
private theorem box27031_5_gram248_right_eq : splitChild? row27031Orientation.signs box27031_5_gram247_left 0 0 0 7 (182626880537307) true = box27031_5_gram248_right := by decide +kernel

private def box27031_5_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram248_left.bind (run row27031Orientation.signs 9 0xa430a1302130a3209174a270327073407140))).map Grid.toRows)
private def box27031_5_gram249_run0 : Option (Grid 12) := box27031_5_gram249_run0Rows.map Grid.ofRows
private theorem box27031_5_gram249_run0_eq : (box27031_5_gram248_left.bind (run row27031Orientation.signs 9 0xa430a1302130a3209174a270327073407140)) = box27031_5_gram249_run0 := by decide +kernel

private theorem box27031_5_gram249_run : box27031_5_gram248_left.bind (run row27031Orientation.signs 9 0xa430a1302130a3209174a270327073407140) = box27031_5_gram249_run0 :=
  box27031_5_gram249_run0_eq

private def box27031_5_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram249_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram249_left : Option (Grid 12) := box27031_5_gram249_leftRows.map Grid.ofRows
private theorem box27031_5_gram249_left_eq : splitChild? row27031Orientation.signs box27031_5_gram249_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram249_left := by decide +kernel

private def box27031_5_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram249_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram249_right : Option (Grid 12) := box27031_5_gram249_rightRows.map Grid.ofRows
private theorem box27031_5_gram249_right_eq : splitChild? row27031Orientation.signs box27031_5_gram249_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram249_right := by decide +kernel

private def box27031_5_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram249_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140))).map Grid.toRows)
private def box27031_5_gram250_run0 : Option (Grid 12) := box27031_5_gram250_run0Rows.map Grid.ofRows
private theorem box27031_5_gram250_run0_eq : (box27031_5_gram249_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140)) = box27031_5_gram250_run0 := by decide +kernel

private theorem box27031_5_gram250_run : box27031_5_gram249_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140) = box27031_5_gram250_run0 :=
  box27031_5_gram250_run0_eq

def box27031_5_gram250 : Tree 12 := .close 13 0x432121402130429792a1a97142a032a0a340a497719491747140
private theorem box27031_5_gram250_checked : box27031_5_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram249_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram250_run (by decide +kernel)

private def box27031_5_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram249_right.bind (run row27031Orientation.signs 7 0x7240429792a1a97142a0a4707140))).map Grid.toRows)
private def box27031_5_gram251_run0 : Option (Grid 12) := box27031_5_gram251_run0Rows.map Grid.ofRows
private theorem box27031_5_gram251_run0_eq : (box27031_5_gram249_right.bind (run row27031Orientation.signs 7 0x7240429792a1a97142a0a4707140)) = box27031_5_gram251_run0 := by decide +kernel

private theorem box27031_5_gram251_run : box27031_5_gram249_right.bind (run row27031Orientation.signs 7 0x7240429792a1a97142a0a4707140) = box27031_5_gram251_run0 :=
  box27031_5_gram251_run0_eq

def box27031_5_gram251 : Tree 12 := .close 7 0x7240429792a1a97142a0a4707140
private theorem box27031_5_gram251_checked : box27031_5_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram249_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram251_run (by decide +kernel)

def box27031_5_gram249 : Tree 12 := .split 9 0xa430a1302130a3209174a270327073407140 4 7 (-135871644451701) box27031_5_gram250 box27031_5_gram251
private theorem box27031_5_gram249_checked : box27031_5_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram248_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram249_run box27031_5_gram249_left_eq box27031_5_gram249_right_eq box27031_5_gram250_checked box27031_5_gram251_checked

private def box27031_5_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram248_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320))).map Grid.toRows)
private def box27031_5_gram252_run0 : Option (Grid 12) := box27031_5_gram252_run0Rows.map Grid.ofRows
private theorem box27031_5_gram252_run0_eq : (box27031_5_gram248_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320)) = box27031_5_gram252_run0 := by decide +kernel

private theorem box27031_5_gram252_run : box27031_5_gram248_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320) = box27031_5_gram252_run0 :=
  box27031_5_gram252_run0_eq

private def box27031_5_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram252_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram252_left : Option (Grid 12) := box27031_5_gram252_leftRows.map Grid.ofRows
private theorem box27031_5_gram252_left_eq : splitChild? row27031Orientation.signs box27031_5_gram252_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram252_left := by decide +kernel

private def box27031_5_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram252_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram252_right : Option (Grid 12) := box27031_5_gram252_rightRows.map Grid.ofRows
private theorem box27031_5_gram252_right_eq : splitChild? row27031Orientation.signs box27031_5_gram252_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram252_right := by decide +kernel

private def box27031_5_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram252_left.bind (run row27031Orientation.signs 12 0x319493729172927192317194937491742173714373407140))).map Grid.toRows)
private def box27031_5_gram253_run0 : Option (Grid 12) := box27031_5_gram253_run0Rows.map Grid.ofRows
private theorem box27031_5_gram253_run0_eq : (box27031_5_gram252_left.bind (run row27031Orientation.signs 12 0x319493729172927192317194937491742173714373407140)) = box27031_5_gram253_run0 := by decide +kernel

private theorem box27031_5_gram253_run : box27031_5_gram252_left.bind (run row27031Orientation.signs 12 0x319493729172927192317194937491742173714373407140) = box27031_5_gram253_run0 :=
  box27031_5_gram253_run0_eq

def box27031_5_gram253 : Tree 12 := .close 12 0x319493729172927192317194937491742173714373407140
private theorem box27031_5_gram253_checked : box27031_5_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram252_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram253_run (by decide +kernel)

private def box27031_5_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram252_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140))).map Grid.toRows)
private def box27031_5_gram254_run0 : Option (Grid 12) := box27031_5_gram254_run0Rows.map Grid.ofRows
private theorem box27031_5_gram254_run0_eq : (box27031_5_gram252_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140)) = box27031_5_gram254_run0 := by decide +kernel

private theorem box27031_5_gram254_run : box27031_5_gram252_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140) = box27031_5_gram254_run0 :=
  box27031_5_gram254_run0_eq

def box27031_5_gram254 : Tree 12 := .close 7 0x42104297219792a1a97191747140
private theorem box27031_5_gram254_checked : box27031_5_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram252_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram254_run (by decide +kernel)

def box27031_5_gram252 : Tree 12 := .split 9 0x42a0a430a1302130a320a270327073407320 4 7 (-135871644451701) box27031_5_gram253 box27031_5_gram254
private theorem box27031_5_gram252_checked : box27031_5_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram248_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram252_run box27031_5_gram252_left_eq box27031_5_gram252_right_eq box27031_5_gram253_checked box27031_5_gram254_checked

def box27031_5_gram248 : Tree 12 := .split 0 0x0 0 7 (182626880537307) box27031_5_gram249 box27031_5_gram252
private theorem box27031_5_gram248_checked : box27031_5_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram247_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram248_run box27031_5_gram248_left_eq box27031_5_gram248_right_eq box27031_5_gram249_checked box27031_5_gram252_checked

private def box27031_5_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram247_right.bind (run row27031Orientation.signs 3 0x423032a0a270))).map Grid.toRows)
private def box27031_5_gram255_run0 : Option (Grid 12) := box27031_5_gram255_run0Rows.map Grid.ofRows
private theorem box27031_5_gram255_run0_eq : (box27031_5_gram247_right.bind (run row27031Orientation.signs 3 0x423032a0a270)) = box27031_5_gram255_run0 := by decide +kernel

private theorem box27031_5_gram255_run : box27031_5_gram247_right.bind (run row27031Orientation.signs 3 0x423032a0a270) = box27031_5_gram255_run0 :=
  box27031_5_gram255_run0_eq

private def box27031_5_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram255_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram255_left : Option (Grid 12) := box27031_5_gram255_leftRows.map Grid.ofRows
private theorem box27031_5_gram255_left_eq : splitChild? row27031Orientation.signs box27031_5_gram255_run0 0 0 0 7 (182626880537307) false = box27031_5_gram255_left := by decide +kernel

private def box27031_5_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram255_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram255_right : Option (Grid 12) := box27031_5_gram255_rightRows.map Grid.ofRows
private theorem box27031_5_gram255_right_eq : splitChild? row27031Orientation.signs box27031_5_gram255_run0 0 0 0 7 (182626880537307) true = box27031_5_gram255_right := by decide +kernel

private def box27031_5_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram255_left.bind (run row27031Orientation.signs 2 0xa430a270))).map Grid.toRows)
private def box27031_5_gram256_run0 : Option (Grid 12) := box27031_5_gram256_run0Rows.map Grid.ofRows
private theorem box27031_5_gram256_run0_eq : (box27031_5_gram255_left.bind (run row27031Orientation.signs 2 0xa430a270)) = box27031_5_gram256_run0 := by decide +kernel

private theorem box27031_5_gram256_run : box27031_5_gram255_left.bind (run row27031Orientation.signs 2 0xa430a270) = box27031_5_gram256_run0 :=
  box27031_5_gram256_run0_eq

private def box27031_5_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram256_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram256_left : Option (Grid 12) := box27031_5_gram256_leftRows.map Grid.ofRows
private theorem box27031_5_gram256_left_eq : splitChild? row27031Orientation.signs box27031_5_gram256_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram256_left := by decide +kernel

private def box27031_5_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram256_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram256_right : Option (Grid 12) := box27031_5_gram256_rightRows.map Grid.ofRows
private theorem box27031_5_gram256_right_eq : splitChild? row27031Orientation.signs box27031_5_gram256_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram256_right := by decide +kernel

private def box27031_5_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram256_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a9712130917432a0a340719442a0a4707140))).map Grid.toRows)
private def box27031_5_gram257_run0 : Option (Grid 12) := box27031_5_gram257_run0Rows.map Grid.ofRows
private theorem box27031_5_gram257_run0_eq : (box27031_5_gram256_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a9712130917432a0a340719442a0a4707140)) = box27031_5_gram257_run0 := by decide +kernel

private theorem box27031_5_gram257_run : box27031_5_gram256_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a9712130917432a0a340719442a0a4707140) = box27031_5_gram257_run0 :=
  box27031_5_gram257_run0_eq

def box27031_5_gram257 : Tree 12 := .close 13 0x42104297219792a1a9712130917432a0a340719442a0a4707140
private theorem box27031_5_gram257_checked : box27031_5_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram256_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram257_run (by decide +kernel)

private def box27031_5_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram256_right.bind (run row27031Orientation.signs 13 0xa0949074907292a1a971a470a430a13021309174a37073407140))).map Grid.toRows)
private def box27031_5_gram258_run0 : Option (Grid 12) := box27031_5_gram258_run0Rows.map Grid.ofRows
private theorem box27031_5_gram258_run0_eq : (box27031_5_gram256_right.bind (run row27031Orientation.signs 13 0xa0949074907292a1a971a470a430a13021309174a37073407140)) = box27031_5_gram258_run0 := by decide +kernel

private theorem box27031_5_gram258_run : box27031_5_gram256_right.bind (run row27031Orientation.signs 13 0xa0949074907292a1a971a470a430a13021309174a37073407140) = box27031_5_gram258_run0 :=
  box27031_5_gram258_run0_eq

def box27031_5_gram258 : Tree 12 := .close 13 0xa0949074907292a1a971a470a430a13021309174a37073407140
private theorem box27031_5_gram258_checked : box27031_5_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram256_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram258_run (by decide +kernel)

def box27031_5_gram256 : Tree 12 := .split 2 0xa430a270 4 7 (-135871644451701) box27031_5_gram257 box27031_5_gram258
private theorem box27031_5_gram256_checked : box27031_5_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram255_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram256_run box27031_5_gram256_left_eq box27031_5_gram256_right_eq box27031_5_gram257_checked box27031_5_gram258_checked

private def box27031_5_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram255_right.bind (run row27031Orientation.signs 7 0x4231213032a0a270a340a4707320))).map Grid.toRows)
private def box27031_5_gram259_run0 : Option (Grid 12) := box27031_5_gram259_run0Rows.map Grid.ofRows
private theorem box27031_5_gram259_run0_eq : (box27031_5_gram255_right.bind (run row27031Orientation.signs 7 0x4231213032a0a270a340a4707320)) = box27031_5_gram259_run0 := by decide +kernel

private theorem box27031_5_gram259_run : box27031_5_gram255_right.bind (run row27031Orientation.signs 7 0x4231213032a0a270a340a4707320) = box27031_5_gram259_run0 :=
  box27031_5_gram259_run0_eq

private def box27031_5_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram259_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram259_left : Option (Grid 12) := box27031_5_gram259_leftRows.map Grid.ofRows
private theorem box27031_5_gram259_left_eq : splitChild? row27031Orientation.signs box27031_5_gram259_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram259_left := by decide +kernel

private def box27031_5_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram259_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram259_right : Option (Grid 12) := box27031_5_gram259_rightRows.map Grid.ofRows
private theorem box27031_5_gram259_right_eq : splitChild? row27031Orientation.signs box27031_5_gram259_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram259_right := by decide +kernel

private def box27031_5_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram259_left.bind (run row27031Orientation.signs 18 0x1094914390439372917290729271923132a0a34071949374917421737143a47073407140))).map Grid.toRows)
private def box27031_5_gram260_run0 : Option (Grid 12) := box27031_5_gram260_run0Rows.map Grid.ofRows
private theorem box27031_5_gram260_run0_eq : (box27031_5_gram259_left.bind (run row27031Orientation.signs 18 0x1094914390439372917290729271923132a0a34071949374917421737143a47073407140)) = box27031_5_gram260_run0 := by decide +kernel

private theorem box27031_5_gram260_run : box27031_5_gram259_left.bind (run row27031Orientation.signs 18 0x1094914390439372917290729271923132a0a34071949374917421737143a47073407140) = box27031_5_gram260_run0 :=
  box27031_5_gram260_run0_eq

def box27031_5_gram260 : Tree 12 := .close 18 0x1094914390439372917290729271923132a0a34071949374917421737143a47073407140
private theorem box27031_5_gram260_checked : box27031_5_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram259_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram260_run (by decide +kernel)

private def box27031_5_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram259_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140))).map Grid.toRows)
private def box27031_5_gram261_run0 : Option (Grid 12) := box27031_5_gram261_run0Rows.map Grid.ofRows
private theorem box27031_5_gram261_run0_eq : (box27031_5_gram259_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140)) = box27031_5_gram261_run0 := by decide +kernel

private theorem box27031_5_gram261_run : box27031_5_gram259_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140) = box27031_5_gram261_run0 :=
  box27031_5_gram261_run0_eq

def box27031_5_gram261 : Tree 12 := .close 7 0x4210429721979231937491747140
private theorem box27031_5_gram261_checked : box27031_5_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram259_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram261_run (by decide +kernel)

def box27031_5_gram259 : Tree 12 := .split 7 0x4231213032a0a270a340a4707320 4 7 (-135871644451701) box27031_5_gram260 box27031_5_gram261
private theorem box27031_5_gram259_checked : box27031_5_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram255_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram259_run box27031_5_gram259_left_eq box27031_5_gram259_right_eq box27031_5_gram260_checked box27031_5_gram261_checked

def box27031_5_gram255 : Tree 12 := .split 3 0x423032a0a270 0 7 (182626880537307) box27031_5_gram256 box27031_5_gram259
private theorem box27031_5_gram255_checked : box27031_5_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram247_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram255_run box27031_5_gram255_left_eq box27031_5_gram255_right_eq box27031_5_gram256_checked box27031_5_gram259_checked

def box27031_5_gram247 : Tree 12 := .split 0 0x0 0 10 (-87501672239784) box27031_5_gram248 box27031_5_gram255
private theorem box27031_5_gram247_checked : box27031_5_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram245_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram247_run box27031_5_gram247_left_eq box27031_5_gram247_right_eq box27031_5_gram248_checked box27031_5_gram255_checked

def box27031_5_gram245 : Tree 12 := .split 1 0x7320 4 7 (-159249262494504) box27031_5_gram246 box27031_5_gram247
private theorem box27031_5_gram245_checked : box27031_5_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram219_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram245_run box27031_5_gram245_left_eq box27031_5_gram245_right_eq box27031_5_gram246_checked box27031_5_gram247_checked

def box27031_5_gram219 : Tree 12 := .split 1 0xa130 0 7 (159249262494504) box27031_5_gram220 box27031_5_gram245
private theorem box27031_5_gram219_checked : box27031_5_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram218_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram219_run box27031_5_gram219_left_eq box27031_5_gram219_right_eq box27031_5_gram220_checked box27031_5_gram245_checked

private theorem box27031_5_gram262_run : box27031_5_gram218_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram218_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram218_right

private def box27031_5_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram218_right 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27031_5_gram262_left : Option (Grid 12) := box27031_5_gram262_leftRows.map Grid.ofRows
private theorem box27031_5_gram262_left_eq : splitChild? row27031Orientation.signs box27031_5_gram218_right 0 0 0 7 (159249262494504) false = box27031_5_gram262_left := by decide +kernel

private def box27031_5_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram218_right 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27031_5_gram262_right : Option (Grid 12) := box27031_5_gram262_rightRows.map Grid.ofRows
private theorem box27031_5_gram262_right_eq : splitChild? row27031Orientation.signs box27031_5_gram218_right 0 0 0 7 (159249262494504) true = box27031_5_gram262_right := by decide +kernel

private def box27031_5_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram262_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_5_gram263_run0 : Option (Grid 12) := box27031_5_gram263_run0Rows.map Grid.ofRows
private theorem box27031_5_gram263_run0_eq : (box27031_5_gram262_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_5_gram263_run0 := by decide +kernel

private theorem box27031_5_gram263_run : box27031_5_gram262_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_5_gram263_run0 :=
  box27031_5_gram263_run0_eq

private def box27031_5_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram263_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram263_left : Option (Grid 12) := box27031_5_gram263_leftRows.map Grid.ofRows
private theorem box27031_5_gram263_left_eq : splitChild? row27031Orientation.signs box27031_5_gram263_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram263_left := by decide +kernel

private def box27031_5_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram263_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram263_right : Option (Grid 12) := box27031_5_gram263_rightRows.map Grid.ofRows
private theorem box27031_5_gram263_right_eq : splitChild? row27031Orientation.signs box27031_5_gram263_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram263_right := by decide +kernel

private def box27031_5_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram263_left.bind (run row27031Orientation.signs 3 0xa49742977194))).map Grid.toRows)
private def box27031_5_gram264_run0 : Option (Grid 12) := box27031_5_gram264_run0Rows.map Grid.ofRows
private theorem box27031_5_gram264_run0_eq : (box27031_5_gram263_left.bind (run row27031Orientation.signs 3 0xa49742977194)) = box27031_5_gram264_run0 := by decide +kernel

private theorem box27031_5_gram264_run : box27031_5_gram263_left.bind (run row27031Orientation.signs 3 0xa49742977194) = box27031_5_gram264_run0 :=
  box27031_5_gram264_run0_eq

private def box27031_5_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram264_run0 0 0 0 10 (-40100541703653) false).map Grid.toRows)
private def box27031_5_gram264_left : Option (Grid 12) := box27031_5_gram264_leftRows.map Grid.ofRows
private theorem box27031_5_gram264_left_eq : splitChild? row27031Orientation.signs box27031_5_gram264_run0 0 0 0 10 (-40100541703653) false = box27031_5_gram264_left := by decide +kernel

private def box27031_5_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram264_run0 0 0 0 10 (-40100541703653) true).map Grid.toRows)
private def box27031_5_gram264_right : Option (Grid 12) := box27031_5_gram264_rightRows.map Grid.ofRows
private theorem box27031_5_gram264_right_eq : splitChild? row27031Orientation.signs box27031_5_gram264_run0 0 0 0 10 (-40100541703653) true = box27031_5_gram264_right := by decide +kernel

private def box27031_5_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram264_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_5_gram265_run0 : Option (Grid 12) := box27031_5_gram265_run0Rows.map Grid.ofRows
private theorem box27031_5_gram265_run0_eq : (box27031_5_gram264_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_5_gram265_run0 := by decide +kernel

private theorem box27031_5_gram265_run : box27031_5_gram264_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_5_gram265_run0 :=
  box27031_5_gram265_run0_eq

private def box27031_5_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram265_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram265_left : Option (Grid 12) := box27031_5_gram265_leftRows.map Grid.ofRows
private theorem box27031_5_gram265_left_eq : splitChild? row27031Orientation.signs box27031_5_gram265_run0 0 0 0 7 (135871644451701) false = box27031_5_gram265_left := by decide +kernel

private def box27031_5_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram265_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram265_right : Option (Grid 12) := box27031_5_gram265_rightRows.map Grid.ofRows
private theorem box27031_5_gram265_right_eq : splitChild? row27031Orientation.signs box27031_5_gram265_run0 0 0 0 7 (135871644451701) true = box27031_5_gram265_right := by decide +kernel

private def box27031_5_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram265_left.bind (run row27031Orientation.signs 3 0x90a79072a270))).map Grid.toRows)
private def box27031_5_gram266_run0 : Option (Grid 12) := box27031_5_gram266_run0Rows.map Grid.ofRows
private theorem box27031_5_gram266_run0_eq : (box27031_5_gram265_left.bind (run row27031Orientation.signs 3 0x90a79072a270)) = box27031_5_gram266_run0 := by decide +kernel

private theorem box27031_5_gram266_run : box27031_5_gram265_left.bind (run row27031Orientation.signs 3 0x90a79072a270) = box27031_5_gram266_run0 :=
  box27031_5_gram266_run0_eq

private def box27031_5_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram266_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram266_left : Option (Grid 12) := box27031_5_gram266_leftRows.map Grid.ofRows
private theorem box27031_5_gram266_left_eq : splitChild? row27031Orientation.signs box27031_5_gram266_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram266_left := by decide +kernel

private def box27031_5_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram266_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram266_right : Option (Grid 12) := box27031_5_gram266_rightRows.map Grid.ofRows
private theorem box27031_5_gram266_right_eq : splitChild? row27031Orientation.signs box27031_5_gram266_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram266_right := by decide +kernel

private def box27031_5_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram266_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a49174a971907132a0a4977194917473407140))).map Grid.toRows)
private def box27031_5_gram267_run0 : Option (Grid 12) := box27031_5_gram267_run0Rows.map Grid.ofRows
private theorem box27031_5_gram267_run0_eq : (box27031_5_gram266_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a49174a971907132a0a4977194917473407140)) = box27031_5_gram267_run0 := by decide +kernel

private theorem box27031_5_gram267_run : box27031_5_gram266_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a49174a971907132a0a4977194917473407140) = box27031_5_gram267_run0 :=
  box27031_5_gram267_run0_eq

def box27031_5_gram267 : Tree 12 := .close 15 0x904393729072934192a090a49174a971907132a0a4977194917473407140
private theorem box27031_5_gram267_checked : box27031_5_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram266_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram267_run (by decide +kernel)

private def box27031_5_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram266_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_5_gram268_run0 : Option (Grid 12) := box27031_5_gram268_run0Rows.map Grid.ofRows
private theorem box27031_5_gram268_run0_eq : (box27031_5_gram266_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_5_gram268_run0 := by decide +kernel

private theorem box27031_5_gram268_run : box27031_5_gram266_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_5_gram268_run0 :=
  box27031_5_gram268_run0_eq

def box27031_5_gram268 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_5_gram268_checked : box27031_5_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram266_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram268_run (by decide +kernel)

def box27031_5_gram266 : Tree 12 := .split 3 0x90a79072a270 4 7 (-182626880537307) box27031_5_gram267 box27031_5_gram268
private theorem box27031_5_gram266_checked : box27031_5_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram265_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram266_run box27031_5_gram266_left_eq box27031_5_gram266_right_eq box27031_5_gram267_checked box27031_5_gram268_checked

private def box27031_5_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram265_right.bind (run row27031Orientation.signs 20 0x21402130429792a42143a97132a0a340a140a420429792a0907292a790a7a971917442a0a2707140))).map Grid.toRows)
private def box27031_5_gram269_run0 : Option (Grid 12) := box27031_5_gram269_run0Rows.map Grid.ofRows
private theorem box27031_5_gram269_run0_eq : (box27031_5_gram265_right.bind (run row27031Orientation.signs 20 0x21402130429792a42143a97132a0a340a140a420429792a0907292a790a7a971917442a0a2707140)) = box27031_5_gram269_run0 := by decide +kernel

private theorem box27031_5_gram269_run : box27031_5_gram265_right.bind (run row27031Orientation.signs 20 0x21402130429792a42143a97132a0a340a140a420429792a0907292a790a7a971917442a0a2707140) = box27031_5_gram269_run0 :=
  box27031_5_gram269_run0_eq

def box27031_5_gram269 : Tree 12 := .close 20 0x21402130429792a42143a97132a0a340a140a420429792a0907292a790a7a971917442a0a2707140
private theorem box27031_5_gram269_checked : box27031_5_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram265_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram269_run (by decide +kernel)

def box27031_5_gram265 : Tree 12 := .split 3 0xa130a340a430 0 7 (135871644451701) box27031_5_gram266 box27031_5_gram269
private theorem box27031_5_gram265_checked : box27031_5_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram264_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram265_run box27031_5_gram265_left_eq box27031_5_gram265_right_eq box27031_5_gram266_checked box27031_5_gram269_checked

private def box27031_5_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram264_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram270_run0 : Option (Grid 12) := box27031_5_gram270_run0Rows.map Grid.ofRows
private theorem box27031_5_gram270_run0_eq : (box27031_5_gram264_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram270_run0 := by decide +kernel

private theorem box27031_5_gram270_run : box27031_5_gram264_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram270_run0 :=
  box27031_5_gram270_run0_eq

private def box27031_5_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram270_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram270_left : Option (Grid 12) := box27031_5_gram270_leftRows.map Grid.ofRows
private theorem box27031_5_gram270_left_eq : splitChild? row27031Orientation.signs box27031_5_gram270_run0 0 0 0 7 (135871644451701) false = box27031_5_gram270_left := by decide +kernel

private def box27031_5_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram270_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram270_right : Option (Grid 12) := box27031_5_gram270_rightRows.map Grid.ofRows
private theorem box27031_5_gram270_right_eq : splitChild? row27031Orientation.signs box27031_5_gram270_run0 0 0 0 7 (135871644451701) true = box27031_5_gram270_right := by decide +kernel

private def box27031_5_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram270_left.bind (run row27031Orientation.signs 3 0x90a79072a270))).map Grid.toRows)
private def box27031_5_gram271_run0 : Option (Grid 12) := box27031_5_gram271_run0Rows.map Grid.ofRows
private theorem box27031_5_gram271_run0_eq : (box27031_5_gram270_left.bind (run row27031Orientation.signs 3 0x90a79072a270)) = box27031_5_gram271_run0 := by decide +kernel

private theorem box27031_5_gram271_run : box27031_5_gram270_left.bind (run row27031Orientation.signs 3 0x90a79072a270) = box27031_5_gram271_run0 :=
  box27031_5_gram271_run0_eq

private def box27031_5_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram271_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram271_left : Option (Grid 12) := box27031_5_gram271_leftRows.map Grid.ofRows
private theorem box27031_5_gram271_left_eq : splitChild? row27031Orientation.signs box27031_5_gram271_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram271_left := by decide +kernel

private def box27031_5_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram271_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram271_right : Option (Grid 12) := box27031_5_gram271_rightRows.map Grid.ofRows
private theorem box27031_5_gram271_right_eq : splitChild? row27031Orientation.signs box27031_5_gram271_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram271_right := by decide +kernel

private def box27031_5_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram271_left.bind (run row27031Orientation.signs 7 0xa940a430a094907292a7a974a470))).map Grid.toRows)
private def box27031_5_gram272_run0 : Option (Grid 12) := box27031_5_gram272_run0Rows.map Grid.ofRows
private theorem box27031_5_gram272_run0_eq : (box27031_5_gram271_left.bind (run row27031Orientation.signs 7 0xa940a430a094907292a7a974a470)) = box27031_5_gram272_run0 := by decide +kernel

private theorem box27031_5_gram272_run : box27031_5_gram271_left.bind (run row27031Orientation.signs 7 0xa940a430a094907292a7a974a470) = box27031_5_gram272_run0 :=
  box27031_5_gram272_run0_eq

def box27031_5_gram272 : Tree 12 := .close 7 0xa940a430a094907292a7a974a470
private theorem box27031_5_gram272_checked : box27031_5_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram271_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram272_run (by decide +kernel)

private def box27031_5_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram271_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_5_gram273_run0 : Option (Grid 12) := box27031_5_gram273_run0Rows.map Grid.ofRows
private theorem box27031_5_gram273_run0_eq : (box27031_5_gram271_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_5_gram273_run0 := by decide +kernel

private theorem box27031_5_gram273_run : box27031_5_gram271_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_5_gram273_run0 :=
  box27031_5_gram273_run0_eq

def box27031_5_gram273 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_5_gram273_checked : box27031_5_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram271_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram273_run (by decide +kernel)

def box27031_5_gram271 : Tree 12 := .split 3 0x90a79072a270 4 7 (-182626880537307) box27031_5_gram272 box27031_5_gram273
private theorem box27031_5_gram271_checked : box27031_5_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram270_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram271_run box27031_5_gram271_left_eq box27031_5_gram271_right_eq box27031_5_gram272_checked box27031_5_gram273_checked

private def box27031_5_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram270_right.bind (run row27031Orientation.signs 8 0xa13032a0a34090a7a470a27073407320))).map Grid.toRows)
private def box27031_5_gram274_run0 : Option (Grid 12) := box27031_5_gram274_run0Rows.map Grid.ofRows
private theorem box27031_5_gram274_run0_eq : (box27031_5_gram270_right.bind (run row27031Orientation.signs 8 0xa13032a0a34090a7a470a27073407320)) = box27031_5_gram274_run0 := by decide +kernel

private theorem box27031_5_gram274_run : box27031_5_gram270_right.bind (run row27031Orientation.signs 8 0xa13032a0a34090a7a470a27073407320) = box27031_5_gram274_run0 :=
  box27031_5_gram274_run0_eq

private def box27031_5_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram274_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram274_left : Option (Grid 12) := box27031_5_gram274_leftRows.map Grid.ofRows
private theorem box27031_5_gram274_left_eq : splitChild? row27031Orientation.signs box27031_5_gram274_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram274_left := by decide +kernel

private def box27031_5_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram274_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram274_right : Option (Grid 12) := box27031_5_gram274_rightRows.map Grid.ofRows
private theorem box27031_5_gram274_right_eq : splitChild? row27031Orientation.signs box27031_5_gram274_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram274_right := by decide +kernel

private def box27031_5_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram274_left.bind (run row27031Orientation.signs 12 0x904393729072934192a032a0a34091a490a4a974a4707340))).map Grid.toRows)
private def box27031_5_gram275_run0 : Option (Grid 12) := box27031_5_gram275_run0Rows.map Grid.ofRows
private theorem box27031_5_gram275_run0_eq : (box27031_5_gram274_left.bind (run row27031Orientation.signs 12 0x904393729072934192a032a0a34091a490a4a974a4707340)) = box27031_5_gram275_run0 := by decide +kernel

private theorem box27031_5_gram275_run : box27031_5_gram274_left.bind (run row27031Orientation.signs 12 0x904393729072934192a032a0a34091a490a4a974a4707340) = box27031_5_gram275_run0 :=
  box27031_5_gram275_run0_eq

def box27031_5_gram275 : Tree 12 := .close 12 0x904393729072934192a032a0a34091a490a4a974a4707340
private theorem box27031_5_gram275_checked : box27031_5_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram274_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram275_run (by decide +kernel)

private def box27031_5_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram274_right.bind (run row27031Orientation.signs 10 0x904393729072934192a092a790a4a97491747140))).map Grid.toRows)
private def box27031_5_gram276_run0 : Option (Grid 12) := box27031_5_gram276_run0Rows.map Grid.ofRows
private theorem box27031_5_gram276_run0_eq : (box27031_5_gram274_right.bind (run row27031Orientation.signs 10 0x904393729072934192a092a790a4a97491747140)) = box27031_5_gram276_run0 := by decide +kernel

private theorem box27031_5_gram276_run : box27031_5_gram274_right.bind (run row27031Orientation.signs 10 0x904393729072934192a092a790a4a97491747140) = box27031_5_gram276_run0 :=
  box27031_5_gram276_run0_eq

def box27031_5_gram276 : Tree 12 := .close 10 0x904393729072934192a092a790a4a97491747140
private theorem box27031_5_gram276_checked : box27031_5_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram274_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram276_run (by decide +kernel)

def box27031_5_gram274 : Tree 12 := .split 8 0xa13032a0a34090a7a470a27073407320 4 7 (-182626880537307) box27031_5_gram275 box27031_5_gram276
private theorem box27031_5_gram274_checked : box27031_5_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram270_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram274_run box27031_5_gram274_left_eq box27031_5_gram274_right_eq box27031_5_gram275_checked box27031_5_gram276_checked

def box27031_5_gram270 : Tree 12 := .split 1 0xa430 0 7 (135871644451701) box27031_5_gram271 box27031_5_gram274
private theorem box27031_5_gram270_checked : box27031_5_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram264_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram270_run box27031_5_gram270_left_eq box27031_5_gram270_right_eq box27031_5_gram271_checked box27031_5_gram274_checked

def box27031_5_gram264 : Tree 12 := .split 3 0xa49742977194 0 10 (-40100541703653) box27031_5_gram265 box27031_5_gram270
private theorem box27031_5_gram264_checked : box27031_5_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram263_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram264_run box27031_5_gram264_left_eq box27031_5_gram264_right_eq box27031_5_gram265_checked box27031_5_gram270_checked

private theorem box27031_5_gram277_run : box27031_5_gram263_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram263_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram263_right

private def box27031_5_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram263_right 0 0 0 10 (-40100541703653) false).map Grid.toRows)
private def box27031_5_gram277_left : Option (Grid 12) := box27031_5_gram277_leftRows.map Grid.ofRows
private theorem box27031_5_gram277_left_eq : splitChild? row27031Orientation.signs box27031_5_gram263_right 0 0 0 10 (-40100541703653) false = box27031_5_gram277_left := by decide +kernel

private def box27031_5_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram263_right 0 0 0 10 (-40100541703653) true).map Grid.toRows)
private def box27031_5_gram277_right : Option (Grid 12) := box27031_5_gram277_rightRows.map Grid.ofRows
private theorem box27031_5_gram277_right_eq : splitChild? row27031Orientation.signs box27031_5_gram263_right 0 0 0 10 (-40100541703653) true = box27031_5_gram277_right := by decide +kernel

private def box27031_5_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram277_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram278_run0 : Option (Grid 12) := box27031_5_gram278_run0Rows.map Grid.ofRows
private theorem box27031_5_gram278_run0_eq : (box27031_5_gram277_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram278_run0 := by decide +kernel

private theorem box27031_5_gram278_run : box27031_5_gram277_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram278_run0 :=
  box27031_5_gram278_run0_eq

private def box27031_5_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram278_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram278_left : Option (Grid 12) := box27031_5_gram278_leftRows.map Grid.ofRows
private theorem box27031_5_gram278_left_eq : splitChild? row27031Orientation.signs box27031_5_gram278_run0 0 0 0 7 (135871644451701) false = box27031_5_gram278_left := by decide +kernel

private def box27031_5_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram278_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram278_right : Option (Grid 12) := box27031_5_gram278_rightRows.map Grid.ofRows
private theorem box27031_5_gram278_right_eq : splitChild? row27031Orientation.signs box27031_5_gram278_run0 0 0 0 7 (135871644451701) true = box27031_5_gram278_right := by decide +kernel

private def box27031_5_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram278_left.bind (run row27031Orientation.signs 11 0x429792a1a1402140a974917442a0a470a27071407130))).map Grid.toRows)
private def box27031_5_gram279_run0 : Option (Grid 12) := box27031_5_gram279_run0Rows.map Grid.ofRows
private theorem box27031_5_gram279_run0_eq : (box27031_5_gram278_left.bind (run row27031Orientation.signs 11 0x429792a1a1402140a974917442a0a470a27071407130)) = box27031_5_gram279_run0 := by decide +kernel

private theorem box27031_5_gram279_run : box27031_5_gram278_left.bind (run row27031Orientation.signs 11 0x429792a1a1402140a974917442a0a470a27071407130) = box27031_5_gram279_run0 :=
  box27031_5_gram279_run0_eq

def box27031_5_gram279 : Tree 12 := .close 11 0x429792a1a1402140a974917442a0a470a27071407130
private theorem box27031_5_gram279_checked : box27031_5_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram278_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram279_run (by decide +kernel)

private def box27031_5_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram278_right.bind (run row27031Orientation.signs 15 0x429792a1a971a1402140917442a0a4707140a4307130a370a27073407320))).map Grid.toRows)
private def box27031_5_gram280_run0 : Option (Grid 12) := box27031_5_gram280_run0Rows.map Grid.ofRows
private theorem box27031_5_gram280_run0_eq : (box27031_5_gram278_right.bind (run row27031Orientation.signs 15 0x429792a1a971a1402140917442a0a4707140a4307130a370a27073407320)) = box27031_5_gram280_run0 := by decide +kernel

private theorem box27031_5_gram280_run : box27031_5_gram278_right.bind (run row27031Orientation.signs 15 0x429792a1a971a1402140917442a0a4707140a4307130a370a27073407320) = box27031_5_gram280_run0 :=
  box27031_5_gram280_run0_eq

def box27031_5_gram280 : Tree 12 := .close 15 0x429792a1a971a1402140917442a0a4707140a4307130a370a27073407320
private theorem box27031_5_gram280_checked : box27031_5_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram278_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram280_run (by decide +kernel)

def box27031_5_gram278 : Tree 12 := .split 1 0xa430 0 7 (135871644451701) box27031_5_gram279 box27031_5_gram280
private theorem box27031_5_gram278_checked : box27031_5_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram277_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram278_run box27031_5_gram278_left_eq box27031_5_gram278_right_eq box27031_5_gram279_checked box27031_5_gram280_checked

private def box27031_5_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram277_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram281_run0 : Option (Grid 12) := box27031_5_gram281_run0Rows.map Grid.ofRows
private theorem box27031_5_gram281_run0_eq : (box27031_5_gram277_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram281_run0 := by decide +kernel

private theorem box27031_5_gram281_run : box27031_5_gram277_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram281_run0 :=
  box27031_5_gram281_run0_eq

private def box27031_5_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram281_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram281_left : Option (Grid 12) := box27031_5_gram281_leftRows.map Grid.ofRows
private theorem box27031_5_gram281_left_eq : splitChild? row27031Orientation.signs box27031_5_gram281_run0 0 0 0 7 (135871644451701) false = box27031_5_gram281_left := by decide +kernel

private def box27031_5_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram281_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram281_right : Option (Grid 12) := box27031_5_gram281_rightRows.map Grid.ofRows
private theorem box27031_5_gram281_right_eq : splitChild? row27031Orientation.signs box27031_5_gram281_run0 0 0 0 7 (135871644451701) true = box27031_5_gram281_right := by decide +kernel

private def box27031_5_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram281_left.bind (run row27031Orientation.signs 17 0x7420429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140))).map Grid.toRows)
private def box27031_5_gram282_run0 : Option (Grid 12) := box27031_5_gram282_run0Rows.map Grid.ofRows
private theorem box27031_5_gram282_run0_eq : (box27031_5_gram281_left.bind (run row27031Orientation.signs 17 0x7420429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140)) = box27031_5_gram282_run0 := by decide +kernel

private theorem box27031_5_gram282_run : box27031_5_gram281_left.bind (run row27031Orientation.signs 17 0x7420429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140) = box27031_5_gram282_run0 :=
  box27031_5_gram282_run0_eq

def box27031_5_gram282 : Tree 12 := .close 17 0x7420429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140
private theorem box27031_5_gram282_checked : box27031_5_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram281_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram282_run (by decide +kernel)

private def box27031_5_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram281_right.bind (run row27031Orientation.signs 23 0x927492a0a240a42074204297907292319031a971907193419174a14071402140713042a0a470a270327073407320))).map Grid.toRows)
private def box27031_5_gram283_run0 : Option (Grid 12) := box27031_5_gram283_run0Rows.map Grid.ofRows
private theorem box27031_5_gram283_run0_eq : (box27031_5_gram281_right.bind (run row27031Orientation.signs 23 0x927492a0a240a42074204297907292319031a971907193419174a14071402140713042a0a470a270327073407320)) = box27031_5_gram283_run0 := by decide +kernel

private theorem box27031_5_gram283_run : box27031_5_gram281_right.bind (run row27031Orientation.signs 23 0x927492a0a240a42074204297907292319031a971907193419174a14071402140713042a0a470a270327073407320) = box27031_5_gram283_run0 :=
  box27031_5_gram283_run0_eq

def box27031_5_gram283 : Tree 12 := .close 23 0x927492a0a240a42074204297907292319031a971907193419174a14071402140713042a0a470a270327073407320
private theorem box27031_5_gram283_checked : box27031_5_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram281_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram283_run (by decide +kernel)

def box27031_5_gram281 : Tree 12 := .split 1 0xa430 0 7 (135871644451701) box27031_5_gram282 box27031_5_gram283
private theorem box27031_5_gram281_checked : box27031_5_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram277_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram281_run box27031_5_gram281_left_eq box27031_5_gram281_right_eq box27031_5_gram282_checked box27031_5_gram283_checked

def box27031_5_gram277 : Tree 12 := .split 0 0x0 0 10 (-40100541703653) box27031_5_gram278 box27031_5_gram281
private theorem box27031_5_gram277_checked : box27031_5_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram263_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram277_run box27031_5_gram277_left_eq box27031_5_gram277_right_eq box27031_5_gram278_checked box27031_5_gram281_checked

def box27031_5_gram263 : Tree 12 := .split 2 0x90727340 4 7 (-159249262494504) box27031_5_gram264 box27031_5_gram277
private theorem box27031_5_gram263_checked : box27031_5_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram262_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram263_run box27031_5_gram263_left_eq box27031_5_gram263_right_eq box27031_5_gram264_checked box27031_5_gram277_checked

private def box27031_5_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram262_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_5_gram284_run0 : Option (Grid 12) := box27031_5_gram284_run0Rows.map Grid.ofRows
private theorem box27031_5_gram284_run0_eq : (box27031_5_gram262_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_5_gram284_run0 := by decide +kernel

private theorem box27031_5_gram284_run : box27031_5_gram262_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_5_gram284_run0 :=
  box27031_5_gram284_run0_eq

private def box27031_5_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram284_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram284_left : Option (Grid 12) := box27031_5_gram284_leftRows.map Grid.ofRows
private theorem box27031_5_gram284_left_eq : splitChild? row27031Orientation.signs box27031_5_gram284_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram284_left := by decide +kernel

private def box27031_5_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram284_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram284_right : Option (Grid 12) := box27031_5_gram284_rightRows.map Grid.ofRows
private theorem box27031_5_gram284_right_eq : splitChild? row27031Orientation.signs box27031_5_gram284_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram284_right := by decide +kernel

private def box27031_5_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram284_left.bind (run row27031Orientation.signs 32 0x214021304297219792a092a7a27390727032a9719071923142a032a0a3407340a430a13071302130429793749174a27370a2a072743132a0a470a34073407130a27370a2a07232a0a273a072a2703270a340734071947032a47032707340))).map Grid.toRows)
private def box27031_5_gram285_run0 : Option (Grid 12) := box27031_5_gram285_run0Rows.map Grid.ofRows
private theorem box27031_5_gram285_run0_eq : (box27031_5_gram284_left.bind (run row27031Orientation.signs 32 0x214021304297219792a092a7a27390727032a9719071923142a032a0a3407340a430a13071302130429793749174a27370a2a072743132a0a470a34073407130a27370a2a07232a0a273a072a2703270a340734071947032a47032707340)) = box27031_5_gram285_run0 := by decide +kernel

private def box27031_5_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram285_run0.bind (run row27031Orientation.signs 15 0x214021304297219792a092a7a27390727032a9719071923142a032a0a340))).map Grid.toRows)
private def box27031_5_gram285_run32 : Option (Grid 12) := box27031_5_gram285_run32Rows.map Grid.ofRows
private theorem box27031_5_gram285_run32_eq : (box27031_5_gram285_run0.bind (run row27031Orientation.signs 15 0x214021304297219792a092a7a27390727032a9719071923142a032a0a340)) = box27031_5_gram285_run32 := by decide +kernel

private theorem box27031_5_gram285_run : box27031_5_gram284_left.bind (run row27031Orientation.signs 47 0x214021304297219792a092a7a27390727032a9719071923142a032a0a3407340a430a13071302130429793749174a27370a2a072743132a0a470a34073407130a27370a2a07232a0a273a072a2703270a340734071947032a47032707340) = box27031_5_gram285_run32 :=
  run_from_eq row27031Orientation.signs 32 15 0x214021304297219792a092a7a27390727032a9719071923142a032a0a3407340a430a13071302130429793749174a27370a2a072743132a0a470a34073407130a27370a2a07232a0a273a072a2703270a340734071947032a47032707340 box27031_5_gram285_run0_eq (box27031_5_gram285_run32_eq)

def box27031_5_gram285 : Tree 12 := .close 47 0x214021304297219792a092a7a27390727032a9719071923142a032a0a3407340a430a13071302130429793749174a27370a2a072743132a0a470a34073407130a27370a2a07232a0a273a072a2703270a340734071947032a47032707340
private theorem box27031_5_gram285_checked : box27031_5_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram284_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram285_run (by decide +kernel)

private theorem box27031_5_gram286_run : box27031_5_gram284_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram284_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram284_right

private def box27031_5_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram284_right 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram286_left : Option (Grid 12) := box27031_5_gram286_leftRows.map Grid.ofRows
private theorem box27031_5_gram286_left_eq : splitChild? row27031Orientation.signs box27031_5_gram284_right 0 0 0 7 (182626880537307) false = box27031_5_gram286_left := by decide +kernel

private def box27031_5_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram284_right 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram286_right : Option (Grid 12) := box27031_5_gram286_rightRows.map Grid.ofRows
private theorem box27031_5_gram286_right_eq : splitChild? row27031Orientation.signs box27031_5_gram284_right 0 0 0 7 (182626880537307) true = box27031_5_gram286_right := by decide +kernel

private def box27031_5_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram286_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340))).map Grid.toRows)
private def box27031_5_gram287_run0 : Option (Grid 12) := box27031_5_gram287_run0Rows.map Grid.ofRows
private theorem box27031_5_gram287_run0_eq : (box27031_5_gram286_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340)) = box27031_5_gram287_run0 := by decide +kernel

private theorem box27031_5_gram287_run : box27031_5_gram286_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340) = box27031_5_gram287_run0 :=
  box27031_5_gram287_run0_eq

private def box27031_5_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram287_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram287_left : Option (Grid 12) := box27031_5_gram287_leftRows.map Grid.ofRows
private theorem box27031_5_gram287_left_eq : splitChild? row27031Orientation.signs box27031_5_gram287_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram287_left := by decide +kernel

private def box27031_5_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram287_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram287_right : Option (Grid 12) := box27031_5_gram287_rightRows.map Grid.ofRows
private theorem box27031_5_gram287_right_eq : splitChild? row27031Orientation.signs box27031_5_gram287_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram287_right := by decide +kernel

private def box27031_5_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram287_left.bind (run row27031Orientation.signs 12 0x214042104297219792319341917421307194327073407140))).map Grid.toRows)
private def box27031_5_gram288_run0 : Option (Grid 12) := box27031_5_gram288_run0Rows.map Grid.ofRows
private theorem box27031_5_gram288_run0_eq : (box27031_5_gram287_left.bind (run row27031Orientation.signs 12 0x214042104297219792319341917421307194327073407140)) = box27031_5_gram288_run0 := by decide +kernel

private theorem box27031_5_gram288_run : box27031_5_gram287_left.bind (run row27031Orientation.signs 12 0x214042104297219792319341917421307194327073407140) = box27031_5_gram288_run0 :=
  box27031_5_gram288_run0_eq

def box27031_5_gram288 : Tree 12 := .close 12 0x214042104297219792319341917421307194327073407140
private theorem box27031_5_gram288_checked : box27031_5_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram287_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram288_run (by decide +kernel)

private def box27031_5_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram287_right.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140))).map Grid.toRows)
private def box27031_5_gram289_run0 : Option (Grid 12) := box27031_5_gram289_run0Rows.map Grid.ofRows
private theorem box27031_5_gram289_run0_eq : (box27031_5_gram287_right.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140)) = box27031_5_gram289_run0 := by decide +kernel

private theorem box27031_5_gram289_run : box27031_5_gram287_right.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140) = box27031_5_gram289_run0 :=
  box27031_5_gram289_run0_eq

def box27031_5_gram289 : Tree 12 := .close 10 0x7420429792312130937491744270327073407140
private theorem box27031_5_gram289_checked : box27031_5_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram287_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram289_run (by decide +kernel)

def box27031_5_gram287 : Tree 12 := .split 5 0x42a0a270423032707340 4 7 (-135871644451701) box27031_5_gram288 box27031_5_gram289
private theorem box27031_5_gram287_checked : box27031_5_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram286_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram287_run box27031_5_gram287_left_eq box27031_5_gram287_right_eq box27031_5_gram288_checked box27031_5_gram289_checked

private def box27031_5_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram286_right.bind (run row27031Orientation.signs 23 0x74929271923142a021a0a430a13021309174a07232a0a370a270713070a2a072a2707340937470a2a072a2707320))).map Grid.toRows)
private def box27031_5_gram290_run0 : Option (Grid 12) := box27031_5_gram290_run0Rows.map Grid.ofRows
private theorem box27031_5_gram290_run0_eq : (box27031_5_gram286_right.bind (run row27031Orientation.signs 23 0x74929271923142a021a0a430a13021309174a07232a0a370a270713070a2a072a2707340937470a2a072a2707320)) = box27031_5_gram290_run0 := by decide +kernel

private theorem box27031_5_gram290_run : box27031_5_gram286_right.bind (run row27031Orientation.signs 23 0x74929271923142a021a0a430a13021309174a07232a0a370a270713070a2a072a2707340937470a2a072a2707320) = box27031_5_gram290_run0 :=
  box27031_5_gram290_run0_eq

def box27031_5_gram290 : Tree 12 := .close 23 0x74929271923142a021a0a430a13021309174a07232a0a370a270713070a2a072a2707340937470a2a072a2707320
private theorem box27031_5_gram290_checked : box27031_5_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram286_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram290_run (by decide +kernel)

def box27031_5_gram286 : Tree 12 := .split 0 0x0 0 7 (182626880537307) box27031_5_gram287 box27031_5_gram290
private theorem box27031_5_gram286_checked : box27031_5_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram284_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram286_run box27031_5_gram286_left_eq box27031_5_gram286_right_eq box27031_5_gram287_checked box27031_5_gram290_checked

def box27031_5_gram284 : Tree 12 := .split 1 0x7320 4 7 (-159249262494504) box27031_5_gram285 box27031_5_gram286
private theorem box27031_5_gram284_checked : box27031_5_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram262_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram284_run box27031_5_gram284_left_eq box27031_5_gram284_right_eq box27031_5_gram285_checked box27031_5_gram286_checked

def box27031_5_gram262 : Tree 12 := .split 0 0x0 0 7 (159249262494504) box27031_5_gram263 box27031_5_gram284
private theorem box27031_5_gram262_checked : box27031_5_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram218_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram262_run box27031_5_gram262_left_eq box27031_5_gram262_right_eq box27031_5_gram263_checked box27031_5_gram284_checked

def box27031_5_gram218 : Tree 12 := .split 2 0xa4977194 0 10 (-63801106971718) box27031_5_gram219 box27031_5_gram262
theorem box27031_5_gram218_checked : box27031_5_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram217_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram218_run box27031_5_gram218_left_eq box27031_5_gram218_right_eq box27031_5_gram219_checked box27031_5_gram262_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
