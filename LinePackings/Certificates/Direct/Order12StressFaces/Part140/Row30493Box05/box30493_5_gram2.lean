module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

/-! # Gram checks for row 30493 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram1_left.bind (run row30493Orientation.signs 1 0x7153))).map Grid.toRows)
private def box30493_5_gram2_run0 : Option (Grid 12) := box30493_5_gram2_run0Rows.map Grid.ofRows
private theorem box30493_5_gram2_run0_eq : (box30493_5_gram1_left.bind (run row30493Orientation.signs 1 0x7153)) = box30493_5_gram2_run0 := by decide +kernel

private theorem box30493_5_gram2_run : box30493_5_gram1_left.bind (run row30493Orientation.signs 1 0x7153) = box30493_5_gram2_run0 :=
  box30493_5_gram2_run0_eq

private def box30493_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram2_run0 0 0 2 3 (65738790323292) false).map Grid.toRows)
private def box30493_5_gram2_left : Option (Grid 12) := box30493_5_gram2_leftRows.map Grid.ofRows
private theorem box30493_5_gram2_left_eq : splitChild? row30493Orientation.signs box30493_5_gram2_run0 0 0 2 3 (65738790323292) false = box30493_5_gram2_left := by decide +kernel

private def box30493_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram2_run0 0 0 2 3 (65738790323292) true).map Grid.toRows)
private def box30493_5_gram2_right : Option (Grid 12) := box30493_5_gram2_rightRows.map Grid.ofRows
private theorem box30493_5_gram2_right_eq : splitChild? row30493Orientation.signs box30493_5_gram2_run0 0 0 2 3 (65738790323292) true = box30493_5_gram2_right := by decide +kernel

private def box30493_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram2_left.bind (run row30493Orientation.signs 15 0xb07575627632327076502150703250323270703232707032327087207032))).map Grid.toRows)
private def box30493_5_gram3_run0 : Option (Grid 12) := box30493_5_gram3_run0Rows.map Grid.ofRows
private theorem box30493_5_gram3_run0_eq : (box30493_5_gram2_left.bind (run row30493Orientation.signs 15 0xb07575627632327076502150703250323270703232707032327087207032)) = box30493_5_gram3_run0 := by decide +kernel

private theorem box30493_5_gram3_run : box30493_5_gram2_left.bind (run row30493Orientation.signs 15 0xb07575627632327076502150703250323270703232707032327087207032) = box30493_5_gram3_run0 :=
  box30493_5_gram3_run0_eq

private def box30493_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram3_run0 0 0 3 5 (-130157902620626) false).map Grid.toRows)
private def box30493_5_gram3_left : Option (Grid 12) := box30493_5_gram3_leftRows.map Grid.ofRows
private theorem box30493_5_gram3_left_eq : splitChild? row30493Orientation.signs box30493_5_gram3_run0 0 0 3 5 (-130157902620626) false = box30493_5_gram3_left := by decide +kernel

private def box30493_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram3_run0 0 0 3 5 (-130157902620626) true).map Grid.toRows)
private def box30493_5_gram3_right : Option (Grid 12) := box30493_5_gram3_rightRows.map Grid.ofRows
private theorem box30493_5_gram3_right_eq : splitChild? row30493Orientation.signs box30493_5_gram3_run0 0 0 3 5 (-130157902620626) true = box30493_5_gram3_right := by decide +kernel

private def box30493_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram3_left.bind (run row30493Orientation.signs 32 0xb5a3a583a3b1b560b360b160a3b8b375b175b07553715061635160517531b860b560b3608650615071203120b07580738753215360528732703250325371753171203120))).map Grid.toRows)
private def box30493_5_gram4_run0 : Option (Grid 12) := box30493_5_gram4_run0Rows.map Grid.ofRows
private theorem box30493_5_gram4_run0_eq : (box30493_5_gram3_left.bind (run row30493Orientation.signs 32 0xb5a3a583a3b1b560b360b160a3b8b375b175b07553715061635160517531b860b560b3608650615071203120b07580738753215360528732703250325371753171203120)) = box30493_5_gram4_run0 := by decide +kernel

private def box30493_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram4_run0.bind (run row30493Orientation.signs 2 0xb5a3a583))).map Grid.toRows)
private def box30493_5_gram4_run32 : Option (Grid 12) := box30493_5_gram4_run32Rows.map Grid.ofRows
private theorem box30493_5_gram4_run32_eq : (box30493_5_gram4_run0.bind (run row30493Orientation.signs 2 0xb5a3a583)) = box30493_5_gram4_run32 := by decide +kernel

private theorem box30493_5_gram4_run : box30493_5_gram3_left.bind (run row30493Orientation.signs 34 0xb5a3a583a3b1b560b360b160a3b8b375b175b07553715061635160517531b860b560b3608650615071203120b07580738753215360528732703250325371753171203120) = box30493_5_gram4_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0xb5a3a583a3b1b560b360b160a3b8b375b175b07553715061635160517531b860b560b3608650615071203120b07580738753215360528732703250325371753171203120 box30493_5_gram4_run0_eq (box30493_5_gram4_run32_eq)

def box30493_5_gram4 : Tree 12 := .close 34 0xb5a3a583a3b1b560b360b160a3b8b375b175b07553715061635160517531b860b560b3608650615071203120b07580738753215360528732703250325371753171203120
private theorem box30493_5_gram4_checked : box30493_5_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram4_run (by decide +kernel)

private def box30493_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram3_right.bind (run row30493Orientation.signs 32 0xa5b3b560b230a3b8b375b075b860b56071203120b0756052753250323270b5608650703250323270b276b075807387327632703250323270b560765082536352605270325032b360))).map Grid.toRows)
private def box30493_5_gram5_run0 : Option (Grid 12) := box30493_5_gram5_run0Rows.map Grid.ofRows
private theorem box30493_5_gram5_run0_eq : (box30493_5_gram3_right.bind (run row30493Orientation.signs 32 0xa5b3b560b230a3b8b375b075b860b56071203120b0756052753250323270b5608650703250323270b276b075807387327632703250323270b560765082536352605270325032b360)) = box30493_5_gram5_run0 := by decide +kernel

private def box30493_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram5_run0.bind (run row30493Orientation.signs 4 0xa5b3b560b230a3b8))).map Grid.toRows)
private def box30493_5_gram5_run32 : Option (Grid 12) := box30493_5_gram5_run32Rows.map Grid.ofRows
private theorem box30493_5_gram5_run32_eq : (box30493_5_gram5_run0.bind (run row30493Orientation.signs 4 0xa5b3b560b230a3b8)) = box30493_5_gram5_run32 := by decide +kernel

private theorem box30493_5_gram5_run : box30493_5_gram3_right.bind (run row30493Orientation.signs 36 0xa5b3b560b230a3b8b375b075b860b56071203120b0756052753250323270b5608650703250323270b276b075807387327632703250323270b560765082536352605270325032b360) = box30493_5_gram5_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xa5b3b560b230a3b8b375b075b860b56071203120b0756052753250323270b5608650703250323270b276b075807387327632703250323270b560765082536352605270325032b360 box30493_5_gram5_run0_eq (box30493_5_gram5_run32_eq)

private def box30493_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram5_run32 0 0 3 5 (-121325964514762) false).map Grid.toRows)
private def box30493_5_gram5_left : Option (Grid 12) := box30493_5_gram5_leftRows.map Grid.ofRows
private theorem box30493_5_gram5_left_eq : splitChild? row30493Orientation.signs box30493_5_gram5_run32 0 0 3 5 (-121325964514762) false = box30493_5_gram5_left := by decide +kernel

private def box30493_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram5_run32 0 0 3 5 (-121325964514762) true).map Grid.toRows)
private def box30493_5_gram5_right : Option (Grid 12) := box30493_5_gram5_rightRows.map Grid.ofRows
private theorem box30493_5_gram5_right_eq : splitChild? row30493Orientation.signs box30493_5_gram5_run32 0 0 3 5 (-121325964514762) true = box30493_5_gram5_right := by decide +kernel

private def box30493_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram5_left.bind (run row30493Orientation.signs 25 0x821081bab175a1b3a382b860b560b16081608650b375b1753175b075a2b38073a2638753a253825371536352605275325032))).map Grid.toRows)
private def box30493_5_gram6_run0 : Option (Grid 12) := box30493_5_gram6_run0Rows.map Grid.ofRows
private theorem box30493_5_gram6_run0_eq : (box30493_5_gram5_left.bind (run row30493Orientation.signs 25 0x821081bab175a1b3a382b860b560b16081608650b375b1753175b075a2b38073a2638753a253825371536352605275325032)) = box30493_5_gram6_run0 := by decide +kernel

private theorem box30493_5_gram6_run : box30493_5_gram5_left.bind (run row30493Orientation.signs 25 0x821081bab175a1b3a382b860b560b16081608650b375b1753175b075a2b38073a2638753a253825371536352605275325032) = box30493_5_gram6_run0 :=
  box30493_5_gram6_run0_eq

def box30493_5_gram6 : Tree 12 := .close 25 0x821081bab175a1b3a382b860b560b16081608650b375b1753175b075a2b38073a2638753a253825371536352605275325032
private theorem box30493_5_gram6_checked : box30493_5_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram6_run (by decide +kernel)

private def box30493_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram5_right.bind (run row30493Orientation.signs 17 0xa194a1b3a982a38298329286b375b1759175a2b398639563b263a263a25382536352))).map Grid.toRows)
private def box30493_5_gram7_run0 : Option (Grid 12) := box30493_5_gram7_run0Rows.map Grid.ofRows
private theorem box30493_5_gram7_run0_eq : (box30493_5_gram5_right.bind (run row30493Orientation.signs 17 0xa194a1b3a982a38298329286b375b1759175a2b398639563b263a263a25382536352)) = box30493_5_gram7_run0 := by decide +kernel

private theorem box30493_5_gram7_run : box30493_5_gram5_right.bind (run row30493Orientation.signs 17 0xa194a1b3a982a38298329286b375b1759175a2b398639563b263a263a25382536352) = box30493_5_gram7_run0 :=
  box30493_5_gram7_run0_eq

def box30493_5_gram7 : Tree 12 := .close 17 0xa194a1b3a982a38298329286b375b1759175a2b398639563b263a263a25382536352
private theorem box30493_5_gram7_checked : box30493_5_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram7_run (by decide +kernel)

def box30493_5_gram5 : Tree 12 := .split 36 0xa5b3b560b230a3b8b375b075b860b56071203120b0756052753250323270b5608650703250323270b276b075807387327632703250323270b560765082536352605270325032b360 3 5 (-121325964514762) box30493_5_gram6 box30493_5_gram7
private theorem box30493_5_gram5_checked : box30493_5_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram5_run box30493_5_gram5_left_eq box30493_5_gram5_right_eq box30493_5_gram6_checked box30493_5_gram7_checked

def box30493_5_gram3 : Tree 12 := .split 15 0xb07575627632327076502150703250323270703232707032327087207032 3 5 (-130157902620626) box30493_5_gram4 box30493_5_gram5
private theorem box30493_5_gram3_checked : box30493_5_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram3_run box30493_5_gram3_left_eq box30493_5_gram3_right_eq box30493_5_gram4_checked box30493_5_gram5_checked

private def box30493_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram2_right.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_5_gram8_run0 : Option (Grid 12) := box30493_5_gram8_run0Rows.map Grid.ofRows
private theorem box30493_5_gram8_run0_eq : (box30493_5_gram2_right.bind (run row30493Orientation.signs 1 0x2153)) = box30493_5_gram8_run0 := by decide +kernel

private theorem box30493_5_gram8_run : box30493_5_gram2_right.bind (run row30493Orientation.signs 1 0x2153) = box30493_5_gram8_run0 :=
  box30493_5_gram8_run0_eq

private def box30493_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram8_run0 0 0 3 5 (-141750387121626) false).map Grid.toRows)
private def box30493_5_gram8_left : Option (Grid 12) := box30493_5_gram8_leftRows.map Grid.ofRows
private theorem box30493_5_gram8_left_eq : splitChild? row30493Orientation.signs box30493_5_gram8_run0 0 0 3 5 (-141750387121626) false = box30493_5_gram8_left := by decide +kernel

private def box30493_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram8_run0 0 0 3 5 (-141750387121626) true).map Grid.toRows)
private def box30493_5_gram8_right : Option (Grid 12) := box30493_5_gram8_rightRows.map Grid.ofRows
private theorem box30493_5_gram8_right_eq : splitChild? row30493Orientation.signs box30493_5_gram8_run0 0 0 3 5 (-141750387121626) true = box30493_5_gram8_right := by decide +kernel

private def box30493_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram8_left.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_5_gram9_run0 : Option (Grid 12) := box30493_5_gram9_run0Rows.map Grid.ofRows
private theorem box30493_5_gram9_run0_eq : (box30493_5_gram8_left.bind (run row30493Orientation.signs 1 0x5032)) = box30493_5_gram9_run0 := by decide +kernel

private theorem box30493_5_gram9_run : box30493_5_gram8_left.bind (run row30493Orientation.signs 1 0x5032) = box30493_5_gram9_run0 :=
  box30493_5_gram9_run0_eq

def box30493_5_gram9 : Tree 12 := .close 1 0x5032
private theorem box30493_5_gram9_checked : box30493_5_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram9_run (by decide +kernel)

private theorem box30493_5_gram10_run : box30493_5_gram8_right.bind (run row30493Orientation.signs 0 0x0) = box30493_5_gram8_right :=
  run_from_zero row30493Orientation.signs 0 box30493_5_gram8_right

private def box30493_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram8_right 0 0 2 3 (88851168553463) false).map Grid.toRows)
private def box30493_5_gram10_left : Option (Grid 12) := box30493_5_gram10_leftRows.map Grid.ofRows
private theorem box30493_5_gram10_left_eq : splitChild? row30493Orientation.signs box30493_5_gram8_right 0 0 2 3 (88851168553463) false = box30493_5_gram10_left := by decide +kernel

private def box30493_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram8_right 0 0 2 3 (88851168553463) true).map Grid.toRows)
private def box30493_5_gram10_right : Option (Grid 12) := box30493_5_gram10_rightRows.map Grid.ofRows
private theorem box30493_5_gram10_right_eq : splitChild? row30493Orientation.signs box30493_5_gram8_right 0 0 2 3 (88851168553463) true = box30493_5_gram10_right := by decide +kernel

private def box30493_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram10_left.bind (run row30493Orientation.signs 3 0x712070323120))).map Grid.toRows)
private def box30493_5_gram11_run0 : Option (Grid 12) := box30493_5_gram11_run0Rows.map Grid.ofRows
private theorem box30493_5_gram11_run0_eq : (box30493_5_gram10_left.bind (run row30493Orientation.signs 3 0x712070323120)) = box30493_5_gram11_run0 := by decide +kernel

private theorem box30493_5_gram11_run : box30493_5_gram10_left.bind (run row30493Orientation.signs 3 0x712070323120) = box30493_5_gram11_run0 :=
  box30493_5_gram11_run0_eq

private def box30493_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram11_run0 0 0 3 5 (-127122206765262) false).map Grid.toRows)
private def box30493_5_gram11_left : Option (Grid 12) := box30493_5_gram11_leftRows.map Grid.ofRows
private theorem box30493_5_gram11_left_eq : splitChild? row30493Orientation.signs box30493_5_gram11_run0 0 0 3 5 (-127122206765262) false = box30493_5_gram11_left := by decide +kernel

private def box30493_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram11_run0 0 0 3 5 (-127122206765262) true).map Grid.toRows)
private def box30493_5_gram11_right : Option (Grid 12) := box30493_5_gram11_rightRows.map Grid.ofRows
private theorem box30493_5_gram11_right_eq : splitChild? row30493Orientation.signs box30493_5_gram11_run0 0 0 3 5 (-127122206765262) true = box30493_5_gram11_right := by decide +kernel

private def box30493_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram11_left.bind (run row30493Orientation.signs 32 0x634164984396639486936493985384924392635298426410421084ba429843854085b4755480b86084bab475b0756052703250325471635175317431b860b5608650745071203120b075326580739563985343927562635260528732703250325471506163517431423140317421b5607650712031204210b0753265768395634392635261526052873270325032506187516351753142314031312054973265816587538653715361532153635295326351))).map Grid.toRows)
private def box30493_5_gram12_run0 : Option (Grid 12) := box30493_5_gram12_run0Rows.map Grid.ofRows
private theorem box30493_5_gram12_run0_eq : (box30493_5_gram11_left.bind (run row30493Orientation.signs 32 0x634164984396639486936493985384924392635298426410421084ba429843854085b4755480b86084bab475b0756052703250325471635175317431b860b5608650745071203120b075326580739563985343927562635260528732703250325471506163517431423140317421b5607650712031204210b0753265768395634392635261526052873270325032506187516351753142314031312054973265816587538653715361532153635295326351)) = box30493_5_gram12_run0 := by decide +kernel

private def box30493_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram12_run0.bind (run row30493Orientation.signs 32 0x634164984396639486936493985384924392635298426410421084ba429843854085b4755480b86084bab475b0756052703250325471635175317431b860b5608650745071203120b075326580739563985343927562635260528732703250325471506163517431423140317421b5607650))).map Grid.toRows)
private def box30493_5_gram12_run32 : Option (Grid 12) := box30493_5_gram12_run32Rows.map Grid.ofRows
private theorem box30493_5_gram12_run32_eq : (box30493_5_gram12_run0.bind (run row30493Orientation.signs 32 0x634164984396639486936493985384924392635298426410421084ba429843854085b4755480b86084bab475b0756052703250325471635175317431b860b5608650745071203120b075326580739563985343927562635260528732703250325471506163517431423140317421b5607650)) = box30493_5_gram12_run32 := by decide +kernel

private def box30493_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram12_run32.bind (run row30493Orientation.signs 25 0x634164984396639486936493985384924392635298426410421084ba429843854085b4755480b86084bab475b07560527032))).map Grid.toRows)
private def box30493_5_gram12_run64 : Option (Grid 12) := box30493_5_gram12_run64Rows.map Grid.ofRows
private theorem box30493_5_gram12_run64_eq : (box30493_5_gram12_run32.bind (run row30493Orientation.signs 25 0x634164984396639486936493985384924392635298426410421084ba429843854085b4755480b86084bab475b07560527032)) = box30493_5_gram12_run64 := by decide +kernel

private theorem box30493_5_gram12_run : box30493_5_gram11_left.bind (run row30493Orientation.signs 89 0x634164984396639486936493985384924392635298426410421084ba429843854085b4755480b86084bab475b0756052703250325471635175317431b860b5608650745071203120b075326580739563985343927562635260528732703250325471506163517431423140317421b5607650712031204210b0753265768395634392635261526052873270325032506187516351753142314031312054973265816587538653715361532153635295326351) = box30493_5_gram12_run64 :=
  run_from_eq row30493Orientation.signs 32 57 0x634164984396639486936493985384924392635298426410421084ba429843854085b4755480b86084bab475b0756052703250325471635175317431b860b5608650745071203120b075326580739563985343927562635260528732703250325471506163517431423140317421b5607650712031204210b0753265768395634392635261526052873270325032506187516351753142314031312054973265816587538653715361532153635295326351 box30493_5_gram12_run0_eq (run_from_eq row30493Orientation.signs 32 25 0x634164984396639486936493985384924392635298426410421084ba429843854085b4755480b86084bab475b0756052703250325471635175317431b860b5608650745071203120b075326580739563985343927562635260528732703250325471506163517431423140317421b5607650 box30493_5_gram12_run32_eq (box30493_5_gram12_run64_eq))

def box30493_5_gram12 : Tree 12 := .close 89 0x634164984396639486936493985384924392635298426410421084ba429843854085b4755480b86084bab475b0756052703250325471635175317431b860b5608650745071203120b075326580739563985343927562635260528732703250325471506163517431423140317421b5607650712031204210b0753265768395634392635261526052873270325032506187516351753142314031312054973265816587538653715361532153635295326351
private theorem box30493_5_gram12_checked : box30493_5_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram12_run (by decide +kernel)

private def box30493_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram11_right.bind (run row30493Orientation.signs 2 0x87929853))).map Grid.toRows)
private def box30493_5_gram13_run0 : Option (Grid 12) := box30493_5_gram13_run0Rows.map Grid.ofRows
private theorem box30493_5_gram13_run0_eq : (box30493_5_gram11_right.bind (run row30493Orientation.signs 2 0x87929853)) = box30493_5_gram13_run0 := by decide +kernel

private theorem box30493_5_gram13_run : box30493_5_gram11_right.bind (run row30493Orientation.signs 2 0x87929853) = box30493_5_gram13_run0 :=
  box30493_5_gram13_run0_eq

private def box30493_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram13_run0 0 0 2 3 (77294979438377) false).map Grid.toRows)
private def box30493_5_gram13_left : Option (Grid 12) := box30493_5_gram13_leftRows.map Grid.ofRows
private theorem box30493_5_gram13_left_eq : splitChild? row30493Orientation.signs box30493_5_gram13_run0 0 0 2 3 (77294979438377) false = box30493_5_gram13_left := by decide +kernel

private def box30493_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram13_run0 0 0 2 3 (77294979438377) true).map Grid.toRows)
private def box30493_5_gram13_right : Option (Grid 12) := box30493_5_gram13_rightRows.map Grid.ofRows
private theorem box30493_5_gram13_right_eq : splitChild? row30493Orientation.signs box30493_5_gram13_run0 0 0 2 3 (77294979438377) true = box30493_5_gram13_right := by decide +kernel

private def box30493_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram13_left.bind (run row30493Orientation.signs 4 0xb360b07570325032))).map Grid.toRows)
private def box30493_5_gram14_run0 : Option (Grid 12) := box30493_5_gram14_run0Rows.map Grid.ofRows
private theorem box30493_5_gram14_run0_eq : (box30493_5_gram13_left.bind (run row30493Orientation.signs 4 0xb360b07570325032)) = box30493_5_gram14_run0 := by decide +kernel

private theorem box30493_5_gram14_run : box30493_5_gram13_left.bind (run row30493Orientation.signs 4 0xb360b07570325032) = box30493_5_gram14_run0 :=
  box30493_5_gram14_run0_eq

private def box30493_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram14_run0 0 0 3 5 (-119808116587080) false).map Grid.toRows)
private def box30493_5_gram14_left : Option (Grid 12) := box30493_5_gram14_leftRows.map Grid.ofRows
private theorem box30493_5_gram14_left_eq : splitChild? row30493Orientation.signs box30493_5_gram14_run0 0 0 3 5 (-119808116587080) false = box30493_5_gram14_left := by decide +kernel

private def box30493_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram14_run0 0 0 3 5 (-119808116587080) true).map Grid.toRows)
private def box30493_5_gram14_right : Option (Grid 12) := box30493_5_gram14_rightRows.map Grid.ofRows
private theorem box30493_5_gram14_right_eq : splitChild? row30493Orientation.signs box30493_5_gram14_run0 0 0 3 5 (-119808116587080) true = box30493_5_gram14_right := by decide +kernel

private def box30493_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram14_left.bind (run row30493Orientation.signs 27 0xb560b075b560b07587534392605250614231b560b0754392756261526052763250616351423176503120715361532153635295325032))).map Grid.toRows)
private def box30493_5_gram15_run0 : Option (Grid 12) := box30493_5_gram15_run0Rows.map Grid.ofRows
private theorem box30493_5_gram15_run0_eq : (box30493_5_gram14_left.bind (run row30493Orientation.signs 27 0xb560b075b560b07587534392605250614231b560b0754392756261526052763250616351423176503120715361532153635295325032)) = box30493_5_gram15_run0 := by decide +kernel

private theorem box30493_5_gram15_run : box30493_5_gram14_left.bind (run row30493Orientation.signs 27 0xb560b075b560b07587534392605250614231b560b0754392756261526052763250616351423176503120715361532153635295325032) = box30493_5_gram15_run0 :=
  box30493_5_gram15_run0_eq

private def box30493_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram15_run0 0 0 2 3 (71516884880834) false).map Grid.toRows)
private def box30493_5_gram15_left : Option (Grid 12) := box30493_5_gram15_leftRows.map Grid.ofRows
private theorem box30493_5_gram15_left_eq : splitChild? row30493Orientation.signs box30493_5_gram15_run0 0 0 2 3 (71516884880834) false = box30493_5_gram15_left := by decide +kernel

private def box30493_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram15_run0 0 0 2 3 (71516884880834) true).map Grid.toRows)
private def box30493_5_gram15_right : Option (Grid 12) := box30493_5_gram15_rightRows.map Grid.ofRows
private theorem box30493_5_gram15_right_eq : splitChild? row30493Orientation.signs box30493_5_gram15_run0 0 0 2 3 (71516884880834) true = box30493_5_gram15_right := by decide +kernel

private def box30493_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram15_left.bind (run row30493Orientation.signs 32 0x82944283439298324280421084ba92869832b860b4509286b07598535471746174314031b5608650765071206410b07554938073956387538253439263526052753270325032423140313120))).map Grid.toRows)
private def box30493_5_gram16_run0 : Option (Grid 12) := box30493_5_gram16_run0Rows.map Grid.ofRows
private theorem box30493_5_gram16_run0_eq : (box30493_5_gram15_left.bind (run row30493Orientation.signs 32 0x82944283439298324280421084ba92869832b860b4509286b07598535471746174314031b5608650765071206410b07554938073956387538253439263526052753270325032423140313120)) = box30493_5_gram16_run0 := by decide +kernel

private def box30493_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram16_run0.bind (run row30493Orientation.signs 6 0x829442834392983242804210))).map Grid.toRows)
private def box30493_5_gram16_run32 : Option (Grid 12) := box30493_5_gram16_run32Rows.map Grid.ofRows
private theorem box30493_5_gram16_run32_eq : (box30493_5_gram16_run0.bind (run row30493Orientation.signs 6 0x829442834392983242804210)) = box30493_5_gram16_run32 := by decide +kernel

private theorem box30493_5_gram16_run : box30493_5_gram15_left.bind (run row30493Orientation.signs 38 0x82944283439298324280421084ba92869832b860b4509286b07598535471746174314031b5608650765071206410b07554938073956387538253439263526052753270325032423140313120) = box30493_5_gram16_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x82944283439298324280421084ba92869832b860b4509286b07598535471746174314031b5608650765071206410b07554938073956387538253439263526052753270325032423140313120 box30493_5_gram16_run0_eq (box30493_5_gram16_run32_eq)

def box30493_5_gram16 : Tree 12 := .close 38 0x82944283439298324280421084ba92869832b860b4509286b07598535471746174314031b5608650765071206410b07554938073956387538253439263526052753270325032423140313120
private theorem box30493_5_gram16_checked : box30493_5_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram16_run (by decide +kernel)

private def box30493_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram15_right.bind (run row30493Orientation.signs 32 0x80baa041b075a1b3b1534031b860b560b160a3b8b375b075439260727562763263514231b860b56086503120b075807321537562635260528732763270325032))).map Grid.toRows)
private def box30493_5_gram17_run0 : Option (Grid 12) := box30493_5_gram17_run0Rows.map Grid.ofRows
private theorem box30493_5_gram17_run0_eq : (box30493_5_gram15_right.bind (run row30493Orientation.signs 32 0x80baa041b075a1b3b1534031b860b560b160a3b8b375b075439260727562763263514231b860b56086503120b075807321537562635260528732763270325032)) = box30493_5_gram17_run0 := by decide +kernel

private theorem box30493_5_gram17_run : box30493_5_gram15_right.bind (run row30493Orientation.signs 32 0x80baa041b075a1b3b1534031b860b560b160a3b8b375b075439260727562763263514231b860b56086503120b075807321537562635260528732763270325032) = box30493_5_gram17_run0 :=
  box30493_5_gram17_run0_eq

def box30493_5_gram17 : Tree 12 := .close 32 0x80baa041b075a1b3b1534031b860b560b160a3b8b375b075439260727562763263514231b860b56086503120b075807321537562635260528732763270325032
private theorem box30493_5_gram17_checked : box30493_5_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram17_run (by decide +kernel)

def box30493_5_gram15 : Tree 12 := .split 27 0xb560b075b560b07587534392605250614231b560b0754392756261526052763250616351423176503120715361532153635295325032 2 3 (71516884880834) box30493_5_gram16 box30493_5_gram17
private theorem box30493_5_gram15_checked : box30493_5_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram15_run box30493_5_gram15_left_eq box30493_5_gram15_right_eq box30493_5_gram16_checked box30493_5_gram17_checked

private def box30493_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram14_right.bind (run row30493Orientation.signs 19 0xa3b8b375b860b560b075b560b175b07580738753753275627650768387538653635260525032))).map Grid.toRows)
private def box30493_5_gram18_run0 : Option (Grid 12) := box30493_5_gram18_run0Rows.map Grid.ofRows
private theorem box30493_5_gram18_run0_eq : (box30493_5_gram14_right.bind (run row30493Orientation.signs 19 0xa3b8b375b860b560b075b560b175b07580738753753275627650768387538653635260525032)) = box30493_5_gram18_run0 := by decide +kernel

private theorem box30493_5_gram18_run : box30493_5_gram14_right.bind (run row30493Orientation.signs 19 0xa3b8b375b860b560b075b560b175b07580738753753275627650768387538653635260525032) = box30493_5_gram18_run0 :=
  box30493_5_gram18_run0_eq

private def box30493_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram18_run0 0 0 2 3 (71516884880834) false).map Grid.toRows)
private def box30493_5_gram18_left : Option (Grid 12) := box30493_5_gram18_leftRows.map Grid.ofRows
private theorem box30493_5_gram18_left_eq : splitChild? row30493Orientation.signs box30493_5_gram18_run0 0 0 2 3 (71516884880834) false = box30493_5_gram18_left := by decide +kernel

private def box30493_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram18_run0 0 0 2 3 (71516884880834) true).map Grid.toRows)
private def box30493_5_gram18_right : Option (Grid 12) := box30493_5_gram18_rightRows.map Grid.ofRows
private theorem box30493_5_gram18_right_eq : splitChild? row30493Orientation.signs box30493_5_gram18_run0 0 0 2 3 (71516884880834) true = box30493_5_gram18_right := by decide +kernel

private def box30493_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram18_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a3829832a251a580b160a0b89286a185a085b3759175b075a5b3a2b3a0838173a253983297329532a0414031b5608160b23071203120a3b8a5b79286b375b075a5b3a1b39853b860b560b16086506150215080739563875386538253635260529532753270325032))).map Grid.toRows)
private def box30493_5_gram19_run0 : Option (Grid 12) := box30493_5_gram19_run0Rows.map Grid.ofRows
private theorem box30493_5_gram19_run0_eq : (box30493_5_gram18_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a3829832a251a580b160a0b89286a185a085b3759175b075a5b3a2b3a0838173a253983297329532a0414031b5608160b23071203120a3b8a5b79286b375b075a5b3a1b39853b860b560b16086506150215080739563875386538253635260529532753270325032)) = box30493_5_gram19_run0 := by decide +kernel

private def box30493_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram19_run0.bind (run row30493Orientation.signs 24 0xa194a1b3b1a3a982a3829832a251a580b160a0b89286a185a085b3759175b075a5b3a2b3a0838173a253983297329532))).map Grid.toRows)
private def box30493_5_gram19_run32 : Option (Grid 12) := box30493_5_gram19_run32Rows.map Grid.ofRows
private theorem box30493_5_gram19_run32_eq : (box30493_5_gram19_run0.bind (run row30493Orientation.signs 24 0xa194a1b3b1a3a982a3829832a251a580b160a0b89286a185a085b3759175b075a5b3a2b3a0838173a253983297329532)) = box30493_5_gram19_run32 := by decide +kernel

private theorem box30493_5_gram19_run : box30493_5_gram18_left.bind (run row30493Orientation.signs 56 0xa194a1b3b1a3a982a3829832a251a580b160a0b89286a185a085b3759175b075a5b3a2b3a0838173a253983297329532a0414031b5608160b23071203120a3b8a5b79286b375b075a5b3a1b39853b860b560b16086506150215080739563875386538253635260529532753270325032) = box30493_5_gram19_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0xa194a1b3b1a3a982a3829832a251a580b160a0b89286a185a085b3759175b075a5b3a2b3a0838173a253983297329532a0414031b5608160b23071203120a3b8a5b79286b375b075a5b3a1b39853b860b560b16086506150215080739563875386538253635260529532753270325032 box30493_5_gram19_run0_eq (box30493_5_gram19_run32_eq)

def box30493_5_gram19 : Tree 12 := .close 56 0xa194a1b3b1a3a982a3829832a251a580b160a0b89286a185a085b3759175b075a5b3a2b3a0838173a253983297329532a0414031b5608160b23071203120a3b8a5b79286b375b075a5b3a1b39853b860b560b16086506150215080739563875386538253635260529532753270325032
private theorem box30493_5_gram19_checked : box30493_5_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram19_run (by decide +kernel)

private def box30493_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram18_right.bind (run row30493Orientation.signs 32 0xb0a5b075a5b3a382a581a361a061a251a6b0a580b56081bab0a8a086a185b375b075a5b3a2b3a063a253a061a6b0a680b860b560b160b230a3b8b375b275b075a5b3a1b3a0838173a0414031b860b5608160865061503120a3b8b375b075a1b38073875386538253215363526052753270325032b1603120))).map Grid.toRows)
private def box30493_5_gram20_run0 : Option (Grid 12) := box30493_5_gram20_run0Rows.map Grid.ofRows
private theorem box30493_5_gram20_run0_eq : (box30493_5_gram18_right.bind (run row30493Orientation.signs 32 0xb0a5b075a5b3a382a581a361a061a251a6b0a580b56081bab0a8a086a185b375b075a5b3a2b3a063a253a061a6b0a680b860b560b160b230a3b8b375b275b075a5b3a1b3a0838173a0414031b860b5608160865061503120a3b8b375b075a1b38073875386538253215363526052753270325032b1603120)) = box30493_5_gram20_run0 := by decide +kernel

private def box30493_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram20_run0.bind (run row30493Orientation.signs 28 0xb0a5b075a5b3a382a581a361a061a251a6b0a580b56081bab0a8a086a185b375b075a5b3a2b3a063a253a061a6b0a680b860b560b160b230))).map Grid.toRows)
private def box30493_5_gram20_run32 : Option (Grid 12) := box30493_5_gram20_run32Rows.map Grid.ofRows
private theorem box30493_5_gram20_run32_eq : (box30493_5_gram20_run0.bind (run row30493Orientation.signs 28 0xb0a5b075a5b3a382a581a361a061a251a6b0a580b56081bab0a8a086a185b375b075a5b3a2b3a063a253a061a6b0a680b860b560b160b230)) = box30493_5_gram20_run32 := by decide +kernel

private theorem box30493_5_gram20_run : box30493_5_gram18_right.bind (run row30493Orientation.signs 60 0xb0a5b075a5b3a382a581a361a061a251a6b0a580b56081bab0a8a086a185b375b075a5b3a2b3a063a253a061a6b0a680b860b560b160b230a3b8b375b275b075a5b3a1b3a0838173a0414031b860b5608160865061503120a3b8b375b075a1b38073875386538253215363526052753270325032b1603120) = box30493_5_gram20_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0xb0a5b075a5b3a382a581a361a061a251a6b0a580b56081bab0a8a086a185b375b075a5b3a2b3a063a253a061a6b0a680b860b560b160b230a3b8b375b275b075a5b3a1b3a0838173a0414031b860b5608160865061503120a3b8b375b075a1b38073875386538253215363526052753270325032b1603120 box30493_5_gram20_run0_eq (box30493_5_gram20_run32_eq)

def box30493_5_gram20 : Tree 12 := .close 60 0xb0a5b075a5b3a382a581a361a061a251a6b0a580b56081bab0a8a086a185b375b075a5b3a2b3a063a253a061a6b0a680b860b560b160b230a3b8b375b275b075a5b3a1b3a0838173a0414031b860b5608160865061503120a3b8b375b075a1b38073875386538253215363526052753270325032b1603120
private theorem box30493_5_gram20_checked : box30493_5_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram20_run (by decide +kernel)

def box30493_5_gram18 : Tree 12 := .split 19 0xa3b8b375b860b560b075b560b175b07580738753753275627650768387538653635260525032 2 3 (71516884880834) box30493_5_gram19 box30493_5_gram20
private theorem box30493_5_gram18_checked : box30493_5_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram18_run box30493_5_gram18_left_eq box30493_5_gram18_right_eq box30493_5_gram19_checked box30493_5_gram20_checked

def box30493_5_gram14 : Tree 12 := .split 4 0xb360b07570325032 3 5 (-119808116587080) box30493_5_gram15 box30493_5_gram18
private theorem box30493_5_gram14_checked : box30493_5_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram14_run box30493_5_gram14_left_eq box30493_5_gram14_right_eq box30493_5_gram15_checked box30493_5_gram18_checked

private def box30493_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram13_right.bind (run row30493Orientation.signs 23 0x54966410439260727562615276325061635142314031b360765071203120b0756153215363529532703250323120))).map Grid.toRows)
private def box30493_5_gram21_run0 : Option (Grid 12) := box30493_5_gram21_run0Rows.map Grid.ofRows
private theorem box30493_5_gram21_run0_eq : (box30493_5_gram13_right.bind (run row30493Orientation.signs 23 0x54966410439260727562615276325061635142314031b360765071203120b0756153215363529532703250323120)) = box30493_5_gram21_run0 := by decide +kernel

private theorem box30493_5_gram21_run : box30493_5_gram13_right.bind (run row30493Orientation.signs 23 0x54966410439260727562615276325061635142314031b360765071203120b0756153215363529532703250323120) = box30493_5_gram21_run0 :=
  box30493_5_gram21_run0_eq

private def box30493_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram21_run0 0 0 3 5 (-119808116587080) false).map Grid.toRows)
private def box30493_5_gram21_left : Option (Grid 12) := box30493_5_gram21_leftRows.map Grid.ofRows
private theorem box30493_5_gram21_left_eq : splitChild? row30493Orientation.signs box30493_5_gram21_run0 0 0 3 5 (-119808116587080) false = box30493_5_gram21_left := by decide +kernel

private def box30493_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram21_run0 0 0 3 5 (-119808116587080) true).map Grid.toRows)
private def box30493_5_gram21_right : Option (Grid 12) := box30493_5_gram21_rightRows.map Grid.ofRows
private theorem box30493_5_gram21_right_eq : splitChild? row30493Orientation.signs box30493_5_gram21_run0 0 0 3 5 (-119808116587080) true = box30493_5_gram21_right := by decide +kernel

private def box30493_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram21_left.bind (run row30493Orientation.signs 32 0x845084bab4a8b4755480b860b560865084507450743084bab0754392607275627632547150616351743142314031b860b5608650b4507430312043105496b07531658073875371536153215363526052953250327531))).map Grid.toRows)
private def box30493_5_gram22_run0 : Option (Grid 12) := box30493_5_gram22_run0Rows.map Grid.ofRows
private theorem box30493_5_gram22_run0_eq : (box30493_5_gram21_left.bind (run row30493Orientation.signs 32 0x845084bab4a8b4755480b860b560865084507450743084bab0754392607275627632547150616351743142314031b860b5608650b4507430312043105496b07531658073875371536153215363526052953250327531)) = box30493_5_gram22_run0 := by decide +kernel

private def box30493_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram22_run0.bind (run row30493Orientation.signs 11 0x845084bab4a8b4755480b860b5608650845074507430))).map Grid.toRows)
private def box30493_5_gram22_run32 : Option (Grid 12) := box30493_5_gram22_run32Rows.map Grid.ofRows
private theorem box30493_5_gram22_run32_eq : (box30493_5_gram22_run0.bind (run row30493Orientation.signs 11 0x845084bab4a8b4755480b860b5608650845074507430)) = box30493_5_gram22_run32 := by decide +kernel

private theorem box30493_5_gram22_run : box30493_5_gram21_left.bind (run row30493Orientation.signs 43 0x845084bab4a8b4755480b860b560865084507450743084bab0754392607275627632547150616351743142314031b860b5608650b4507430312043105496b07531658073875371536153215363526052953250327531) = box30493_5_gram22_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x845084bab4a8b4755480b860b560865084507450743084bab0754392607275627632547150616351743142314031b860b5608650b4507430312043105496b07531658073875371536153215363526052953250327531 box30493_5_gram22_run0_eq (box30493_5_gram22_run32_eq)

def box30493_5_gram22 : Tree 12 := .close 43 0x845084bab4a8b4755480b860b560865084507450743084bab0754392607275627632547150616351743142314031b860b5608650b4507430312043105496b07531658073875371536153215363526052953250327531
private theorem box30493_5_gram22_checked : box30493_5_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram22_run (by decide +kernel)

private def box30493_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram21_right.bind (run row30493Orientation.signs 25 0x84bab450548184bab450548184bab450548184bab450548184bab8608160b450b07560727562763286508073875381536352))).map Grid.toRows)
private def box30493_5_gram23_run0 : Option (Grid 12) := box30493_5_gram23_run0Rows.map Grid.ofRows
private theorem box30493_5_gram23_run0_eq : (box30493_5_gram21_right.bind (run row30493Orientation.signs 25 0x84bab450548184bab450548184bab450548184bab450548184bab8608160b450b07560727562763286508073875381536352)) = box30493_5_gram23_run0 := by decide +kernel

private theorem box30493_5_gram23_run : box30493_5_gram21_right.bind (run row30493Orientation.signs 25 0x84bab450548184bab450548184bab450548184bab450548184bab8608160b450b07560727562763286508073875381536352) = box30493_5_gram23_run0 :=
  box30493_5_gram23_run0_eq

private def box30493_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram23_run0 0 0 2 3 (83073073995920) false).map Grid.toRows)
private def box30493_5_gram23_left : Option (Grid 12) := box30493_5_gram23_leftRows.map Grid.ofRows
private theorem box30493_5_gram23_left_eq : splitChild? row30493Orientation.signs box30493_5_gram23_run0 0 0 2 3 (83073073995920) false = box30493_5_gram23_left := by decide +kernel

private def box30493_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram23_run0 0 0 2 3 (83073073995920) true).map Grid.toRows)
private def box30493_5_gram23_right : Option (Grid 12) := box30493_5_gram23_rightRows.map Grid.ofRows
private theorem box30493_5_gram23_right_eq : splitChild? row30493Orientation.signs box30493_5_gram23_run0 0 0 2 3 (83073073995920) true = box30493_5_gram23_right := by decide +kernel

private def box30493_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram23_left.bind (run row30493Orientation.signs 32 0x81a6a186a6b081baa0b8a6b5a085b075a5b3a1b3a083a581a041b860b560b160a3b8b375b075a1b38173b860b560b16081608650a3b8b375b175b075a18487538153605275327032503240313120))).map Grid.toRows)
private def box30493_5_gram24_run0 : Option (Grid 12) := box30493_5_gram24_run0Rows.map Grid.ofRows
private theorem box30493_5_gram24_run0_eq : (box30493_5_gram23_left.bind (run row30493Orientation.signs 32 0x81a6a186a6b081baa0b8a6b5a085b075a5b3a1b3a083a581a041b860b560b160a3b8b375b075a1b38173b860b560b16081608650a3b8b375b175b075a18487538153605275327032503240313120)) = box30493_5_gram24_run0 := by decide +kernel

private def box30493_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram24_run0.bind (run row30493Orientation.signs 7 0x81a6a186a6b081baa0b8a6b5a085))).map Grid.toRows)
private def box30493_5_gram24_run32 : Option (Grid 12) := box30493_5_gram24_run32Rows.map Grid.ofRows
private theorem box30493_5_gram24_run32_eq : (box30493_5_gram24_run0.bind (run row30493Orientation.signs 7 0x81a6a186a6b081baa0b8a6b5a085)) = box30493_5_gram24_run32 := by decide +kernel

private theorem box30493_5_gram24_run : box30493_5_gram23_left.bind (run row30493Orientation.signs 39 0x81a6a186a6b081baa0b8a6b5a085b075a5b3a1b3a083a581a041b860b560b160a3b8b375b075a1b38173b860b560b16081608650a3b8b375b175b075a18487538153605275327032503240313120) = box30493_5_gram24_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x81a6a186a6b081baa0b8a6b5a085b075a5b3a1b3a083a581a041b860b560b160a3b8b375b075a1b38173b860b560b16081608650a3b8b375b175b075a18487538153605275327032503240313120 box30493_5_gram24_run0_eq (box30493_5_gram24_run32_eq)

def box30493_5_gram24 : Tree 12 := .close 39 0x81a6a186a6b081baa0b8a6b5a085b075a5b3a1b3a083a581a041b860b560b160a3b8b375b075a1b38173b860b560b16081608650a3b8b375b175b075a18487538153605275327032503240313120
private theorem box30493_5_gram24_checked : box30493_5_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram24_run (by decide +kernel)

private def box30493_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram23_right.bind (run row30493Orientation.signs 32 0xb0a5a085a054a5b3a583a3b15061a04140315480b560b16084baa3b8b1a8b375b075a184817387534392607275626152763254716351743142314031b860b560816086507430712031204310b075807361532153607275626352763270325032))).map Grid.toRows)
private def box30493_5_gram25_run0 : Option (Grid 12) := box30493_5_gram25_run0Rows.map Grid.ofRows
private theorem box30493_5_gram25_run0_eq : (box30493_5_gram23_right.bind (run row30493Orientation.signs 32 0xb0a5a085a054a5b3a583a3b15061a04140315480b560b16084baa3b8b1a8b375b075a184817387534392607275626152763254716351743142314031b860b560816086507430712031204310b075807361532153607275626352763270325032)) = box30493_5_gram25_run0 := by decide +kernel

private def box30493_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram25_run0.bind (run row30493Orientation.signs 16 0xb0a5a085a054a5b3a583a3b15061a04140315480b560b16084baa3b8b1a8b375))).map Grid.toRows)
private def box30493_5_gram25_run32 : Option (Grid 12) := box30493_5_gram25_run32Rows.map Grid.ofRows
private theorem box30493_5_gram25_run32_eq : (box30493_5_gram25_run0.bind (run row30493Orientation.signs 16 0xb0a5a085a054a5b3a583a3b15061a04140315480b560b16084baa3b8b1a8b375)) = box30493_5_gram25_run32 := by decide +kernel

private theorem box30493_5_gram25_run : box30493_5_gram23_right.bind (run row30493Orientation.signs 48 0xb0a5a085a054a5b3a583a3b15061a04140315480b560b16084baa3b8b1a8b375b075a184817387534392607275626152763254716351743142314031b860b560816086507430712031204310b075807361532153607275626352763270325032) = box30493_5_gram25_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0xb0a5a085a054a5b3a583a3b15061a04140315480b560b16084baa3b8b1a8b375b075a184817387534392607275626152763254716351743142314031b860b560816086507430712031204310b075807361532153607275626352763270325032 box30493_5_gram25_run0_eq (box30493_5_gram25_run32_eq)

def box30493_5_gram25 : Tree 12 := .close 48 0xb0a5a085a054a5b3a583a3b15061a04140315480b560b16084baa3b8b1a8b375b075a184817387534392607275626152763254716351743142314031b860b560816086507430712031204310b075807361532153607275626352763270325032
private theorem box30493_5_gram25_checked : box30493_5_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram25_run (by decide +kernel)

def box30493_5_gram23 : Tree 12 := .split 25 0x84bab450548184bab450548184bab450548184bab450548184bab8608160b450b07560727562763286508073875381536352 2 3 (83073073995920) box30493_5_gram24 box30493_5_gram25
private theorem box30493_5_gram23_checked : box30493_5_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram23_run box30493_5_gram23_left_eq box30493_5_gram23_right_eq box30493_5_gram24_checked box30493_5_gram25_checked

def box30493_5_gram21 : Tree 12 := .split 23 0x54966410439260727562615276325061635142314031b360765071203120b0756153215363529532703250323120 3 5 (-119808116587080) box30493_5_gram22 box30493_5_gram23
private theorem box30493_5_gram21_checked : box30493_5_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram21_run box30493_5_gram21_left_eq box30493_5_gram21_right_eq box30493_5_gram22_checked box30493_5_gram23_checked

def box30493_5_gram13 : Tree 12 := .split 2 0x87929853 2 3 (77294979438377) box30493_5_gram14 box30493_5_gram21
private theorem box30493_5_gram13_checked : box30493_5_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram13_run box30493_5_gram13_left_eq box30493_5_gram13_right_eq box30493_5_gram14_checked box30493_5_gram21_checked

def box30493_5_gram11 : Tree 12 := .split 3 0x712070323120 3 5 (-127122206765262) box30493_5_gram12 box30493_5_gram13
private theorem box30493_5_gram11_checked : box30493_5_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram11_run box30493_5_gram11_left_eq box30493_5_gram11_right_eq box30493_5_gram12_checked box30493_5_gram13_checked

private def box30493_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram10_right.bind (run row30493Orientation.signs 32 0x84bab4a8b475b8a45480b860b5608650b4508450745084ba549774b5b475b075807374926072876275627032503254715061325197317631743142314031b860b560865074507430712031205496b07591658073439260728762756263526152763270325032635132517631423140315321502186507120312064104310615321536352605295327032503240313120))).map Grid.toRows)
private def box30493_5_gram26_run0 : Option (Grid 12) := box30493_5_gram26_run0Rows.map Grid.ofRows
private theorem box30493_5_gram26_run0_eq : (box30493_5_gram10_right.bind (run row30493Orientation.signs 32 0x84bab4a8b475b8a45480b860b5608650b4508450745084ba549774b5b475b075807374926072876275627032503254715061325197317631743142314031b860b560865074507430712031205496b07591658073439260728762756263526152763270325032635132517631423140315321502186507120312064104310615321536352605295327032503240313120)) = box30493_5_gram26_run0 := by decide +kernel

private def box30493_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram26_run0.bind (run row30493Orientation.signs 32 0x84bab4a8b475b8a45480b860b5608650b4508450745084ba549774b5b475b075807374926072876275627032503254715061325197317631743142314031b860b560865074507430712031205496b075))).map Grid.toRows)
private def box30493_5_gram26_run32 : Option (Grid 12) := box30493_5_gram26_run32Rows.map Grid.ofRows
private theorem box30493_5_gram26_run32_eq : (box30493_5_gram26_run0.bind (run row30493Orientation.signs 32 0x84bab4a8b475b8a45480b860b5608650b4508450745084ba549774b5b475b075807374926072876275627032503254715061325197317631743142314031b860b560865074507430712031205496b075)) = box30493_5_gram26_run32 := by decide +kernel

private def box30493_5_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram26_run32.bind (run row30493Orientation.signs 8 0x84bab4a8b475b8a45480b860b5608650))).map Grid.toRows)
private def box30493_5_gram26_run64 : Option (Grid 12) := box30493_5_gram26_run64Rows.map Grid.ofRows
private theorem box30493_5_gram26_run64_eq : (box30493_5_gram26_run32.bind (run row30493Orientation.signs 8 0x84bab4a8b475b8a45480b860b5608650)) = box30493_5_gram26_run64 := by decide +kernel

private theorem box30493_5_gram26_run : box30493_5_gram10_right.bind (run row30493Orientation.signs 72 0x84bab4a8b475b8a45480b860b5608650b4508450745084ba549774b5b475b075807374926072876275627032503254715061325197317631743142314031b860b560865074507430712031205496b07591658073439260728762756263526152763270325032635132517631423140315321502186507120312064104310615321536352605295327032503240313120) = box30493_5_gram26_run64 :=
  run_from_eq row30493Orientation.signs 32 40 0x84bab4a8b475b8a45480b860b5608650b4508450745084ba549774b5b475b075807374926072876275627032503254715061325197317631743142314031b860b560865074507430712031205496b07591658073439260728762756263526152763270325032635132517631423140315321502186507120312064104310615321536352605295327032503240313120 box30493_5_gram26_run0_eq (run_from_eq row30493Orientation.signs 32 8 0x84bab4a8b475b8a45480b860b5608650b4508450745084ba549774b5b475b075807374926072876275627032503254715061325197317631743142314031b860b560865074507430712031205496b075 box30493_5_gram26_run32_eq (box30493_5_gram26_run64_eq))

def box30493_5_gram26 : Tree 12 := .close 72 0x84bab4a8b475b8a45480b860b5608650b4508450745084ba549774b5b475b075807374926072876275627032503254715061325197317631743142314031b860b560865074507430712031205496b07591658073439260728762756263526152763270325032635132517631423140315321502186507120312064104310615321536352605295327032503240313120
private theorem box30493_5_gram26_checked : box30493_5_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram26_run (by decide +kernel)

def box30493_5_gram10 : Tree 12 := .split 0 0x0 2 3 (88851168553463) box30493_5_gram11 box30493_5_gram26
private theorem box30493_5_gram10_checked : box30493_5_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram10_run box30493_5_gram10_left_eq box30493_5_gram10_right_eq box30493_5_gram11_checked box30493_5_gram26_checked

def box30493_5_gram8 : Tree 12 := .split 1 0x2153 3 5 (-141750387121626) box30493_5_gram9 box30493_5_gram10
private theorem box30493_5_gram8_checked : box30493_5_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram8_run box30493_5_gram8_left_eq box30493_5_gram8_right_eq box30493_5_gram9_checked box30493_5_gram10_checked

def box30493_5_gram2 : Tree 12 := .split 1 0x7153 2 3 (65738790323292) box30493_5_gram3 box30493_5_gram8
theorem box30493_5_gram2_checked : box30493_5_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram2_run box30493_5_gram2_left_eq box30493_5_gram2_right_eq box30493_5_gram3_checked box30493_5_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
