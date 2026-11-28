module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26365 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26365_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26365Pattern row26365Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box26365_0_start : Option (Grid 12) := box26365_0_startRows.map Grid.ofRows
private theorem box26365_0_start_eq : (some (angleStart row26365Pattern row26365Cuts (203787883138514, 204157319045446))) = box26365_0_start := by decide +kernel

private def box26365_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_start.bind (run row26365Orientation.signs 6 0xb28790436081526180618531))).map Grid.toRows)
private def box26365_0_gram0_run0 : Option (Grid 12) := box26365_0_gram0_run0Rows.map Grid.ofRows
private theorem box26365_0_gram0_run0_eq : (box26365_0_start.bind (run row26365Orientation.signs 6 0xb28790436081526180618531)) = box26365_0_gram0_run0 := by decide +kernel

private theorem box26365_0_gram0_run : box26365_0_start.bind (run row26365Orientation.signs 6 0xb28790436081526180618531) = box26365_0_gram0_run0 :=
  box26365_0_gram0_run0_eq

private def box26365_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram0_run0 0 0 2 9 (-108883598559678) false).map Grid.toRows)
private def box26365_0_gram0_left : Option (Grid 12) := box26365_0_gram0_leftRows.map Grid.ofRows
private theorem box26365_0_gram0_left_eq : splitChild? row26365Orientation.signs box26365_0_gram0_run0 0 0 2 9 (-108883598559678) false = box26365_0_gram0_left := by decide +kernel

private def box26365_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram0_run0 0 0 2 9 (-108883598559678) true).map Grid.toRows)
private def box26365_0_gram0_right : Option (Grid 12) := box26365_0_gram0_rightRows.map Grid.ofRows
private theorem box26365_0_gram0_right_eq : splitChild? row26365Orientation.signs box26365_0_gram0_run0 0 0 2 9 (-108883598559678) true = box26365_0_gram0_right := by decide +kernel

private theorem box26365_0_gram1_run : box26365_0_gram0_left.bind (run row26365Orientation.signs 0 0x0) = box26365_0_gram0_left :=
  run_from_zero row26365Orientation.signs 0 box26365_0_gram0_left

private def box26365_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram0_left 0 0 2 4 (-111320701832466) false).map Grid.toRows)
private def box26365_0_gram1_left : Option (Grid 12) := box26365_0_gram1_leftRows.map Grid.ofRows
private theorem box26365_0_gram1_left_eq : splitChild? row26365Orientation.signs box26365_0_gram0_left 0 0 2 4 (-111320701832466) false = box26365_0_gram1_left := by decide +kernel

private def box26365_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram0_left 0 0 2 4 (-111320701832466) true).map Grid.toRows)
private def box26365_0_gram1_right : Option (Grid 12) := box26365_0_gram1_rightRows.map Grid.ofRows
private theorem box26365_0_gram1_right_eq : splitChild? row26365Orientation.signs box26365_0_gram0_left 0 0 2 4 (-111320701832466) true = box26365_0_gram1_right := by decide +kernel

private def box26365_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram1_left.bind (run row26365Orientation.signs 3 0x712032402140))).map Grid.toRows)
private def box26365_0_gram2_run0 : Option (Grid 12) := box26365_0_gram2_run0Rows.map Grid.ofRows
private theorem box26365_0_gram2_run0_eq : (box26365_0_gram1_left.bind (run row26365Orientation.signs 3 0x712032402140)) = box26365_0_gram2_run0 := by decide +kernel

private theorem box26365_0_gram2_run : box26365_0_gram1_left.bind (run row26365Orientation.signs 3 0x712032402140) = box26365_0_gram2_run0 :=
  box26365_0_gram2_run0_eq

private def box26365_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram2_run0 0 0 2 9 (-156520458802562) false).map Grid.toRows)
private def box26365_0_gram2_left : Option (Grid 12) := box26365_0_gram2_leftRows.map Grid.ofRows
private theorem box26365_0_gram2_left_eq : splitChild? row26365Orientation.signs box26365_0_gram2_run0 0 0 2 9 (-156520458802562) false = box26365_0_gram2_left := by decide +kernel

private def box26365_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram2_run0 0 0 2 9 (-156520458802562) true).map Grid.toRows)
private def box26365_0_gram2_right : Option (Grid 12) := box26365_0_gram2_rightRows.map Grid.ofRows
private theorem box26365_0_gram2_right_eq : splitChild? row26365Orientation.signs box26365_0_gram2_run0 0 0 2 9 (-156520458802562) true = box26365_0_gram2_right := by decide +kernel

private def box26365_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram2_left.bind (run row26365Orientation.signs 8 0xa16565a1a16565a1a261a186a821a165))).map Grid.toRows)
private def box26365_0_gram3_run0 : Option (Grid 12) := box26365_0_gram3_run0Rows.map Grid.ofRows
private theorem box26365_0_gram3_run0_eq : (box26365_0_gram2_left.bind (run row26365Orientation.signs 8 0xa16565a1a16565a1a261a186a821a165)) = box26365_0_gram3_run0 := by decide +kernel

private theorem box26365_0_gram3_run : box26365_0_gram2_left.bind (run row26365Orientation.signs 8 0xa16565a1a16565a1a261a186a821a165) = box26365_0_gram3_run0 :=
  box26365_0_gram3_run0_eq

private def box26365_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram3_run0 0 0 2 4 (-151441735581305) false).map Grid.toRows)
private def box26365_0_gram3_left : Option (Grid 12) := box26365_0_gram3_leftRows.map Grid.ofRows
private theorem box26365_0_gram3_left_eq : splitChild? row26365Orientation.signs box26365_0_gram3_run0 0 0 2 4 (-151441735581305) false = box26365_0_gram3_left := by decide +kernel

private def box26365_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram3_run0 0 0 2 4 (-151441735581305) true).map Grid.toRows)
private def box26365_0_gram3_right : Option (Grid 12) := box26365_0_gram3_rightRows.map Grid.ofRows
private theorem box26365_0_gram3_right_eq : splitChild? row26365Orientation.signs box26365_0_gram3_run0 0 0 2 4 (-151441735581305) true = box26365_0_gram3_right := by decide +kernel

private def box26365_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram3_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_0_gram4_run0 : Option (Grid 12) := box26365_0_gram4_run0Rows.map Grid.ofRows
private theorem box26365_0_gram4_run0_eq : (box26365_0_gram3_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_0_gram4_run0 := by decide +kernel

private theorem box26365_0_gram4_run : box26365_0_gram3_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_0_gram4_run0 :=
  box26365_0_gram4_run0_eq

def box26365_0_gram4 : Tree 12 := .close 1 0x4120
private theorem box26365_0_gram4_checked : box26365_0_gram4.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram4_run (by decide +kernel)

private def box26365_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram3_right.bind (run row26365Orientation.signs 3 0xa261a186a821))).map Grid.toRows)
private def box26365_0_gram5_run0 : Option (Grid 12) := box26365_0_gram5_run0Rows.map Grid.ofRows
private theorem box26365_0_gram5_run0_eq : (box26365_0_gram3_right.bind (run row26365Orientation.signs 3 0xa261a186a821)) = box26365_0_gram5_run0 := by decide +kernel

private theorem box26365_0_gram5_run : box26365_0_gram3_right.bind (run row26365Orientation.signs 3 0xa261a186a821) = box26365_0_gram5_run0 :=
  box26365_0_gram5_run0_eq

private def box26365_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram5_run0 0 0 2 9 (-180338888924004) false).map Grid.toRows)
private def box26365_0_gram5_left : Option (Grid 12) := box26365_0_gram5_leftRows.map Grid.ofRows
private theorem box26365_0_gram5_left_eq : splitChild? row26365Orientation.signs box26365_0_gram5_run0 0 0 2 9 (-180338888924004) false = box26365_0_gram5_left := by decide +kernel

private def box26365_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram5_run0 0 0 2 9 (-180338888924004) true).map Grid.toRows)
private def box26365_0_gram5_right : Option (Grid 12) := box26365_0_gram5_rightRows.map Grid.ofRows
private theorem box26365_0_gram5_right_eq : splitChild? row26365Orientation.signs box26365_0_gram5_run0 0 0 2 9 (-180338888924004) true = box26365_0_gram5_right := by decide +kernel

private def box26365_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram5_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_0_gram6_run0 : Option (Grid 12) := box26365_0_gram6_run0Rows.map Grid.ofRows
private theorem box26365_0_gram6_run0_eq : (box26365_0_gram5_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_0_gram6_run0 := by decide +kernel

private theorem box26365_0_gram6_run : box26365_0_gram5_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_0_gram6_run0 :=
  box26365_0_gram6_run0_eq

private def box26365_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram6_run0 0 0 2 4 (-131381218706886) false).map Grid.toRows)
private def box26365_0_gram6_left : Option (Grid 12) := box26365_0_gram6_leftRows.map Grid.ofRows
private theorem box26365_0_gram6_left_eq : splitChild? row26365Orientation.signs box26365_0_gram6_run0 0 0 2 4 (-131381218706886) false = box26365_0_gram6_left := by decide +kernel

private def box26365_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram6_run0 0 0 2 4 (-131381218706886) true).map Grid.toRows)
private def box26365_0_gram6_right : Option (Grid 12) := box26365_0_gram6_rightRows.map Grid.ofRows
private theorem box26365_0_gram6_right_eq : splitChild? row26365Orientation.signs box26365_0_gram6_run0 0 0 2 4 (-131381218706886) true = box26365_0_gram6_right := by decide +kernel

private def box26365_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram6_left.bind (run row26365Orientation.signs 32 0x82b7b281b1a5b532528185bab287a18687b2b382b532a821b28787b2b3828761a261b287a1657642714265a187617120a1865293749276427142a82132402140))).map Grid.toRows)
private def box26365_0_gram7_run0 : Option (Grid 12) := box26365_0_gram7_run0Rows.map Grid.ofRows
private theorem box26365_0_gram7_run0_eq : (box26365_0_gram6_left.bind (run row26365Orientation.signs 32 0x82b7b281b1a5b532528185bab287a18687b2b382b532a821b28787b2b3828761a261b287a1657642714265a187617120a1865293749276427142a82132402140)) = box26365_0_gram7_run0 := by decide +kernel

private theorem box26365_0_gram7_run : box26365_0_gram6_left.bind (run row26365Orientation.signs 32 0x82b7b281b1a5b532528185bab287a18687b2b382b532a821b28787b2b3828761a261b287a1657642714265a187617120a1865293749276427142a82132402140) = box26365_0_gram7_run0 :=
  box26365_0_gram7_run0_eq

def box26365_0_gram7 : Tree 12 := .close 32 0x82b7b281b1a5b532528185bab287a18687b2b382b532a821b28787b2b3828761a261b287a1657642714265a187617120a1865293749276427142a82132402140
private theorem box26365_0_gram7_checked : box26365_0_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram7_run (by decide +kernel)

private def box26365_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram6_right.bind (run row26365Orientation.signs 9 0xb28787b2b287876190727642714270427492))).map Grid.toRows)
private def box26365_0_gram8_run0 : Option (Grid 12) := box26365_0_gram8_run0Rows.map Grid.ofRows
private theorem box26365_0_gram8_run0_eq : (box26365_0_gram6_right.bind (run row26365Orientation.signs 9 0xb28787b2b287876190727642714270427492)) = box26365_0_gram8_run0 := by decide +kernel

private theorem box26365_0_gram8_run : box26365_0_gram6_right.bind (run row26365Orientation.signs 9 0xb28787b2b287876190727642714270427492) = box26365_0_gram8_run0 :=
  box26365_0_gram8_run0_eq

private def box26365_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram8_run0 0 0 2 9 (-192248103984725) false).map Grid.toRows)
private def box26365_0_gram8_left : Option (Grid 12) := box26365_0_gram8_leftRows.map Grid.ofRows
private theorem box26365_0_gram8_left_eq : splitChild? row26365Orientation.signs box26365_0_gram8_run0 0 0 2 9 (-192248103984725) false = box26365_0_gram8_left := by decide +kernel

private def box26365_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram8_run0 0 0 2 9 (-192248103984725) true).map Grid.toRows)
private def box26365_0_gram8_right : Option (Grid 12) := box26365_0_gram8_rightRows.map Grid.ofRows
private theorem box26365_0_gram8_right_eq : splitChild? row26365Orientation.signs box26365_0_gram8_run0 0 0 2 9 (-192248103984725) true = box26365_0_gram8_right := by decide +kernel

private def box26365_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram8_left.bind (run row26365Orientation.signs 28 0xb084b093b4838043b382b082b972b472b072b28182618061324184212140b1a6b1a5619421946042b5329140913060945293749296429042))).map Grid.toRows)
private def box26365_0_gram9_run0 : Option (Grid 12) := box26365_0_gram9_run0Rows.map Grid.ofRows
private theorem box26365_0_gram9_run0_eq : (box26365_0_gram8_left.bind (run row26365Orientation.signs 28 0xb084b093b4838043b382b082b972b472b072b28182618061324184212140b1a6b1a5619421946042b5329140913060945293749296429042)) = box26365_0_gram9_run0 := by decide +kernel

private theorem box26365_0_gram9_run : box26365_0_gram8_left.bind (run row26365Orientation.signs 28 0xb084b093b4838043b382b082b972b472b072b28182618061324184212140b1a6b1a5619421946042b5329140913060945293749296429042) = box26365_0_gram9_run0 :=
  box26365_0_gram9_run0_eq

def box26365_0_gram9 : Tree 12 := .close 28 0xb084b093b4838043b382b082b972b472b072b28182618061324184212140b1a6b1a5619421946042b5329140913060945293749296429042
private theorem box26365_0_gram9_checked : box26365_0_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram9_run (by decide +kernel)

private def box26365_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram8_right.bind (run row26365Orientation.signs 32 0xb043b4a2b392b382b082b972b472b072b281a26182618061a25132412140b287b1a6a186b1a5619421946042b5328761914091307120b287607490427042876152937692749290729642))).map Grid.toRows)
private def box26365_0_gram10_run0 : Option (Grid 12) := box26365_0_gram10_run0Rows.map Grid.ofRows
private theorem box26365_0_gram10_run0_eq : (box26365_0_gram8_right.bind (run row26365Orientation.signs 32 0xb043b4a2b392b382b082b972b472b072b281a26182618061a25132412140b287b1a6a186b1a5619421946042b5328761914091307120b287607490427042876152937692749290729642)) = box26365_0_gram10_run0 := by decide +kernel

private def box26365_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram10_run0.bind (run row26365Orientation.signs 5 0xb043b4a2b392b382b082))).map Grid.toRows)
private def box26365_0_gram10_run32 : Option (Grid 12) := box26365_0_gram10_run32Rows.map Grid.ofRows
private theorem box26365_0_gram10_run32_eq : (box26365_0_gram10_run0.bind (run row26365Orientation.signs 5 0xb043b4a2b392b382b082)) = box26365_0_gram10_run32 := by decide +kernel

private theorem box26365_0_gram10_run : box26365_0_gram8_right.bind (run row26365Orientation.signs 37 0xb043b4a2b392b382b082b972b472b072b281a26182618061a25132412140b287b1a6a186b1a5619421946042b5328761914091307120b287607490427042876152937692749290729642) = box26365_0_gram10_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0xb043b4a2b392b382b082b972b472b072b281a26182618061a25132412140b287b1a6a186b1a5619421946042b5328761914091307120b287607490427042876152937692749290729642 box26365_0_gram10_run0_eq (box26365_0_gram10_run32_eq)

def box26365_0_gram10 : Tree 12 := .close 37 0xb043b4a2b392b382b082b972b472b072b281a26182618061a25132412140b287b1a6a186b1a5619421946042b5328761914091307120b287607490427042876152937692749290729642
private theorem box26365_0_gram10_checked : box26365_0_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram10_run (by decide +kernel)

def box26365_0_gram8 : Tree 12 := .split 9 0xb28787b2b287876190727642714270427492 2 9 (-192248103984725) box26365_0_gram9 box26365_0_gram10
private theorem box26365_0_gram8_checked : box26365_0_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram8_run box26365_0_gram8_left_eq box26365_0_gram8_right_eq box26365_0_gram9_checked box26365_0_gram10_checked

def box26365_0_gram6 : Tree 12 := .split 1 0x7492 2 4 (-131381218706886) box26365_0_gram7 box26365_0_gram8
private theorem box26365_0_gram6_checked : box26365_0_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram6_run box26365_0_gram6_left_eq box26365_0_gram6_right_eq box26365_0_gram7_checked box26365_0_gram8_checked

private def box26365_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram5_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_0_gram11_run0 : Option (Grid 12) := box26365_0_gram11_run0Rows.map Grid.ofRows
private theorem box26365_0_gram11_run0_eq : (box26365_0_gram5_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_0_gram11_run0 := by decide +kernel

private theorem box26365_0_gram11_run : box26365_0_gram5_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_0_gram11_run0 :=
  box26365_0_gram11_run0_eq

private def box26365_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram11_run0 0 0 2 4 (-131381218706886) false).map Grid.toRows)
private def box26365_0_gram11_left : Option (Grid 12) := box26365_0_gram11_leftRows.map Grid.ofRows
private theorem box26365_0_gram11_left_eq : splitChild? row26365Orientation.signs box26365_0_gram11_run0 0 0 2 4 (-131381218706886) false = box26365_0_gram11_left := by decide +kernel

private def box26365_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram11_run0 0 0 2 4 (-131381218706886) true).map Grid.toRows)
private def box26365_0_gram11_right : Option (Grid 12) := box26365_0_gram11_rightRows.map Grid.ofRows
private theorem box26365_0_gram11_right_eq : splitChild? row26365Orientation.signs box26365_0_gram11_run0 0 0 2 4 (-131381218706886) true = box26365_0_gram11_right := by decide +kernel

private def box26365_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram11_left.bind (run row26365Orientation.signs 32 0xb294b293b483b392b382b972b472b932b281b1a9b297a186b1a591a5a165b972b932b53265a1b281a951a821b287b1a6a186b1a5a16587b2b382b53265a18761a261a251a82153219140b2877196a165529390727642704265a18761a251904153219140913071207196a186529374929072964276427142704284329132a82132402140))).map Grid.toRows)
private def box26365_0_gram12_run0 : Option (Grid 12) := box26365_0_gram12_run0Rows.map Grid.ofRows
private theorem box26365_0_gram12_run0_eq : (box26365_0_gram11_left.bind (run row26365Orientation.signs 32 0xb294b293b483b392b382b972b472b932b281b1a9b297a186b1a591a5a165b972b932b53265a1b281a951a821b287b1a6a186b1a5a16587b2b382b53265a18761a261a251a82153219140b2877196a165529390727642704265a18761a251904153219140913071207196a186529374929072964276427142704284329132a82132402140)) = box26365_0_gram12_run0 := by decide +kernel

private def box26365_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram12_run0.bind (run row26365Orientation.signs 32 0xb294b293b483b392b382b972b472b932b281b1a9b297a186b1a591a5a165b972b932b53265a1b281a951a821b287b1a6a186b1a5a16587b2b382b53265a18761a261a251))).map Grid.toRows)
private def box26365_0_gram12_run32 : Option (Grid 12) := box26365_0_gram12_run32Rows.map Grid.ofRows
private theorem box26365_0_gram12_run32_eq : (box26365_0_gram12_run0.bind (run row26365Orientation.signs 32 0xb294b293b483b392b382b972b472b932b281b1a9b297a186b1a591a5a165b972b932b53265a1b281a951a821b287b1a6a186b1a5a16587b2b382b53265a18761a261a251)) = box26365_0_gram12_run32 := by decide +kernel

private def box26365_0_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram12_run32.bind (run row26365Orientation.signs 2 0xb294b293))).map Grid.toRows)
private def box26365_0_gram12_run64 : Option (Grid 12) := box26365_0_gram12_run64Rows.map Grid.ofRows
private theorem box26365_0_gram12_run64_eq : (box26365_0_gram12_run32.bind (run row26365Orientation.signs 2 0xb294b293)) = box26365_0_gram12_run64 := by decide +kernel

private theorem box26365_0_gram12_run : box26365_0_gram11_left.bind (run row26365Orientation.signs 66 0xb294b293b483b392b382b972b472b932b281b1a9b297a186b1a591a5a165b972b932b53265a1b281a951a821b287b1a6a186b1a5a16587b2b382b53265a18761a261a251a82153219140b2877196a165529390727642704265a18761a251904153219140913071207196a186529374929072964276427142704284329132a82132402140) = box26365_0_gram12_run64 :=
  run_from_eq row26365Orientation.signs 32 34 0xb294b293b483b392b382b972b472b932b281b1a9b297a186b1a591a5a165b972b932b53265a1b281a951a821b287b1a6a186b1a5a16587b2b382b53265a18761a261a251a82153219140b2877196a165529390727642704265a18761a251904153219140913071207196a186529374929072964276427142704284329132a82132402140 box26365_0_gram12_run0_eq (run_from_eq row26365Orientation.signs 32 2 0xb294b293b483b392b382b972b472b932b281b1a9b297a186b1a591a5a165b972b932b53265a1b281a951a821b287b1a6a186b1a5a16587b2b382b53265a18761a261a251 box26365_0_gram12_run32_eq (box26365_0_gram12_run64_eq))

def box26365_0_gram12 : Tree 12 := .close 66 0xb294b293b483b392b382b972b472b932b281b1a9b297a186b1a591a5a165b972b932b53265a1b281a951a821b287b1a6a186b1a5a16587b2b382b53265a18761a261a251a82153219140b2877196a165529390727642704265a18761a251904153219140913071207196a186529374929072964276427142704284329132a82132402140
private theorem box26365_0_gram12_checked : box26365_0_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram12_run (by decide +kernel)

private def box26365_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram11_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_0_gram13_run0 : Option (Grid 12) := box26365_0_gram13_run0Rows.map Grid.ofRows
private theorem box26365_0_gram13_run0_eq : (box26365_0_gram11_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_0_gram13_run0 := by decide +kernel

private theorem box26365_0_gram13_run : box26365_0_gram11_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_0_gram13_run0 :=
  box26365_0_gram13_run0_eq

private def box26365_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram13_run0 0 0 2 9 (-168429673863283) false).map Grid.toRows)
private def box26365_0_gram13_left : Option (Grid 12) := box26365_0_gram13_leftRows.map Grid.ofRows
private theorem box26365_0_gram13_left_eq : splitChild? row26365Orientation.signs box26365_0_gram13_run0 0 0 2 9 (-168429673863283) false = box26365_0_gram13_left := by decide +kernel

private def box26365_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram13_run0 0 0 2 9 (-168429673863283) true).map Grid.toRows)
private def box26365_0_gram13_right : Option (Grid 12) := box26365_0_gram13_rightRows.map Grid.ofRows
private theorem box26365_0_gram13_right_eq : splitChild? row26365Orientation.signs box26365_0_gram13_run0 0 0 2 9 (-168429673863283) true = box26365_0_gram13_right := by decide +kernel

private def box26365_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram13_left.bind (run row26365Orientation.signs 21 0xa162a15252a1a261a2512140a186a195619421945293a951a82193409140219490429140913090729642))).map Grid.toRows)
private def box26365_0_gram14_run0 : Option (Grid 12) := box26365_0_gram14_run0Rows.map Grid.ofRows
private theorem box26365_0_gram14_run0_eq : (box26365_0_gram13_left.bind (run row26365Orientation.signs 21 0xa162a15252a1a261a2512140a186a195619421945293a951a82193409140219490429140913090729642)) = box26365_0_gram14_run0 := by decide +kernel

private theorem box26365_0_gram14_run : box26365_0_gram13_left.bind (run row26365Orientation.signs 21 0xa162a15252a1a261a2512140a186a195619421945293a951a82193409140219490429140913090729642) = box26365_0_gram14_run0 :=
  box26365_0_gram14_run0_eq

def box26365_0_gram14 : Tree 12 := .close 21 0xa162a15252a1a261a2512140a186a195619421945293a951a82193409140219490429140913090729642
private theorem box26365_0_gram14_checked : box26365_0_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram14_run (by decide +kernel)

private def box26365_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram13_right.bind (run row26365Orientation.signs 20 0xa195a194a951a9409140a186a1656194904265a1a051a82191405093907270429130749290729642))).map Grid.toRows)
private def box26365_0_gram15_run0 : Option (Grid 12) := box26365_0_gram15_run0Rows.map Grid.ofRows
private theorem box26365_0_gram15_run0_eq : (box26365_0_gram13_right.bind (run row26365Orientation.signs 20 0xa195a194a951a9409140a186a1656194904265a1a051a82191405093907270429130749290729642)) = box26365_0_gram15_run0 := by decide +kernel

private theorem box26365_0_gram15_run : box26365_0_gram13_right.bind (run row26365Orientation.signs 20 0xa195a194a951a9409140a186a1656194904265a1a051a82191405093907270429130749290729642) = box26365_0_gram15_run0 :=
  box26365_0_gram15_run0_eq

def box26365_0_gram15 : Tree 12 := .close 20 0xa195a194a951a9409140a186a1656194904265a1a051a82191405093907270429130749290729642
private theorem box26365_0_gram15_checked : box26365_0_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram15_run (by decide +kernel)

def box26365_0_gram13 : Tree 12 := .split 2 0x70427492 2 9 (-168429673863283) box26365_0_gram14 box26365_0_gram15
private theorem box26365_0_gram13_checked : box26365_0_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram13_run box26365_0_gram13_left_eq box26365_0_gram13_right_eq box26365_0_gram14_checked box26365_0_gram15_checked

def box26365_0_gram11 : Tree 12 := .split 1 0x7492 2 4 (-131381218706886) box26365_0_gram12 box26365_0_gram13
private theorem box26365_0_gram11_checked : box26365_0_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram11_run box26365_0_gram11_left_eq box26365_0_gram11_right_eq box26365_0_gram12_checked box26365_0_gram13_checked

def box26365_0_gram5 : Tree 12 := .split 3 0xa261a186a821 2 9 (-180338888924004) box26365_0_gram6 box26365_0_gram11
private theorem box26365_0_gram5_checked : box26365_0_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram5_run box26365_0_gram5_left_eq box26365_0_gram5_right_eq box26365_0_gram6_checked box26365_0_gram11_checked

def box26365_0_gram3 : Tree 12 := .split 8 0xa16565a1a16565a1a261a186a821a165 2 4 (-151441735581305) box26365_0_gram4 box26365_0_gram5
private theorem box26365_0_gram3_checked : box26365_0_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram3_run box26365_0_gram3_left_eq box26365_0_gram3_right_eq box26365_0_gram4_checked box26365_0_gram5_checked

private def box26365_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram2_right.bind (run row26365Orientation.signs 10 0xa16565a1a186a821a16565a1a261a186a821a165))).map Grid.toRows)
private def box26365_0_gram16_run0 : Option (Grid 12) := box26365_0_gram16_run0Rows.map Grid.ofRows
private theorem box26365_0_gram16_run0_eq : (box26365_0_gram2_right.bind (run row26365Orientation.signs 10 0xa16565a1a186a821a16565a1a261a186a821a165)) = box26365_0_gram16_run0 := by decide +kernel

private theorem box26365_0_gram16_run : box26365_0_gram2_right.bind (run row26365Orientation.signs 10 0xa16565a1a186a821a16565a1a261a186a821a165) = box26365_0_gram16_run0 :=
  box26365_0_gram16_run0_eq

private def box26365_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram16_run0 0 0 2 4 (-151441735581305) false).map Grid.toRows)
private def box26365_0_gram16_left : Option (Grid 12) := box26365_0_gram16_leftRows.map Grid.ofRows
private theorem box26365_0_gram16_left_eq : splitChild? row26365Orientation.signs box26365_0_gram16_run0 0 0 2 4 (-151441735581305) false = box26365_0_gram16_left := by decide +kernel

private def box26365_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram16_run0 0 0 2 4 (-151441735581305) true).map Grid.toRows)
private def box26365_0_gram16_right : Option (Grid 12) := box26365_0_gram16_rightRows.map Grid.ofRows
private theorem box26365_0_gram16_right_eq : splitChild? row26365Orientation.signs box26365_0_gram16_run0 0 0 2 4 (-151441735581305) true = box26365_0_gram16_right := by decide +kernel

private def box26365_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram16_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_0_gram17_run0 : Option (Grid 12) := box26365_0_gram17_run0Rows.map Grid.ofRows
private theorem box26365_0_gram17_run0_eq : (box26365_0_gram16_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_0_gram17_run0 := by decide +kernel

private theorem box26365_0_gram17_run : box26365_0_gram16_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_0_gram17_run0 :=
  box26365_0_gram17_run0_eq

def box26365_0_gram17 : Tree 12 := .close 1 0x4120
private theorem box26365_0_gram17_checked : box26365_0_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram17_run (by decide +kernel)

private theorem box26365_0_gram18_run : box26365_0_gram16_right.bind (run row26365Orientation.signs 0 0x0) = box26365_0_gram16_right :=
  run_from_zero row26365Orientation.signs 0 box26365_0_gram16_right

private def box26365_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram16_right 0 0 2 9 (-132702028681120) false).map Grid.toRows)
private def box26365_0_gram18_left : Option (Grid 12) := box26365_0_gram18_leftRows.map Grid.ofRows
private theorem box26365_0_gram18_left_eq : splitChild? row26365Orientation.signs box26365_0_gram16_right 0 0 2 9 (-132702028681120) false = box26365_0_gram18_left := by decide +kernel

private def box26365_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram16_right 0 0 2 9 (-132702028681120) true).map Grid.toRows)
private def box26365_0_gram18_right : Option (Grid 12) := box26365_0_gram18_rightRows.map Grid.ofRows
private theorem box26365_0_gram18_right_eq : splitChild? row26365Orientation.signs box26365_0_gram16_right 0 0 2 9 (-132702028681120) true = box26365_0_gram18_right := by decide +kernel

private def box26365_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram18_left.bind (run row26365Orientation.signs 32 0xa297a16565a1a951a251a186a16565a1a821a297a186a16565a1a951a8219130a165907265a1a2517096a1869072a821709690727042a25160945293769274929642))).map Grid.toRows)
private def box26365_0_gram19_run0 : Option (Grid 12) := box26365_0_gram19_run0Rows.map Grid.ofRows
private theorem box26365_0_gram19_run0_eq : (box26365_0_gram18_left.bind (run row26365Orientation.signs 32 0xa297a16565a1a951a251a186a16565a1a821a297a186a16565a1a951a8219130a165907265a1a2517096a1869072a821709690727042a25160945293769274929642)) = box26365_0_gram19_run0 := by decide +kernel

private def box26365_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram19_run0.bind (run row26365Orientation.signs 1 0xa297))).map Grid.toRows)
private def box26365_0_gram19_run32 : Option (Grid 12) := box26365_0_gram19_run32Rows.map Grid.ofRows
private theorem box26365_0_gram19_run32_eq : (box26365_0_gram19_run0.bind (run row26365Orientation.signs 1 0xa297)) = box26365_0_gram19_run32 := by decide +kernel

private theorem box26365_0_gram19_run : box26365_0_gram18_left.bind (run row26365Orientation.signs 33 0xa297a16565a1a951a251a186a16565a1a821a297a186a16565a1a951a8219130a165907265a1a2517096a1869072a821709690727042a25160945293769274929642) = box26365_0_gram19_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0xa297a16565a1a951a251a186a16565a1a821a297a186a16565a1a951a8219130a165907265a1a2517096a1869072a821709690727042a25160945293769274929642 box26365_0_gram19_run0_eq (box26365_0_gram19_run32_eq)

private def box26365_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram19_run32 0 0 2 4 (-131381218706886) false).map Grid.toRows)
private def box26365_0_gram19_left : Option (Grid 12) := box26365_0_gram19_leftRows.map Grid.ofRows
private theorem box26365_0_gram19_left_eq : splitChild? row26365Orientation.signs box26365_0_gram19_run32 0 0 2 4 (-131381218706886) false = box26365_0_gram19_left := by decide +kernel

private def box26365_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram19_run32 0 0 2 4 (-131381218706886) true).map Grid.toRows)
private def box26365_0_gram19_right : Option (Grid 12) := box26365_0_gram19_rightRows.map Grid.ofRows
private theorem box26365_0_gram19_right_eq : splitChild? row26365Orientation.signs box26365_0_gram19_run32 0 0 2 4 (-131381218706886) true = box26365_0_gram19_right := by decide +kernel

private def box26365_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram19_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b281b321b1a9b29782a6a186b1a591a5a165b382b932b53265a1a951a251a82191409130b297a186a165529390727042b93265a1a251a82132402140))).map Grid.toRows)
private def box26365_0_gram20_run0 : Option (Grid 12) := box26365_0_gram20_run0Rows.map Grid.ofRows
private theorem box26365_0_gram20_run0_eq : (box26365_0_gram19_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b281b321b1a9b29782a6a186b1a591a5a165b382b932b53265a1a951a251a82191409130b297a186a165529390727042b93265a1a251a82132402140)) = box26365_0_gram20_run0 := by decide +kernel

private def box26365_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram20_run0.bind (run row26365Orientation.signs 2 0xb392b382))).map Grid.toRows)
private def box26365_0_gram20_run32 : Option (Grid 12) := box26365_0_gram20_run32Rows.map Grid.ofRows
private theorem box26365_0_gram20_run32_eq : (box26365_0_gram20_run0.bind (run row26365Orientation.signs 2 0xb392b382)) = box26365_0_gram20_run32 := by decide +kernel

private theorem box26365_0_gram20_run : box26365_0_gram19_left.bind (run row26365Orientation.signs 34 0xb392b382b972b932b281b321b1a9b29782a6a186b1a591a5a165b382b932b53265a1a951a251a82191409130b297a186a165529390727042b93265a1a251a82132402140) = box26365_0_gram20_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0xb392b382b972b932b281b321b1a9b29782a6a186b1a591a5a165b382b932b53265a1a951a251a82191409130b297a186a165529390727042b93265a1a251a82132402140 box26365_0_gram20_run0_eq (box26365_0_gram20_run32_eq)

def box26365_0_gram20 : Tree 12 := .close 34 0xb392b382b972b932b281b321b1a9b29782a6a186b1a591a5a165b382b932b53265a1a951a251a82191409130b297a186a165529390727042b93265a1a251a82132402140
private theorem box26365_0_gram20_checked : box26365_0_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram20_run (by decide +kernel)

private def box26365_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram19_right.bind (run row26365Orientation.signs 32 0x931091a5a9629642904290419240a29791a5a2949072a95191407096a186a165609265a19041a821a29791a5a294a951a186a821a297a165a294219465a1a95191409130a1869072a821709660929642))).map Grid.toRows)
private def box26365_0_gram21_run0 : Option (Grid 12) := box26365_0_gram21_run0Rows.map Grid.ofRows
private theorem box26365_0_gram21_run0_eq : (box26365_0_gram19_right.bind (run row26365Orientation.signs 32 0x931091a5a9629642904290419240a29791a5a2949072a95191407096a186a165609265a19041a821a29791a5a294a951a186a821a297a165a294219465a1a95191409130a1869072a821709660929642)) = box26365_0_gram21_run0 := by decide +kernel

private def box26365_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram21_run0.bind (run row26365Orientation.signs 8 0x931091a5a9629642904290419240a297))).map Grid.toRows)
private def box26365_0_gram21_run32 : Option (Grid 12) := box26365_0_gram21_run32Rows.map Grid.ofRows
private theorem box26365_0_gram21_run32_eq : (box26365_0_gram21_run0.bind (run row26365Orientation.signs 8 0x931091a5a9629642904290419240a297)) = box26365_0_gram21_run32 := by decide +kernel

private theorem box26365_0_gram21_run : box26365_0_gram19_right.bind (run row26365Orientation.signs 40 0x931091a5a9629642904290419240a29791a5a2949072a95191407096a186a165609265a19041a821a29791a5a294a951a186a821a297a165a294219465a1a95191409130a1869072a821709660929642) = box26365_0_gram21_run32 :=
  run_from_eq row26365Orientation.signs 32 8 0x931091a5a9629642904290419240a29791a5a2949072a95191407096a186a165609265a19041a821a29791a5a294a951a186a821a297a165a294219465a1a95191409130a1869072a821709660929642 box26365_0_gram21_run0_eq (box26365_0_gram21_run32_eq)

def box26365_0_gram21 : Tree 12 := .close 40 0x931091a5a9629642904290419240a29791a5a2949072a95191407096a186a165609265a19041a821a29791a5a294a951a186a821a297a165a294219465a1a95191409130a1869072a821709660929642
private theorem box26365_0_gram21_checked : box26365_0_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram21_run (by decide +kernel)

def box26365_0_gram19 : Tree 12 := .split 33 0xa297a16565a1a951a251a186a16565a1a821a297a186a16565a1a951a8219130a165907265a1a2517096a1869072a821709690727042a25160945293769274929642 2 4 (-131381218706886) box26365_0_gram20 box26365_0_gram21
private theorem box26365_0_gram19_checked : box26365_0_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram19_run box26365_0_gram19_left_eq box26365_0_gram19_right_eq box26365_0_gram20_checked box26365_0_gram21_checked

private def box26365_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram18_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b183b382b932b53265a1b297a1655293b392b382b93265a132909340b297a186b3929072b9329041a821329093409140b287709290728761a2517196709671945293769274926092964290429132))).map Grid.toRows)
private def box26365_0_gram22_run0 : Option (Grid 12) := box26365_0_gram22_run0Rows.map Grid.ofRows
private theorem box26365_0_gram22_run0_eq : (box26365_0_gram18_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b183b382b932b53265a1b297a1655293b392b382b93265a132909340b297a186b3929072b9329041a821329093409140b287709290728761a2517196709671945293769274926092964290429132)) = box26365_0_gram22_run0 := by decide +kernel

private def box26365_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram22_run0.bind (run row26365Orientation.signs 11 0x21b8b297b1a5a165b183b382b932b53265a1b297a165))).map Grid.toRows)
private def box26365_0_gram22_run32 : Option (Grid 12) := box26365_0_gram22_run32Rows.map Grid.ofRows
private theorem box26365_0_gram22_run32_eq : (box26365_0_gram22_run0.bind (run row26365Orientation.signs 11 0x21b8b297b1a5a165b183b382b932b53265a1b297a165)) = box26365_0_gram22_run32 := by decide +kernel

private theorem box26365_0_gram22_run : box26365_0_gram18_right.bind (run row26365Orientation.signs 43 0x21b8b297b1a5a165b183b382b932b53265a1b297a1655293b392b382b93265a132909340b297a186b3929072b9329041a821329093409140b287709290728761a2517196709671945293769274926092964290429132) = box26365_0_gram22_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0x21b8b297b1a5a165b183b382b932b53265a1b297a1655293b392b382b93265a132909340b297a186b3929072b9329041a821329093409140b287709290728761a2517196709671945293769274926092964290429132 box26365_0_gram22_run0_eq (box26365_0_gram22_run32_eq)

def box26365_0_gram22 : Tree 12 := .close 43 0x21b8b297b1a5a165b183b382b932b53265a1b297a1655293b392b382b93265a132909340b297a186b3929072b9329041a821329093409140b287709290728761a2517196709671945293769274926092964290429132
private theorem box26365_0_gram22_checked : box26365_0_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram22_run (by decide +kernel)

def box26365_0_gram18 : Tree 12 := .split 0 0x0 2 9 (-132702028681120) box26365_0_gram19 box26365_0_gram22
private theorem box26365_0_gram18_checked : box26365_0_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram18_run box26365_0_gram18_left_eq box26365_0_gram18_right_eq box26365_0_gram19_checked box26365_0_gram22_checked

def box26365_0_gram16 : Tree 12 := .split 10 0xa16565a1a186a821a16565a1a261a186a821a165 2 4 (-151441735581305) box26365_0_gram17 box26365_0_gram18
private theorem box26365_0_gram16_checked : box26365_0_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram16_run box26365_0_gram16_left_eq box26365_0_gram16_right_eq box26365_0_gram17_checked box26365_0_gram18_checked

def box26365_0_gram2 : Tree 12 := .split 3 0x712032402140 2 9 (-156520458802562) box26365_0_gram3 box26365_0_gram16
private theorem box26365_0_gram2_checked : box26365_0_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram2_run box26365_0_gram2_left_eq box26365_0_gram2_right_eq box26365_0_gram3_checked box26365_0_gram16_checked

private def box26365_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram1_right.bind (run row26365Orientation.signs 3 0x328080438462))).map Grid.toRows)
private def box26365_0_gram23_run0 : Option (Grid 12) := box26365_0_gram23_run0Rows.map Grid.ofRows
private theorem box26365_0_gram23_run0_eq : (box26365_0_gram1_right.bind (run row26365Orientation.signs 3 0x328080438462)) = box26365_0_gram23_run0 := by decide +kernel

private theorem box26365_0_gram23_run : box26365_0_gram1_right.bind (run row26365Orientation.signs 3 0x328080438462) = box26365_0_gram23_run0 :=
  box26365_0_gram23_run0_eq

private def box26365_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram23_run0 0 0 2 9 (-156520458802562) false).map Grid.toRows)
private def box26365_0_gram23_left : Option (Grid 12) := box26365_0_gram23_leftRows.map Grid.ofRows
private theorem box26365_0_gram23_left_eq : splitChild? row26365Orientation.signs box26365_0_gram23_run0 0 0 2 9 (-156520458802562) false = box26365_0_gram23_left := by decide +kernel

private def box26365_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram23_run0 0 0 2 9 (-156520458802562) true).map Grid.toRows)
private def box26365_0_gram23_right : Option (Grid 12) := box26365_0_gram23_rightRows.map Grid.ofRows
private theorem box26365_0_gram23_right_eq : splitChild? row26365Orientation.signs box26365_0_gram23_run0 0 0 2 9 (-156520458802562) true = box26365_0_gram23_right := by decide +kernel

private theorem box26365_0_gram24_run : box26365_0_gram23_left.bind (run row26365Orientation.signs 0 0x0) = box26365_0_gram23_left :=
  run_from_zero row26365Orientation.signs 0 box26365_0_gram23_left

private def box26365_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram23_left 0 0 2 4 (-64902393225976) false).map Grid.toRows)
private def box26365_0_gram24_left : Option (Grid 12) := box26365_0_gram24_leftRows.map Grid.ofRows
private theorem box26365_0_gram24_left_eq : splitChild? row26365Orientation.signs box26365_0_gram23_left 0 0 2 4 (-64902393225976) false = box26365_0_gram24_left := by decide +kernel

private def box26365_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram23_left 0 0 2 4 (-64902393225976) true).map Grid.toRows)
private def box26365_0_gram24_right : Option (Grid 12) := box26365_0_gram24_rightRows.map Grid.ofRows
private theorem box26365_0_gram24_right_eq : splitChild? row26365Orientation.signs box26365_0_gram23_left 0 0 2 4 (-64902393225976) true = box26365_0_gram24_right := by decide +kernel

private theorem box26365_0_gram25_run : box26365_0_gram24_left.bind (run row26365Orientation.signs 0 0x0) = box26365_0_gram24_left :=
  run_from_zero row26365Orientation.signs 0 box26365_0_gram24_left

private def box26365_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram24_left 0 0 2 9 (-180338888924004) false).map Grid.toRows)
private def box26365_0_gram25_left : Option (Grid 12) := box26365_0_gram25_leftRows.map Grid.ofRows
private theorem box26365_0_gram25_left_eq : splitChild? row26365Orientation.signs box26365_0_gram24_left 0 0 2 9 (-180338888924004) false = box26365_0_gram25_left := by decide +kernel

private def box26365_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram24_left 0 0 2 9 (-180338888924004) true).map Grid.toRows)
private def box26365_0_gram25_right : Option (Grid 12) := box26365_0_gram25_rightRows.map Grid.ofRows
private theorem box26365_0_gram25_right_eq : splitChild? row26365Orientation.signs box26365_0_gram24_left 0 0 2 9 (-180338888924004) true = box26365_0_gram25_right := by decide +kernel

private def box26365_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram25_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_0_gram26_run0 : Option (Grid 12) := box26365_0_gram26_run0Rows.map Grid.ofRows
private theorem box26365_0_gram26_run0_eq : (box26365_0_gram25_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_0_gram26_run0 := by decide +kernel

private theorem box26365_0_gram26_run : box26365_0_gram25_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_0_gram26_run0 :=
  box26365_0_gram26_run0_eq

private def box26365_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram26_run0 0 0 2 4 (-88111547529221) false).map Grid.toRows)
private def box26365_0_gram26_left : Option (Grid 12) := box26365_0_gram26_leftRows.map Grid.ofRows
private theorem box26365_0_gram26_left_eq : splitChild? row26365Orientation.signs box26365_0_gram26_run0 0 0 2 4 (-88111547529221) false = box26365_0_gram26_left := by decide +kernel

private def box26365_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram26_run0 0 0 2 4 (-88111547529221) true).map Grid.toRows)
private def box26365_0_gram26_right : Option (Grid 12) := box26365_0_gram26_rightRows.map Grid.ofRows
private theorem box26365_0_gram26_right_eq : splitChild? row26365Orientation.signs box26365_0_gram26_run0 0 0 2 4 (-88111547529221) true = box26365_0_gram26_right := by decide +kernel

private def box26365_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram26_left.bind (run row26365Orientation.signs 32 0xb1a5b182b54252a1a2615421b480814021408420b287b1a6a1865293b48387b2b682b382b082804254613261a821218087406340824084206120a165806460428460607476427042))).map Grid.toRows)
private def box26365_0_gram27_run0 : Option (Grid 12) := box26365_0_gram27_run0Rows.map Grid.ofRows
private theorem box26365_0_gram27_run0_eq : (box26365_0_gram26_left.bind (run row26365Orientation.signs 32 0xb1a5b182b54252a1a2615421b480814021408420b287b1a6a1865293b48387b2b682b382b082804254613261a821218087406340824084206120a165806460428460607476427042)) = box26365_0_gram27_run0 := by decide +kernel

private def box26365_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram27_run0.bind (run row26365Orientation.signs 4 0xb1a5b182b54252a1))).map Grid.toRows)
private def box26365_0_gram27_run32 : Option (Grid 12) := box26365_0_gram27_run32Rows.map Grid.ofRows
private theorem box26365_0_gram27_run32_eq : (box26365_0_gram27_run0.bind (run row26365Orientation.signs 4 0xb1a5b182b54252a1)) = box26365_0_gram27_run32 := by decide +kernel

private theorem box26365_0_gram27_run : box26365_0_gram26_left.bind (run row26365Orientation.signs 36 0xb1a5b182b54252a1a2615421b480814021408420b287b1a6a1865293b48387b2b682b382b082804254613261a821218087406340824084206120a165806460428460607476427042) = box26365_0_gram27_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0xb1a5b182b54252a1a2615421b480814021408420b287b1a6a1865293b48387b2b682b382b082804254613261a821218087406340824084206120a165806460428460607476427042 box26365_0_gram27_run0_eq (box26365_0_gram27_run32_eq)

def box26365_0_gram27 : Tree 12 := .close 36 0xb1a5b182b54252a1a2615421b480814021408420b287b1a6a1865293b48387b2b682b382b082804254613261a821218087406340824084206120a165806460428460607476427042
private theorem box26365_0_gram27_checked : box26365_0_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram27_run (by decide +kernel)

private def box26365_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram26_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_0_gram28_run0 : Option (Grid 12) := box26365_0_gram28_run0Rows.map Grid.ofRows
private theorem box26365_0_gram28_run0_eq : (box26365_0_gram26_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_0_gram28_run0 := by decide +kernel

private theorem box26365_0_gram28_run : box26365_0_gram26_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_0_gram28_run0 :=
  box26365_0_gram28_run0_eq

def box26365_0_gram28 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_0_gram28_checked : box26365_0_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram28_run (by decide +kernel)

def box26365_0_gram26 : Tree 12 := .split 1 0x7492 2 4 (-88111547529221) box26365_0_gram27 box26365_0_gram28
private theorem box26365_0_gram26_checked : box26365_0_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram25_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram26_run box26365_0_gram26_left_eq box26365_0_gram26_right_eq box26365_0_gram27_checked box26365_0_gram28_checked

private def box26365_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram25_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_0_gram29_run0 : Option (Grid 12) := box26365_0_gram29_run0Rows.map Grid.ofRows
private theorem box26365_0_gram29_run0_eq : (box26365_0_gram25_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_0_gram29_run0 := by decide +kernel

private theorem box26365_0_gram29_run : box26365_0_gram25_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_0_gram29_run0 :=
  box26365_0_gram29_run0_eq

private def box26365_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram29_run0 0 0 2 4 (-88111547529221) false).map Grid.toRows)
private def box26365_0_gram29_left : Option (Grid 12) := box26365_0_gram29_leftRows.map Grid.ofRows
private theorem box26365_0_gram29_left_eq : splitChild? row26365Orientation.signs box26365_0_gram29_run0 0 0 2 4 (-88111547529221) false = box26365_0_gram29_left := by decide +kernel

private def box26365_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram29_run0 0 0 2 4 (-88111547529221) true).map Grid.toRows)
private def box26365_0_gram29_right : Option (Grid 12) := box26365_0_gram29_rightRows.map Grid.ofRows
private theorem box26365_0_gram29_right_eq : splitChild? row26365Orientation.signs box26365_0_gram29_run0 0 0 2 4 (-88111547529221) true = box26365_0_gram29_right := by decide +kernel

private def box26365_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram29_left.bind (run row26365Orientation.signs 21 0x91a5a194a951a9409140a186a1656194a06465939062a842604263409140913090726072964276427042))).map Grid.toRows)
private def box26365_0_gram30_run0 : Option (Grid 12) := box26365_0_gram30_run0Rows.map Grid.ofRows
private theorem box26365_0_gram30_run0_eq : (box26365_0_gram29_left.bind (run row26365Orientation.signs 21 0x91a5a194a951a9409140a186a1656194a06465939062a842604263409140913090726072964276427042)) = box26365_0_gram30_run0 := by decide +kernel

private theorem box26365_0_gram30_run : box26365_0_gram29_left.bind (run row26365Orientation.signs 21 0x91a5a194a951a9409140a186a1656194a06465939062a842604263409140913090726072964276427042) = box26365_0_gram30_run0 :=
  box26365_0_gram30_run0_eq

def box26365_0_gram30 : Tree 12 := .close 21 0x91a5a194a951a9409140a186a1656194a06465939062a842604263409140913090726072964276427042
private theorem box26365_0_gram30_checked : box26365_0_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram30_run (by decide +kernel)

private def box26365_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram29_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_0_gram31_run0 : Option (Grid 12) := box26365_0_gram31_run0Rows.map Grid.ofRows
private theorem box26365_0_gram31_run0_eq : (box26365_0_gram29_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_0_gram31_run0 := by decide +kernel

private theorem box26365_0_gram31_run : box26365_0_gram29_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_0_gram31_run0 :=
  box26365_0_gram31_run0_eq

def box26365_0_gram31 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_0_gram31_checked : box26365_0_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram31_run (by decide +kernel)

def box26365_0_gram29 : Tree 12 := .split 1 0x7492 2 4 (-88111547529221) box26365_0_gram30 box26365_0_gram31
private theorem box26365_0_gram29_checked : box26365_0_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram29_run box26365_0_gram29_left_eq box26365_0_gram29_right_eq box26365_0_gram30_checked box26365_0_gram31_checked

def box26365_0_gram25 : Tree 12 := .split 0 0x0 2 9 (-180338888924004) box26365_0_gram26 box26365_0_gram29
private theorem box26365_0_gram25_checked : box26365_0_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram25_run box26365_0_gram25_left_eq box26365_0_gram25_right_eq box26365_0_gram26_checked box26365_0_gram29_checked

private def box26365_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram24_right.bind (run row26365Orientation.signs 3 0x846284323240))).map Grid.toRows)
private def box26365_0_gram32_run0 : Option (Grid 12) := box26365_0_gram32_run0Rows.map Grid.ofRows
private theorem box26365_0_gram32_run0_eq : (box26365_0_gram24_right.bind (run row26365Orientation.signs 3 0x846284323240)) = box26365_0_gram32_run0 := by decide +kernel

private theorem box26365_0_gram32_run : box26365_0_gram24_right.bind (run row26365Orientation.signs 3 0x846284323240) = box26365_0_gram32_run0 :=
  box26365_0_gram32_run0_eq

def box26365_0_gram32 : Tree 12 := .close 3 0x846284323240
private theorem box26365_0_gram32_checked : box26365_0_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram32_run (by decide +kernel)

def box26365_0_gram24 : Tree 12 := .split 0 0x0 2 4 (-64902393225976) box26365_0_gram25 box26365_0_gram32
private theorem box26365_0_gram24_checked : box26365_0_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram24_run box26365_0_gram24_left_eq box26365_0_gram24_right_eq box26365_0_gram25_checked box26365_0_gram32_checked

private theorem box26365_0_gram33_run : box26365_0_gram23_right.bind (run row26365Orientation.signs 0 0x0) = box26365_0_gram23_right :=
  run_from_zero row26365Orientation.signs 0 box26365_0_gram23_right

private def box26365_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram23_right 0 0 2 4 (-64902393225976) false).map Grid.toRows)
private def box26365_0_gram33_left : Option (Grid 12) := box26365_0_gram33_leftRows.map Grid.ofRows
private theorem box26365_0_gram33_left_eq : splitChild? row26365Orientation.signs box26365_0_gram23_right 0 0 2 4 (-64902393225976) false = box26365_0_gram33_left := by decide +kernel

private def box26365_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram23_right 0 0 2 4 (-64902393225976) true).map Grid.toRows)
private def box26365_0_gram33_right : Option (Grid 12) := box26365_0_gram33_rightRows.map Grid.ofRows
private theorem box26365_0_gram33_right_eq : splitChild? row26365Orientation.signs box26365_0_gram23_right 0 0 2 4 (-64902393225976) true = box26365_0_gram33_right := by decide +kernel

private theorem box26365_0_gram34_run : box26365_0_gram33_left.bind (run row26365Orientation.signs 0 0x0) = box26365_0_gram33_left :=
  run_from_zero row26365Orientation.signs 0 box26365_0_gram33_left

private def box26365_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram33_left 0 0 2 9 (-132702028681120) false).map Grid.toRows)
private def box26365_0_gram34_left : Option (Grid 12) := box26365_0_gram34_leftRows.map Grid.ofRows
private theorem box26365_0_gram34_left_eq : splitChild? row26365Orientation.signs box26365_0_gram33_left 0 0 2 9 (-132702028681120) false = box26365_0_gram34_left := by decide +kernel

private def box26365_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram33_left 0 0 2 9 (-132702028681120) true).map Grid.toRows)
private def box26365_0_gram34_right : Option (Grid 12) := box26365_0_gram34_rightRows.map Grid.ofRows
private theorem box26365_0_gram34_right_eq : splitChild? row26365Orientation.signs box26365_0_gram33_left 0 0 2 9 (-132702028681120) true = box26365_0_gram34_right := by decide +kernel

private def box26365_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram34_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_0_gram35_run0 : Option (Grid 12) := box26365_0_gram35_run0Rows.map Grid.ofRows
private theorem box26365_0_gram35_run0_eq : (box26365_0_gram34_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_0_gram35_run0 := by decide +kernel

private theorem box26365_0_gram35_run : box26365_0_gram34_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_0_gram35_run0 :=
  box26365_0_gram35_run0_eq

private def box26365_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram35_run0 0 0 2 4 (-88111547529221) false).map Grid.toRows)
private def box26365_0_gram35_left : Option (Grid 12) := box26365_0_gram35_leftRows.map Grid.ofRows
private theorem box26365_0_gram35_left_eq : splitChild? row26365Orientation.signs box26365_0_gram35_run0 0 0 2 4 (-88111547529221) false = box26365_0_gram35_left := by decide +kernel

private def box26365_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram35_run0 0 0 2 4 (-88111547529221) true).map Grid.toRows)
private def box26365_0_gram35_right : Option (Grid 12) := box26365_0_gram35_rightRows.map Grid.ofRows
private theorem box26365_0_gram35_right_eq : splitChild? row26365Orientation.signs box26365_0_gram35_run0 0 0 2 4 (-88111547529221) true = box26365_0_gram35_right := by decide +kernel

private def box26365_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram35_left.bind (run row26365Orientation.signs 9 0x209770647692749270926092907296427042))).map Grid.toRows)
private def box26365_0_gram36_run0 : Option (Grid 12) := box26365_0_gram36_run0Rows.map Grid.ofRows
private theorem box26365_0_gram36_run0_eq : (box26365_0_gram35_left.bind (run row26365Orientation.signs 9 0x209770647692749270926092907296427042)) = box26365_0_gram36_run0 := by decide +kernel

private theorem box26365_0_gram36_run : box26365_0_gram35_left.bind (run row26365Orientation.signs 9 0x209770647692749270926092907296427042) = box26365_0_gram36_run0 :=
  box26365_0_gram36_run0_eq

def box26365_0_gram36 : Tree 12 := .close 9 0x209770647692749270926092907296427042
private theorem box26365_0_gram36_checked : box26365_0_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram36_run (by decide +kernel)

private def box26365_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram35_right.bind (run row26365Orientation.signs 3 0x907290427042))).map Grid.toRows)
private def box26365_0_gram37_run0 : Option (Grid 12) := box26365_0_gram37_run0Rows.map Grid.ofRows
private theorem box26365_0_gram37_run0_eq : (box26365_0_gram35_right.bind (run row26365Orientation.signs 3 0x907290427042)) = box26365_0_gram37_run0 := by decide +kernel

private theorem box26365_0_gram37_run : box26365_0_gram35_right.bind (run row26365Orientation.signs 3 0x907290427042) = box26365_0_gram37_run0 :=
  box26365_0_gram37_run0_eq

def box26365_0_gram37 : Tree 12 := .close 3 0x907290427042
private theorem box26365_0_gram37_checked : box26365_0_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram37_run (by decide +kernel)

def box26365_0_gram35 : Tree 12 := .split 1 0x7492 2 4 (-88111547529221) box26365_0_gram36 box26365_0_gram37
private theorem box26365_0_gram35_checked : box26365_0_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram35_run box26365_0_gram35_left_eq box26365_0_gram35_right_eq box26365_0_gram36_checked box26365_0_gram37_checked

private def box26365_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram34_right.bind (run row26365Orientation.signs 10 0x7062704276407420706476927492609296429042))).map Grid.toRows)
private def box26365_0_gram38_run0 : Option (Grid 12) := box26365_0_gram38_run0Rows.map Grid.ofRows
private theorem box26365_0_gram38_run0_eq : (box26365_0_gram34_right.bind (run row26365Orientation.signs 10 0x7062704276407420706476927492609296429042)) = box26365_0_gram38_run0 := by decide +kernel

private theorem box26365_0_gram38_run : box26365_0_gram34_right.bind (run row26365Orientation.signs 10 0x7062704276407420706476927492609296429042) = box26365_0_gram38_run0 :=
  box26365_0_gram38_run0_eq

def box26365_0_gram38 : Tree 12 := .close 10 0x7062704276407420706476927492609296429042
private theorem box26365_0_gram38_checked : box26365_0_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram38_run (by decide +kernel)

def box26365_0_gram34 : Tree 12 := .split 0 0x0 2 9 (-132702028681120) box26365_0_gram35 box26365_0_gram38
private theorem box26365_0_gram34_checked : box26365_0_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram34_run box26365_0_gram34_left_eq box26365_0_gram34_right_eq box26365_0_gram35_checked box26365_0_gram38_checked

private def box26365_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram33_right.bind (run row26365Orientation.signs 3 0x846284323240))).map Grid.toRows)
private def box26365_0_gram39_run0 : Option (Grid 12) := box26365_0_gram39_run0Rows.map Grid.ofRows
private theorem box26365_0_gram39_run0_eq : (box26365_0_gram33_right.bind (run row26365Orientation.signs 3 0x846284323240)) = box26365_0_gram39_run0 := by decide +kernel

private theorem box26365_0_gram39_run : box26365_0_gram33_right.bind (run row26365Orientation.signs 3 0x846284323240) = box26365_0_gram39_run0 :=
  box26365_0_gram39_run0_eq

def box26365_0_gram39 : Tree 12 := .close 3 0x846284323240
private theorem box26365_0_gram39_checked : box26365_0_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram39_run (by decide +kernel)

def box26365_0_gram33 : Tree 12 := .split 0 0x0 2 4 (-64902393225976) box26365_0_gram34 box26365_0_gram39
private theorem box26365_0_gram33_checked : box26365_0_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram23_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram33_run box26365_0_gram33_left_eq box26365_0_gram33_right_eq box26365_0_gram34_checked box26365_0_gram39_checked

def box26365_0_gram23 : Tree 12 := .split 3 0x328080438462 2 9 (-156520458802562) box26365_0_gram24 box26365_0_gram33
private theorem box26365_0_gram23_checked : box26365_0_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram23_run box26365_0_gram23_left_eq box26365_0_gram23_right_eq box26365_0_gram24_checked box26365_0_gram33_checked

def box26365_0_gram1 : Tree 12 := .split 0 0x0 2 4 (-111320701832466) box26365_0_gram2 box26365_0_gram23
private theorem box26365_0_gram1_checked : box26365_0_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram1_run box26365_0_gram1_left_eq box26365_0_gram1_right_eq box26365_0_gram2_checked box26365_0_gram23_checked

private theorem box26365_0_gram40_run : box26365_0_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_0_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_0_gram0_right

private def box26365_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram0_right 0 0 2 4 (-111320701832466) false).map Grid.toRows)
private def box26365_0_gram40_left : Option (Grid 12) := box26365_0_gram40_leftRows.map Grid.ofRows
private theorem box26365_0_gram40_left_eq : splitChild? row26365Orientation.signs box26365_0_gram0_right 0 0 2 4 (-111320701832466) false = box26365_0_gram40_left := by decide +kernel

private def box26365_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram0_right 0 0 2 4 (-111320701832466) true).map Grid.toRows)
private def box26365_0_gram40_right : Option (Grid 12) := box26365_0_gram40_rightRows.map Grid.ofRows
private theorem box26365_0_gram40_right_eq : splitChild? row26365Orientation.signs box26365_0_gram0_right 0 0 2 4 (-111320701832466) true = box26365_0_gram40_right := by decide +kernel

private def box26365_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram40_left.bind (run row26365Orientation.signs 32 0xa186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a821a186a16565a1a261a821a186a16565a1a821a16565a1a261a186a8219240a165904190429132423132402140))).map Grid.toRows)
private def box26365_0_gram41_run0 : Option (Grid 12) := box26365_0_gram41_run0Rows.map Grid.ofRows
private theorem box26365_0_gram41_run0_eq : (box26365_0_gram40_left.bind (run row26365Orientation.signs 32 0xa186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a821a186a16565a1a261a821a186a16565a1a821a16565a1a261a186a8219240a165904190429132423132402140)) = box26365_0_gram41_run0 := by decide +kernel

private def box26365_0_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram41_run0.bind (run row26365Orientation.signs 9 0xa186a16565a1a261a821a186a16565a1a261))).map Grid.toRows)
private def box26365_0_gram41_run32 : Option (Grid 12) := box26365_0_gram41_run32Rows.map Grid.ofRows
private theorem box26365_0_gram41_run32_eq : (box26365_0_gram41_run0.bind (run row26365Orientation.signs 9 0xa186a16565a1a261a821a186a16565a1a261)) = box26365_0_gram41_run32 := by decide +kernel

private theorem box26365_0_gram41_run : box26365_0_gram40_left.bind (run row26365Orientation.signs 41 0xa186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a821a186a16565a1a261a821a186a16565a1a821a16565a1a261a186a8219240a165904190429132423132402140) = box26365_0_gram41_run32 :=
  run_from_eq row26365Orientation.signs 32 9 0xa186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a821a186a16565a1a261a821a186a16565a1a821a16565a1a261a186a8219240a165904190429132423132402140 box26365_0_gram41_run0_eq (box26365_0_gram41_run32_eq)

private def box26365_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram41_run32 0 0 2 9 (-66231794018853) false).map Grid.toRows)
private def box26365_0_gram41_left : Option (Grid 12) := box26365_0_gram41_leftRows.map Grid.ofRows
private theorem box26365_0_gram41_left_eq : splitChild? row26365Orientation.signs box26365_0_gram41_run32 0 0 2 9 (-66231794018853) false = box26365_0_gram41_left := by decide +kernel

private def box26365_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram41_run32 0 0 2 9 (-66231794018853) true).map Grid.toRows)
private def box26365_0_gram41_right : Option (Grid 12) := box26365_0_gram41_rightRows.map Grid.ofRows
private theorem box26365_0_gram41_right_eq : splitChild? row26365Orientation.signs box26365_0_gram41_run32 0 0 2 9 (-66231794018853) true = box26365_0_gram41_right := by decide +kernel

private def box26365_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram41_left.bind (run row26365Orientation.signs 30 0x21a55293a25153213210a18621a55293a251a8213210a18621a55293a251a8213210a18621a5a16565a1a251a821a186a165529365a1a261a8213290))).map Grid.toRows)
private def box26365_0_gram42_run0 : Option (Grid 12) := box26365_0_gram42_run0Rows.map Grid.ofRows
private theorem box26365_0_gram42_run0_eq : (box26365_0_gram41_left.bind (run row26365Orientation.signs 30 0x21a55293a25153213210a18621a55293a251a8213210a18621a55293a251a8213210a18621a5a16565a1a251a821a186a165529365a1a261a8213290)) = box26365_0_gram42_run0 := by decide +kernel

private theorem box26365_0_gram42_run : box26365_0_gram41_left.bind (run row26365Orientation.signs 30 0x21a55293a25153213210a18621a55293a251a8213210a18621a55293a251a8213210a18621a5a16565a1a251a821a186a165529365a1a261a8213290) = box26365_0_gram42_run0 :=
  box26365_0_gram42_run0_eq

def box26365_0_gram42 : Tree 12 := .close 30 0x21a55293a25153213210a18621a55293a251a8213210a18621a55293a251a8213210a18621a5a16565a1a251a821a186a165529365a1a261a8213290
private theorem box26365_0_gram42_checked : box26365_0_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram41_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram42_run (by decide +kernel)

private def box26365_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram41_right.bind (run row26365Orientation.signs 14 0xa195a962a951a251964021a552936092964290429132526142903290))).map Grid.toRows)
private def box26365_0_gram43_run0 : Option (Grid 12) := box26365_0_gram43_run0Rows.map Grid.ofRows
private theorem box26365_0_gram43_run0_eq : (box26365_0_gram41_right.bind (run row26365Orientation.signs 14 0xa195a962a951a251964021a552936092964290429132526142903290)) = box26365_0_gram43_run0 := by decide +kernel

private theorem box26365_0_gram43_run : box26365_0_gram41_right.bind (run row26365Orientation.signs 14 0xa195a962a951a251964021a552936092964290429132526142903290) = box26365_0_gram43_run0 :=
  box26365_0_gram43_run0_eq

def box26365_0_gram43 : Tree 12 := .close 14 0xa195a962a951a251964021a552936092964290429132526142903290
private theorem box26365_0_gram43_checked : box26365_0_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram41_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram43_run (by decide +kernel)

def box26365_0_gram41 : Tree 12 := .split 41 0xa186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a821a186a16565a1a261a821a186a16565a1a821a16565a1a261a186a8219240a165904190429132423132402140 2 9 (-66231794018853) box26365_0_gram42 box26365_0_gram43
private theorem box26365_0_gram41_checked : box26365_0_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram41_run box26365_0_gram41_left_eq box26365_0_gram41_right_eq box26365_0_gram42_checked box26365_0_gram43_checked

private def box26365_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram40_right.bind (run row26365Orientation.signs 6 0xa186a165a842328080438462))).map Grid.toRows)
private def box26365_0_gram44_run0 : Option (Grid 12) := box26365_0_gram44_run0Rows.map Grid.ofRows
private theorem box26365_0_gram44_run0_eq : (box26365_0_gram40_right.bind (run row26365Orientation.signs 6 0xa186a165a842328080438462)) = box26365_0_gram44_run0 := by decide +kernel

private theorem box26365_0_gram44_run : box26365_0_gram40_right.bind (run row26365Orientation.signs 6 0xa186a165a842328080438462) = box26365_0_gram44_run0 :=
  box26365_0_gram44_run0_eq

private def box26365_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram44_run0 0 0 2 9 (-61246738316794) false).map Grid.toRows)
private def box26365_0_gram44_left : Option (Grid 12) := box26365_0_gram44_leftRows.map Grid.ofRows
private theorem box26365_0_gram44_left_eq : splitChild? row26365Orientation.signs box26365_0_gram44_run0 0 0 2 9 (-61246738316794) false = box26365_0_gram44_left := by decide +kernel

private def box26365_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram44_run0 0 0 2 9 (-61246738316794) true).map Grid.toRows)
private def box26365_0_gram44_right : Option (Grid 12) := box26365_0_gram44_rightRows.map Grid.ofRows
private theorem box26365_0_gram44_right_eq : splitChild? row26365Orientation.signs box26365_0_gram44_run0 0 0 2 9 (-61246738316794) true = box26365_0_gram44_right := by decide +kernel

private theorem box26365_0_gram45_run : box26365_0_gram44_left.bind (run row26365Orientation.signs 0 0x0) = box26365_0_gram44_left :=
  run_from_zero row26365Orientation.signs 0 box26365_0_gram44_left

private def box26365_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram44_left 0 0 2 4 (-64902393225976) false).map Grid.toRows)
private def box26365_0_gram45_left : Option (Grid 12) := box26365_0_gram45_leftRows.map Grid.ofRows
private theorem box26365_0_gram45_left_eq : splitChild? row26365Orientation.signs box26365_0_gram44_left 0 0 2 4 (-64902393225976) false = box26365_0_gram45_left := by decide +kernel

private def box26365_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_0_gram44_left 0 0 2 4 (-64902393225976) true).map Grid.toRows)
private def box26365_0_gram45_right : Option (Grid 12) := box26365_0_gram45_rightRows.map Grid.ofRows
private theorem box26365_0_gram45_right_eq : splitChild? row26365Orientation.signs box26365_0_gram44_left 0 0 2 4 (-64902393225976) true = box26365_0_gram45_right := by decide +kernel

private def box26365_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram45_left.bind (run row26365Orientation.signs 32 0x953252a1a25193215321214021303210a18691a521a5a19552a3a2935293a9538143a842a93284329132324021303210a386a1862194a8429132213032648463634063106042609290629640846296429042))).map Grid.toRows)
private def box26365_0_gram46_run0 : Option (Grid 12) := box26365_0_gram46_run0Rows.map Grid.ofRows
private theorem box26365_0_gram46_run0_eq : (box26365_0_gram45_left.bind (run row26365Orientation.signs 32 0x953252a1a25193215321214021303210a18691a521a5a19552a3a2935293a9538143a842a93284329132324021303210a386a1862194a8429132213032648463634063106042609290629640846296429042)) = box26365_0_gram46_run0 := by decide +kernel

private def box26365_0_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram46_run0.bind (run row26365Orientation.signs 9 0x953252a1a25193215321214021303210a186))).map Grid.toRows)
private def box26365_0_gram46_run32 : Option (Grid 12) := box26365_0_gram46_run32Rows.map Grid.ofRows
private theorem box26365_0_gram46_run32_eq : (box26365_0_gram46_run0.bind (run row26365Orientation.signs 9 0x953252a1a25193215321214021303210a186)) = box26365_0_gram46_run32 := by decide +kernel

private theorem box26365_0_gram46_run : box26365_0_gram45_left.bind (run row26365Orientation.signs 41 0x953252a1a25193215321214021303210a18691a521a5a19552a3a2935293a9538143a842a93284329132324021303210a386a1862194a8429132213032648463634063106042609290629640846296429042) = box26365_0_gram46_run32 :=
  run_from_eq row26365Orientation.signs 32 9 0x953252a1a25193215321214021303210a18691a521a5a19552a3a2935293a9538143a842a93284329132324021303210a386a1862194a8429132213032648463634063106042609290629640846296429042 box26365_0_gram46_run0_eq (box26365_0_gram46_run32_eq)

def box26365_0_gram46 : Tree 12 := .close 41 0x953252a1a25193215321214021303210a18691a521a5a19552a3a2935293a9538143a842a93284329132324021303210a386a1862194a8429132213032648463634063106042609290629640846296429042
private theorem box26365_0_gram46_checked : box26365_0_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram45_left = true :=
  Tree.checkToFrom_close_eq box26365_0_gram46_run (by decide +kernel)

private def box26365_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram45_right.bind (run row26365Orientation.signs 3 0x846284323240))).map Grid.toRows)
private def box26365_0_gram47_run0 : Option (Grid 12) := box26365_0_gram47_run0Rows.map Grid.ofRows
private theorem box26365_0_gram47_run0_eq : (box26365_0_gram45_right.bind (run row26365Orientation.signs 3 0x846284323240)) = box26365_0_gram47_run0 := by decide +kernel

private theorem box26365_0_gram47_run : box26365_0_gram45_right.bind (run row26365Orientation.signs 3 0x846284323240) = box26365_0_gram47_run0 :=
  box26365_0_gram47_run0_eq

def box26365_0_gram47 : Tree 12 := .close 3 0x846284323240
private theorem box26365_0_gram47_checked : box26365_0_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram45_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram47_run (by decide +kernel)

def box26365_0_gram45 : Tree 12 := .split 0 0x0 2 4 (-64902393225976) box26365_0_gram46 box26365_0_gram47
private theorem box26365_0_gram45_checked : box26365_0_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram44_left = true :=
  Tree.checkToFrom_split_eq box26365_0_gram45_run box26365_0_gram45_left_eq box26365_0_gram45_right_eq box26365_0_gram46_checked box26365_0_gram47_checked

private def box26365_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_0_gram44_right.bind (run row26365Orientation.signs 28 0xa953a392a932a951a251324021404210a386a1862194a84284329132a2514231634021306310849352932143609296829832329098729062))).map Grid.toRows)
private def box26365_0_gram48_run0 : Option (Grid 12) := box26365_0_gram48_run0Rows.map Grid.ofRows
private theorem box26365_0_gram48_run0_eq : (box26365_0_gram44_right.bind (run row26365Orientation.signs 28 0xa953a392a932a951a251324021404210a386a1862194a84284329132a2514231634021306310849352932143609296829832329098729062)) = box26365_0_gram48_run0 := by decide +kernel

private theorem box26365_0_gram48_run : box26365_0_gram44_right.bind (run row26365Orientation.signs 28 0xa953a392a932a951a251324021404210a386a1862194a84284329132a2514231634021306310849352932143609296829832329098729062) = box26365_0_gram48_run0 :=
  box26365_0_gram48_run0_eq

def box26365_0_gram48 : Tree 12 := .close 28 0xa953a392a932a951a251324021404210a386a1862194a84284329132a2514231634021306310849352932143609296829832329098729062
private theorem box26365_0_gram48_checked : box26365_0_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box26365_0_gram48_run (by decide +kernel)

def box26365_0_gram44 : Tree 12 := .split 6 0xa186a165a842328080438462 2 9 (-61246738316794) box26365_0_gram45 box26365_0_gram48
private theorem box26365_0_gram44_checked : box26365_0_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram44_run box26365_0_gram44_left_eq box26365_0_gram44_right_eq box26365_0_gram45_checked box26365_0_gram48_checked

def box26365_0_gram40 : Tree 12 := .split 0 0x0 2 4 (-111320701832466) box26365_0_gram41 box26365_0_gram44
private theorem box26365_0_gram40_checked : box26365_0_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_0_gram40_run box26365_0_gram40_left_eq box26365_0_gram40_right_eq box26365_0_gram41_checked box26365_0_gram44_checked

def box26365_0_gram0 : Tree 12 := .split 6 0xb28790436081526180618531 2 9 (-108883598559678) box26365_0_gram1 box26365_0_gram40
private theorem box26365_0_gram0_checked : box26365_0_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_0_start = true :=
  Tree.checkToFrom_split_eq box26365_0_gram0_run box26365_0_gram0_left_eq box26365_0_gram0_right_eq box26365_0_gram1_checked box26365_0_gram40_checked

def box26365_0 : CoherenceTree 12 := .box box26365_0_gram0

theorem box26365_0_checked : box26365_0.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box26365_0_gram0)
    box26365_0_start_eq box26365_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
