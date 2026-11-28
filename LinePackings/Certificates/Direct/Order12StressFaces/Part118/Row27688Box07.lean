module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27688_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27688_7_start : Option (Grid 12) := box27688_7_startRows.map Grid.ofRows
private theorem box27688_7_start_eq : (some (angleStart row27688Pattern row27688Cuts (206373934487043, 206743370393976))) = box27688_7_start := by decide +kernel

private def box27688_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_start.bind (run row27688Orientation.signs 11 0x321073a896b7b276438597b4508476b2548121303210))).map Grid.toRows)
private def box27688_7_gram0_run0 : Option (Grid 12) := box27688_7_gram0_run0Rows.map Grid.ofRows
private theorem box27688_7_gram0_run0_eq : (box27688_7_start.bind (run row27688Orientation.signs 11 0x321073a896b7b276438597b4508476b2548121303210)) = box27688_7_gram0_run0 := by decide +kernel

private theorem box27688_7_gram0_run : box27688_7_start.bind (run row27688Orientation.signs 11 0x321073a896b7b276438597b4508476b2548121303210) = box27688_7_gram0_run0 :=
  box27688_7_gram0_run0_eq

private def box27688_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram0_run0 0 0 1 7 (-113944985933378) false).map Grid.toRows)
private def box27688_7_gram0_left : Option (Grid 12) := box27688_7_gram0_leftRows.map Grid.ofRows
private theorem box27688_7_gram0_left_eq : splitChild? row27688Orientation.signs box27688_7_gram0_run0 0 0 1 7 (-113944985933378) false = box27688_7_gram0_left := by decide +kernel

private def box27688_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram0_run0 0 0 1 7 (-113944985933378) true).map Grid.toRows)
private def box27688_7_gram0_right : Option (Grid 12) := box27688_7_gram0_rightRows.map Grid.ofRows
private theorem box27688_7_gram0_right_eq : splitChild? row27688Orientation.signs box27688_7_gram0_run0 0 0 1 7 (-113944985933378) true = box27688_7_gram0_right := by decide +kernel

private def box27688_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram0_left.bind (run row27688Orientation.signs 8 0x32102130321021303210213032717341))).map Grid.toRows)
private def box27688_7_gram1_run0 : Option (Grid 12) := box27688_7_gram1_run0Rows.map Grid.ofRows
private theorem box27688_7_gram1_run0_eq : (box27688_7_gram0_left.bind (run row27688Orientation.signs 8 0x32102130321021303210213032717341)) = box27688_7_gram1_run0 := by decide +kernel

private theorem box27688_7_gram1_run : box27688_7_gram0_left.bind (run row27688Orientation.signs 8 0x32102130321021303210213032717341) = box27688_7_gram1_run0 :=
  box27688_7_gram1_run0_eq

private def box27688_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram1_run0 0 0 3 7 (74839516567914) false).map Grid.toRows)
private def box27688_7_gram1_left : Option (Grid 12) := box27688_7_gram1_leftRows.map Grid.ofRows
private theorem box27688_7_gram1_left_eq : splitChild? row27688Orientation.signs box27688_7_gram1_run0 0 0 3 7 (74839516567914) false = box27688_7_gram1_left := by decide +kernel

private def box27688_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram1_run0 0 0 3 7 (74839516567914) true).map Grid.toRows)
private def box27688_7_gram1_right : Option (Grid 12) := box27688_7_gram1_rightRows.map Grid.ofRows
private theorem box27688_7_gram1_right_eq : splitChild? row27688Orientation.signs box27688_7_gram1_run0 0 0 3 7 (74839516567914) true = box27688_7_gram1_right := by decide +kernel

private theorem box27688_7_gram2_run : box27688_7_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_7_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_7_gram1_left

private def box27688_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram1_left 0 0 1 7 (-153208453104014) false).map Grid.toRows)
private def box27688_7_gram2_left : Option (Grid 12) := box27688_7_gram2_leftRows.map Grid.ofRows
private theorem box27688_7_gram2_left_eq : splitChild? row27688Orientation.signs box27688_7_gram1_left 0 0 1 7 (-153208453104014) false = box27688_7_gram2_left := by decide +kernel

private def box27688_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram1_left 0 0 1 7 (-153208453104014) true).map Grid.toRows)
private def box27688_7_gram2_right : Option (Grid 12) := box27688_7_gram2_rightRows.map Grid.ofRows
private theorem box27688_7_gram2_right_eq : splitChild? row27688Orientation.signs box27688_7_gram1_left 0 0 1 7 (-153208453104014) true = box27688_7_gram2_right := by decide +kernel

private def box27688_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram2_left.bind (run row27688Orientation.signs 11 0x21a5a17571945273917321737382a172827132717531))).map Grid.toRows)
private def box27688_7_gram3_run0 : Option (Grid 12) := box27688_7_gram3_run0Rows.map Grid.ofRows
private theorem box27688_7_gram3_run0_eq : (box27688_7_gram2_left.bind (run row27688Orientation.signs 11 0x21a5a17571945273917321737382a172827132717531)) = box27688_7_gram3_run0 := by decide +kernel

private theorem box27688_7_gram3_run : box27688_7_gram2_left.bind (run row27688Orientation.signs 11 0x21a5a17571945273917321737382a172827132717531) = box27688_7_gram3_run0 :=
  box27688_7_gram3_run0_eq

def box27688_7_gram3 : Tree 12 := .close 11 0x21a5a17571945273917321737382a172827132717531
private theorem box27688_7_gram3_checked : box27688_7_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_7_gram3_run (by decide +kernel)

private theorem box27688_7_gram4_run : box27688_7_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_7_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_7_gram2_right

private def box27688_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram2_right 0 0 3 7 (47993059020347) false).map Grid.toRows)
private def box27688_7_gram4_left : Option (Grid 12) := box27688_7_gram4_leftRows.map Grid.ofRows
private theorem box27688_7_gram4_left_eq : splitChild? row27688Orientation.signs box27688_7_gram2_right 0 0 3 7 (47993059020347) false = box27688_7_gram4_left := by decide +kernel

private def box27688_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram2_right 0 0 3 7 (47993059020347) true).map Grid.toRows)
private def box27688_7_gram4_right : Option (Grid 12) := box27688_7_gram4_rightRows.map Grid.ofRows
private theorem box27688_7_gram4_right_eq : splitChild? row27688Orientation.signs box27688_7_gram2_right 0 0 3 7 (47993059020347) true = box27688_7_gram4_right := by decide +kernel

private theorem box27688_7_gram5_run : box27688_7_gram4_left.bind (run row27688Orientation.signs 0 0x0) = box27688_7_gram4_left :=
  run_from_zero row27688Orientation.signs 0 box27688_7_gram4_left

private def box27688_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram4_left 0 0 1 7 (-133576719518696) false).map Grid.toRows)
private def box27688_7_gram5_left : Option (Grid 12) := box27688_7_gram5_leftRows.map Grid.ofRows
private theorem box27688_7_gram5_left_eq : splitChild? row27688Orientation.signs box27688_7_gram4_left 0 0 1 7 (-133576719518696) false = box27688_7_gram5_left := by decide +kernel

private def box27688_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram4_left 0 0 1 7 (-133576719518696) true).map Grid.toRows)
private def box27688_7_gram5_right : Option (Grid 12) := box27688_7_gram5_rightRows.map Grid.ofRows
private theorem box27688_7_gram5_right_eq : splitChild? row27688Orientation.signs box27688_7_gram4_left 0 0 1 7 (-133576719518696) true = box27688_7_gram5_right := by decide +kernel

private def box27688_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram5_left.bind (run row27688Orientation.signs 10 0xa172974021303210213032102173437132717031))).map Grid.toRows)
private def box27688_7_gram6_run0 : Option (Grid 12) := box27688_7_gram6_run0Rows.map Grid.ofRows
private theorem box27688_7_gram6_run0_eq : (box27688_7_gram5_left.bind (run row27688Orientation.signs 10 0xa172974021303210213032102173437132717031)) = box27688_7_gram6_run0 := by decide +kernel

private theorem box27688_7_gram6_run : box27688_7_gram5_left.bind (run row27688Orientation.signs 10 0xa172974021303210213032102173437132717031) = box27688_7_gram6_run0 :=
  box27688_7_gram6_run0_eq

private def box27688_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram6_run0 0 0 3 7 (34569830246563) false).map Grid.toRows)
private def box27688_7_gram6_left : Option (Grid 12) := box27688_7_gram6_leftRows.map Grid.ofRows
private theorem box27688_7_gram6_left_eq : splitChild? row27688Orientation.signs box27688_7_gram6_run0 0 0 3 7 (34569830246563) false = box27688_7_gram6_left := by decide +kernel

private def box27688_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram6_run0 0 0 3 7 (34569830246563) true).map Grid.toRows)
private def box27688_7_gram6_right : Option (Grid 12) := box27688_7_gram6_rightRows.map Grid.ofRows
private theorem box27688_7_gram6_right_eq : splitChild? row27688Orientation.signs box27688_7_gram6_run0 0 0 3 7 (34569830246563) true = box27688_7_gram6_right := by decide +kernel

private def box27688_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram6_left.bind (run row27688Orientation.signs 18 0xa152a25152b6b5a3b573b273752153bab39752a3b5739740b397a3879073703140314370))).map Grid.toRows)
private def box27688_7_gram7_run0 : Option (Grid 12) := box27688_7_gram7_run0Rows.map Grid.ofRows
private theorem box27688_7_gram7_run0_eq : (box27688_7_gram6_left.bind (run row27688Orientation.signs 18 0xa152a25152b6b5a3b573b273752153bab39752a3b5739740b397a3879073703140314370)) = box27688_7_gram7_run0 := by decide +kernel

private theorem box27688_7_gram7_run : box27688_7_gram6_left.bind (run row27688Orientation.signs 18 0xa152a25152b6b5a3b573b273752153bab39752a3b5739740b397a3879073703140314370) = box27688_7_gram7_run0 :=
  box27688_7_gram7_run0_eq

def box27688_7_gram7 : Tree 12 := .close 18 0xa152a25152b6b5a3b573b273752153bab39752a3b5739740b397a3879073703140314370
private theorem box27688_7_gram7_checked : box27688_7_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27688_7_gram7_run (by decide +kernel)

private def box27688_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram6_right.bind (run row27688Orientation.signs 3 0x53a7a3877531))).map Grid.toRows)
private def box27688_7_gram8_run0 : Option (Grid 12) := box27688_7_gram8_run0Rows.map Grid.ofRows
private theorem box27688_7_gram8_run0_eq : (box27688_7_gram6_right.bind (run row27688Orientation.signs 3 0x53a7a3877531)) = box27688_7_gram8_run0 := by decide +kernel

private theorem box27688_7_gram8_run : box27688_7_gram6_right.bind (run row27688Orientation.signs 3 0x53a7a3877531) = box27688_7_gram8_run0 :=
  box27688_7_gram8_run0_eq

def box27688_7_gram8 : Tree 12 := .close 3 0x53a7a3877531
private theorem box27688_7_gram8_checked : box27688_7_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram8_run (by decide +kernel)

def box27688_7_gram6 : Tree 12 := .split 10 0xa172974021303210213032102173437132717031 3 7 (34569830246563) box27688_7_gram7 box27688_7_gram8
private theorem box27688_7_gram6_checked : box27688_7_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram6_run box27688_7_gram6_left_eq box27688_7_gram6_right_eq box27688_7_gram7_checked box27688_7_gram8_checked

private def box27688_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram5_right.bind (run row27688Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27688_7_gram9_run0 : Option (Grid 12) := box27688_7_gram9_run0Rows.map Grid.ofRows
private theorem box27688_7_gram9_run0_eq : (box27688_7_gram5_right.bind (run row27688Orientation.signs 2 0x40314371)) = box27688_7_gram9_run0 := by decide +kernel

private theorem box27688_7_gram9_run : box27688_7_gram5_right.bind (run row27688Orientation.signs 2 0x40314371) = box27688_7_gram9_run0 :=
  box27688_7_gram9_run0_eq

private def box27688_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram9_run0 0 0 3 7 (34569830246563) false).map Grid.toRows)
private def box27688_7_gram9_left : Option (Grid 12) := box27688_7_gram9_leftRows.map Grid.ofRows
private theorem box27688_7_gram9_left_eq : splitChild? row27688Orientation.signs box27688_7_gram9_run0 0 0 3 7 (34569830246563) false = box27688_7_gram9_left := by decide +kernel

private def box27688_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram9_run0 0 0 3 7 (34569830246563) true).map Grid.toRows)
private def box27688_7_gram9_right : Option (Grid 12) := box27688_7_gram9_rightRows.map Grid.ofRows
private theorem box27688_7_gram9_right_eq : splitChild? row27688Orientation.signs box27688_7_gram9_run0 0 0 3 7 (34569830246563) true = box27688_7_gram9_right := by decide +kernel

private def box27688_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram9_left.bind (run row27688Orientation.signs 8 0xb193b397917340319740a38743717031))).map Grid.toRows)
private def box27688_7_gram10_run0 : Option (Grid 12) := box27688_7_gram10_run0Rows.map Grid.ofRows
private theorem box27688_7_gram10_run0_eq : (box27688_7_gram9_left.bind (run row27688Orientation.signs 8 0xb193b397917340319740a38743717031)) = box27688_7_gram10_run0 := by decide +kernel

private theorem box27688_7_gram10_run : box27688_7_gram9_left.bind (run row27688Orientation.signs 8 0xb193b397917340319740a38743717031) = box27688_7_gram10_run0 :=
  box27688_7_gram10_run0_eq

private def box27688_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram10_run0 0 0 1 7 (-123760852726037) false).map Grid.toRows)
private def box27688_7_gram10_left : Option (Grid 12) := box27688_7_gram10_leftRows.map Grid.ofRows
private theorem box27688_7_gram10_left_eq : splitChild? row27688Orientation.signs box27688_7_gram10_run0 0 0 1 7 (-123760852726037) false = box27688_7_gram10_left := by decide +kernel

private def box27688_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram10_run0 0 0 1 7 (-123760852726037) true).map Grid.toRows)
private def box27688_7_gram10_right : Option (Grid 12) := box27688_7_gram10_rightRows.map Grid.ofRows
private theorem box27688_7_gram10_right_eq : splitChild? row27688Orientation.signs box27688_7_gram10_run0 0 0 1 7 (-123760852726037) true = box27688_7_gram10_right := by decide +kernel

private def box27688_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram10_left.bind (run row27688Orientation.signs 26 0xb753b7919740b397b1a5a17575b3b5a375a3b573b1739173907375415431974053bab397b57340319740a1739073a17243717031))).map Grid.toRows)
private def box27688_7_gram11_run0 : Option (Grid 12) := box27688_7_gram11_run0Rows.map Grid.ofRows
private theorem box27688_7_gram11_run0_eq : (box27688_7_gram10_left.bind (run row27688Orientation.signs 26 0xb753b7919740b397b1a5a17575b3b5a375a3b573b1739173907375415431974053bab397b57340319740a1739073a17243717031)) = box27688_7_gram11_run0 := by decide +kernel

private theorem box27688_7_gram11_run : box27688_7_gram10_left.bind (run row27688Orientation.signs 26 0xb753b7919740b397b1a5a17575b3b5a375a3b573b1739173907375415431974053bab397b57340319740a1739073a17243717031) = box27688_7_gram11_run0 :=
  box27688_7_gram11_run0_eq

def box27688_7_gram11 : Tree 12 := .close 26 0xb753b7919740b397b1a5a17575b3b5a375a3b573b1739173907375415431974053bab397b57340319740a1739073a17243717031
private theorem box27688_7_gram11_checked : box27688_7_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27688_7_gram11_run (by decide +kernel)

private def box27688_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram10_right.bind (run row27688Orientation.signs 23 0x21a552b6b5a352a3b573b2737541543153bab397b3a5b37132709740b1a5b573b173a17321739073437175417031))).map Grid.toRows)
private def box27688_7_gram12_run0 : Option (Grid 12) := box27688_7_gram12_run0Rows.map Grid.ofRows
private theorem box27688_7_gram12_run0_eq : (box27688_7_gram10_right.bind (run row27688Orientation.signs 23 0x21a552b6b5a352a3b573b2737541543153bab397b3a5b37132709740b1a5b573b173a17321739073437175417031)) = box27688_7_gram12_run0 := by decide +kernel

private theorem box27688_7_gram12_run : box27688_7_gram10_right.bind (run row27688Orientation.signs 23 0x21a552b6b5a352a3b573b2737541543153bab397b3a5b37132709740b1a5b573b173a17321739073437175417031) = box27688_7_gram12_run0 :=
  box27688_7_gram12_run0_eq

def box27688_7_gram12 : Tree 12 := .close 23 0x21a552b6b5a352a3b573b2737541543153bab397b3a5b37132709740b1a5b573b173a17321739073437175417031
private theorem box27688_7_gram12_checked : box27688_7_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram12_run (by decide +kernel)

def box27688_7_gram10 : Tree 12 := .split 8 0xb193b397917340319740a38743717031 1 7 (-123760852726037) box27688_7_gram11 box27688_7_gram12
private theorem box27688_7_gram10_checked : box27688_7_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram10_run box27688_7_gram10_left_eq box27688_7_gram10_right_eq box27688_7_gram11_checked box27688_7_gram12_checked

private def box27688_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram9_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531))).map Grid.toRows)
private def box27688_7_gram13_run0 : Option (Grid 12) := box27688_7_gram13_run0Rows.map Grid.ofRows
private theorem box27688_7_gram13_run0_eq : (box27688_7_gram9_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531)) = box27688_7_gram13_run0 := by decide +kernel

private theorem box27688_7_gram13_run : box27688_7_gram9_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531) = box27688_7_gram13_run0 :=
  box27688_7_gram13_run0_eq

def box27688_7_gram13 : Tree 12 := .close 4 0x73a553a7a3877531
private theorem box27688_7_gram13_checked : box27688_7_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram13_run (by decide +kernel)

def box27688_7_gram9 : Tree 12 := .split 2 0x40314371 3 7 (34569830246563) box27688_7_gram10 box27688_7_gram13
private theorem box27688_7_gram9_checked : box27688_7_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_7_gram9_run box27688_7_gram9_left_eq box27688_7_gram9_right_eq box27688_7_gram10_checked box27688_7_gram13_checked

def box27688_7_gram5 : Tree 12 := .split 0 0x0 1 7 (-133576719518696) box27688_7_gram6 box27688_7_gram9
private theorem box27688_7_gram5_checked : box27688_7_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram5_run box27688_7_gram5_left_eq box27688_7_gram5_right_eq box27688_7_gram6_checked box27688_7_gram9_checked

private def box27688_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531))).map Grid.toRows)
private def box27688_7_gram14_run0 : Option (Grid 12) := box27688_7_gram14_run0Rows.map Grid.ofRows
private theorem box27688_7_gram14_run0_eq : (box27688_7_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531)) = box27688_7_gram14_run0 := by decide +kernel

private theorem box27688_7_gram14_run : box27688_7_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531) = box27688_7_gram14_run0 :=
  box27688_7_gram14_run0_eq

def box27688_7_gram14 : Tree 12 := .close 4 0x53a7a38775837531
private theorem box27688_7_gram14_checked : box27688_7_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram14_run (by decide +kernel)

def box27688_7_gram4 : Tree 12 := .split 0 0x0 3 7 (47993059020347) box27688_7_gram5 box27688_7_gram14
private theorem box27688_7_gram4_checked : box27688_7_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_7_gram4_run box27688_7_gram4_left_eq box27688_7_gram4_right_eq box27688_7_gram5_checked box27688_7_gram14_checked

def box27688_7_gram2 : Tree 12 := .split 0 0x0 1 7 (-153208453104014) box27688_7_gram3 box27688_7_gram4
private theorem box27688_7_gram2_checked : box27688_7_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram2_run box27688_7_gram2_left_eq box27688_7_gram2_right_eq box27688_7_gram3_checked box27688_7_gram4_checked

private def box27688_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram1_right.bind (run row27688Orientation.signs 5 0x20755283827332717531))).map Grid.toRows)
private def box27688_7_gram15_run0 : Option (Grid 12) := box27688_7_gram15_run0Rows.map Grid.ofRows
private theorem box27688_7_gram15_run0_eq : (box27688_7_gram1_right.bind (run row27688Orientation.signs 5 0x20755283827332717531)) = box27688_7_gram15_run0 := by decide +kernel

private theorem box27688_7_gram15_run : box27688_7_gram1_right.bind (run row27688Orientation.signs 5 0x20755283827332717531) = box27688_7_gram15_run0 :=
  box27688_7_gram15_run0_eq

def box27688_7_gram15 : Tree 12 := .close 5 0x20755283827332717531
private theorem box27688_7_gram15_checked : box27688_7_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram15_run (by decide +kernel)

def box27688_7_gram1 : Tree 12 := .split 8 0x32102130321021303210213032717341 3 7 (74839516567914) box27688_7_gram2 box27688_7_gram15
private theorem box27688_7_gram1_checked : box27688_7_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram1_run box27688_7_gram1_left_eq box27688_7_gram1_right_eq box27688_7_gram2_checked box27688_7_gram15_checked

private def box27688_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram0_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_7_gram16_run0 : Option (Grid 12) := box27688_7_gram16_run0Rows.map Grid.ofRows
private theorem box27688_7_gram16_run0_eq : (box27688_7_gram0_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_7_gram16_run0 := by decide +kernel

private theorem box27688_7_gram16_run : box27688_7_gram0_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_7_gram16_run0 :=
  box27688_7_gram16_run0_eq

private def box27688_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram16_run0 0 0 3 7 (98352620757526) false).map Grid.toRows)
private def box27688_7_gram16_left : Option (Grid 12) := box27688_7_gram16_leftRows.map Grid.ofRows
private theorem box27688_7_gram16_left_eq : splitChild? row27688Orientation.signs box27688_7_gram16_run0 0 0 3 7 (98352620757526) false = box27688_7_gram16_left := by decide +kernel

private def box27688_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram16_run0 0 0 3 7 (98352620757526) true).map Grid.toRows)
private def box27688_7_gram16_right : Option (Grid 12) := box27688_7_gram16_rightRows.map Grid.ofRows
private theorem box27688_7_gram16_right_eq : splitChild? row27688Orientation.signs box27688_7_gram16_run0 0 0 3 7 (98352620757526) true = box27688_7_gram16_right := by decide +kernel

private theorem box27688_7_gram17_run : box27688_7_gram16_left.bind (run row27688Orientation.signs 0 0x0) = box27688_7_gram16_left :=
  run_from_zero row27688Orientation.signs 0 box27688_7_gram16_left

private def box27688_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram16_left 0 0 1 7 (-67545793703079) false).map Grid.toRows)
private def box27688_7_gram17_left : Option (Grid 12) := box27688_7_gram17_leftRows.map Grid.ofRows
private theorem box27688_7_gram17_left_eq : splitChild? row27688Orientation.signs box27688_7_gram16_left 0 0 1 7 (-67545793703079) false = box27688_7_gram17_left := by decide +kernel

private def box27688_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram16_left 0 0 1 7 (-67545793703079) true).map Grid.toRows)
private def box27688_7_gram17_right : Option (Grid 12) := box27688_7_gram17_rightRows.map Grid.ofRows
private theorem box27688_7_gram17_right_eq : splitChild? row27688Orientation.signs box27688_7_gram16_left 0 0 1 7 (-67545793703079) true = box27688_7_gram17_right := by decide +kernel

private def box27688_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram17_left.bind (run row27688Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27688_7_gram18_run0 : Option (Grid 12) := box27688_7_gram18_run0Rows.map Grid.ofRows
private theorem box27688_7_gram18_run0_eq : (box27688_7_gram17_left.bind (run row27688Orientation.signs 1 0x8271)) = box27688_7_gram18_run0 := by decide +kernel

private theorem box27688_7_gram18_run : box27688_7_gram17_left.bind (run row27688Orientation.signs 1 0x8271) = box27688_7_gram18_run0 :=
  box27688_7_gram18_run0_eq

private def box27688_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram18_run0 0 0 3 7 (59749611115153) false).map Grid.toRows)
private def box27688_7_gram18_left : Option (Grid 12) := box27688_7_gram18_leftRows.map Grid.ofRows
private theorem box27688_7_gram18_left_eq : splitChild? row27688Orientation.signs box27688_7_gram18_run0 0 0 3 7 (59749611115153) false = box27688_7_gram18_left := by decide +kernel

private def box27688_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram18_run0 0 0 3 7 (59749611115153) true).map Grid.toRows)
private def box27688_7_gram18_right : Option (Grid 12) := box27688_7_gram18_rightRows.map Grid.ofRows
private theorem box27688_7_gram18_right_eq : splitChild? row27688Orientation.signs box27688_7_gram18_run0 0 0 3 7 (59749611115153) true = box27688_7_gram18_right := by decide +kernel

private theorem box27688_7_gram19_run : box27688_7_gram18_left.bind (run row27688Orientation.signs 0 0x0) = box27688_7_gram18_left :=
  run_from_zero row27688Orientation.signs 0 box27688_7_gram18_left

private def box27688_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram18_left 0 0 1 7 (-90745389818229) false).map Grid.toRows)
private def box27688_7_gram19_left : Option (Grid 12) := box27688_7_gram19_leftRows.map Grid.ofRows
private theorem box27688_7_gram19_left_eq : splitChild? row27688Orientation.signs box27688_7_gram18_left 0 0 1 7 (-90745389818229) false = box27688_7_gram19_left := by decide +kernel

private def box27688_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram18_left 0 0 1 7 (-90745389818229) true).map Grid.toRows)
private def box27688_7_gram19_right : Option (Grid 12) := box27688_7_gram19_rightRows.map Grid.ofRows
private theorem box27688_7_gram19_right_eq : splitChild? row27688Orientation.signs box27688_7_gram18_left 0 0 1 7 (-90745389818229) true = box27688_7_gram19_right := by decide +kernel

private theorem box27688_7_gram20_run : box27688_7_gram19_left.bind (run row27688Orientation.signs 0 0x0) = box27688_7_gram19_left :=
  run_from_zero row27688Orientation.signs 0 box27688_7_gram19_left

private def box27688_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram19_left 0 0 3 7 (40448106293966) false).map Grid.toRows)
private def box27688_7_gram20_left : Option (Grid 12) := box27688_7_gram20_leftRows.map Grid.ofRows
private theorem box27688_7_gram20_left_eq : splitChild? row27688Orientation.signs box27688_7_gram19_left 0 0 3 7 (40448106293966) false = box27688_7_gram20_left := by decide +kernel

private def box27688_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram19_left 0 0 3 7 (40448106293966) true).map Grid.toRows)
private def box27688_7_gram20_right : Option (Grid 12) := box27688_7_gram20_rightRows.map Grid.ofRows
private theorem box27688_7_gram20_right_eq : splitChild? row27688Orientation.signs box27688_7_gram19_left 0 0 3 7 (40448106293966) true = box27688_7_gram20_right := by decide +kernel

private def box27688_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram20_left.bind (run row27688Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27688_7_gram21_run0 : Option (Grid 12) := box27688_7_gram21_run0Rows.map Grid.ofRows
private theorem box27688_7_gram21_run0_eq : (box27688_7_gram20_left.bind (run row27688Orientation.signs 1 0xa387)) = box27688_7_gram21_run0 := by decide +kernel

private theorem box27688_7_gram21_run : box27688_7_gram20_left.bind (run row27688Orientation.signs 1 0xa387) = box27688_7_gram21_run0 :=
  box27688_7_gram21_run0_eq

private def box27688_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram21_run0 0 0 1 7 (-102345187875804) false).map Grid.toRows)
private def box27688_7_gram21_left : Option (Grid 12) := box27688_7_gram21_leftRows.map Grid.ofRows
private theorem box27688_7_gram21_left_eq : splitChild? row27688Orientation.signs box27688_7_gram21_run0 0 0 1 7 (-102345187875804) false = box27688_7_gram21_left := by decide +kernel

private def box27688_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram21_run0 0 0 1 7 (-102345187875804) true).map Grid.toRows)
private def box27688_7_gram21_right : Option (Grid 12) := box27688_7_gram21_rightRows.map Grid.ofRows
private theorem box27688_7_gram21_right_eq : splitChild? row27688Orientation.signs box27688_7_gram21_run0 0 0 1 7 (-102345187875804) true = box27688_7_gram21_right := by decide +kernel

private def box27688_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram21_left.bind (run row27688Orientation.signs 11 0xb371b1a5b193b573b39797404031a187914343717031))).map Grid.toRows)
private def box27688_7_gram22_run0 : Option (Grid 12) := box27688_7_gram22_run0Rows.map Grid.ofRows
private theorem box27688_7_gram22_run0_eq : (box27688_7_gram21_left.bind (run row27688Orientation.signs 11 0xb371b1a5b193b573b39797404031a187914343717031)) = box27688_7_gram22_run0 := by decide +kernel

private theorem box27688_7_gram22_run : box27688_7_gram21_left.bind (run row27688Orientation.signs 11 0xb371b1a5b193b573b39797404031a187914343717031) = box27688_7_gram22_run0 :=
  box27688_7_gram22_run0_eq

private def box27688_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram22_run0 0 0 3 7 (30797353883373) false).map Grid.toRows)
private def box27688_7_gram22_left : Option (Grid 12) := box27688_7_gram22_leftRows.map Grid.ofRows
private theorem box27688_7_gram22_left_eq : splitChild? row27688Orientation.signs box27688_7_gram22_run0 0 0 3 7 (30797353883373) false = box27688_7_gram22_left := by decide +kernel

private def box27688_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram22_run0 0 0 3 7 (30797353883373) true).map Grid.toRows)
private def box27688_7_gram22_right : Option (Grid 12) := box27688_7_gram22_rightRows.map Grid.ofRows
private theorem box27688_7_gram22_right_eq : splitChild? row27688Orientation.signs box27688_7_gram22_run0 0 0 3 7 (30797353883373) true = box27688_7_gram22_right := by decide +kernel

private def box27688_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram22_left.bind (run row27688Orientation.signs 10 0xa152a28752b6b573b27382732173327075a37031))).map Grid.toRows)
private def box27688_7_gram23_run0 : Option (Grid 12) := box27688_7_gram23_run0Rows.map Grid.ofRows
private theorem box27688_7_gram23_run0_eq : (box27688_7_gram22_left.bind (run row27688Orientation.signs 10 0xa152a28752b6b573b27382732173327075a37031)) = box27688_7_gram23_run0 := by decide +kernel

private theorem box27688_7_gram23_run : box27688_7_gram22_left.bind (run row27688Orientation.signs 10 0xa152a28752b6b573b27382732173327075a37031) = box27688_7_gram23_run0 :=
  box27688_7_gram23_run0_eq

def box27688_7_gram23 : Tree 12 := .close 10 0xa152a28752b6b573b27382732173327075a37031
private theorem box27688_7_gram23_checked : box27688_7_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27688_7_gram23_run (by decide +kernel)

private def box27688_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram22_right.bind (run row27688Orientation.signs 10 0x327575a352a3327053baa38752b6b27370313270))).map Grid.toRows)
private def box27688_7_gram24_run0 : Option (Grid 12) := box27688_7_gram24_run0Rows.map Grid.ofRows
private theorem box27688_7_gram24_run0_eq : (box27688_7_gram22_right.bind (run row27688Orientation.signs 10 0x327575a352a3327053baa38752b6b27370313270)) = box27688_7_gram24_run0 := by decide +kernel

private theorem box27688_7_gram24_run : box27688_7_gram22_right.bind (run row27688Orientation.signs 10 0x327575a352a3327053baa38752b6b27370313270) = box27688_7_gram24_run0 :=
  box27688_7_gram24_run0_eq

def box27688_7_gram24 : Tree 12 := .close 10 0x327575a352a3327053baa38752b6b27370313270
private theorem box27688_7_gram24_checked : box27688_7_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram24_run (by decide +kernel)

def box27688_7_gram22 : Tree 12 := .split 11 0xb371b1a5b193b573b39797404031a187914343717031 3 7 (30797353883373) box27688_7_gram23 box27688_7_gram24
private theorem box27688_7_gram22_checked : box27688_7_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram22_run box27688_7_gram22_left_eq box27688_7_gram22_right_eq box27688_7_gram23_checked box27688_7_gram24_checked

private theorem box27688_7_gram25_run : box27688_7_gram21_right.bind (run row27688Orientation.signs 0 0x0) = box27688_7_gram21_right :=
  run_from_zero row27688Orientation.signs 0 box27688_7_gram21_right

private def box27688_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram21_right 0 0 3 7 (30797353883373) false).map Grid.toRows)
private def box27688_7_gram25_left : Option (Grid 12) := box27688_7_gram25_leftRows.map Grid.ofRows
private theorem box27688_7_gram25_left_eq : splitChild? row27688Orientation.signs box27688_7_gram21_right 0 0 3 7 (30797353883373) false = box27688_7_gram25_left := by decide +kernel

private def box27688_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram21_right 0 0 3 7 (30797353883373) true).map Grid.toRows)
private def box27688_7_gram25_right : Option (Grid 12) := box27688_7_gram25_rightRows.map Grid.ofRows
private theorem box27688_7_gram25_right_eq : splitChild? row27688Orientation.signs box27688_7_gram21_right 0 0 3 7 (30797353883373) true = box27688_7_gram25_right := by decide +kernel

private def box27688_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram25_left.bind (run row27688Orientation.signs 13 0xa15252b6b573b273b397974075a3217340313270a18743717031))).map Grid.toRows)
private def box27688_7_gram26_run0 : Option (Grid 12) := box27688_7_gram26_run0Rows.map Grid.ofRows
private theorem box27688_7_gram26_run0_eq : (box27688_7_gram25_left.bind (run row27688Orientation.signs 13 0xa15252b6b573b273b397974075a3217340313270a18743717031)) = box27688_7_gram26_run0 := by decide +kernel

private theorem box27688_7_gram26_run : box27688_7_gram25_left.bind (run row27688Orientation.signs 13 0xa15252b6b573b273b397974075a3217340313270a18743717031) = box27688_7_gram26_run0 :=
  box27688_7_gram26_run0_eq

def box27688_7_gram26 : Tree 12 := .close 13 0xa15252b6b573b273b397974075a3217340313270a18743717031
private theorem box27688_7_gram26_checked : box27688_7_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27688_7_gram26_run (by decide +kernel)

private def box27688_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram25_right.bind (run row27688Orientation.signs 26 0x21b6b1a56175b174b493b2736152763263b9b39752b6b573b27352739740b3a9b37575a3a973a173217340313270a38743717031))).map Grid.toRows)
private def box27688_7_gram27_run0 : Option (Grid 12) := box27688_7_gram27_run0Rows.map Grid.ofRows
private theorem box27688_7_gram27_run0_eq : (box27688_7_gram25_right.bind (run row27688Orientation.signs 26 0x21b6b1a56175b174b493b2736152763263b9b39752b6b573b27352739740b3a9b37575a3a973a173217340313270a38743717031)) = box27688_7_gram27_run0 := by decide +kernel

private theorem box27688_7_gram27_run : box27688_7_gram25_right.bind (run row27688Orientation.signs 26 0x21b6b1a56175b174b493b2736152763263b9b39752b6b573b27352739740b3a9b37575a3a973a173217340313270a38743717031) = box27688_7_gram27_run0 :=
  box27688_7_gram27_run0_eq

def box27688_7_gram27 : Tree 12 := .close 26 0x21b6b1a56175b174b493b2736152763263b9b39752b6b573b27352739740b3a9b37575a3a973a173217340313270a38743717031
private theorem box27688_7_gram27_checked : box27688_7_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram27_run (by decide +kernel)

def box27688_7_gram25 : Tree 12 := .split 0 0x0 3 7 (30797353883373) box27688_7_gram26 box27688_7_gram27
private theorem box27688_7_gram25_checked : box27688_7_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box27688_7_gram25_run box27688_7_gram25_left_eq box27688_7_gram25_right_eq box27688_7_gram26_checked box27688_7_gram27_checked

def box27688_7_gram21 : Tree 12 := .split 1 0xa387 1 7 (-102345187875804) box27688_7_gram22 box27688_7_gram25
private theorem box27688_7_gram21_checked : box27688_7_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram21_run box27688_7_gram21_left_eq box27688_7_gram21_right_eq box27688_7_gram22_checked box27688_7_gram25_checked

private def box27688_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram20_right.bind (run row27688Orientation.signs 6 0x75a35371b3a975a3a973a387))).map Grid.toRows)
private def box27688_7_gram28_run0 : Option (Grid 12) := box27688_7_gram28_run0Rows.map Grid.ofRows
private theorem box27688_7_gram28_run0_eq : (box27688_7_gram20_right.bind (run row27688Orientation.signs 6 0x75a35371b3a975a3a973a387)) = box27688_7_gram28_run0 := by decide +kernel

private theorem box27688_7_gram28_run : box27688_7_gram20_right.bind (run row27688Orientation.signs 6 0x75a35371b3a975a3a973a387) = box27688_7_gram28_run0 :=
  box27688_7_gram28_run0_eq

private def box27688_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram28_run0 0 0 1 7 (-102345187875804) false).map Grid.toRows)
private def box27688_7_gram28_left : Option (Grid 12) := box27688_7_gram28_leftRows.map Grid.ofRows
private theorem box27688_7_gram28_left_eq : splitChild? row27688Orientation.signs box27688_7_gram28_run0 0 0 1 7 (-102345187875804) false = box27688_7_gram28_left := by decide +kernel

private def box27688_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram28_run0 0 0 1 7 (-102345187875804) true).map Grid.toRows)
private def box27688_7_gram28_right : Option (Grid 12) := box27688_7_gram28_rightRows.map Grid.ofRows
private theorem box27688_7_gram28_right_eq : splitChild? row27688Orientation.signs box27688_7_gram28_run0 0 0 1 7 (-102345187875804) true = box27688_7_gram28_right := by decide +kernel

private def box27688_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram28_left.bind (run row27688Orientation.signs 11 0x43b9b3a5b475a375437575a3b5735471537173517531))).map Grid.toRows)
private def box27688_7_gram29_run0 : Option (Grid 12) := box27688_7_gram29_run0Rows.map Grid.ofRows
private theorem box27688_7_gram29_run0_eq : (box27688_7_gram28_left.bind (run row27688Orientation.signs 11 0x43b9b3a5b475a375437575a3b5735471537173517531)) = box27688_7_gram29_run0 := by decide +kernel

private theorem box27688_7_gram29_run : box27688_7_gram28_left.bind (run row27688Orientation.signs 11 0x43b9b3a5b475a375437575a3b5735471537173517531) = box27688_7_gram29_run0 :=
  box27688_7_gram29_run0_eq

def box27688_7_gram29 : Tree 12 := .close 11 0x43b9b3a5b475a375437575a3b5735471537173517531
private theorem box27688_7_gram29_checked : box27688_7_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box27688_7_gram29_run (by decide +kernel)

private def box27688_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram28_right.bind (run row27688Orientation.signs 14 0x52b6b573b27352733270b397b3a5b573705150319740403143717031))).map Grid.toRows)
private def box27688_7_gram30_run0 : Option (Grid 12) := box27688_7_gram30_run0Rows.map Grid.ofRows
private theorem box27688_7_gram30_run0_eq : (box27688_7_gram28_right.bind (run row27688Orientation.signs 14 0x52b6b573b27352733270b397b3a5b573705150319740403143717031)) = box27688_7_gram30_run0 := by decide +kernel

private theorem box27688_7_gram30_run : box27688_7_gram28_right.bind (run row27688Orientation.signs 14 0x52b6b573b27352733270b397b3a5b573705150319740403143717031) = box27688_7_gram30_run0 :=
  box27688_7_gram30_run0_eq

def box27688_7_gram30 : Tree 12 := .close 14 0x52b6b573b27352733270b397b3a5b573705150319740403143717031
private theorem box27688_7_gram30_checked : box27688_7_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram30_run (by decide +kernel)

def box27688_7_gram28 : Tree 12 := .split 6 0x75a35371b3a975a3a973a387 1 7 (-102345187875804) box27688_7_gram29 box27688_7_gram30
private theorem box27688_7_gram28_checked : box27688_7_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box27688_7_gram28_run box27688_7_gram28_left_eq box27688_7_gram28_right_eq box27688_7_gram29_checked box27688_7_gram30_checked

def box27688_7_gram20 : Tree 12 := .split 0 0x0 3 7 (40448106293966) box27688_7_gram21 box27688_7_gram28
private theorem box27688_7_gram20_checked : box27688_7_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram20_run box27688_7_gram20_left_eq box27688_7_gram20_right_eq box27688_7_gram21_checked box27688_7_gram28_checked

private def box27688_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram19_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_7_gram31_run0 : Option (Grid 12) := box27688_7_gram31_run0Rows.map Grid.ofRows
private theorem box27688_7_gram31_run0_eq : (box27688_7_gram19_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_7_gram31_run0 := by decide +kernel

private theorem box27688_7_gram31_run : box27688_7_gram19_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_7_gram31_run0 :=
  box27688_7_gram31_run0_eq

private def box27688_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram31_run0 0 0 3 7 (40448106293966) false).map Grid.toRows)
private def box27688_7_gram31_left : Option (Grid 12) := box27688_7_gram31_leftRows.map Grid.ofRows
private theorem box27688_7_gram31_left_eq : splitChild? row27688Orientation.signs box27688_7_gram31_run0 0 0 3 7 (40448106293966) false = box27688_7_gram31_left := by decide +kernel

private def box27688_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram31_run0 0 0 3 7 (40448106293966) true).map Grid.toRows)
private def box27688_7_gram31_right : Option (Grid 12) := box27688_7_gram31_rightRows.map Grid.ofRows
private theorem box27688_7_gram31_right_eq : splitChild? row27688Orientation.signs box27688_7_gram31_run0 0 0 3 7 (40448106293966) true = box27688_7_gram31_right := by decide +kernel

private def box27688_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram31_left.bind (run row27688Orientation.signs 3 0xb37575a3a387))).map Grid.toRows)
private def box27688_7_gram32_run0 : Option (Grid 12) := box27688_7_gram32_run0Rows.map Grid.ofRows
private theorem box27688_7_gram32_run0_eq : (box27688_7_gram31_left.bind (run row27688Orientation.signs 3 0xb37575a3a387)) = box27688_7_gram32_run0 := by decide +kernel

private theorem box27688_7_gram32_run : box27688_7_gram31_left.bind (run row27688Orientation.signs 3 0xb37575a3a387) = box27688_7_gram32_run0 :=
  box27688_7_gram32_run0_eq

private def box27688_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram32_run0 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27688_7_gram32_left : Option (Grid 12) := box27688_7_gram32_leftRows.map Grid.ofRows
private theorem box27688_7_gram32_left_eq : splitChild? row27688Orientation.signs box27688_7_gram32_run0 0 0 1 7 (-79145591760654) false = box27688_7_gram32_left := by decide +kernel

private def box27688_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram32_run0 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27688_7_gram32_right : Option (Grid 12) := box27688_7_gram32_rightRows.map Grid.ofRows
private theorem box27688_7_gram32_right_eq : splitChild? row27688Orientation.signs box27688_7_gram32_run0 0 0 1 7 (-79145591760654) true = box27688_7_gram32_right := by decide +kernel

private def box27688_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram32_left.bind (run row27688Orientation.signs 4 0xb0a7a08780737031))).map Grid.toRows)
private def box27688_7_gram33_run0 : Option (Grid 12) := box27688_7_gram33_run0Rows.map Grid.ofRows
private theorem box27688_7_gram33_run0_eq : (box27688_7_gram32_left.bind (run row27688Orientation.signs 4 0xb0a7a08780737031)) = box27688_7_gram33_run0 := by decide +kernel

private theorem box27688_7_gram33_run : box27688_7_gram32_left.bind (run row27688Orientation.signs 4 0xb0a7a08780737031) = box27688_7_gram33_run0 :=
  box27688_7_gram33_run0_eq

private def box27688_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram33_run0 0 0 3 7 (30797353883373) false).map Grid.toRows)
private def box27688_7_gram33_left : Option (Grid 12) := box27688_7_gram33_leftRows.map Grid.ofRows
private theorem box27688_7_gram33_left_eq : splitChild? row27688Orientation.signs box27688_7_gram33_run0 0 0 3 7 (30797353883373) false = box27688_7_gram33_left := by decide +kernel

private def box27688_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram33_run0 0 0 3 7 (30797353883373) true).map Grid.toRows)
private def box27688_7_gram33_right : Option (Grid 12) := box27688_7_gram33_rightRows.map Grid.ofRows
private theorem box27688_7_gram33_right_eq : splitChild? row27688Orientation.signs box27688_7_gram33_run0 0 0 3 7 (30797353883373) true = box27688_7_gram33_right := by decide +kernel

private def box27688_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram33_left.bind (run row27688Orientation.signs 32 0xb173b073b371b1a5b394b173b490b394b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b073b571b371b1a5b573b173b371b1a5a1734031a387a187b493b57343717031))).map Grid.toRows)
private def box27688_7_gram34_run0 : Option (Grid 12) := box27688_7_gram34_run0Rows.map Grid.ofRows
private theorem box27688_7_gram34_run0_eq : (box27688_7_gram33_left.bind (run row27688Orientation.signs 32 0xb173b073b371b1a5b394b173b490b394b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b073b571b371b1a5b573b173b371b1a5a1734031a387a187b493b57343717031)) = box27688_7_gram34_run0 := by decide +kernel

private def box27688_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram34_run0.bind (run row27688Orientation.signs 9 0xb173b073b371b1a5b394b173b490b394b073))).map Grid.toRows)
private def box27688_7_gram34_run32 : Option (Grid 12) := box27688_7_gram34_run32Rows.map Grid.ofRows
private theorem box27688_7_gram34_run32_eq : (box27688_7_gram34_run0.bind (run row27688Orientation.signs 9 0xb173b073b371b1a5b394b173b490b394b073)) = box27688_7_gram34_run32 := by decide +kernel

private theorem box27688_7_gram34_run : box27688_7_gram33_left.bind (run row27688Orientation.signs 41 0xb173b073b371b1a5b394b173b490b394b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b073b571b371b1a5b573b173b371b1a5a1734031a387a187b493b57343717031) = box27688_7_gram34_run32 :=
  run_from_eq row27688Orientation.signs 32 9 0xb173b073b371b1a5b394b173b490b394b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b073b571b371b1a5b573b173b371b1a5a1734031a387a187b493b57343717031 box27688_7_gram34_run0_eq (box27688_7_gram34_run32_eq)

private def box27688_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram34_run32 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27688_7_gram34_left : Option (Grid 12) := box27688_7_gram34_leftRows.map Grid.ofRows
private theorem box27688_7_gram34_left_eq : splitChild? row27688Orientation.signs box27688_7_gram34_run32 0 0 1 7 (-84945490789442) false = box27688_7_gram34_left := by decide +kernel

private def box27688_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram34_run32 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27688_7_gram34_right : Option (Grid 12) := box27688_7_gram34_rightRows.map Grid.ofRows
private theorem box27688_7_gram34_right_eq : splitChild? row27688Orientation.signs box27688_7_gram34_run32 0 0 1 7 (-84945490789442) true = box27688_7_gram34_right := by decide +kernel

private def box27688_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram34_left.bind (run row27688Orientation.signs 25 0xa152a251a28752b6b573b27382735273217375a1b37182703270a187b1a5b394b194a173817380739143b57143717031b490))).map Grid.toRows)
private def box27688_7_gram35_run0 : Option (Grid 12) := box27688_7_gram35_run0Rows.map Grid.ofRows
private theorem box27688_7_gram35_run0_eq : (box27688_7_gram34_left.bind (run row27688Orientation.signs 25 0xa152a251a28752b6b573b27382735273217375a1b37182703270a187b1a5b394b194a173817380739143b57143717031b490)) = box27688_7_gram35_run0 := by decide +kernel

private theorem box27688_7_gram35_run : box27688_7_gram34_left.bind (run row27688Orientation.signs 25 0xa152a251a28752b6b573b27382735273217375a1b37182703270a187b1a5b394b194a173817380739143b57143717031b490) = box27688_7_gram35_run0 :=
  box27688_7_gram35_run0_eq

def box27688_7_gram35 : Tree 12 := .close 25 0xa152a251a28752b6b573b27382735273217375a1b37182703270a187b1a5b394b194a173817380739143b57143717031b490
private theorem box27688_7_gram35_checked : box27688_7_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box27688_7_gram35_run (by decide +kernel)

private def box27688_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram34_right.bind (run row27688Orientation.signs 15 0x52b6b573b273527375a1b37153713270a187b3948173758143717031b490))).map Grid.toRows)
private def box27688_7_gram36_run0 : Option (Grid 12) := box27688_7_gram36_run0Rows.map Grid.ofRows
private theorem box27688_7_gram36_run0_eq : (box27688_7_gram34_right.bind (run row27688Orientation.signs 15 0x52b6b573b273527375a1b37153713270a187b3948173758143717031b490)) = box27688_7_gram36_run0 := by decide +kernel

private theorem box27688_7_gram36_run : box27688_7_gram34_right.bind (run row27688Orientation.signs 15 0x52b6b573b273527375a1b37153713270a187b3948173758143717031b490) = box27688_7_gram36_run0 :=
  box27688_7_gram36_run0_eq

def box27688_7_gram36 : Tree 12 := .close 15 0x52b6b573b273527375a1b37153713270a187b3948173758143717031b490
private theorem box27688_7_gram36_checked : box27688_7_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram36_run (by decide +kernel)

def box27688_7_gram34 : Tree 12 := .split 41 0xb173b073b371b1a5b394b173b490b394b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b073b571b371b1a5b573b173b371b1a5a1734031a387a187b493b57343717031 1 7 (-84945490789442) box27688_7_gram35 box27688_7_gram36
private theorem box27688_7_gram34_checked : box27688_7_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram34_run box27688_7_gram34_left_eq box27688_7_gram34_right_eq box27688_7_gram35_checked box27688_7_gram36_checked

private def box27688_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram33_right.bind (run row27688Orientation.signs 22 0x43b9b475b375b5627532547152b6b26575a3b573b27352735371b3a9b37575a3a973b5733270a38743717031))).map Grid.toRows)
private def box27688_7_gram37_run0 : Option (Grid 12) := box27688_7_gram37_run0Rows.map Grid.ofRows
private theorem box27688_7_gram37_run0_eq : (box27688_7_gram33_right.bind (run row27688Orientation.signs 22 0x43b9b475b375b5627532547152b6b26575a3b573b27352735371b3a9b37575a3a973b5733270a38743717031)) = box27688_7_gram37_run0 := by decide +kernel

private theorem box27688_7_gram37_run : box27688_7_gram33_right.bind (run row27688Orientation.signs 22 0x43b9b475b375b5627532547152b6b26575a3b573b27352735371b3a9b37575a3a973b5733270a38743717031) = box27688_7_gram37_run0 :=
  box27688_7_gram37_run0_eq

def box27688_7_gram37 : Tree 12 := .close 22 0x43b9b475b375b5627532547152b6b26575a3b573b27352735371b3a9b37575a3a973b5733270a38743717031
private theorem box27688_7_gram37_checked : box27688_7_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram37_run (by decide +kernel)

def box27688_7_gram33 : Tree 12 := .split 4 0xb0a7a08780737031 3 7 (30797353883373) box27688_7_gram34 box27688_7_gram37
private theorem box27688_7_gram33_checked : box27688_7_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram33_run box27688_7_gram33_left_eq box27688_7_gram33_right_eq box27688_7_gram34_checked box27688_7_gram37_checked

private def box27688_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram32_right.bind (run row27688Orientation.signs 17 0xa940b175b173a47153714031b0a7a187a087b375b175b493b5738073758143717031))).map Grid.toRows)
private def box27688_7_gram38_run0 : Option (Grid 12) := box27688_7_gram38_run0Rows.map Grid.ofRows
private theorem box27688_7_gram38_run0_eq : (box27688_7_gram32_right.bind (run row27688Orientation.signs 17 0xa940b175b173a47153714031b0a7a187a087b375b175b493b5738073758143717031)) = box27688_7_gram38_run0 := by decide +kernel

private theorem box27688_7_gram38_run : box27688_7_gram32_right.bind (run row27688Orientation.signs 17 0xa940b175b173a47153714031b0a7a187a087b375b175b493b5738073758143717031) = box27688_7_gram38_run0 :=
  box27688_7_gram38_run0_eq

private def box27688_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram38_run0 0 0 3 7 (30797353883373) false).map Grid.toRows)
private def box27688_7_gram38_left : Option (Grid 12) := box27688_7_gram38_leftRows.map Grid.ofRows
private theorem box27688_7_gram38_left_eq : splitChild? row27688Orientation.signs box27688_7_gram38_run0 0 0 3 7 (30797353883373) false = box27688_7_gram38_left := by decide +kernel

private def box27688_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram38_run0 0 0 3 7 (30797353883373) true).map Grid.toRows)
private def box27688_7_gram38_right : Option (Grid 12) := box27688_7_gram38_rightRows.map Grid.ofRows
private theorem box27688_7_gram38_right_eq : splitChild? row27688Orientation.signs box27688_7_gram38_run0 0 0 3 7 (30797353883373) true = box27688_7_gram38_right := by decide +kernel

private def box27688_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram38_left.bind (run row27688Orientation.signs 23 0xa1757532537152b6b573b2737532b37152b6b1a5b394b573b273b173a173b4903270a387b073b371537143717031))).map Grid.toRows)
private def box27688_7_gram39_run0 : Option (Grid 12) := box27688_7_gram39_run0Rows.map Grid.ofRows
private theorem box27688_7_gram39_run0_eq : (box27688_7_gram38_left.bind (run row27688Orientation.signs 23 0xa1757532537152b6b573b2737532b37152b6b1a5b394b573b273b173a173b4903270a387b073b371537143717031)) = box27688_7_gram39_run0 := by decide +kernel

private theorem box27688_7_gram39_run : box27688_7_gram38_left.bind (run row27688Orientation.signs 23 0xa1757532537152b6b573b2737532b37152b6b1a5b394b573b273b173a173b4903270a387b073b371537143717031) = box27688_7_gram39_run0 :=
  box27688_7_gram39_run0_eq

def box27688_7_gram39 : Tree 12 := .close 23 0xa1757532537152b6b573b2737532b37152b6b1a5b394b573b273b173a173b4903270a387b073b371537143717031
private theorem box27688_7_gram39_checked : box27688_7_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box27688_7_gram39_run (by decide +kernel)

private def box27688_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram38_right.bind (run row27688Orientation.signs 9 0x753252b675a3b573b2733270b3a9a3877031))).map Grid.toRows)
private def box27688_7_gram40_run0 : Option (Grid 12) := box27688_7_gram40_run0Rows.map Grid.ofRows
private theorem box27688_7_gram40_run0_eq : (box27688_7_gram38_right.bind (run row27688Orientation.signs 9 0x753252b675a3b573b2733270b3a9a3877031)) = box27688_7_gram40_run0 := by decide +kernel

private theorem box27688_7_gram40_run : box27688_7_gram38_right.bind (run row27688Orientation.signs 9 0x753252b675a3b573b2733270b3a9a3877031) = box27688_7_gram40_run0 :=
  box27688_7_gram40_run0_eq

def box27688_7_gram40 : Tree 12 := .close 9 0x753252b675a3b573b2733270b3a9a3877031
private theorem box27688_7_gram40_checked : box27688_7_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram40_run (by decide +kernel)

def box27688_7_gram38 : Tree 12 := .split 17 0xa940b175b173a47153714031b0a7a187a087b375b175b493b5738073758143717031 3 7 (30797353883373) box27688_7_gram39 box27688_7_gram40
private theorem box27688_7_gram38_checked : box27688_7_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box27688_7_gram38_run box27688_7_gram38_left_eq box27688_7_gram38_right_eq box27688_7_gram39_checked box27688_7_gram40_checked

def box27688_7_gram32 : Tree 12 := .split 3 0xb37575a3a387 1 7 (-79145591760654) box27688_7_gram33 box27688_7_gram38
private theorem box27688_7_gram32_checked : box27688_7_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram32_run box27688_7_gram32_left_eq box27688_7_gram32_right_eq box27688_7_gram33_checked box27688_7_gram38_checked

private def box27688_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram31_right.bind (run row27688Orientation.signs 5 0xb573b3a975a3a973a387))).map Grid.toRows)
private def box27688_7_gram41_run0 : Option (Grid 12) := box27688_7_gram41_run0Rows.map Grid.ofRows
private theorem box27688_7_gram41_run0_eq : (box27688_7_gram31_right.bind (run row27688Orientation.signs 5 0xb573b3a975a3a973a387)) = box27688_7_gram41_run0 := by decide +kernel

private theorem box27688_7_gram41_run : box27688_7_gram31_right.bind (run row27688Orientation.signs 5 0xb573b3a975a3a973a387) = box27688_7_gram41_run0 :=
  box27688_7_gram41_run0_eq

private def box27688_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram41_run0 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27688_7_gram41_left : Option (Grid 12) := box27688_7_gram41_leftRows.map Grid.ofRows
private theorem box27688_7_gram41_left_eq : splitChild? row27688Orientation.signs box27688_7_gram41_run0 0 0 1 7 (-79145591760654) false = box27688_7_gram41_left := by decide +kernel

private def box27688_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram41_run0 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27688_7_gram41_right : Option (Grid 12) := box27688_7_gram41_rightRows.map Grid.ofRows
private theorem box27688_7_gram41_right_eq : splitChild? row27688Orientation.signs box27688_7_gram41_run0 0 0 1 7 (-79145591760654) true = box27688_7_gram41_right := by decide +kernel

private def box27688_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram41_left.bind (run row27688Orientation.signs 2 0xb3757031))).map Grid.toRows)
private def box27688_7_gram42_run0 : Option (Grid 12) := box27688_7_gram42_run0Rows.map Grid.ofRows
private theorem box27688_7_gram42_run0_eq : (box27688_7_gram41_left.bind (run row27688Orientation.signs 2 0xb3757031)) = box27688_7_gram42_run0 := by decide +kernel

private theorem box27688_7_gram42_run : box27688_7_gram41_left.bind (run row27688Orientation.signs 2 0xb3757031) = box27688_7_gram42_run0 :=
  box27688_7_gram42_run0_eq

private def box27688_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram42_run0 0 0 3 7 (50098858704559) false).map Grid.toRows)
private def box27688_7_gram42_left : Option (Grid 12) := box27688_7_gram42_leftRows.map Grid.ofRows
private theorem box27688_7_gram42_left_eq : splitChild? row27688Orientation.signs box27688_7_gram42_run0 0 0 3 7 (50098858704559) false = box27688_7_gram42_left := by decide +kernel

private def box27688_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram42_run0 0 0 3 7 (50098858704559) true).map Grid.toRows)
private def box27688_7_gram42_right : Option (Grid 12) := box27688_7_gram42_rightRows.map Grid.ofRows
private theorem box27688_7_gram42_right_eq : splitChild? row27688Orientation.signs box27688_7_gram42_run0 0 0 3 7 (50098858704559) true = box27688_7_gram42_right := by decide +kernel

private def box27688_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram42_left.bind (run row27688Orientation.signs 6 0x52b6b573b273527332707031))).map Grid.toRows)
private def box27688_7_gram43_run0 : Option (Grid 12) := box27688_7_gram43_run0Rows.map Grid.ofRows
private theorem box27688_7_gram43_run0_eq : (box27688_7_gram42_left.bind (run row27688Orientation.signs 6 0x52b6b573b273527332707031)) = box27688_7_gram43_run0 := by decide +kernel

private theorem box27688_7_gram43_run : box27688_7_gram42_left.bind (run row27688Orientation.signs 6 0x52b6b573b273527332707031) = box27688_7_gram43_run0 :=
  box27688_7_gram43_run0_eq

def box27688_7_gram43 : Tree 12 := .close 6 0x52b6b573b273527332707031
private theorem box27688_7_gram43_checked : box27688_7_gram43.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box27688_7_gram43_run (by decide +kernel)

private def box27688_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram42_right.bind (run row27688Orientation.signs 17 0x217575a352a3a2732173753253713270a38752b675a3b573b2735273537170313270))).map Grid.toRows)
private def box27688_7_gram44_run0 : Option (Grid 12) := box27688_7_gram44_run0Rows.map Grid.ofRows
private theorem box27688_7_gram44_run0_eq : (box27688_7_gram42_right.bind (run row27688Orientation.signs 17 0x217575a352a3a2732173753253713270a38752b675a3b573b2735273537170313270)) = box27688_7_gram44_run0 := by decide +kernel

private theorem box27688_7_gram44_run : box27688_7_gram42_right.bind (run row27688Orientation.signs 17 0x217575a352a3a2732173753253713270a38752b675a3b573b2735273537170313270) = box27688_7_gram44_run0 :=
  box27688_7_gram44_run0_eq

def box27688_7_gram44 : Tree 12 := .close 17 0x217575a352a3a2732173753253713270a38752b675a3b573b2735273537170313270
private theorem box27688_7_gram44_checked : box27688_7_gram44.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram44_run (by decide +kernel)

def box27688_7_gram42 : Tree 12 := .split 2 0xb3757031 3 7 (50098858704559) box27688_7_gram43 box27688_7_gram44
private theorem box27688_7_gram42_checked : box27688_7_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram42_run box27688_7_gram42_left_eq box27688_7_gram42_right_eq box27688_7_gram43_checked box27688_7_gram44_checked

private def box27688_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram41_right.bind (run row27688Orientation.signs 27 0x43b9b475b375b5625471b27121a5b175a175b265753252b6b573b273a2735273b17321733270a187b375b17575a38173537143717031))).map Grid.toRows)
private def box27688_7_gram45_run0 : Option (Grid 12) := box27688_7_gram45_run0Rows.map Grid.ofRows
private theorem box27688_7_gram45_run0_eq : (box27688_7_gram41_right.bind (run row27688Orientation.signs 27 0x43b9b475b375b5625471b27121a5b175a175b265753252b6b573b273a2735273b17321733270a187b375b17575a38173537143717031)) = box27688_7_gram45_run0 := by decide +kernel

private theorem box27688_7_gram45_run : box27688_7_gram41_right.bind (run row27688Orientation.signs 27 0x43b9b475b375b5625471b27121a5b175a175b265753252b6b573b273a2735273b17321733270a187b375b17575a38173537143717031) = box27688_7_gram45_run0 :=
  box27688_7_gram45_run0_eq

def box27688_7_gram45 : Tree 12 := .close 27 0x43b9b475b375b5625471b27121a5b175a175b265753252b6b573b273a2735273b17321733270a187b375b17575a38173537143717031
private theorem box27688_7_gram45_checked : box27688_7_gram45.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram45_run (by decide +kernel)

def box27688_7_gram41 : Tree 12 := .split 5 0xb573b3a975a3a973a387 1 7 (-79145591760654) box27688_7_gram42 box27688_7_gram45
private theorem box27688_7_gram41_checked : box27688_7_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box27688_7_gram41_run box27688_7_gram41_left_eq box27688_7_gram41_right_eq box27688_7_gram42_checked box27688_7_gram45_checked

def box27688_7_gram31 : Tree 12 := .split 1 0x7541 3 7 (40448106293966) box27688_7_gram32 box27688_7_gram41
private theorem box27688_7_gram31_checked : box27688_7_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_7_gram31_run box27688_7_gram31_left_eq box27688_7_gram31_right_eq box27688_7_gram32_checked box27688_7_gram41_checked

def box27688_7_gram19 : Tree 12 := .split 0 0x0 1 7 (-90745389818229) box27688_7_gram20 box27688_7_gram31
private theorem box27688_7_gram19_checked : box27688_7_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram19_run box27688_7_gram19_left_eq box27688_7_gram19_right_eq box27688_7_gram20_checked box27688_7_gram31_checked

private def box27688_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram18_right.bind (run row27688Orientation.signs 24 0x52b6b265b5a3b27352733250b3a7a3875387528752b6b3a573857583b573857382735031b3a7a3875387738575a3a387))).map Grid.toRows)
private def box27688_7_gram46_run0 : Option (Grid 12) := box27688_7_gram46_run0Rows.map Grid.ofRows
private theorem box27688_7_gram46_run0_eq : (box27688_7_gram18_right.bind (run row27688Orientation.signs 24 0x52b6b265b5a3b27352733250b3a7a3875387528752b6b3a573857583b573857382735031b3a7a3875387738575a3a387)) = box27688_7_gram46_run0 := by decide +kernel

private theorem box27688_7_gram46_run : box27688_7_gram18_right.bind (run row27688Orientation.signs 24 0x52b6b265b5a3b27352733250b3a7a3875387528752b6b3a573857583b573857382735031b3a7a3875387738575a3a387) = box27688_7_gram46_run0 :=
  box27688_7_gram46_run0_eq

def box27688_7_gram46 : Tree 12 := .close 24 0x52b6b265b5a3b27352733250b3a7a3875387528752b6b3a573857583b573857382735031b3a7a3875387738575a3a387
private theorem box27688_7_gram46_checked : box27688_7_gram46.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram46_run (by decide +kernel)

def box27688_7_gram18 : Tree 12 := .split 1 0x8271 3 7 (59749611115153) box27688_7_gram19 box27688_7_gram46
private theorem box27688_7_gram18_checked : box27688_7_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram18_run box27688_7_gram18_left_eq box27688_7_gram18_right_eq box27688_7_gram19_checked box27688_7_gram46_checked

private def box27688_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram17_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_7_gram47_run0 : Option (Grid 12) := box27688_7_gram47_run0Rows.map Grid.ofRows
private theorem box27688_7_gram47_run0_eq : (box27688_7_gram17_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_7_gram47_run0 := by decide +kernel

private theorem box27688_7_gram47_run : box27688_7_gram17_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_7_gram47_run0 :=
  box27688_7_gram47_run0_eq

private def box27688_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram47_run0 0 0 3 7 (55805526217153) false).map Grid.toRows)
private def box27688_7_gram47_left : Option (Grid 12) := box27688_7_gram47_leftRows.map Grid.ofRows
private theorem box27688_7_gram47_left_eq : splitChild? row27688Orientation.signs box27688_7_gram47_run0 0 0 3 7 (55805526217153) false = box27688_7_gram47_left := by decide +kernel

private def box27688_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram47_run0 0 0 3 7 (55805526217153) true).map Grid.toRows)
private def box27688_7_gram47_right : Option (Grid 12) := box27688_7_gram47_rightRows.map Grid.ofRows
private theorem box27688_7_gram47_right_eq : splitChild? row27688Orientation.signs box27688_7_gram47_run0 0 0 3 7 (55805526217153) true = box27688_7_gram47_right := by decide +kernel

private def box27688_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram47_left.bind (run row27688Orientation.signs 5 0x32702130703232707031))).map Grid.toRows)
private def box27688_7_gram48_run0 : Option (Grid 12) := box27688_7_gram48_run0Rows.map Grid.ofRows
private theorem box27688_7_gram48_run0_eq : (box27688_7_gram47_left.bind (run row27688Orientation.signs 5 0x32702130703232707031)) = box27688_7_gram48_run0 := by decide +kernel

private theorem box27688_7_gram48_run : box27688_7_gram47_left.bind (run row27688Orientation.signs 5 0x32702130703232707031) = box27688_7_gram48_run0 :=
  box27688_7_gram48_run0_eq

private def box27688_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram48_run0 0 0 1 7 (-44346197587930) false).map Grid.toRows)
private def box27688_7_gram48_left : Option (Grid 12) := box27688_7_gram48_leftRows.map Grid.ofRows
private theorem box27688_7_gram48_left_eq : splitChild? row27688Orientation.signs box27688_7_gram48_run0 0 0 1 7 (-44346197587930) false = box27688_7_gram48_left := by decide +kernel

private def box27688_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram48_run0 0 0 1 7 (-44346197587930) true).map Grid.toRows)
private def box27688_7_gram48_right : Option (Grid 12) := box27688_7_gram48_rightRows.map Grid.ofRows
private theorem box27688_7_gram48_right_eq : splitChild? row27688Orientation.signs box27688_7_gram48_run0 0 0 1 7 (-44346197587930) true = box27688_7_gram48_right := by decide +kernel

private def box27688_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram48_left.bind (run row27688Orientation.signs 11 0x2130327070515083a4715371a1874375807375817031))).map Grid.toRows)
private def box27688_7_gram49_run0 : Option (Grid 12) := box27688_7_gram49_run0Rows.map Grid.ofRows
private theorem box27688_7_gram49_run0_eq : (box27688_7_gram48_left.bind (run row27688Orientation.signs 11 0x2130327070515083a4715371a1874375807375817031)) = box27688_7_gram49_run0 := by decide +kernel

private theorem box27688_7_gram49_run : box27688_7_gram48_left.bind (run row27688Orientation.signs 11 0x2130327070515083a4715371a1874375807375817031) = box27688_7_gram49_run0 :=
  box27688_7_gram49_run0_eq

private def box27688_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram49_run0 0 0 3 7 (38476063844966) false).map Grid.toRows)
private def box27688_7_gram49_left : Option (Grid 12) := box27688_7_gram49_leftRows.map Grid.ofRows
private theorem box27688_7_gram49_left_eq : splitChild? row27688Orientation.signs box27688_7_gram49_run0 0 0 3 7 (38476063844966) false = box27688_7_gram49_left := by decide +kernel

private def box27688_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_7_gram49_run0 0 0 3 7 (38476063844966) true).map Grid.toRows)
private def box27688_7_gram49_right : Option (Grid 12) := box27688_7_gram49_rightRows.map Grid.ofRows
private theorem box27688_7_gram49_right_eq : splitChild? row27688Orientation.signs box27688_7_gram49_run0 0 0 3 7 (38476063844966) true = box27688_7_gram49_right := by decide +kernel

private def box27688_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram49_left.bind (run row27688Orientation.signs 31 0x71a881a7a18771a5a17575327581537185a752b6b2737532321052b6b2735273217321303210b573217321303210b375b573217321303210217353713270))).map Grid.toRows)
private def box27688_7_gram50_run0 : Option (Grid 12) := box27688_7_gram50_run0Rows.map Grid.ofRows
private theorem box27688_7_gram50_run0_eq : (box27688_7_gram49_left.bind (run row27688Orientation.signs 31 0x71a881a7a18771a5a17575327581537185a752b6b2737532321052b6b2735273217321303210b573217321303210b375b573217321303210217353713270)) = box27688_7_gram50_run0 := by decide +kernel

private theorem box27688_7_gram50_run : box27688_7_gram49_left.bind (run row27688Orientation.signs 31 0x71a881a7a18771a5a17575327581537185a752b6b2737532321052b6b2735273217321303210b573217321303210b375b573217321303210217353713270) = box27688_7_gram50_run0 :=
  box27688_7_gram50_run0_eq

def box27688_7_gram50 : Tree 12 := .close 31 0x71a881a7a18771a5a17575327581537185a752b6b2737532321052b6b2735273217321303210b573217321303210b375b573217321303210217353713270
private theorem box27688_7_gram50_checked : box27688_7_gram50.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box27688_7_gram50_run (by decide +kernel)

private def box27688_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram49_right.bind (run row27688Orientation.signs 29 0x32a7a375327575a3a25353727532537152b6b573b2733270b3a9b37575a3b573527353717051a94075a3a0734031327043a7a387a08743717031))).map Grid.toRows)
private def box27688_7_gram51_run0 : Option (Grid 12) := box27688_7_gram51_run0Rows.map Grid.ofRows
private theorem box27688_7_gram51_run0_eq : (box27688_7_gram49_right.bind (run row27688Orientation.signs 29 0x32a7a375327575a3a25353727532537152b6b573b2733270b3a9b37575a3b573527353717051a94075a3a0734031327043a7a387a08743717031)) = box27688_7_gram51_run0 := by decide +kernel

private theorem box27688_7_gram51_run : box27688_7_gram49_right.bind (run row27688Orientation.signs 29 0x32a7a375327575a3a25353727532537152b6b573b2733270b3a9b37575a3b573527353717051a94075a3a0734031327043a7a387a08743717031) = box27688_7_gram51_run0 :=
  box27688_7_gram51_run0_eq

def box27688_7_gram51 : Tree 12 := .close 29 0x32a7a375327575a3a25353727532537152b6b573b2733270b3a9b37575a3b573527353717051a94075a3a0734031327043a7a387a08743717031
private theorem box27688_7_gram51_checked : box27688_7_gram51.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram51_run (by decide +kernel)

def box27688_7_gram49 : Tree 12 := .split 11 0x2130327070515083a4715371a1874375807375817031 3 7 (38476063844966) box27688_7_gram50 box27688_7_gram51
private theorem box27688_7_gram49_checked : box27688_7_gram49.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram49_run box27688_7_gram49_left_eq box27688_7_gram49_right_eq box27688_7_gram50_checked box27688_7_gram51_checked

private def box27688_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram48_right.bind (run row27688Orientation.signs 14 0x52b65273b5715371b27121303210b1a7a1877185b174217375818571))).map Grid.toRows)
private def box27688_7_gram52_run0 : Option (Grid 12) := box27688_7_gram52_run0Rows.map Grid.ofRows
private theorem box27688_7_gram52_run0_eq : (box27688_7_gram48_right.bind (run row27688Orientation.signs 14 0x52b65273b5715371b27121303210b1a7a1877185b174217375818571)) = box27688_7_gram52_run0 := by decide +kernel

private theorem box27688_7_gram52_run : box27688_7_gram48_right.bind (run row27688Orientation.signs 14 0x52b65273b5715371b27121303210b1a7a1877185b174217375818571) = box27688_7_gram52_run0 :=
  box27688_7_gram52_run0_eq

def box27688_7_gram52 : Tree 12 := .close 14 0x52b65273b5715371b27121303210b1a7a1877185b174217375818571
private theorem box27688_7_gram52_checked : box27688_7_gram52.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram52_run (by decide +kernel)

def box27688_7_gram48 : Tree 12 := .split 5 0x32702130703232707031 1 7 (-44346197587930) box27688_7_gram49 box27688_7_gram52
private theorem box27688_7_gram48_checked : box27688_7_gram48.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram48_run box27688_7_gram48_left_eq box27688_7_gram48_right_eq box27688_7_gram49_checked box27688_7_gram52_checked

private def box27688_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram47_right.bind (run row27688Orientation.signs 31 0x521021b752b6b265b573b2735273b17350313270b3a7a387538752b6b3a57385b175b5a37583b5738573705170315031b3a7a3875387738575a3a3877385))).map Grid.toRows)
private def box27688_7_gram53_run0 : Option (Grid 12) := box27688_7_gram53_run0Rows.map Grid.ofRows
private theorem box27688_7_gram53_run0_eq : (box27688_7_gram47_right.bind (run row27688Orientation.signs 31 0x521021b752b6b265b573b2735273b17350313270b3a7a387538752b6b3a57385b175b5a37583b5738573705170315031b3a7a3875387738575a3a3877385)) = box27688_7_gram53_run0 := by decide +kernel

private theorem box27688_7_gram53_run : box27688_7_gram47_right.bind (run row27688Orientation.signs 31 0x521021b752b6b265b573b2735273b17350313270b3a7a387538752b6b3a57385b175b5a37583b5738573705170315031b3a7a3875387738575a3a3877385) = box27688_7_gram53_run0 :=
  box27688_7_gram53_run0_eq

def box27688_7_gram53 : Tree 12 := .close 31 0x521021b752b6b265b573b2735273b17350313270b3a7a387538752b6b3a57385b175b5a37583b5738573705170315031b3a7a3875387738575a3a3877385
private theorem box27688_7_gram53_checked : box27688_7_gram53.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram53_run (by decide +kernel)

def box27688_7_gram47 : Tree 12 := .split 1 0x7541 3 7 (55805526217153) box27688_7_gram48 box27688_7_gram53
private theorem box27688_7_gram47_checked : box27688_7_gram47.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_7_gram47_run box27688_7_gram47_left_eq box27688_7_gram47_right_eq box27688_7_gram48_checked box27688_7_gram53_checked

def box27688_7_gram17 : Tree 12 := .split 0 0x0 1 7 (-67545793703079) box27688_7_gram18 box27688_7_gram47
private theorem box27688_7_gram17_checked : box27688_7_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_7_gram17_run box27688_7_gram17_left_eq box27688_7_gram17_right_eq box27688_7_gram18_checked box27688_7_gram47_checked

private def box27688_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_7_gram16_right.bind (run row27688Orientation.signs 6 0x207575a352a3758373a8a387))).map Grid.toRows)
private def box27688_7_gram54_run0 : Option (Grid 12) := box27688_7_gram54_run0Rows.map Grid.ofRows
private theorem box27688_7_gram54_run0_eq : (box27688_7_gram16_right.bind (run row27688Orientation.signs 6 0x207575a352a3758373a8a387)) = box27688_7_gram54_run0 := by decide +kernel

private theorem box27688_7_gram54_run : box27688_7_gram16_right.bind (run row27688Orientation.signs 6 0x207575a352a3758373a8a387) = box27688_7_gram54_run0 :=
  box27688_7_gram54_run0_eq

def box27688_7_gram54 : Tree 12 := .close 6 0x207575a352a3758373a8a387
private theorem box27688_7_gram54_checked : box27688_7_gram54.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box27688_7_gram54_run (by decide +kernel)

def box27688_7_gram16 : Tree 12 := .split 1 0x7541 3 7 (98352620757526) box27688_7_gram17 box27688_7_gram54
private theorem box27688_7_gram16_checked : box27688_7_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_7_gram16_run box27688_7_gram16_left_eq box27688_7_gram16_right_eq box27688_7_gram17_checked box27688_7_gram54_checked

def box27688_7_gram0 : Tree 12 := .split 11 0x321073a896b7b276438597b4508476b2548121303210 1 7 (-113944985933378) box27688_7_gram1 box27688_7_gram16
private theorem box27688_7_gram0_checked : box27688_7_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_7_start = true :=
  Tree.checkToFrom_split_eq box27688_7_gram0_run box27688_7_gram0_left_eq box27688_7_gram0_right_eq box27688_7_gram1_checked box27688_7_gram16_checked

def box27688_7 : CoherenceTree 12 := .box box27688_7_gram0

theorem box27688_7_checked : box27688_7.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27688_7_gram0)
    box27688_7_start_eq box27688_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
