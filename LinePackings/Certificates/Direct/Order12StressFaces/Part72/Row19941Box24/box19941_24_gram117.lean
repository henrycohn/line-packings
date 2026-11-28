module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram117_run : box19941_24_gram79_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram79_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram79_right

private def box19941_24_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram79_right 0 0 3 11 (-128860601135486) false).map Grid.toRows)
private def box19941_24_gram117_left : Option (Grid 12) := box19941_24_gram117_leftRows.map Grid.ofRows
private theorem box19941_24_gram117_left_eq : splitChild? row19941Orientation.signs box19941_24_gram79_right 0 0 3 11 (-128860601135486) false = box19941_24_gram117_left := by decide +kernel

private def box19941_24_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram79_right 0 0 3 11 (-128860601135486) true).map Grid.toRows)
private def box19941_24_gram117_right : Option (Grid 12) := box19941_24_gram117_rightRows.map Grid.ofRows
private theorem box19941_24_gram117_right_eq : splitChild? row19941Orientation.signs box19941_24_gram79_right 0 0 3 11 (-128860601135486) true = box19941_24_gram117_right := by decide +kernel

private def box19941_24_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram117_left.bind (run row19941Orientation.signs 4 0x8173708187b381b3))).map Grid.toRows)
private def box19941_24_gram118_run0 : Option (Grid 12) := box19941_24_gram118_run0Rows.map Grid.ofRows
private theorem box19941_24_gram118_run0_eq : (box19941_24_gram117_left.bind (run row19941Orientation.signs 4 0x8173708187b381b3)) = box19941_24_gram118_run0 := by decide +kernel

private theorem box19941_24_gram118_run : box19941_24_gram117_left.bind (run row19941Orientation.signs 4 0x8173708187b381b3) = box19941_24_gram118_run0 :=
  box19941_24_gram118_run0_eq

private def box19941_24_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram118_run0 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram118_left : Option (Grid 12) := box19941_24_gram118_leftRows.map Grid.ofRows
private theorem box19941_24_gram118_left_eq : splitChild? row19941Orientation.signs box19941_24_gram118_run0 0 0 1 11 (60678974701466) false = box19941_24_gram118_left := by decide +kernel

private def box19941_24_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram118_run0 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram118_right : Option (Grid 12) := box19941_24_gram118_rightRows.map Grid.ofRows
private theorem box19941_24_gram118_right_eq : splitChild? row19941Orientation.signs box19941_24_gram118_run0 0 0 1 11 (60678974701466) true = box19941_24_gram118_right := by decide +kernel

private def box19941_24_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram118_left.bind (run row19941Orientation.signs 13 0x65326320605250b1b0736571703171baa1b4b652b251b731b031))).map Grid.toRows)
private def box19941_24_gram119_run0 : Option (Grid 12) := box19941_24_gram119_run0Rows.map Grid.ofRows
private theorem box19941_24_gram119_run0_eq : (box19941_24_gram118_left.bind (run row19941Orientation.signs 13 0x65326320605250b1b0736571703171baa1b4b652b251b731b031)) = box19941_24_gram119_run0 := by decide +kernel

private theorem box19941_24_gram119_run : box19941_24_gram118_left.bind (run row19941Orientation.signs 13 0x65326320605250b1b0736571703171baa1b4b652b251b731b031) = box19941_24_gram119_run0 :=
  box19941_24_gram119_run0_eq

private def box19941_24_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram119_run0 0 0 4 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram119_left : Option (Grid 12) := box19941_24_gram119_leftRows.map Grid.ofRows
private theorem box19941_24_gram119_left_eq : splitChild? row19941Orientation.signs box19941_24_gram119_run0 0 0 4 11 (60678974701466) false = box19941_24_gram119_left := by decide +kernel

private def box19941_24_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram119_run0 0 0 4 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram119_right : Option (Grid 12) := box19941_24_gram119_rightRows.map Grid.ofRows
private theorem box19941_24_gram119_right_eq : splitChild? row19941Orientation.signs box19941_24_gram119_run0 0 0 4 11 (60678974701466) true = box19941_24_gram119_right := by decide +kernel

private def box19941_24_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram119_left.bind (run row19941Orientation.signs 5 0xb671a67171baa1b454b1))).map Grid.toRows)
private def box19941_24_gram120_run0 : Option (Grid 12) := box19941_24_gram120_run0Rows.map Grid.ofRows
private theorem box19941_24_gram120_run0_eq : (box19941_24_gram119_left.bind (run row19941Orientation.signs 5 0xb671a67171baa1b454b1)) = box19941_24_gram120_run0 := by decide +kernel

private theorem box19941_24_gram120_run : box19941_24_gram119_left.bind (run row19941Orientation.signs 5 0xb671a67171baa1b454b1) = box19941_24_gram120_run0 :=
  box19941_24_gram120_run0_eq

private def box19941_24_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram120_run0 0 0 3 11 (-134542403338321) false).map Grid.toRows)
private def box19941_24_gram120_left : Option (Grid 12) := box19941_24_gram120_leftRows.map Grid.ofRows
private theorem box19941_24_gram120_left_eq : splitChild? row19941Orientation.signs box19941_24_gram120_run0 0 0 3 11 (-134542403338321) false = box19941_24_gram120_left := by decide +kernel

private def box19941_24_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram120_run0 0 0 3 11 (-134542403338321) true).map Grid.toRows)
private def box19941_24_gram120_right : Option (Grid 12) := box19941_24_gram120_rightRows.map Grid.ofRows
private theorem box19941_24_gram120_right_eq : splitChild? row19941Orientation.signs box19941_24_gram120_run0 0 0 3 11 (-134542403338321) true = box19941_24_gram120_right := by decide +kernel

private def box19941_24_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram120_left.bind (run row19941Orientation.signs 18 0x64b060b484b08073605250b140b1b6717031612071ba60b487b3b07340b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram121_run0 : Option (Grid 12) := box19941_24_gram121_run0Rows.map Grid.ofRows
private theorem box19941_24_gram121_run0_eq : (box19941_24_gram120_left.bind (run row19941Orientation.signs 18 0x64b060b484b08073605250b140b1b6717031612071ba60b487b3b07340b1b671b731b031)) = box19941_24_gram121_run0 := by decide +kernel

private theorem box19941_24_gram121_run : box19941_24_gram120_left.bind (run row19941Orientation.signs 18 0x64b060b484b08073605250b140b1b6717031612071ba60b487b3b07340b1b671b731b031) = box19941_24_gram121_run0 :=
  box19941_24_gram121_run0_eq

private def box19941_24_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram121_run0 0 0 1 11 (54997172498631) false).map Grid.toRows)
private def box19941_24_gram121_left : Option (Grid 12) := box19941_24_gram121_leftRows.map Grid.ofRows
private theorem box19941_24_gram121_left_eq : splitChild? row19941Orientation.signs box19941_24_gram121_run0 0 0 1 11 (54997172498631) false = box19941_24_gram121_left := by decide +kernel

private def box19941_24_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram121_run0 0 0 1 11 (54997172498631) true).map Grid.toRows)
private def box19941_24_gram121_right : Option (Grid 12) := box19941_24_gram121_rightRows.map Grid.ofRows
private theorem box19941_24_gram121_right_eq : splitChild? row19941Orientation.signs box19941_24_gram121_run0 0 0 1 11 (54997172498631) true = box19941_24_gram121_right := by decide +kernel

private def box19941_24_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram121_left.bind (run row19941Orientation.signs 25 0x653265b163b1b67161b0b680b640321071baa1b461b4869480b32153b6526052653253b150b140b1b671b251b731b0316370))).map Grid.toRows)
private def box19941_24_gram122_run0 : Option (Grid 12) := box19941_24_gram122_run0Rows.map Grid.ofRows
private theorem box19941_24_gram122_run0_eq : (box19941_24_gram121_left.bind (run row19941Orientation.signs 25 0x653265b163b1b67161b0b680b640321071baa1b461b4869480b32153b6526052653253b150b140b1b671b251b731b0316370)) = box19941_24_gram122_run0 := by decide +kernel

private theorem box19941_24_gram122_run : box19941_24_gram121_left.bind (run row19941Orientation.signs 25 0x653265b163b1b67161b0b680b640321071baa1b461b4869480b32153b6526052653253b150b140b1b671b251b731b0316370) = box19941_24_gram122_run0 :=
  box19941_24_gram122_run0_eq

def box19941_24_gram122 : Tree 12 := .close 25 0x653265b163b1b67161b0b680b640321071baa1b461b4869480b32153b6526052653253b150b140b1b671b251b731b0316370
private theorem box19941_24_gram122_checked : box19941_24_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram122_run (by decide +kernel)

private def box19941_24_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram121_right.bind (run row19941Orientation.signs 31 0x8094906292719761726161b0b68061b460b4869491849764b67184b064b0612074ba71ba81b3b0732153b652605274b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_24_gram123_run0 : Option (Grid 12) := box19941_24_gram123_run0Rows.map Grid.ofRows
private theorem box19941_24_gram123_run0_eq : (box19941_24_gram121_right.bind (run row19941Orientation.signs 31 0x8094906292719761726161b0b68061b460b4869491849764b67184b064b0612074ba71ba81b3b0732153b652605274b153b150b140b1b671b251b731b031)) = box19941_24_gram123_run0 := by decide +kernel

private theorem box19941_24_gram123_run : box19941_24_gram121_right.bind (run row19941Orientation.signs 31 0x8094906292719761726161b0b68061b460b4869491849764b67184b064b0612074ba71ba81b3b0732153b652605274b153b150b140b1b671b251b731b031) = box19941_24_gram123_run0 :=
  box19941_24_gram123_run0_eq

def box19941_24_gram123 : Tree 12 := .close 31 0x8094906292719761726161b0b68061b460b4869491849764b67184b064b0612074ba71ba81b3b0732153b652605274b153b150b140b1b671b251b731b031
private theorem box19941_24_gram123_checked : box19941_24_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram123_run (by decide +kernel)

def box19941_24_gram121 : Tree 12 := .split 18 0x64b060b484b08073605250b140b1b6717031612071ba60b487b3b07340b1b671b731b031 1 11 (54997172498631) box19941_24_gram122 box19941_24_gram123
private theorem box19941_24_gram121_checked : box19941_24_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram121_run box19941_24_gram121_left_eq box19941_24_gram121_right_eq box19941_24_gram122_checked box19941_24_gram123_checked

private def box19941_24_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram120_right.bind (run row19941Orientation.signs 32 0x9084906490626052653264b160b1b6a1635184b061b0b68061b4869492436052653264b1b6a163519041803161b0b68042b5b26561b486949384918484b381b342536052653243b1b671635184b064b043b081b061b05310605250b140b1b031))).map Grid.toRows)
private def box19941_24_gram124_run0 : Option (Grid 12) := box19941_24_gram124_run0Rows.map Grid.ofRows
private theorem box19941_24_gram124_run0_eq : (box19941_24_gram120_right.bind (run row19941Orientation.signs 32 0x9084906490626052653264b160b1b6a1635184b061b0b68061b4869492436052653264b1b6a163519041803161b0b68042b5b26561b486949384918484b381b342536052653243b1b671635184b064b043b081b061b05310605250b140b1b031)) = box19941_24_gram124_run0 := by decide +kernel

private def box19941_24_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram124_run0.bind (run row19941Orientation.signs 16 0x9084906490626052653264b160b1b6a1635184b061b0b68061b4869492436052))).map Grid.toRows)
private def box19941_24_gram124_run32 : Option (Grid 12) := box19941_24_gram124_run32Rows.map Grid.ofRows
private theorem box19941_24_gram124_run32_eq : (box19941_24_gram124_run0.bind (run row19941Orientation.signs 16 0x9084906490626052653264b160b1b6a1635184b061b0b68061b4869492436052)) = box19941_24_gram124_run32 := by decide +kernel

private theorem box19941_24_gram124_run : box19941_24_gram120_right.bind (run row19941Orientation.signs 48 0x9084906490626052653264b160b1b6a1635184b061b0b68061b4869492436052653264b1b6a163519041803161b0b68042b5b26561b486949384918484b381b342536052653243b1b671635184b064b043b081b061b05310605250b140b1b031) = box19941_24_gram124_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x9084906490626052653264b160b1b6a1635184b061b0b68061b4869492436052653264b1b6a163519041803161b0b68042b5b26561b486949384918484b381b342536052653243b1b671635184b064b043b081b061b05310605250b140b1b031 box19941_24_gram124_run0_eq (box19941_24_gram124_run32_eq)

def box19941_24_gram124 : Tree 12 := .close 48 0x9084906490626052653264b160b1b6a1635184b061b0b68061b4869492436052653264b1b6a163519041803161b0b68042b5b26561b486949384918484b381b342536052653243b1b671635184b064b043b081b061b05310605250b140b1b031
private theorem box19941_24_gram124_checked : box19941_24_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram124_run (by decide +kernel)

def box19941_24_gram120 : Tree 12 := .split 5 0xb671a67171baa1b454b1 3 11 (-134542403338321) box19941_24_gram121 box19941_24_gram124
private theorem box19941_24_gram120_checked : box19941_24_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram119_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram120_run box19941_24_gram120_left_eq box19941_24_gram120_right_eq box19941_24_gram121_checked box19941_24_gram124_checked

private def box19941_24_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram119_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_24_gram125_run0 : Option (Grid 12) := box19941_24_gram125_run0Rows.map Grid.ofRows
private theorem box19941_24_gram125_run0_eq : (box19941_24_gram119_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71baa1b4)) = box19941_24_gram125_run0 := by decide +kernel

private theorem box19941_24_gram125_run : box19941_24_gram119_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71baa1b4) = box19941_24_gram125_run0 :=
  box19941_24_gram125_run0_eq

def box19941_24_gram125 : Tree 12 := .close 7 0xb7a474b1b7a1b74174ba71baa1b4
private theorem box19941_24_gram125_checked : box19941_24_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram119_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram125_run (by decide +kernel)

def box19941_24_gram119 : Tree 12 := .split 13 0x65326320605250b1b0736571703171baa1b4b652b251b731b031 4 11 (60678974701466) box19941_24_gram120 box19941_24_gram125
private theorem box19941_24_gram119_checked : box19941_24_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram118_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram119_run box19941_24_gram119_left_eq box19941_24_gram119_right_eq box19941_24_gram120_checked box19941_24_gram125_checked

private def box19941_24_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram118_right.bind (run row19941Orientation.signs 10 0xb073703171baa1b487b381b3b652b251b731b031))).map Grid.toRows)
private def box19941_24_gram126_run0 : Option (Grid 12) := box19941_24_gram126_run0Rows.map Grid.ofRows
private theorem box19941_24_gram126_run0_eq : (box19941_24_gram118_right.bind (run row19941Orientation.signs 10 0xb073703171baa1b487b381b3b652b251b731b031)) = box19941_24_gram126_run0 := by decide +kernel

private theorem box19941_24_gram126_run : box19941_24_gram118_right.bind (run row19941Orientation.signs 10 0xb073703171baa1b487b381b3b652b251b731b031) = box19941_24_gram126_run0 :=
  box19941_24_gram126_run0_eq

private def box19941_24_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram126_run0 0 0 4 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram126_left : Option (Grid 12) := box19941_24_gram126_leftRows.map Grid.ofRows
private theorem box19941_24_gram126_left_eq : splitChild? row19941Orientation.signs box19941_24_gram126_run0 0 0 4 11 (60678974701466) false = box19941_24_gram126_left := by decide +kernel

private def box19941_24_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram126_run0 0 0 4 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram126_right : Option (Grid 12) := box19941_24_gram126_rightRows.map Grid.ofRows
private theorem box19941_24_gram126_right_eq : splitChild? row19941Orientation.signs box19941_24_gram126_run0 0 0 4 11 (60678974701466) true = box19941_24_gram126_right := by decide +kernel

private def box19941_24_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram126_left.bind (run row19941Orientation.signs 7 0x918484b08073703171baa1b440b1))).map Grid.toRows)
private def box19941_24_gram127_run0 : Option (Grid 12) := box19941_24_gram127_run0Rows.map Grid.ofRows
private theorem box19941_24_gram127_run0_eq : (box19941_24_gram126_left.bind (run row19941Orientation.signs 7 0x918484b08073703171baa1b440b1)) = box19941_24_gram127_run0 := by decide +kernel

private theorem box19941_24_gram127_run : box19941_24_gram126_left.bind (run row19941Orientation.signs 7 0x918484b08073703171baa1b440b1) = box19941_24_gram127_run0 :=
  box19941_24_gram127_run0_eq

private def box19941_24_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram127_run0 0 0 1 11 (66360776904301) false).map Grid.toRows)
private def box19941_24_gram127_left : Option (Grid 12) := box19941_24_gram127_leftRows.map Grid.ofRows
private theorem box19941_24_gram127_left_eq : splitChild? row19941Orientation.signs box19941_24_gram127_run0 0 0 1 11 (66360776904301) false = box19941_24_gram127_left := by decide +kernel

private def box19941_24_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram127_run0 0 0 1 11 (66360776904301) true).map Grid.toRows)
private def box19941_24_gram127_right : Option (Grid 12) := box19941_24_gram127_rightRows.map Grid.ofRows
private theorem box19941_24_gram127_right_eq : splitChild? row19941Orientation.signs box19941_24_gram127_run0 0 0 1 11 (66360776904301) true = box19941_24_gram127_right := by decide +kernel

private def box19941_24_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram127_left.bind (run row19941Orientation.signs 32 0xb841849081308094906292b1b980b940b26560b4906292b1b671b9409076b26560b491849084615265329781b67184b063706120b6a760b49184807360526532a6b164b150b140b1b6719041703184b06370612071baa1b461b460b487b3b073605264b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_24_gram128_run0 : Option (Grid 12) := box19941_24_gram128_run0Rows.map Grid.ofRows
private theorem box19941_24_gram128_run0_eq : (box19941_24_gram127_left.bind (run row19941Orientation.signs 32 0xb841849081308094906292b1b980b940b26560b4906292b1b671b9409076b26560b491849084615265329781b67184b063706120b6a760b49184807360526532a6b164b150b140b1b6719041703184b06370612071baa1b461b460b487b3b073605264b150b140b1b671b251b731b031)) = box19941_24_gram128_run0 := by decide +kernel

private def box19941_24_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram128_run0.bind (run row19941Orientation.signs 24 0xb841849081308094906292b1b980b940b26560b4906292b1b671b9409076b26560b491849084615265329781b67184b0))).map Grid.toRows)
private def box19941_24_gram128_run32 : Option (Grid 12) := box19941_24_gram128_run32Rows.map Grid.ofRows
private theorem box19941_24_gram128_run32_eq : (box19941_24_gram128_run0.bind (run row19941Orientation.signs 24 0xb841849081308094906292b1b980b940b26560b4906292b1b671b9409076b26560b491849084615265329781b67184b0)) = box19941_24_gram128_run32 := by decide +kernel

private theorem box19941_24_gram128_run : box19941_24_gram127_left.bind (run row19941Orientation.signs 56 0xb841849081308094906292b1b980b940b26560b4906292b1b671b9409076b26560b491849084615265329781b67184b063706120b6a760b49184807360526532a6b164b150b140b1b6719041703184b06370612071baa1b461b460b487b3b073605264b150b140b1b671b251b731b031) = box19941_24_gram128_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0xb841849081308094906292b1b980b940b26560b4906292b1b671b9409076b26560b491849084615265329781b67184b063706120b6a760b49184807360526532a6b164b150b140b1b6719041703184b06370612071baa1b461b460b487b3b073605264b150b140b1b671b251b731b031 box19941_24_gram128_run0_eq (box19941_24_gram128_run32_eq)

def box19941_24_gram128 : Tree 12 := .close 56 0xb841849081308094906292b1b980b940b26560b4906292b1b671b9409076b26560b491849084615265329781b67184b063706120b6a760b49184807360526532a6b164b150b140b1b6719041703184b06370612071baa1b461b460b487b3b073605264b150b140b1b671b251b731b031
private theorem box19941_24_gram128_checked : box19941_24_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram127_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram128_run (by decide +kernel)

private def box19941_24_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram127_right.bind (run row19941Orientation.signs 32 0x8094906292719761726184b021306120321061b460b491848073725321536052653250b140b197819041753184b064b0637060b487b381b3b07353b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram129_run0 : Option (Grid 12) := box19941_24_gram129_run0Rows.map Grid.ofRows
private theorem box19941_24_gram129_run0_eq : (box19941_24_gram127_right.bind (run row19941Orientation.signs 32 0x8094906292719761726184b021306120321061b460b491848073725321536052653250b140b197819041753184b064b0637060b487b381b3b07353b1b671b731b031)) = box19941_24_gram129_run0 := by decide +kernel

private def box19941_24_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram129_run0.bind (run row19941Orientation.signs 1 0x8094))).map Grid.toRows)
private def box19941_24_gram129_run32 : Option (Grid 12) := box19941_24_gram129_run32Rows.map Grid.ofRows
private theorem box19941_24_gram129_run32_eq : (box19941_24_gram129_run0.bind (run row19941Orientation.signs 1 0x8094)) = box19941_24_gram129_run32 := by decide +kernel

private theorem box19941_24_gram129_run : box19941_24_gram127_right.bind (run row19941Orientation.signs 33 0x8094906292719761726184b021306120321061b460b491848073725321536052653250b140b197819041753184b064b0637060b487b381b3b07353b1b671b731b031) = box19941_24_gram129_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x8094906292719761726184b021306120321061b460b491848073725321536052653250b140b197819041753184b064b0637060b487b381b3b07353b1b671b731b031 box19941_24_gram129_run0_eq (box19941_24_gram129_run32_eq)

def box19941_24_gram129 : Tree 12 := .close 33 0x8094906292719761726184b021306120321061b460b491848073725321536052653250b140b197819041753184b064b0637060b487b381b3b07353b1b671b731b031
private theorem box19941_24_gram129_checked : box19941_24_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram127_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram129_run (by decide +kernel)

def box19941_24_gram127 : Tree 12 := .split 7 0x918484b08073703171baa1b440b1 1 11 (66360776904301) box19941_24_gram128 box19941_24_gram129
private theorem box19941_24_gram127_checked : box19941_24_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram126_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram127_run box19941_24_gram127_left_eq box19941_24_gram127_right_eq box19941_24_gram128_checked box19941_24_gram129_checked

private def box19941_24_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram126_right.bind (run row19941Orientation.signs 5 0xba71b74174bab7a1a1b4))).map Grid.toRows)
private def box19941_24_gram130_run0 : Option (Grid 12) := box19941_24_gram130_run0Rows.map Grid.ofRows
private theorem box19941_24_gram130_run0_eq : (box19941_24_gram126_right.bind (run row19941Orientation.signs 5 0xba71b74174bab7a1a1b4)) = box19941_24_gram130_run0 := by decide +kernel

private theorem box19941_24_gram130_run : box19941_24_gram126_right.bind (run row19941Orientation.signs 5 0xba71b74174bab7a1a1b4) = box19941_24_gram130_run0 :=
  box19941_24_gram130_run0_eq

def box19941_24_gram130 : Tree 12 := .close 5 0xba71b74174bab7a1a1b4
private theorem box19941_24_gram130_checked : box19941_24_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram126_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram130_run (by decide +kernel)

def box19941_24_gram126 : Tree 12 := .split 10 0xb073703171baa1b487b381b3b652b251b731b031 4 11 (60678974701466) box19941_24_gram127 box19941_24_gram130
private theorem box19941_24_gram126_checked : box19941_24_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram118_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram126_run box19941_24_gram126_left_eq box19941_24_gram126_right_eq box19941_24_gram127_checked box19941_24_gram130_checked

def box19941_24_gram118 : Tree 12 := .split 4 0x8173708187b381b3 1 11 (60678974701466) box19941_24_gram119 box19941_24_gram126
private theorem box19941_24_gram118_checked : box19941_24_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram117_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram118_run box19941_24_gram118_left_eq box19941_24_gram118_right_eq box19941_24_gram119_checked box19941_24_gram126_checked

private def box19941_24_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram117_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_24_gram131_run0 : Option (Grid 12) := box19941_24_gram131_run0Rows.map Grid.ofRows
private theorem box19941_24_gram131_run0_eq : (box19941_24_gram117_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_24_gram131_run0 := by decide +kernel

private theorem box19941_24_gram131_run : box19941_24_gram117_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_24_gram131_run0 :=
  box19941_24_gram131_run0_eq

private def box19941_24_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram131_run0 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram131_left : Option (Grid 12) := box19941_24_gram131_leftRows.map Grid.ofRows
private theorem box19941_24_gram131_left_eq : splitChild? row19941Orientation.signs box19941_24_gram131_run0 0 0 1 11 (60678974701466) false = box19941_24_gram131_left := by decide +kernel

private def box19941_24_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram131_run0 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram131_right : Option (Grid 12) := box19941_24_gram131_rightRows.map Grid.ofRows
private theorem box19941_24_gram131_right_eq : splitChild? row19941Orientation.signs box19941_24_gram131_run0 0 0 1 11 (60678974701466) true = box19941_24_gram131_right := by decide +kernel

private def box19941_24_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram131_left.bind (run row19941Orientation.signs 32 0xb654653263b164b061b0b680b640321086942153b65260526532635164b061b0b21032102153b65260526532b671635184b061b05310b21080b3b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_24_gram132_run0 : Option (Grid 12) := box19941_24_gram132_run0Rows.map Grid.ofRows
private theorem box19941_24_gram132_run0_eq : (box19941_24_gram131_left.bind (run row19941Orientation.signs 32 0xb654653263b164b061b0b680b640321086942153b65260526532635164b061b0b21032102153b65260526532b671635184b061b05310b21080b3b652605254b150b140b1b671b251b051b731b031)) = box19941_24_gram132_run0 := by decide +kernel

private def box19941_24_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram132_run0.bind (run row19941Orientation.signs 7 0xb654653263b164b061b0b680b640))).map Grid.toRows)
private def box19941_24_gram132_run32 : Option (Grid 12) := box19941_24_gram132_run32Rows.map Grid.ofRows
private theorem box19941_24_gram132_run32_eq : (box19941_24_gram132_run0.bind (run row19941Orientation.signs 7 0xb654653263b164b061b0b680b640)) = box19941_24_gram132_run32 := by decide +kernel

private theorem box19941_24_gram132_run : box19941_24_gram131_left.bind (run row19941Orientation.signs 39 0xb654653263b164b061b0b680b640321086942153b65260526532635164b061b0b21032102153b65260526532b671635184b061b05310b21080b3b652605254b150b140b1b671b251b051b731b031) = box19941_24_gram132_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0xb654653263b164b061b0b680b640321086942153b65260526532635164b061b0b21032102153b65260526532b671635184b061b05310b21080b3b652605254b150b140b1b671b251b051b731b031 box19941_24_gram132_run0_eq (box19941_24_gram132_run32_eq)

def box19941_24_gram132 : Tree 12 := .close 39 0xb654653263b164b061b0b680b640321086942153b65260526532635164b061b0b21032102153b65260526532b671635184b061b05310b21080b3b652605254b150b140b1b671b251b051b731b031
private theorem box19941_24_gram132_checked : box19941_24_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram132_run (by decide +kernel)

private def box19941_24_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram131_right.bind (run row19941Orientation.signs 9 0x70b17081657171baa1b481b3b652b051b731))).map Grid.toRows)
private def box19941_24_gram133_run0 : Option (Grid 12) := box19941_24_gram133_run0Rows.map Grid.ofRows
private theorem box19941_24_gram133_run0_eq : (box19941_24_gram131_right.bind (run row19941Orientation.signs 9 0x70b17081657171baa1b481b3b652b051b731)) = box19941_24_gram133_run0 := by decide +kernel

private theorem box19941_24_gram133_run : box19941_24_gram131_right.bind (run row19941Orientation.signs 9 0x70b17081657171baa1b481b3b652b051b731) = box19941_24_gram133_run0 :=
  box19941_24_gram133_run0_eq

private def box19941_24_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram133_run0 0 0 4 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram133_left : Option (Grid 12) := box19941_24_gram133_leftRows.map Grid.ofRows
private theorem box19941_24_gram133_left_eq : splitChild? row19941Orientation.signs box19941_24_gram133_run0 0 0 4 11 (60678974701466) false = box19941_24_gram133_left := by decide +kernel

private def box19941_24_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram133_run0 0 0 4 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram133_right : Option (Grid 12) := box19941_24_gram133_rightRows.map Grid.ofRows
private theorem box19941_24_gram133_right_eq : splitChild? row19941Orientation.signs box19941_24_gram133_run0 0 0 4 11 (60678974701466) true = box19941_24_gram133_right := by decide +kernel

private def box19941_24_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram133_left.bind (run row19941Orientation.signs 11 0x615265326320a0b4605250b140b1b073703171baa1b4))).map Grid.toRows)
private def box19941_24_gram134_run0 : Option (Grid 12) := box19941_24_gram134_run0Rows.map Grid.ofRows
private theorem box19941_24_gram134_run0_eq : (box19941_24_gram133_left.bind (run row19941Orientation.signs 11 0x615265326320a0b4605250b140b1b073703171baa1b4)) = box19941_24_gram134_run0 := by decide +kernel

private theorem box19941_24_gram134_run : box19941_24_gram133_left.bind (run row19941Orientation.signs 11 0x615265326320a0b4605250b140b1b073703171baa1b4) = box19941_24_gram134_run0 :=
  box19941_24_gram134_run0_eq

private def box19941_24_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram134_run0 0 0 1 11 (66360776904301) false).map Grid.toRows)
private def box19941_24_gram134_left : Option (Grid 12) := box19941_24_gram134_leftRows.map Grid.ofRows
private theorem box19941_24_gram134_left_eq : splitChild? row19941Orientation.signs box19941_24_gram134_run0 0 0 1 11 (66360776904301) false = box19941_24_gram134_left := by decide +kernel

private def box19941_24_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram134_run0 0 0 1 11 (66360776904301) true).map Grid.toRows)
private def box19941_24_gram134_right : Option (Grid 12) := box19941_24_gram134_rightRows.map Grid.ofRows
private theorem box19941_24_gram134_right_eq : splitChild? row19941Orientation.signs box19941_24_gram134_run0 0 0 1 11 (66360776904301) true = box19941_24_gram134_right := by decide +kernel

private def box19941_24_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram134_left.bind (run row19941Orientation.signs 32 0x6540653060b4b6526052653253b1b671635164b061b0b6a0b240b730a6306320531042b5a0b460b4b652605254b1a3b1a0b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_24_gram135_run0 : Option (Grid 12) := box19941_24_gram135_run0Rows.map Grid.ofRows
private theorem box19941_24_gram135_run0_eq : (box19941_24_gram134_left.bind (run row19941Orientation.signs 32 0x6540653060b4b6526052653253b1b671635164b061b0b6a0b240b730a6306320531042b5a0b460b4b652605254b1a3b1a0b150b140b1b671b251b051b731b031)) = box19941_24_gram135_run0 := by decide +kernel

private theorem box19941_24_gram135_run : box19941_24_gram134_left.bind (run row19941Orientation.signs 32 0x6540653060b4b6526052653253b1b671635164b061b0b6a0b240b730a6306320531042b5a0b460b4b652605254b1a3b1a0b150b140b1b671b251b051b731b031) = box19941_24_gram135_run0 :=
  box19941_24_gram135_run0_eq

def box19941_24_gram135 : Tree 12 := .close 32 0x6540653060b4b6526052653253b1b671635164b061b0b6a0b240b730a6306320531042b5a0b460b4b652605254b1a3b1a0b150b140b1b671b251b051b731b031
private theorem box19941_24_gram135_checked : box19941_24_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram134_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram135_run (by decide +kernel)

private def box19941_24_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram134_right.bind (run row19941Orientation.signs 32 0xb6a764b1b671a6306120b6a761b460b4b67164b0a630612060b46532b671a05163206120a0b460b46052a5b1a3b150b140b1b671a05171baa5b4a1b4b073b65254b1b251b051b731))).map Grid.toRows)
private def box19941_24_gram136_run0 : Option (Grid 12) := box19941_24_gram136_run0Rows.map Grid.ofRows
private theorem box19941_24_gram136_run0_eq : (box19941_24_gram134_right.bind (run row19941Orientation.signs 32 0xb6a764b1b671a6306120b6a761b460b4b67164b0a630612060b46532b671a05163206120a0b460b46052a5b1a3b150b140b1b671a05171baa5b4a1b4b073b65254b1b251b051b731)) = box19941_24_gram136_run0 := by decide +kernel

private def box19941_24_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram136_run0.bind (run row19941Orientation.signs 4 0xb6a764b1b671a630))).map Grid.toRows)
private def box19941_24_gram136_run32 : Option (Grid 12) := box19941_24_gram136_run32Rows.map Grid.ofRows
private theorem box19941_24_gram136_run32_eq : (box19941_24_gram136_run0.bind (run row19941Orientation.signs 4 0xb6a764b1b671a630)) = box19941_24_gram136_run32 := by decide +kernel

private theorem box19941_24_gram136_run : box19941_24_gram134_right.bind (run row19941Orientation.signs 36 0xb6a764b1b671a6306120b6a761b460b4b67164b0a630612060b46532b671a05163206120a0b460b46052a5b1a3b150b140b1b671a05171baa5b4a1b4b073b65254b1b251b051b731) = box19941_24_gram136_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb6a764b1b671a6306120b6a761b460b4b67164b0a630612060b46532b671a05163206120a0b460b46052a5b1a3b150b140b1b671a05171baa5b4a1b4b073b65254b1b251b051b731 box19941_24_gram136_run0_eq (box19941_24_gram136_run32_eq)

private def box19941_24_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram136_run32 0 0 3 11 (-123178798932651) false).map Grid.toRows)
private def box19941_24_gram136_left : Option (Grid 12) := box19941_24_gram136_leftRows.map Grid.ofRows
private theorem box19941_24_gram136_left_eq : splitChild? row19941Orientation.signs box19941_24_gram136_run32 0 0 3 11 (-123178798932651) false = box19941_24_gram136_left := by decide +kernel

private def box19941_24_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram136_run32 0 0 3 11 (-123178798932651) true).map Grid.toRows)
private def box19941_24_gram136_right : Option (Grid 12) := box19941_24_gram136_rightRows.map Grid.ofRows
private theorem box19941_24_gram136_right_eq : splitChild? row19941Orientation.signs box19941_24_gram136_run32 0 0 3 11 (-123178798932651) true = box19941_24_gram136_right := by decide +kernel

private def box19941_24_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram136_left.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b48694918464b19781b67184b06180b6a761b48694918481738073605250b140b1703184b064b0a63071bab6a787b381b380b3b073a3b1b671b731))).map Grid.toRows)
private def box19941_24_gram137_run0 : Option (Grid 12) := box19941_24_gram137_run0Rows.map Grid.ofRows
private theorem box19941_24_gram137_run0_eq : (box19941_24_gram136_left.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b48694918464b19781b67184b06180b6a761b48694918481738073605250b140b1703184b064b0a63071bab6a787b381b380b3b073a3b1b671b731)) = box19941_24_gram137_run0 := by decide +kernel

private def box19941_24_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram137_run0.bind (run row19941Orientation.signs 6 0x809490629271976172616180))).map Grid.toRows)
private def box19941_24_gram137_run32 : Option (Grid 12) := box19941_24_gram137_run32Rows.map Grid.ofRows
private theorem box19941_24_gram137_run32_eq : (box19941_24_gram137_run0.bind (run row19941Orientation.signs 6 0x809490629271976172616180)) = box19941_24_gram137_run32 := by decide +kernel

private theorem box19941_24_gram137_run : box19941_24_gram136_left.bind (run row19941Orientation.signs 38 0x809490629271976172616180726061b460b48694918464b19781b67184b06180b6a761b48694918481738073605250b140b1703184b064b0a63071bab6a787b381b380b3b073a3b1b671b731) = box19941_24_gram137_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x809490629271976172616180726061b460b48694918464b19781b67184b06180b6a761b48694918481738073605250b140b1703184b064b0a63071bab6a787b381b380b3b073a3b1b671b731 box19941_24_gram137_run0_eq (box19941_24_gram137_run32_eq)

def box19941_24_gram137 : Tree 12 := .close 38 0x809490629271976172616180726061b460b48694918464b19781b67184b06180b6a761b48694918481738073605250b140b1703184b064b0a63071bab6a787b381b380b3b073a3b1b671b731
private theorem box19941_24_gram137_checked : box19941_24_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram136_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram137_run (by decide +kernel)

private def box19941_24_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram136_right.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031))).map Grid.toRows)
private def box19941_24_gram138_run0 : Option (Grid 12) := box19941_24_gram138_run0Rows.map Grid.ofRows
private theorem box19941_24_gram138_run0_eq : (box19941_24_gram136_right.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031)) = box19941_24_gram138_run0 := by decide +kernel

private theorem box19941_24_gram138_run : box19941_24_gram136_right.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031) = box19941_24_gram138_run0 :=
  box19941_24_gram138_run0_eq

def box19941_24_gram138 : Tree 12 := .close 7 0x6540652060b4605250b140b1b031
private theorem box19941_24_gram138_checked : box19941_24_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram136_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram138_run (by decide +kernel)

def box19941_24_gram136 : Tree 12 := .split 36 0xb6a764b1b671a6306120b6a761b460b4b67164b0a630612060b46532b671a05163206120a0b460b46052a5b1a3b150b140b1b671a05171baa5b4a1b4b073b65254b1b251b051b731 3 11 (-123178798932651) box19941_24_gram137 box19941_24_gram138
private theorem box19941_24_gram136_checked : box19941_24_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram134_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram136_run box19941_24_gram136_left_eq box19941_24_gram136_right_eq box19941_24_gram137_checked box19941_24_gram138_checked

def box19941_24_gram134 : Tree 12 := .split 11 0x615265326320a0b4605250b140b1b073703171baa1b4 1 11 (66360776904301) box19941_24_gram135 box19941_24_gram136
private theorem box19941_24_gram134_checked : box19941_24_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram133_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram134_run box19941_24_gram134_left_eq box19941_24_gram134_right_eq box19941_24_gram135_checked box19941_24_gram136_checked

private def box19941_24_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram133_right.bind (run row19941Orientation.signs 16 0x61526532637061756052653250b16370b073703175ba74ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_24_gram139_run0 : Option (Grid 12) := box19941_24_gram139_run0Rows.map Grid.ofRows
private theorem box19941_24_gram139_run0_eq : (box19941_24_gram133_right.bind (run row19941Orientation.signs 16 0x61526532637061756052653250b16370b073703175ba74ba71baa5b4a1b454b1)) = box19941_24_gram139_run0 := by decide +kernel

private theorem box19941_24_gram139_run : box19941_24_gram133_right.bind (run row19941Orientation.signs 16 0x61526532637061756052653250b16370b073703175ba74ba71baa5b4a1b454b1) = box19941_24_gram139_run0 :=
  box19941_24_gram139_run0_eq

private def box19941_24_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram139_run0 0 0 1 11 (66360776904301) false).map Grid.toRows)
private def box19941_24_gram139_left : Option (Grid 12) := box19941_24_gram139_leftRows.map Grid.ofRows
private theorem box19941_24_gram139_left_eq : splitChild? row19941Orientation.signs box19941_24_gram139_run0 0 0 1 11 (66360776904301) false = box19941_24_gram139_left := by decide +kernel

private def box19941_24_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram139_run0 0 0 1 11 (66360776904301) true).map Grid.toRows)
private def box19941_24_gram139_right : Option (Grid 12) := box19941_24_gram139_rightRows.map Grid.ofRows
private theorem box19941_24_gram139_right_eq : splitChild? row19941Orientation.signs box19941_24_gram139_run0 0 0 1 11 (66360776904301) true = box19941_24_gram139_right := by decide +kernel

private def box19941_24_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram139_left.bind (run row19941Orientation.signs 16 0x60b4b674607470b3b652605274b164b150b140b1b7a1b671b251b051b731b031))).map Grid.toRows)
private def box19941_24_gram140_run0 : Option (Grid 12) := box19941_24_gram140_run0Rows.map Grid.ofRows
private theorem box19941_24_gram140_run0_eq : (box19941_24_gram139_left.bind (run row19941Orientation.signs 16 0x60b4b674607470b3b652605274b164b150b140b1b7a1b671b251b051b731b031)) = box19941_24_gram140_run0 := by decide +kernel

private theorem box19941_24_gram140_run : box19941_24_gram139_left.bind (run row19941Orientation.signs 16 0x60b4b674607470b3b652605274b164b150b140b1b7a1b671b251b051b731b031) = box19941_24_gram140_run0 :=
  box19941_24_gram140_run0_eq

def box19941_24_gram140 : Tree 12 := .close 16 0x60b4b674607470b3b652605274b164b150b140b1b7a1b671b251b051b731b031
private theorem box19941_24_gram140_checked : box19941_24_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram139_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram140_run (by decide +kernel)

private def box19941_24_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram139_right.bind (run row19941Orientation.signs 32 0x60a7a675a0b460b3b073b063a6b175b1b7a1b6a1b671a6716371a051b74170316370617074ba71ba61b460b461526052653250b140b1b671b741703164b06370612074ba71baa1b460b4b073b652605250b140b1b671b251b731))).map Grid.toRows)
private def box19941_24_gram141_run0 : Option (Grid 12) := box19941_24_gram141_run0Rows.map Grid.ofRows
private theorem box19941_24_gram141_run0_eq : (box19941_24_gram139_right.bind (run row19941Orientation.signs 32 0x60a7a675a0b460b3b073b063a6b175b1b7a1b6a1b671a6716371a051b74170316370617074ba71ba61b460b461526052653250b140b1b671b741703164b06370612074ba71baa1b460b4b073b652605250b140b1b671b251b731)) = box19941_24_gram141_run0 := by decide +kernel

private def box19941_24_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram141_run0.bind (run row19941Orientation.signs 13 0x60a7a675a0b460b3b073b063a6b175b1b7a1b6a1b671a6716371))).map Grid.toRows)
private def box19941_24_gram141_run32 : Option (Grid 12) := box19941_24_gram141_run32Rows.map Grid.ofRows
private theorem box19941_24_gram141_run32_eq : (box19941_24_gram141_run0.bind (run row19941Orientation.signs 13 0x60a7a675a0b460b3b073b063a6b175b1b7a1b6a1b671a6716371)) = box19941_24_gram141_run32 := by decide +kernel

private theorem box19941_24_gram141_run : box19941_24_gram139_right.bind (run row19941Orientation.signs 45 0x60a7a675a0b460b3b073b063a6b175b1b7a1b6a1b671a6716371a051b74170316370617074ba71ba61b460b461526052653250b140b1b671b741703164b06370612074ba71baa1b460b4b073b652605250b140b1b671b251b731) = box19941_24_gram141_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x60a7a675a0b460b3b073b063a6b175b1b7a1b6a1b671a6716371a051b74170316370617074ba71ba61b460b461526052653250b140b1b671b741703164b06370612074ba71baa1b460b4b073b652605250b140b1b671b251b731 box19941_24_gram141_run0_eq (box19941_24_gram141_run32_eq)

def box19941_24_gram141 : Tree 12 := .close 45 0x60a7a675a0b460b3b073b063a6b175b1b7a1b6a1b671a6716371a051b74170316370617074ba71ba61b460b461526052653250b140b1b671b741703164b06370612074ba71baa1b460b4b073b652605250b140b1b671b251b731
private theorem box19941_24_gram141_checked : box19941_24_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram139_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram141_run (by decide +kernel)

def box19941_24_gram139 : Tree 12 := .split 16 0x61526532637061756052653250b16370b073703175ba74ba71baa5b4a1b454b1 1 11 (66360776904301) box19941_24_gram140 box19941_24_gram141
private theorem box19941_24_gram139_checked : box19941_24_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram133_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram139_run box19941_24_gram139_left_eq box19941_24_gram139_right_eq box19941_24_gram140_checked box19941_24_gram141_checked

def box19941_24_gram133 : Tree 12 := .split 9 0x70b17081657171baa1b481b3b652b051b731 4 11 (60678974701466) box19941_24_gram134 box19941_24_gram139
private theorem box19941_24_gram133_checked : box19941_24_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram131_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram133_run box19941_24_gram133_left_eq box19941_24_gram133_right_eq box19941_24_gram134_checked box19941_24_gram139_checked

def box19941_24_gram131 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (60678974701466) box19941_24_gram132 box19941_24_gram133
private theorem box19941_24_gram131_checked : box19941_24_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram117_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram131_run box19941_24_gram131_left_eq box19941_24_gram131_right_eq box19941_24_gram132_checked box19941_24_gram133_checked

def box19941_24_gram117 : Tree 12 := .split 0 0x0 3 11 (-128860601135486) box19941_24_gram118 box19941_24_gram131
theorem box19941_24_gram117_checked : box19941_24_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram79_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram117_run box19941_24_gram117_left_eq box19941_24_gram117_right_eq box19941_24_gram118_checked box19941_24_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
