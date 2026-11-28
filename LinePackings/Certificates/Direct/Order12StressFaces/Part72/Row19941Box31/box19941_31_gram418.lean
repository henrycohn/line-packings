module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram392_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_31_gram418_run0 : Option (Grid 12) := box19941_31_gram418_run0Rows.map Grid.ofRows
private theorem box19941_31_gram418_run0_eq : (box19941_31_gram392_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_31_gram418_run0 := by decide +kernel

private theorem box19941_31_gram418_run : box19941_31_gram392_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_31_gram418_run0 :=
  box19941_31_gram418_run0_eq

private def box19941_31_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram418_run0 0 0 4 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram418_left : Option (Grid 12) := box19941_31_gram418_leftRows.map Grid.ofRows
private theorem box19941_31_gram418_left_eq : splitChild? row19941Orientation.signs box19941_31_gram418_run0 0 0 4 11 (97653386698533) false = box19941_31_gram418_left := by decide +kernel

private def box19941_31_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram418_run0 0 0 4 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram418_right : Option (Grid 12) := box19941_31_gram418_rightRows.map Grid.ofRows
private theorem box19941_31_gram418_right_eq : splitChild? row19941Orientation.signs box19941_31_gram418_run0 0 0 4 11 (97653386698533) true = box19941_31_gram418_right := by decide +kernel

private def box19941_31_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram418_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_31_gram419_run0 : Option (Grid 12) := box19941_31_gram419_run0Rows.map Grid.ofRows
private theorem box19941_31_gram419_run0_eq : (box19941_31_gram418_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_31_gram419_run0 := by decide +kernel

private theorem box19941_31_gram419_run : box19941_31_gram418_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_31_gram419_run0 :=
  box19941_31_gram419_run0_eq

private def box19941_31_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram419_run0 0 0 1 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram419_left : Option (Grid 12) := box19941_31_gram419_leftRows.map Grid.ofRows
private theorem box19941_31_gram419_left_eq : splitChild? row19941Orientation.signs box19941_31_gram419_run0 0 0 1 11 (86448839603442) false = box19941_31_gram419_left := by decide +kernel

private def box19941_31_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram419_run0 0 0 1 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram419_right : Option (Grid 12) := box19941_31_gram419_rightRows.map Grid.ofRows
private theorem box19941_31_gram419_right_eq : splitChild? row19941Orientation.signs box19941_31_gram419_run0 0 0 1 11 (86448839603442) true = box19941_31_gram419_right := by decide +kernel

private def box19941_31_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram419_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_31_gram420_run0 : Option (Grid 12) := box19941_31_gram420_run0Rows.map Grid.ofRows
private theorem box19941_31_gram420_run0_eq : (box19941_31_gram419_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_31_gram420_run0 := by decide +kernel

private theorem box19941_31_gram420_run : box19941_31_gram419_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_31_gram420_run0 :=
  box19941_31_gram420_run0_eq

def box19941_31_gram420 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_31_gram420_checked : box19941_31_gram420.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram419_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram420_run (by decide +kernel)

private def box19941_31_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram419_right.bind (run row19941Orientation.signs 32 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a5b375ba74bab754a35474bab75475ba74bab754743075bab754a5b34031743075baa354a5b170814351a1b481b354b1b251b051b731))).map Grid.toRows)
private def box19941_31_gram421_run0 : Option (Grid 12) := box19941_31_gram421_run0Rows.map Grid.ofRows
private theorem box19941_31_gram421_run0_eq : (box19941_31_gram419_right.bind (run row19941Orientation.signs 32 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a5b375ba74bab754a35474bab75475ba74bab754743075bab754a5b34031743075baa354a5b170814351a1b481b354b1b251b051b731)) = box19941_31_gram421_run0 := by decide +kernel

private def box19941_31_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram421_run0.bind (run row19941Orientation.signs 13 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba))).map Grid.toRows)
private def box19941_31_gram421_run32 : Option (Grid 12) := box19941_31_gram421_run32Rows.map Grid.ofRows
private theorem box19941_31_gram421_run32_eq : (box19941_31_gram421_run0.bind (run row19941Orientation.signs 13 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba)) = box19941_31_gram421_run32 := by decide +kernel

private theorem box19941_31_gram421_run : box19941_31_gram419_right.bind (run row19941Orientation.signs 45 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a5b375ba74bab754a35474bab75475ba74bab754743075bab754a5b34031743075baa354a5b170814351a1b481b354b1b251b051b731) = box19941_31_gram421_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a5b375ba74bab754a35474bab75475ba74bab754743075bab754a5b34031743075baa354a5b170814351a1b481b354b1b251b051b731 box19941_31_gram421_run0_eq (box19941_31_gram421_run32_eq)

private def box19941_31_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram421_run32 0 0 3 11 (-86448839603444) false).map Grid.toRows)
private def box19941_31_gram421_left : Option (Grid 12) := box19941_31_gram421_leftRows.map Grid.ofRows
private theorem box19941_31_gram421_left_eq : splitChild? row19941Orientation.signs box19941_31_gram421_run32 0 0 3 11 (-86448839603444) false = box19941_31_gram421_left := by decide +kernel

private def box19941_31_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram421_run32 0 0 3 11 (-86448839603444) true).map Grid.toRows)
private def box19941_31_gram421_right : Option (Grid 12) := box19941_31_gram421_rightRows.map Grid.ofRows
private theorem box19941_31_gram421_right_eq : splitChild? row19941Orientation.signs box19941_31_gram421_run32 0 0 3 11 (-86448839603444) true = box19941_31_gram421_right := by decide +kernel

private def box19941_31_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram421_left.bind (run row19941Orientation.signs 32 0x65326320605250b1b07365717031612071ba70b4b073605250b16571b73074ba70b4b073b73074ba70b4b073b73074ba70b4b754b07375ba74ba70b4b754b0737081403175ba74ba43bab75487b3a5b381b3))).map Grid.toRows)
private def box19941_31_gram422_run0 : Option (Grid 12) := box19941_31_gram422_run0Rows.map Grid.ofRows
private theorem box19941_31_gram422_run0_eq : (box19941_31_gram421_left.bind (run row19941Orientation.signs 32 0x65326320605250b1b07365717031612071ba70b4b073605250b16571b73074ba70b4b073b73074ba70b4b073b73074ba70b4b754b07375ba74ba70b4b754b0737081403175ba74ba43bab75487b3a5b381b3)) = box19941_31_gram422_run0 := by decide +kernel

private def box19941_31_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram422_run0.bind (run row19941Orientation.signs 9 0x65326320605250b1b07365717031612071ba))).map Grid.toRows)
private def box19941_31_gram422_run32 : Option (Grid 12) := box19941_31_gram422_run32Rows.map Grid.ofRows
private theorem box19941_31_gram422_run32_eq : (box19941_31_gram422_run0.bind (run row19941Orientation.signs 9 0x65326320605250b1b07365717031612071ba)) = box19941_31_gram422_run32 := by decide +kernel

private theorem box19941_31_gram422_run : box19941_31_gram421_left.bind (run row19941Orientation.signs 41 0x65326320605250b1b07365717031612071ba70b4b073605250b16571b73074ba70b4b073b73074ba70b4b073b73074ba70b4b754b07375ba74ba70b4b754b0737081403175ba74ba43bab75487b3a5b381b3) = box19941_31_gram422_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x65326320605250b1b07365717031612071ba70b4b073605250b16571b73074ba70b4b073b73074ba70b4b073b73074ba70b4b754b07375ba74ba70b4b754b0737081403175ba74ba43bab75487b3a5b381b3 box19941_31_gram422_run0_eq (box19941_31_gram422_run32_eq)

private def box19941_31_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram422_run32 0 0 4 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram422_left : Option (Grid 12) := box19941_31_gram422_leftRows.map Grid.ofRows
private theorem box19941_31_gram422_left_eq : splitChild? row19941Orientation.signs box19941_31_gram422_run32 0 0 4 11 (86448839603442) false = box19941_31_gram422_left := by decide +kernel

private def box19941_31_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram422_run32 0 0 4 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram422_right : Option (Grid 12) := box19941_31_gram422_rightRows.map Grid.ofRows
private theorem box19941_31_gram422_right_eq : splitChild? row19941Orientation.signs box19941_31_gram422_run32 0 0 4 11 (86448839603442) true = box19941_31_gram422_right := by decide +kernel

private def box19941_31_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram422_left.bind (run row19941Orientation.signs 11 0x53625341321021b5b25343b1534143baa3b1a1b454b1))).map Grid.toRows)
private def box19941_31_gram423_run0 : Option (Grid 12) := box19941_31_gram423_run0Rows.map Grid.ofRows
private theorem box19941_31_gram423_run0_eq : (box19941_31_gram422_left.bind (run row19941Orientation.signs 11 0x53625341321021b5b25343b1534143baa3b1a1b454b1)) = box19941_31_gram423_run0 := by decide +kernel

private theorem box19941_31_gram423_run : box19941_31_gram422_left.bind (run row19941Orientation.signs 11 0x53625341321021b5b25343b1534143baa3b1a1b454b1) = box19941_31_gram423_run0 :=
  box19941_31_gram423_run0_eq

def box19941_31_gram423 : Tree 12 := .close 11 0x53625341321021b5b25343b1534143baa3b1a1b454b1
private theorem box19941_31_gram423_checked : box19941_31_gram423.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram422_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram423_run (by decide +kernel)

private def box19941_31_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram422_right.bind (run row19941Orientation.signs 28 0x60a760b4a643a043704364b143b1b6714371b741618074bab6a786a76175a8b387b3a653b7a1a051b74174ba71baa3b5a5b4a1b454b140b1))).map Grid.toRows)
private def box19941_31_gram424_run0 : Option (Grid 12) := box19941_31_gram424_run0Rows.map Grid.ofRows
private theorem box19941_31_gram424_run0_eq : (box19941_31_gram422_right.bind (run row19941Orientation.signs 28 0x60a760b4a643a043704364b143b1b6714371b741618074bab6a786a76175a8b387b3a653b7a1a051b74174ba71baa3b5a5b4a1b454b140b1)) = box19941_31_gram424_run0 := by decide +kernel

private theorem box19941_31_gram424_run : box19941_31_gram422_right.bind (run row19941Orientation.signs 28 0x60a760b4a643a043704364b143b1b6714371b741618074bab6a786a76175a8b387b3a653b7a1a051b74174ba71baa3b5a5b4a1b454b140b1) = box19941_31_gram424_run0 :=
  box19941_31_gram424_run0_eq

def box19941_31_gram424 : Tree 12 := .close 28 0x60a760b4a643a043704364b143b1b6714371b741618074bab6a786a76175a8b387b3a653b7a1a051b74174ba71baa3b5a5b4a1b454b140b1
private theorem box19941_31_gram424_checked : box19941_31_gram424.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram422_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram424_run (by decide +kernel)

def box19941_31_gram422 : Tree 12 := .split 41 0x65326320605250b1b07365717031612071ba70b4b073605250b16571b73074ba70b4b073b73074ba70b4b073b73074ba70b4b754b07375ba74ba70b4b754b0737081403175ba74ba43bab75487b3a5b381b3 4 11 (86448839603442) box19941_31_gram423 box19941_31_gram424
private theorem box19941_31_gram422_checked : box19941_31_gram422.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram421_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram422_run box19941_31_gram422_left_eq box19941_31_gram422_right_eq box19941_31_gram423_checked box19941_31_gram424_checked

private def box19941_31_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram421_right.bind (run row19941Orientation.signs 2 0xb083b031))).map Grid.toRows)
private def box19941_31_gram425_run0 : Option (Grid 12) := box19941_31_gram425_run0Rows.map Grid.ofRows
private theorem box19941_31_gram425_run0_eq : (box19941_31_gram421_right.bind (run row19941Orientation.signs 2 0xb083b031)) = box19941_31_gram425_run0 := by decide +kernel

private theorem box19941_31_gram425_run : box19941_31_gram421_right.bind (run row19941Orientation.signs 2 0xb083b031) = box19941_31_gram425_run0 :=
  box19941_31_gram425_run0_eq

def box19941_31_gram425 : Tree 12 := .close 2 0xb083b031
private theorem box19941_31_gram425_checked : box19941_31_gram425.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram421_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram425_run (by decide +kernel)

def box19941_31_gram421 : Tree 12 := .split 45 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a5b375ba74bab754a35474bab75475ba74bab754743075bab754a5b34031743075baa354a5b170814351a1b481b354b1b251b051b731 3 11 (-86448839603444) box19941_31_gram422 box19941_31_gram425
private theorem box19941_31_gram421_checked : box19941_31_gram421.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram419_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram421_run box19941_31_gram421_left_eq box19941_31_gram421_right_eq box19941_31_gram422_checked box19941_31_gram425_checked

def box19941_31_gram419 : Tree 12 := .split 1 0x43ba 1 11 (86448839603442) box19941_31_gram420 box19941_31_gram421
private theorem box19941_31_gram419_checked : box19941_31_gram419.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram418_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram419_run box19941_31_gram419_left_eq box19941_31_gram419_right_eq box19941_31_gram420_checked box19941_31_gram421_checked

private def box19941_31_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram418_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_31_gram426_run0 : Option (Grid 12) := box19941_31_gram426_run0Rows.map Grid.ofRows
private theorem box19941_31_gram426_run0_eq : (box19941_31_gram418_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_31_gram426_run0 := by decide +kernel

private theorem box19941_31_gram426_run : box19941_31_gram418_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_31_gram426_run0 :=
  box19941_31_gram426_run0_eq

private def box19941_31_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram426_run0 0 0 1 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram426_left : Option (Grid 12) := box19941_31_gram426_leftRows.map Grid.ofRows
private theorem box19941_31_gram426_left_eq : splitChild? row19941Orientation.signs box19941_31_gram426_run0 0 0 1 11 (86448839603442) false = box19941_31_gram426_left := by decide +kernel

private def box19941_31_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram426_run0 0 0 1 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram426_right : Option (Grid 12) := box19941_31_gram426_rightRows.map Grid.ofRows
private theorem box19941_31_gram426_right_eq : splitChild? row19941Orientation.signs box19941_31_gram426_run0 0 0 1 11 (86448839603442) true = box19941_31_gram426_right := by decide +kernel

private def box19941_31_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram426_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_31_gram427_run0 : Option (Grid 12) := box19941_31_gram427_run0Rows.map Grid.ofRows
private theorem box19941_31_gram427_run0_eq : (box19941_31_gram426_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_31_gram427_run0 := by decide +kernel

private theorem box19941_31_gram427_run : box19941_31_gram426_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_31_gram427_run0 :=
  box19941_31_gram427_run0_eq

def box19941_31_gram427 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_31_gram427_checked : box19941_31_gram427.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram426_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram427_run (by decide +kernel)

private def box19941_31_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram426_right.bind (run row19941Orientation.signs 32 0x327663a56375a3947294a974a5b392b39783a653b253653243b1b47132517541b3415341423174ba93b863b89375b9749574a354978375b143b1b6714371b741754174ba71ba93b875b495a4b97487b3b7a1b74174bab74174ba71bab75475ba74bab75475ba74bab754a5b14351425175ba74baa1b4a5b154b1b731))).map Grid.toRows)
private def box19941_31_gram428_run0 : Option (Grid 12) := box19941_31_gram428_run0Rows.map Grid.ofRows
private theorem box19941_31_gram428_run0_eq : (box19941_31_gram426_right.bind (run row19941Orientation.signs 32 0x327663a56375a3947294a974a5b392b39783a653b253653243b1b47132517541b3415341423174ba93b863b89375b9749574a354978375b143b1b6714371b741754174ba71ba93b875b495a4b97487b3b7a1b74174bab74174ba71bab75475ba74bab75475ba74bab754a5b14351425175ba74baa1b4a5b154b1b731)) = box19941_31_gram428_run0 := by decide +kernel

private def box19941_31_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram428_run0.bind (run row19941Orientation.signs 30 0x327663a56375a3947294a974a5b392b39783a653b253653243b1b47132517541b3415341423174ba93b863b89375b9749574a354978375b143b1b671))).map Grid.toRows)
private def box19941_31_gram428_run32 : Option (Grid 12) := box19941_31_gram428_run32Rows.map Grid.ofRows
private theorem box19941_31_gram428_run32_eq : (box19941_31_gram428_run0.bind (run row19941Orientation.signs 30 0x327663a56375a3947294a974a5b392b39783a653b253653243b1b47132517541b3415341423174ba93b863b89375b9749574a354978375b143b1b671)) = box19941_31_gram428_run32 := by decide +kernel

private theorem box19941_31_gram428_run : box19941_31_gram426_right.bind (run row19941Orientation.signs 62 0x327663a56375a3947294a974a5b392b39783a653b253653243b1b47132517541b3415341423174ba93b863b89375b9749574a354978375b143b1b6714371b741754174ba71ba93b875b495a4b97487b3b7a1b74174bab74174ba71bab75475ba74bab75475ba74bab754a5b14351425175ba74baa1b4a5b154b1b731) = box19941_31_gram428_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x327663a56375a3947294a974a5b392b39783a653b253653243b1b47132517541b3415341423174ba93b863b89375b9749574a354978375b143b1b6714371b741754174ba71ba93b875b495a4b97487b3b7a1b74174bab74174ba71bab75475ba74bab75475ba74bab754a5b14351425175ba74baa1b4a5b154b1b731 box19941_31_gram428_run0_eq (box19941_31_gram428_run32_eq)

def box19941_31_gram428 : Tree 12 := .close 62 0x327663a56375a3947294a974a5b392b39783a653b253653243b1b47132517541b3415341423174ba93b863b89375b9749574a354978375b143b1b6714371b741754174ba71ba93b875b495a4b97487b3b7a1b74174bab74174ba71bab75475ba74bab75475ba74bab754a5b14351425175ba74baa1b4a5b154b1b731
private theorem box19941_31_gram428_checked : box19941_31_gram428.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram426_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram428_run (by decide +kernel)

def box19941_31_gram426 : Tree 12 := .split 1 0xa1b4 1 11 (86448839603442) box19941_31_gram427 box19941_31_gram428
private theorem box19941_31_gram426_checked : box19941_31_gram426.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram418_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram426_run box19941_31_gram426_left_eq box19941_31_gram426_right_eq box19941_31_gram427_checked box19941_31_gram428_checked

def box19941_31_gram418 : Tree 12 := .split 1 0xb083 4 11 (97653386698533) box19941_31_gram419 box19941_31_gram426
theorem box19941_31_gram418_checked : box19941_31_gram418.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram392_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram418_run box19941_31_gram418_left_eq box19941_31_gram418_right_eq box19941_31_gram419_checked box19941_31_gram426_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
