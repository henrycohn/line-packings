module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram109_right.bind (run row19941Orientation.signs 4 0x70b474baa5b454b1))).map Grid.toRows)
private def box19941_13_gram121_run0 : Option (Grid 12) := box19941_13_gram121_run0Rows.map Grid.ofRows
private theorem box19941_13_gram121_run0_eq : (box19941_13_gram109_right.bind (run row19941Orientation.signs 4 0x70b474baa5b454b1)) = box19941_13_gram121_run0 := by decide +kernel

private theorem box19941_13_gram121_run : box19941_13_gram109_right.bind (run row19941Orientation.signs 4 0x70b474baa5b454b1) = box19941_13_gram121_run0 :=
  box19941_13_gram121_run0_eq

private def box19941_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram121_run0 0 0 3 11 (-126112259280631) false).map Grid.toRows)
private def box19941_13_gram121_left : Option (Grid 12) := box19941_13_gram121_leftRows.map Grid.ofRows
private theorem box19941_13_gram121_left_eq : splitChild? row19941Orientation.signs box19941_13_gram121_run0 0 0 3 11 (-126112259280631) false = box19941_13_gram121_left := by decide +kernel

private def box19941_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram121_run0 0 0 3 11 (-126112259280631) true).map Grid.toRows)
private def box19941_13_gram121_right : Option (Grid 12) := box19941_13_gram121_rightRows.map Grid.ofRows
private theorem box19941_13_gram121_right_eq : splitChild? row19941Orientation.signs box19941_13_gram121_run0 0 0 3 11 (-126112259280631) true = box19941_13_gram121_right := by decide +kernel

private def box19941_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram121_left.bind (run row19941Orientation.signs 20 0xb6a7a653653263206052653250b1657163206120b073605250b1708174baa3b787b381b3b073b731))).map Grid.toRows)
private def box19941_13_gram122_run0 : Option (Grid 12) := box19941_13_gram122_run0Rows.map Grid.ofRows
private theorem box19941_13_gram122_run0_eq : (box19941_13_gram121_left.bind (run row19941Orientation.signs 20 0xb6a7a653653263206052653250b1657163206120b073605250b1708174baa3b787b381b3b073b731)) = box19941_13_gram122_run0 := by decide +kernel

private theorem box19941_13_gram122_run : box19941_13_gram121_left.bind (run row19941Orientation.signs 20 0xb6a7a653653263206052653250b1657163206120b073605250b1708174baa3b787b381b3b073b731) = box19941_13_gram122_run0 :=
  box19941_13_gram122_run0_eq

private def box19941_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram122_run0 0 0 4 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram122_left : Option (Grid 12) := box19941_13_gram122_leftRows.map Grid.ofRows
private theorem box19941_13_gram122_left_eq : splitChild? row19941Orientation.signs box19941_13_gram122_run0 0 0 4 11 (55436766490183) false = box19941_13_gram122_left := by decide +kernel

private def box19941_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram122_run0 0 0 4 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram122_right : Option (Grid 12) := box19941_13_gram122_rightRows.map Grid.ofRows
private theorem box19941_13_gram122_right_eq : splitChild? row19941Orientation.signs box19941_13_gram122_run0 0 0 4 11 (55436766490183) true = box19941_13_gram122_right := by decide +kernel

private def box19941_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram122_left.bind (run row19941Orientation.signs 32 0xb6a761b4a67464b1b6a761b4a67464b1b6a761b4a67464b1b6a761b4a67464b16120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b671612061b460b464b1b6716120))).map Grid.toRows)
private def box19941_13_gram123_run0 : Option (Grid 12) := box19941_13_gram123_run0Rows.map Grid.ofRows
private theorem box19941_13_gram123_run0_eq : (box19941_13_gram122_left.bind (run row19941Orientation.signs 32 0xb6a761b4a67464b1b6a761b4a67464b1b6a761b4a67464b1b6a761b4a67464b16120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b671612061b460b464b1b6716120)) = box19941_13_gram123_run0 := by decide +kernel

private def box19941_13_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram123_run0.bind (run row19941Orientation.signs 10 0xb6a761b4a67464b1b6a761b4a67464b1b6a761b4))).map Grid.toRows)
private def box19941_13_gram123_run32 : Option (Grid 12) := box19941_13_gram123_run32Rows.map Grid.ofRows
private theorem box19941_13_gram123_run32_eq : (box19941_13_gram123_run0.bind (run row19941Orientation.signs 10 0xb6a761b4a67464b1b6a761b4a67464b1b6a761b4)) = box19941_13_gram123_run32 := by decide +kernel

private theorem box19941_13_gram123_run : box19941_13_gram122_left.bind (run row19941Orientation.signs 42 0xb6a761b4a67464b1b6a761b4a67464b1b6a761b4a67464b1b6a761b4a67464b16120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b671612061b460b464b1b6716120) = box19941_13_gram123_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xb6a761b4a67464b1b6a761b4a67464b1b6a761b4a67464b1b6a761b4a67464b16120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b671612061b460b464b1b6716120 box19941_13_gram123_run0_eq (box19941_13_gram123_run32_eq)

private def box19941_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram123_run32 0 0 1 11 (78657869258930) false).map Grid.toRows)
private def box19941_13_gram123_left : Option (Grid 12) := box19941_13_gram123_leftRows.map Grid.ofRows
private theorem box19941_13_gram123_left_eq : splitChild? row19941Orientation.signs box19941_13_gram123_run32 0 0 1 11 (78657869258930) false = box19941_13_gram123_left := by decide +kernel

private def box19941_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram123_run32 0 0 1 11 (78657869258930) true).map Grid.toRows)
private def box19941_13_gram123_right : Option (Grid 12) := box19941_13_gram123_rightRows.map Grid.ofRows
private theorem box19941_13_gram123_right_eq : splitChild? row19941Orientation.signs box19941_13_gram123_run32 0 0 1 11 (78657869258930) true = box19941_13_gram123_right := by decide +kernel

private def box19941_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram123_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b680b6a761b4869491849764b654807360526532a6b150b1b671703184b064b06320612074ba71bab6a7a1b460b4a67487b3b073605274b164b154b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_13_gram124_run0 : Option (Grid 12) := box19941_13_gram124_run0Rows.map Grid.ofRows
private theorem box19941_13_gram124_run0_eq : (box19941_13_gram123_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b680b6a761b4869491849764b654807360526532a6b150b1b671703184b064b06320612074ba71bab6a7a1b460b4a67487b3b073605274b164b154b150b140b1b671b051b731)) = box19941_13_gram124_run0 := by decide +kernel

private def box19941_13_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram124_run0.bind (run row19941Orientation.signs 9 0x8094906292719761726161b0b680b6a761b4))).map Grid.toRows)
private def box19941_13_gram124_run32 : Option (Grid 12) := box19941_13_gram124_run32Rows.map Grid.ofRows
private theorem box19941_13_gram124_run32_eq : (box19941_13_gram124_run0.bind (run row19941Orientation.signs 9 0x8094906292719761726161b0b680b6a761b4)) = box19941_13_gram124_run32 := by decide +kernel

private theorem box19941_13_gram124_run : box19941_13_gram123_left.bind (run row19941Orientation.signs 41 0x8094906292719761726161b0b680b6a761b4869491849764b654807360526532a6b150b1b671703184b064b06320612074ba71bab6a7a1b460b4a67487b3b073605274b164b154b150b140b1b671b051b731) = box19941_13_gram124_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x8094906292719761726161b0b680b6a761b4869491849764b654807360526532a6b150b1b671703184b064b06320612074ba71bab6a7a1b460b4a67487b3b073605274b164b154b150b140b1b671b051b731 box19941_13_gram124_run0_eq (box19941_13_gram124_run32_eq)

def box19941_13_gram124 : Tree 12 := .close 41 0x8094906292719761726161b0b680b6a761b4869491849764b654807360526532a6b150b1b671703184b064b06320612074ba71bab6a7a1b460b4a67487b3b073605274b164b154b150b140b1b671b051b731
private theorem box19941_13_gram124_checked : box19941_13_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram123_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram124_run (by decide +kernel)

private def box19941_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram123_right.bind (run row19941Orientation.signs 19 0xa6535362653263b03210a3b7b6a7a5b4a65321536052653254b163b153b150b1b341b731b031))).map Grid.toRows)
private def box19941_13_gram125_run0 : Option (Grid 12) := box19941_13_gram125_run0Rows.map Grid.ofRows
private theorem box19941_13_gram125_run0_eq : (box19941_13_gram123_right.bind (run row19941Orientation.signs 19 0xa6535362653263b03210a3b7b6a7a5b4a65321536052653254b163b153b150b1b341b731b031)) = box19941_13_gram125_run0 := by decide +kernel

private theorem box19941_13_gram125_run : box19941_13_gram123_right.bind (run row19941Orientation.signs 19 0xa6535362653263b03210a3b7b6a7a5b4a65321536052653254b163b153b150b1b341b731b031) = box19941_13_gram125_run0 :=
  box19941_13_gram125_run0_eq

def box19941_13_gram125 : Tree 12 := .close 19 0xa6535362653263b03210a3b7b6a7a5b4a65321536052653254b163b153b150b1b341b731b031
private theorem box19941_13_gram125_checked : box19941_13_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram123_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram125_run (by decide +kernel)

def box19941_13_gram123 : Tree 12 := .split 42 0xb6a761b4a67464b1b6a761b4a67464b1b6a761b4a67464b1b6a761b4a67464b16120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b671612061b460b464b1b6716120 1 11 (78657869258930) box19941_13_gram124 box19941_13_gram125
private theorem box19941_13_gram123_checked : box19941_13_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram123_run box19941_13_gram123_left_eq box19941_13_gram123_right_eq box19941_13_gram124_checked box19941_13_gram125_checked

private def box19941_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram122_right.bind (run row19941Orientation.signs 32 0x907490629271976172619031403143b074ba93b861a7a67597b475b461b460b491a4a974a67461526052653250b140b1b6714371b74164b063707230612074bab6a760b4a674b07364b1b7a1b6714351b7417031612074ba71baa5b4a1b460b474b164b154b140b1b671))).map Grid.toRows)
private def box19941_13_gram126_run0 : Option (Grid 12) := box19941_13_gram126_run0Rows.map Grid.ofRows
private theorem box19941_13_gram126_run0_eq : (box19941_13_gram122_right.bind (run row19941Orientation.signs 32 0x907490629271976172619031403143b074ba93b861a7a67597b475b461b460b491a4a974a67461526052653250b140b1b6714371b74164b063707230612074bab6a760b4a674b07364b1b7a1b6714351b7417031612074ba71baa5b4a1b460b474b164b154b140b1b671)) = box19941_13_gram126_run0 := by decide +kernel

private def box19941_13_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram126_run0.bind (run row19941Orientation.signs 21 0x907490629271976172619031403143b074ba93b861a7a67597b475b461b460b491a4a974a67461526052))).map Grid.toRows)
private def box19941_13_gram126_run32 : Option (Grid 12) := box19941_13_gram126_run32Rows.map Grid.ofRows
private theorem box19941_13_gram126_run32_eq : (box19941_13_gram126_run0.bind (run row19941Orientation.signs 21 0x907490629271976172619031403143b074ba93b861a7a67597b475b461b460b491a4a974a67461526052)) = box19941_13_gram126_run32 := by decide +kernel

private theorem box19941_13_gram126_run : box19941_13_gram122_right.bind (run row19941Orientation.signs 53 0x907490629271976172619031403143b074ba93b861a7a67597b475b461b460b491a4a974a67461526052653250b140b1b6714371b74164b063707230612074bab6a760b4a674b07364b1b7a1b6714351b7417031612074ba71baa5b4a1b460b474b164b154b140b1b671) = box19941_13_gram126_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x907490629271976172619031403143b074ba93b861a7a67597b475b461b460b491a4a974a67461526052653250b140b1b6714371b74164b063707230612074bab6a760b4a674b07364b1b7a1b6714351b7417031612074ba71baa5b4a1b460b474b164b154b140b1b671 box19941_13_gram126_run0_eq (box19941_13_gram126_run32_eq)

def box19941_13_gram126 : Tree 12 := .close 53 0x907490629271976172619031403143b074ba93b861a7a67597b475b461b460b491a4a974a67461526052653250b140b1b6714371b74164b063707230612074bab6a760b4a674b07364b1b7a1b6714351b7417031612074ba71baa5b4a1b460b474b164b154b140b1b671
private theorem box19941_13_gram126_checked : box19941_13_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram122_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram126_run (by decide +kernel)

def box19941_13_gram122 : Tree 12 := .split 20 0xb6a7a653653263206052653250b1657163206120b073605250b1708174baa3b787b381b3b073b731 4 11 (55436766490183) box19941_13_gram123 box19941_13_gram126
private theorem box19941_13_gram122_checked : box19941_13_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram121_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram122_run box19941_13_gram122_left_eq box19941_13_gram122_right_eq box19941_13_gram123_checked box19941_13_gram126_checked

private theorem box19941_13_gram127_run : box19941_13_gram121_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram121_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram121_right

private def box19941_13_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram121_right 0 0 4 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram127_left : Option (Grid 12) := box19941_13_gram127_leftRows.map Grid.ofRows
private theorem box19941_13_gram127_left_eq : splitChild? row19941Orientation.signs box19941_13_gram121_right 0 0 4 11 (55436766490183) false = box19941_13_gram127_left := by decide +kernel

private def box19941_13_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram121_right 0 0 4 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram127_right : Option (Grid 12) := box19941_13_gram127_rightRows.map Grid.ofRows
private theorem box19941_13_gram127_right_eq : splitChild? row19941Orientation.signs box19941_13_gram121_right 0 0 4 11 (55436766490183) true = box19941_13_gram127_right := by decide +kernel

private def box19941_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram127_left.bind (run row19941Orientation.signs 21 0xb6a7a6536532632061206052653250b1a3416320b073605250b14351705175ba71baa5b4a1b4b07354b1))).map Grid.toRows)
private def box19941_13_gram128_run0 : Option (Grid 12) := box19941_13_gram128_run0Rows.map Grid.ofRows
private theorem box19941_13_gram128_run0_eq : (box19941_13_gram127_left.bind (run row19941Orientation.signs 21 0xb6a7a6536532632061206052653250b1a3416320b073605250b14351705175ba71baa5b4a1b4b07354b1)) = box19941_13_gram128_run0 := by decide +kernel

private theorem box19941_13_gram128_run : box19941_13_gram127_left.bind (run row19941Orientation.signs 21 0xb6a7a6536532632061206052653250b1a3416320b073605250b14351705175ba71baa5b4a1b4b07354b1) = box19941_13_gram128_run0 :=
  box19941_13_gram128_run0_eq

private def box19941_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram128_run0 0 0 1 11 (78657869258930) false).map Grid.toRows)
private def box19941_13_gram128_left : Option (Grid 12) := box19941_13_gram128_leftRows.map Grid.ofRows
private theorem box19941_13_gram128_left_eq : splitChild? row19941Orientation.signs box19941_13_gram128_run0 0 0 1 11 (78657869258930) false = box19941_13_gram128_left := by decide +kernel

private def box19941_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram128_run0 0 0 1 11 (78657869258930) true).map Grid.toRows)
private def box19941_13_gram128_right : Option (Grid 12) := box19941_13_gram128_rightRows.map Grid.ofRows
private theorem box19941_13_gram128_right_eq : splitChild? row19941Orientation.signs box19941_13_gram128_run0 0 0 1 11 (78657869258930) true = box19941_13_gram128_right := by decide +kernel

private def box19941_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram128_left.bind (run row19941Orientation.signs 32 0x631061b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b460b4b654b073a6536052653250b164b0b680b730b6a763758694b073a6536532b67184b064b0b7306320612075baa5b4a1b4605254b170b150b140b1b671b051))).map Grid.toRows)
private def box19941_13_gram129_run0 : Option (Grid 12) := box19941_13_gram129_run0Rows.map Grid.ofRows
private theorem box19941_13_gram129_run0_eq : (box19941_13_gram128_left.bind (run row19941Orientation.signs 32 0x631061b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b460b4b654b073a6536052653250b164b0b680b730b6a763758694b073a6536532b67184b064b0b7306320612075baa5b4a1b4605254b170b150b140b1b671b051)) = box19941_13_gram129_run0 := by decide +kernel

private def box19941_13_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram129_run0.bind (run row19941Orientation.signs 18 0x631061b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b4))).map Grid.toRows)
private def box19941_13_gram129_run32 : Option (Grid 12) := box19941_13_gram129_run32Rows.map Grid.ofRows
private theorem box19941_13_gram129_run32_eq : (box19941_13_gram129_run0.bind (run row19941Orientation.signs 18 0x631061b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b4)) = box19941_13_gram129_run32 := by decide +kernel

private theorem box19941_13_gram129_run : box19941_13_gram128_left.bind (run row19941Orientation.signs 50 0x631061b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b460b4b654b073a6536052653250b164b0b680b730b6a763758694b073a6536532b67184b064b0b7306320612075baa5b4a1b4605254b170b150b140b1b671b051) = box19941_13_gram129_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x631061b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b460b4b654b073a6536052653250b164b0b680b730b6a763758694b073a6536532b67184b064b0b7306320612075baa5b4a1b4605254b170b150b140b1b671b051 box19941_13_gram129_run0_eq (box19941_13_gram129_run32_eq)

def box19941_13_gram129 : Tree 12 := .close 50 0x631061b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b460b4b654b073a6536052653250b164b0b680b730b6a763758694b073a6536532b67184b064b0b7306320612075baa5b4a1b4605254b170b150b140b1b671b051
private theorem box19941_13_gram129_checked : box19941_13_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram129_run (by decide +kernel)

private def box19941_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram128_right.bind (run row19941Orientation.signs 32 0x631061ba61b460b4b6546052653264b063b06370b6a760b4b654a6536052653250b140b1b671a341703164b06320612071bab6a7a1b460b4b073605254b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_13_gram130_run0 : Option (Grid 12) := box19941_13_gram130_run0Rows.map Grid.ofRows
private theorem box19941_13_gram130_run0_eq : (box19941_13_gram128_right.bind (run row19941Orientation.signs 32 0x631061ba61b460b4b6546052653264b063b06370b6a760b4b654a6536052653250b140b1b671a341703164b06320612071bab6a7a1b460b4b073605254b150b140b1b671b051b731)) = box19941_13_gram130_run0 := by decide +kernel

private def box19941_13_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram130_run0.bind (run row19941Orientation.signs 4 0x631061ba61b460b4))).map Grid.toRows)
private def box19941_13_gram130_run32 : Option (Grid 12) := box19941_13_gram130_run32Rows.map Grid.ofRows
private theorem box19941_13_gram130_run32_eq : (box19941_13_gram130_run0.bind (run row19941Orientation.signs 4 0x631061ba61b460b4)) = box19941_13_gram130_run32 := by decide +kernel

private theorem box19941_13_gram130_run : box19941_13_gram128_right.bind (run row19941Orientation.signs 36 0x631061ba61b460b4b6546052653264b063b06370b6a760b4b654a6536052653250b140b1b671a341703164b06320612071bab6a7a1b460b4b073605254b150b140b1b671b051b731) = box19941_13_gram130_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x631061ba61b460b4b6546052653264b063b06370b6a760b4b654a6536052653250b140b1b671a341703164b06320612071bab6a7a1b460b4b073605254b150b140b1b671b051b731 box19941_13_gram130_run0_eq (box19941_13_gram130_run32_eq)

def box19941_13_gram130 : Tree 12 := .close 36 0x631061ba61b460b4b6546052653264b063b06370b6a760b4b654a6536052653250b140b1b671a341703164b06320612071bab6a7a1b460b4b073605254b150b140b1b671b051b731
private theorem box19941_13_gram130_checked : box19941_13_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram128_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram130_run (by decide +kernel)

def box19941_13_gram128 : Tree 12 := .split 21 0xb6a7a6536532632061206052653250b1a3416320b073605250b14351705175ba71baa5b4a1b4b07354b1 1 11 (78657869258930) box19941_13_gram129 box19941_13_gram130
private theorem box19941_13_gram128_checked : box19941_13_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram127_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram128_run box19941_13_gram128_left_eq box19941_13_gram128_right_eq box19941_13_gram129_checked box19941_13_gram130_checked

private def box19941_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram127_right.bind (run row19941Orientation.signs 32 0xb6a1a671b65161a7a67575b461b46532a6b164b1b671b741637074bab6a761b460b4b6546152653264b1b7a1b671b741637074bab6a760b4a65361526052653250b140b1b671b741637074ba60b4b671b741612074bab6a7b073a6536052653250b140b1b741637074bab74174baa3b4b754b07343714351703175ba74ba71baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_13_gram131_run0 : Option (Grid 12) := box19941_13_gram131_run0Rows.map Grid.ofRows
private theorem box19941_13_gram131_run0_eq : (box19941_13_gram127_right.bind (run row19941Orientation.signs 32 0xb6a1a671b65161a7a67575b461b46532a6b164b1b671b741637074bab6a761b460b4b6546152653264b1b7a1b671b741637074bab6a760b4a65361526052653250b140b1b671b741637074ba60b4b671b741612074bab6a7b073a6536052653250b140b1b741637074bab74174baa3b4b754b07343714351703175ba74ba71baa5b4a1b474b154b1)) = box19941_13_gram131_run0 := by decide +kernel

private def box19941_13_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram131_run0.bind (run row19941Orientation.signs 32 0xb6a1a671b65161a7a67575b461b46532a6b164b1b671b741637074bab6a761b460b4b6546152653264b1b7a1b671b741637074bab6a760b4a65361526052653250b140b1b671b741))).map Grid.toRows)
private def box19941_13_gram131_run32 : Option (Grid 12) := box19941_13_gram131_run32Rows.map Grid.ofRows
private theorem box19941_13_gram131_run32_eq : (box19941_13_gram131_run0.bind (run row19941Orientation.signs 32 0xb6a1a671b65161a7a67575b461b46532a6b164b1b671b741637074bab6a761b460b4b6546152653264b1b7a1b671b741637074bab6a760b4a65361526052653250b140b1b671b741)) = box19941_13_gram131_run32 := by decide +kernel

private def box19941_13_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram131_run32.bind (run row19941Orientation.signs 4 0xb6a1a671b65161a7))).map Grid.toRows)
private def box19941_13_gram131_run64 : Option (Grid 12) := box19941_13_gram131_run64Rows.map Grid.ofRows
private theorem box19941_13_gram131_run64_eq : (box19941_13_gram131_run32.bind (run row19941Orientation.signs 4 0xb6a1a671b65161a7)) = box19941_13_gram131_run64 := by decide +kernel

private theorem box19941_13_gram131_run : box19941_13_gram127_right.bind (run row19941Orientation.signs 68 0xb6a1a671b65161a7a67575b461b46532a6b164b1b671b741637074bab6a761b460b4b6546152653264b1b7a1b671b741637074bab6a760b4a65361526052653250b140b1b671b741637074ba60b4b671b741612074bab6a7b073a6536052653250b140b1b741637074bab74174baa3b4b754b07343714351703175ba74ba71baa5b4a1b474b154b1) = box19941_13_gram131_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0xb6a1a671b65161a7a67575b461b46532a6b164b1b671b741637074bab6a761b460b4b6546152653264b1b7a1b671b741637074bab6a760b4a65361526052653250b140b1b671b741637074ba60b4b671b741612074bab6a7b073a6536052653250b140b1b741637074bab74174baa3b4b754b07343714351703175ba74ba71baa5b4a1b474b154b1 box19941_13_gram131_run0_eq (run_from_eq row19941Orientation.signs 32 4 0xb6a1a671b65161a7a67575b461b46532a6b164b1b671b741637074bab6a761b460b4b6546152653264b1b7a1b671b741637074bab6a760b4a65361526052653250b140b1b671b741 box19941_13_gram131_run32_eq (box19941_13_gram131_run64_eq))

def box19941_13_gram131 : Tree 12 := .close 68 0xb6a1a671b65161a7a67575b461b46532a6b164b1b671b741637074bab6a761b460b4b6546152653264b1b7a1b671b741637074bab6a760b4a65361526052653250b140b1b671b741637074ba60b4b671b741612074bab6a7b073a6536052653250b140b1b741637074bab74174baa3b4b754b07343714351703175ba74ba71baa5b4a1b474b154b1
private theorem box19941_13_gram131_checked : box19941_13_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram127_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram131_run (by decide +kernel)

def box19941_13_gram127 : Tree 12 := .split 0 0x0 4 11 (55436766490183) box19941_13_gram128 box19941_13_gram131
private theorem box19941_13_gram127_checked : box19941_13_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram121_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram127_run box19941_13_gram127_left_eq box19941_13_gram127_right_eq box19941_13_gram128_checked box19941_13_gram131_checked

def box19941_13_gram121 : Tree 12 := .split 4 0x70b474baa5b454b1 3 11 (-126112259280631) box19941_13_gram122 box19941_13_gram127
theorem box19941_13_gram121_checked : box19941_13_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram109_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram121_run box19941_13_gram121_left_eq box19941_13_gram121_right_eq box19941_13_gram122_checked box19941_13_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
