module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

/-! # Gram checks for row 19941 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram0_right.bind (run row19941Orientation.signs 19 0x6532632061203210725321536052502182302130321021532130321021536032b35121303210))).map Grid.toRows)
private def box19941_0_gram114_run0 : Option (Grid 12) := box19941_0_gram114_run0Rows.map Grid.ofRows
private theorem box19941_0_gram114_run0_eq : (box19941_0_gram0_right.bind (run row19941Orientation.signs 19 0x6532632061203210725321536052502182302130321021532130321021536032b35121303210)) = box19941_0_gram114_run0 := by decide +kernel

private theorem box19941_0_gram114_run : box19941_0_gram0_right.bind (run row19941Orientation.signs 19 0x6532632061203210725321536052502182302130321021532130321021536032b35121303210) = box19941_0_gram114_run0 :=
  box19941_0_gram114_run0_eq

private def box19941_0_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram114_run0 0 0 4 11 (108791239582945) false).map Grid.toRows)
private def box19941_0_gram114_left : Option (Grid 12) := box19941_0_gram114_leftRows.map Grid.ofRows
private theorem box19941_0_gram114_left_eq : splitChild? row19941Orientation.signs box19941_0_gram114_run0 0 0 4 11 (108791239582945) false = box19941_0_gram114_left := by decide +kernel

private def box19941_0_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram114_run0 0 0 4 11 (108791239582945) true).map Grid.toRows)
private def box19941_0_gram114_right : Option (Grid 12) := box19941_0_gram114_rightRows.map Grid.ofRows
private theorem box19941_0_gram114_right_eq : splitChild? row19941Orientation.signs box19941_0_gram114_run0 0 0 4 11 (108791239582945) true = box19941_0_gram114_right := by decide +kernel

private theorem box19941_0_gram115_run : box19941_0_gram114_left.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram114_left :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram114_left

private def box19941_0_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram114_left 0 0 3 11 (-81632157131557) false).map Grid.toRows)
private def box19941_0_gram115_left : Option (Grid 12) := box19941_0_gram115_leftRows.map Grid.ofRows
private theorem box19941_0_gram115_left_eq : splitChild? row19941Orientation.signs box19941_0_gram114_left 0 0 3 11 (-81632157131557) false = box19941_0_gram115_left := by decide +kernel

private def box19941_0_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram114_left 0 0 3 11 (-81632157131557) true).map Grid.toRows)
private def box19941_0_gram115_right : Option (Grid 12) := box19941_0_gram115_rightRows.map Grid.ofRows
private theorem box19941_0_gram115_right_eq : splitChild? row19941Orientation.signs box19941_0_gram114_left 0 0 3 11 (-81632157131557) true = box19941_0_gram115_right := by decide +kernel

private theorem box19941_0_gram116_run : box19941_0_gram115_left.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram115_left :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram115_left

private def box19941_0_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram115_left 0 0 4 11 (61200558828427) false).map Grid.toRows)
private def box19941_0_gram116_left : Option (Grid 12) := box19941_0_gram116_leftRows.map Grid.ofRows
private theorem box19941_0_gram116_left_eq : splitChild? row19941Orientation.signs box19941_0_gram115_left 0 0 4 11 (61200558828427) false = box19941_0_gram116_left := by decide +kernel

private def box19941_0_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram115_left 0 0 4 11 (61200558828427) true).map Grid.toRows)
private def box19941_0_gram116_right : Option (Grid 12) := box19941_0_gram116_rightRows.map Grid.ofRows
private theorem box19941_0_gram116_right_eq : splitChild? row19941Orientation.signs box19941_0_gram115_left 0 0 4 11 (61200558828427) true = box19941_0_gram116_right := by decide +kernel

private def box19941_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram116_left.bind (run row19941Orientation.signs 2 0xa1b4b041))).map Grid.toRows)
private def box19941_0_gram117_run0 : Option (Grid 12) := box19941_0_gram117_run0Rows.map Grid.ofRows
private theorem box19941_0_gram117_run0_eq : (box19941_0_gram116_left.bind (run row19941Orientation.signs 2 0xa1b4b041)) = box19941_0_gram117_run0 := by decide +kernel

private theorem box19941_0_gram117_run : box19941_0_gram116_left.bind (run row19941Orientation.signs 2 0xa1b4b041) = box19941_0_gram117_run0 :=
  box19941_0_gram117_run0_eq

private def box19941_0_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram117_run0 0 0 1 11 (145749448886183) false).map Grid.toRows)
private def box19941_0_gram117_left : Option (Grid 12) := box19941_0_gram117_leftRows.map Grid.ofRows
private theorem box19941_0_gram117_left_eq : splitChild? row19941Orientation.signs box19941_0_gram117_run0 0 0 1 11 (145749448886183) false = box19941_0_gram117_left := by decide +kernel

private def box19941_0_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram117_run0 0 0 1 11 (145749448886183) true).map Grid.toRows)
private def box19941_0_gram117_right : Option (Grid 12) := box19941_0_gram117_rightRows.map Grid.ofRows
private theorem box19941_0_gram117_right_eq : splitChild? row19941Orientation.signs box19941_0_gram117_run0 0 0 1 11 (145749448886183) true = box19941_0_gram117_right := by decide +kernel

private def box19941_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram117_left.bind (run row19941Orientation.signs 16 0x6532a341743063206052a2b5a5b450b4b253a5b154b143b1b251b051b341b731))).map Grid.toRows)
private def box19941_0_gram118_run0 : Option (Grid 12) := box19941_0_gram118_run0Rows.map Grid.ofRows
private theorem box19941_0_gram118_run0_eq : (box19941_0_gram117_left.bind (run row19941Orientation.signs 16 0x6532a341743063206052a2b5a5b450b4b253a5b154b143b1b251b051b341b731)) = box19941_0_gram118_run0 := by decide +kernel

private theorem box19941_0_gram118_run : box19941_0_gram117_left.bind (run row19941Orientation.signs 16 0x6532a341743063206052a2b5a5b450b4b253a5b154b143b1b251b051b341b731) = box19941_0_gram118_run0 :=
  box19941_0_gram118_run0_eq

private def box19941_0_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram118_run0 0 0 3 11 (-110138519346326) false).map Grid.toRows)
private def box19941_0_gram118_left : Option (Grid 12) := box19941_0_gram118_leftRows.map Grid.ofRows
private theorem box19941_0_gram118_left_eq : splitChild? row19941Orientation.signs box19941_0_gram118_run0 0 0 3 11 (-110138519346326) false = box19941_0_gram118_left := by decide +kernel

private def box19941_0_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram118_run0 0 0 3 11 (-110138519346326) true).map Grid.toRows)
private def box19941_0_gram118_right : Option (Grid 12) := box19941_0_gram118_rightRows.map Grid.ofRows
private theorem box19941_0_gram118_right_eq : splitChild? row19941Orientation.signs box19941_0_gram118_run0 0 0 3 11 (-110138519346326) true = box19941_0_gram118_right := by decide +kernel

private def box19941_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram118_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_0_gram119_run0 : Option (Grid 12) := box19941_0_gram119_run0Rows.map Grid.ofRows
private theorem box19941_0_gram119_run0_eq : (box19941_0_gram118_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_0_gram119_run0 := by decide +kernel

private theorem box19941_0_gram119_run : box19941_0_gram118_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_0_gram119_run0 :=
  box19941_0_gram119_run0_eq

def box19941_0_gram119 : Tree 12 := .close 1 0xb031
private theorem box19941_0_gram119_checked : box19941_0_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram118_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram119_run (by decide +kernel)

private def box19941_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram118_right.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a775b4b754a5b321535362a632632065a7a27674a5a6536052a35175ba50b4a5b3b073a532708187b3a2b372b381b3b253))).map Grid.toRows)
private def box19941_0_gram120_run0 : Option (Grid 12) := box19941_0_gram120_run0Rows.map Grid.ofRows
private theorem box19941_0_gram120_run0_eq : (box19941_0_gram118_right.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a775b4b754a5b321535362a632632065a7a27674a5a6536052a35175ba50b4a5b3b073a532708187b3a2b372b381b3b253)) = box19941_0_gram120_run0 := by decide +kernel

private theorem box19941_0_gram120_run : box19941_0_gram118_right.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a775b4b754a5b321535362a632632065a7a27674a5a6536052a35175ba50b4a5b3b073a532708187b3a2b372b381b3b253) = box19941_0_gram120_run0 :=
  box19941_0_gram120_run0_eq

def box19941_0_gram120 : Tree 12 := .close 32 0x306263526052503150212130321065a775b4b754a5b321535362a632632065a7a27674a5a6536052a35175ba50b4a5b3b073a532708187b3a2b372b381b3b253
private theorem box19941_0_gram120_checked : box19941_0_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram118_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram120_run (by decide +kernel)

def box19941_0_gram118 : Tree 12 := .split 16 0x6532a341743063206052a2b5a5b450b4b253a5b154b143b1b251b051b341b731 3 11 (-110138519346326) box19941_0_gram119 box19941_0_gram120
private theorem box19941_0_gram118_checked : box19941_0_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram117_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram118_run box19941_0_gram118_left_eq box19941_0_gram118_right_eq box19941_0_gram119_checked box19941_0_gram120_checked

private def box19941_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram117_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_0_gram121_run0 : Option (Grid 12) := box19941_0_gram121_run0Rows.map Grid.ofRows
private theorem box19941_0_gram121_run0_eq : (box19941_0_gram117_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_0_gram121_run0 := by decide +kernel

private theorem box19941_0_gram121_run : box19941_0_gram117_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_0_gram121_run0 :=
  box19941_0_gram121_run0_eq

def box19941_0_gram121 : Tree 12 := .close 1 0xb031
private theorem box19941_0_gram121_checked : box19941_0_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram117_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram121_run (by decide +kernel)

def box19941_0_gram117 : Tree 12 := .split 2 0xa1b4b041 1 11 (145749448886183) box19941_0_gram118 box19941_0_gram121
private theorem box19941_0_gram117_checked : box19941_0_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram116_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram117_run box19941_0_gram117_left_eq box19941_0_gram117_right_eq box19941_0_gram118_checked box19941_0_gram121_checked

private theorem box19941_0_gram122_run : box19941_0_gram116_right.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram116_right :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram116_right

private def box19941_0_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram116_right 0 0 1 11 (144180301072917) false).map Grid.toRows)
private def box19941_0_gram122_left : Option (Grid 12) := box19941_0_gram122_leftRows.map Grid.ofRows
private theorem box19941_0_gram122_left_eq : splitChild? row19941Orientation.signs box19941_0_gram116_right 0 0 1 11 (144180301072917) false = box19941_0_gram122_left := by decide +kernel

private def box19941_0_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram116_right 0 0 1 11 (144180301072917) true).map Grid.toRows)
private def box19941_0_gram122_right : Option (Grid 12) := box19941_0_gram122_rightRows.map Grid.ofRows
private theorem box19941_0_gram122_right_eq : splitChild? row19941Orientation.signs box19941_0_gram116_right 0 0 1 11 (144180301072917) true = box19941_0_gram122_right := by decide +kernel

private def box19941_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram122_left.bind (run row19941Orientation.signs 7 0xa3547532435174baa5b454b1b731))).map Grid.toRows)
private def box19941_0_gram123_run0 : Option (Grid 12) := box19941_0_gram123_run0Rows.map Grid.ofRows
private theorem box19941_0_gram123_run0_eq : (box19941_0_gram122_left.bind (run row19941Orientation.signs 7 0xa3547532435174baa5b454b1b731)) = box19941_0_gram123_run0 := by decide +kernel

private theorem box19941_0_gram123_run : box19941_0_gram122_left.bind (run row19941Orientation.signs 7 0xa3547532435174baa5b454b1b731) = box19941_0_gram123_run0 :=
  box19941_0_gram123_run0_eq

private def box19941_0_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram123_run0 0 0 4 11 (84995899205686) false).map Grid.toRows)
private def box19941_0_gram123_left : Option (Grid 12) := box19941_0_gram123_leftRows.map Grid.ofRows
private theorem box19941_0_gram123_left_eq : splitChild? row19941Orientation.signs box19941_0_gram123_run0 0 0 4 11 (84995899205686) false = box19941_0_gram123_left := by decide +kernel

private def box19941_0_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram123_run0 0 0 4 11 (84995899205686) true).map Grid.toRows)
private def box19941_0_gram123_right : Option (Grid 12) := box19941_0_gram123_rightRows.map Grid.ofRows
private theorem box19941_0_gram123_right_eq : splitChild? row19941Orientation.signs box19941_0_gram123_run0 0 0 4 11 (84995899205686) true = box19941_0_gram123_right := by decide +kernel

private def box19941_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram123_left.bind (run row19941Orientation.signs 8 0x536265a7a653a3756375a5b475b454b1))).map Grid.toRows)
private def box19941_0_gram124_run0 : Option (Grid 12) := box19941_0_gram124_run0Rows.map Grid.ofRows
private theorem box19941_0_gram124_run0_eq : (box19941_0_gram123_left.bind (run row19941Orientation.signs 8 0x536265a7a653a3756375a5b475b454b1)) = box19941_0_gram124_run0 := by decide +kernel

private theorem box19941_0_gram124_run : box19941_0_gram123_left.bind (run row19941Orientation.signs 8 0x536265a7a653a3756375a5b475b454b1) = box19941_0_gram124_run0 :=
  box19941_0_gram124_run0_eq

def box19941_0_gram124 : Tree 12 := .close 8 0x536265a7a653a3756375a5b475b454b1
private theorem box19941_0_gram124_checked : box19941_0_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram123_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram124_run (by decide +kernel)

private def box19941_0_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram123_right.bind (run row19941Orientation.signs 7 0x5362635265a7a653a375a5b475b4))).map Grid.toRows)
private def box19941_0_gram125_run0 : Option (Grid 12) := box19941_0_gram125_run0Rows.map Grid.ofRows
private theorem box19941_0_gram125_run0_eq : (box19941_0_gram123_right.bind (run row19941Orientation.signs 7 0x5362635265a7a653a375a5b475b4)) = box19941_0_gram125_run0 := by decide +kernel

private theorem box19941_0_gram125_run : box19941_0_gram123_right.bind (run row19941Orientation.signs 7 0x5362635265a7a653a375a5b475b4) = box19941_0_gram125_run0 :=
  box19941_0_gram125_run0_eq

def box19941_0_gram125 : Tree 12 := .close 7 0x5362635265a7a653a375a5b475b4
private theorem box19941_0_gram125_checked : box19941_0_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram123_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram125_run (by decide +kernel)

def box19941_0_gram123 : Tree 12 := .split 7 0xa3547532435174baa5b454b1b731 4 11 (84995899205686) box19941_0_gram124 box19941_0_gram125
private theorem box19941_0_gram123_checked : box19941_0_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram122_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram123_run box19941_0_gram123_left_eq box19941_0_gram123_right_eq box19941_0_gram124_checked box19941_0_gram125_checked

private def box19941_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram122_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_0_gram126_run0 : Option (Grid 12) := box19941_0_gram126_run0Rows.map Grid.ofRows
private theorem box19941_0_gram126_run0_eq : (box19941_0_gram122_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_0_gram126_run0 := by decide +kernel

private theorem box19941_0_gram126_run : box19941_0_gram122_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_0_gram126_run0 :=
  box19941_0_gram126_run0_eq

def box19941_0_gram126 : Tree 12 := .close 1 0xb031
private theorem box19941_0_gram126_checked : box19941_0_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram122_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram126_run (by decide +kernel)

def box19941_0_gram122 : Tree 12 := .split 0 0x0 1 11 (144180301072917) box19941_0_gram123 box19941_0_gram126
private theorem box19941_0_gram122_checked : box19941_0_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram116_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram122_run box19941_0_gram122_left_eq box19941_0_gram122_right_eq box19941_0_gram123_checked box19941_0_gram126_checked

def box19941_0_gram116 : Tree 12 := .split 0 0x0 4 11 (61200558828427) box19941_0_gram117 box19941_0_gram122
private theorem box19941_0_gram116_checked : box19941_0_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram116_run box19941_0_gram116_left_eq box19941_0_gram116_right_eq box19941_0_gram117_checked box19941_0_gram122_checked

private def box19941_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram115_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_0_gram127_run0 : Option (Grid 12) := box19941_0_gram127_run0Rows.map Grid.ofRows
private theorem box19941_0_gram127_run0_eq : (box19941_0_gram115_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_0_gram127_run0 := by decide +kernel

private theorem box19941_0_gram127_run : box19941_0_gram115_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_0_gram127_run0 :=
  box19941_0_gram127_run0_eq

private def box19941_0_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram127_run0 0 0 1 11 (156381920337462) false).map Grid.toRows)
private def box19941_0_gram127_left : Option (Grid 12) := box19941_0_gram127_leftRows.map Grid.ofRows
private theorem box19941_0_gram127_left_eq : splitChild? row19941Orientation.signs box19941_0_gram127_run0 0 0 1 11 (156381920337462) false = box19941_0_gram127_left := by decide +kernel

private def box19941_0_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram127_run0 0 0 1 11 (156381920337462) true).map Grid.toRows)
private def box19941_0_gram127_right : Option (Grid 12) := box19941_0_gram127_rightRows.map Grid.ofRows
private theorem box19941_0_gram127_right_eq : splitChild? row19941Orientation.signs box19941_0_gram127_run0 0 0 1 11 (156381920337462) true = box19941_0_gram127_right := by decide +kernel

private def box19941_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram127_left.bind (run row19941Orientation.signs 2 0xb051b721))).map Grid.toRows)
private def box19941_0_gram128_run0 : Option (Grid 12) := box19941_0_gram128_run0Rows.map Grid.ofRows
private theorem box19941_0_gram128_run0_eq : (box19941_0_gram127_left.bind (run row19941Orientation.signs 2 0xb051b721)) = box19941_0_gram128_run0 := by decide +kernel

private theorem box19941_0_gram128_run : box19941_0_gram127_left.bind (run row19941Orientation.signs 2 0xb051b721) = box19941_0_gram128_run0 :=
  box19941_0_gram128_run0_eq

private def box19941_0_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram128_run0 0 0 4 11 (61200558828427) false).map Grid.toRows)
private def box19941_0_gram128_left : Option (Grid 12) := box19941_0_gram128_leftRows.map Grid.ofRows
private theorem box19941_0_gram128_left_eq : splitChild? row19941Orientation.signs box19941_0_gram128_run0 0 0 4 11 (61200558828427) false = box19941_0_gram128_left := by decide +kernel

private def box19941_0_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram128_run0 0 0 4 11 (61200558828427) true).map Grid.toRows)
private def box19941_0_gram128_right : Option (Grid 12) := box19941_0_gram128_rightRows.map Grid.ofRows
private theorem box19941_0_gram128_right_eq : splitChild? row19941Orientation.signs box19941_0_gram128_run0 0 0 4 11 (61200558828427) true = box19941_0_gram128_right := by decide +kernel

private def box19941_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram128_left.bind (run row19941Orientation.signs 23 0x63a5a6756375a5b475b465a3a6536532b74054bab4a574a5637575b4a5b37541a341743143b5a1b454b354b143b0))).map Grid.toRows)
private def box19941_0_gram129_run0 : Option (Grid 12) := box19941_0_gram129_run0Rows.map Grid.ofRows
private theorem box19941_0_gram129_run0_eq : (box19941_0_gram128_left.bind (run row19941Orientation.signs 23 0x63a5a6756375a5b475b465a3a6536532b74054bab4a574a5637575b4a5b37541a341743143b5a1b454b354b143b0)) = box19941_0_gram129_run0 := by decide +kernel

private theorem box19941_0_gram129_run : box19941_0_gram128_left.bind (run row19941Orientation.signs 23 0x63a5a6756375a5b475b465a3a6536532b74054bab4a574a5637575b4a5b37541a341743143b5a1b454b354b143b0) = box19941_0_gram129_run0 :=
  box19941_0_gram129_run0_eq

def box19941_0_gram129 : Tree 12 := .close 23 0x63a5a6756375a5b475b465a3a6536532b74054bab4a574a5637575b4a5b37541a341743143b5a1b454b354b143b0
private theorem box19941_0_gram129_checked : box19941_0_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram129_run (by decide +kernel)

private def box19941_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram128_right.bind (run row19941Orientation.signs 4 0x70b474baa5b454b1))).map Grid.toRows)
private def box19941_0_gram130_run0 : Option (Grid 12) := box19941_0_gram130_run0Rows.map Grid.ofRows
private theorem box19941_0_gram130_run0_eq : (box19941_0_gram128_right.bind (run row19941Orientation.signs 4 0x70b474baa5b454b1)) = box19941_0_gram130_run0 := by decide +kernel

private theorem box19941_0_gram130_run : box19941_0_gram128_right.bind (run row19941Orientation.signs 4 0x70b474baa5b454b1) = box19941_0_gram130_run0 :=
  box19941_0_gram130_run0_eq

private def box19941_0_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram130_run0 0 0 3 11 (-47621017602734) false).map Grid.toRows)
private def box19941_0_gram130_left : Option (Grid 12) := box19941_0_gram130_leftRows.map Grid.ofRows
private theorem box19941_0_gram130_left_eq : splitChild? row19941Orientation.signs box19941_0_gram130_run0 0 0 3 11 (-47621017602734) false = box19941_0_gram130_left := by decide +kernel

private def box19941_0_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram130_run0 0 0 3 11 (-47621017602734) true).map Grid.toRows)
private def box19941_0_gram130_right : Option (Grid 12) := box19941_0_gram130_rightRows.map Grid.ofRows
private theorem box19941_0_gram130_right_eq : splitChild? row19941Orientation.signs box19941_0_gram130_run0 0 0 3 11 (-47621017602734) true = box19941_0_gram130_right := by decide +kernel

private def box19941_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram130_left.bind (run row19941Orientation.signs 16 0x30626352605265a7a653a37575b4a5b374baa3b7b73070b4753274ba72b3b730))).map Grid.toRows)
private def box19941_0_gram131_run0 : Option (Grid 12) := box19941_0_gram131_run0Rows.map Grid.ofRows
private theorem box19941_0_gram131_run0_eq : (box19941_0_gram130_left.bind (run row19941Orientation.signs 16 0x30626352605265a7a653a37575b4a5b374baa3b7b73070b4753274ba72b3b730)) = box19941_0_gram131_run0 := by decide +kernel

private theorem box19941_0_gram131_run : box19941_0_gram130_left.bind (run row19941Orientation.signs 16 0x30626352605265a7a653a37575b4a5b374baa3b7b73070b4753274ba72b3b730) = box19941_0_gram131_run0 :=
  box19941_0_gram131_run0_eq

def box19941_0_gram131 : Tree 12 := .close 16 0x30626352605265a7a653a37575b4a5b374baa3b7b73070b4753274ba72b3b730
private theorem box19941_0_gram131_checked : box19941_0_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram130_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram131_run (by decide +kernel)

private def box19941_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram130_right.bind (run row19941Orientation.signs 12 0xb063b65363b260b2b65265326320321021b5b683b083b253))).map Grid.toRows)
private def box19941_0_gram132_run0 : Option (Grid 12) := box19941_0_gram132_run0Rows.map Grid.ofRows
private theorem box19941_0_gram132_run0_eq : (box19941_0_gram130_right.bind (run row19941Orientation.signs 12 0xb063b65363b260b2b65265326320321021b5b683b083b253)) = box19941_0_gram132_run0 := by decide +kernel

private theorem box19941_0_gram132_run : box19941_0_gram130_right.bind (run row19941Orientation.signs 12 0xb063b65363b260b2b65265326320321021b5b683b083b253) = box19941_0_gram132_run0 :=
  box19941_0_gram132_run0_eq

def box19941_0_gram132 : Tree 12 := .close 12 0xb063b65363b260b2b65265326320321021b5b683b083b253
private theorem box19941_0_gram132_checked : box19941_0_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram130_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram132_run (by decide +kernel)

def box19941_0_gram130 : Tree 12 := .split 4 0x70b474baa5b454b1 3 11 (-47621017602734) box19941_0_gram131 box19941_0_gram132
private theorem box19941_0_gram130_checked : box19941_0_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram128_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram130_run box19941_0_gram130_left_eq box19941_0_gram130_right_eq box19941_0_gram131_checked box19941_0_gram132_checked

def box19941_0_gram128 : Tree 12 := .split 2 0xb051b721 4 11 (61200558828427) box19941_0_gram129 box19941_0_gram130
private theorem box19941_0_gram128_checked : box19941_0_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram127_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram128_run box19941_0_gram128_left_eq box19941_0_gram128_right_eq box19941_0_gram129_checked box19941_0_gram130_checked

private def box19941_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram127_right.bind (run row19941Orientation.signs 19 0x74a5a5b3a35175baa5b36153a3517430a5b37081a34181b043b5a5b4a1b454b1b451b351b051))).map Grid.toRows)
private def box19941_0_gram133_run0 : Option (Grid 12) := box19941_0_gram133_run0Rows.map Grid.ofRows
private theorem box19941_0_gram133_run0_eq : (box19941_0_gram127_right.bind (run row19941Orientation.signs 19 0x74a5a5b3a35175baa5b36153a3517430a5b37081a34181b043b5a5b4a1b454b1b451b351b051)) = box19941_0_gram133_run0 := by decide +kernel

private theorem box19941_0_gram133_run : box19941_0_gram127_right.bind (run row19941Orientation.signs 19 0x74a5a5b3a35175baa5b36153a3517430a5b37081a34181b043b5a5b4a1b454b1b451b351b051) = box19941_0_gram133_run0 :=
  box19941_0_gram133_run0_eq

private def box19941_0_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram133_run0 0 0 3 11 (-47002236660885) false).map Grid.toRows)
private def box19941_0_gram133_left : Option (Grid 12) := box19941_0_gram133_leftRows.map Grid.ofRows
private theorem box19941_0_gram133_left_eq : splitChild? row19941Orientation.signs box19941_0_gram133_run0 0 0 3 11 (-47002236660885) false = box19941_0_gram133_left := by decide +kernel

private def box19941_0_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram133_run0 0 0 3 11 (-47002236660885) true).map Grid.toRows)
private def box19941_0_gram133_right : Option (Grid 12) := box19941_0_gram133_rightRows.map Grid.ofRows
private theorem box19941_0_gram133_right_eq : splitChild? row19941Orientation.signs box19941_0_gram133_run0 0 0 3 11 (-47002236660885) true = box19941_0_gram133_right := by decide +kernel

private def box19941_0_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram133_left.bind (run row19941Orientation.signs 9 0xb362b6326381b6a781b3a653b253b671b731))).map Grid.toRows)
private def box19941_0_gram134_run0 : Option (Grid 12) := box19941_0_gram134_run0Rows.map Grid.ofRows
private theorem box19941_0_gram134_run0_eq : (box19941_0_gram133_left.bind (run row19941Orientation.signs 9 0xb362b6326381b6a781b3a653b253b671b731)) = box19941_0_gram134_run0 := by decide +kernel

private theorem box19941_0_gram134_run : box19941_0_gram133_left.bind (run row19941Orientation.signs 9 0xb362b6326381b6a781b3a653b253b671b731) = box19941_0_gram134_run0 :=
  box19941_0_gram134_run0_eq

def box19941_0_gram134 : Tree 12 := .close 9 0xb362b6326381b6a781b3a653b253b671b731
private theorem box19941_0_gram134_checked : box19941_0_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram134_run (by decide +kernel)

private def box19941_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram133_right.bind (run row19941Orientation.signs 10 0x30626352605265a750b475a4a5b354b3b083a653))).map Grid.toRows)
private def box19941_0_gram135_run0 : Option (Grid 12) := box19941_0_gram135_run0Rows.map Grid.ofRows
private theorem box19941_0_gram135_run0_eq : (box19941_0_gram133_right.bind (run row19941Orientation.signs 10 0x30626352605265a750b475a4a5b354b3b083a653)) = box19941_0_gram135_run0 := by decide +kernel

private theorem box19941_0_gram135_run : box19941_0_gram133_right.bind (run row19941Orientation.signs 10 0x30626352605265a750b475a4a5b354b3b083a653) = box19941_0_gram135_run0 :=
  box19941_0_gram135_run0_eq

def box19941_0_gram135 : Tree 12 := .close 10 0x30626352605265a750b475a4a5b354b3b083a653
private theorem box19941_0_gram135_checked : box19941_0_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram133_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram135_run (by decide +kernel)

def box19941_0_gram133 : Tree 12 := .split 19 0x74a5a5b3a35175baa5b36153a3517430a5b37081a34181b043b5a5b4a1b454b1b451b351b051 3 11 (-47002236660885) box19941_0_gram134 box19941_0_gram135
private theorem box19941_0_gram133_checked : box19941_0_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram127_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram133_run box19941_0_gram133_left_eq box19941_0_gram133_right_eq box19941_0_gram134_checked box19941_0_gram135_checked

def box19941_0_gram127 : Tree 12 := .split 2 0xb083b253 1 11 (156381920337462) box19941_0_gram128 box19941_0_gram133
private theorem box19941_0_gram127_checked : box19941_0_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram115_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram127_run box19941_0_gram127_left_eq box19941_0_gram127_right_eq box19941_0_gram128_checked box19941_0_gram133_checked

def box19941_0_gram115 : Tree 12 := .split 0 0x0 3 11 (-81632157131557) box19941_0_gram116 box19941_0_gram127
private theorem box19941_0_gram115_checked : box19941_0_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram115_run box19941_0_gram115_left_eq box19941_0_gram115_right_eq box19941_0_gram116_checked box19941_0_gram127_checked

private theorem box19941_0_gram136_run : box19941_0_gram114_right.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram114_right :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram114_right

private def box19941_0_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram114_right 0 0 3 11 (-81632157131557) false).map Grid.toRows)
private def box19941_0_gram136_left : Option (Grid 12) := box19941_0_gram136_leftRows.map Grid.ofRows
private theorem box19941_0_gram136_left_eq : splitChild? row19941Orientation.signs box19941_0_gram114_right 0 0 3 11 (-81632157131557) false = box19941_0_gram136_left := by decide +kernel

private def box19941_0_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram114_right 0 0 3 11 (-81632157131557) true).map Grid.toRows)
private def box19941_0_gram136_right : Option (Grid 12) := box19941_0_gram136_rightRows.map Grid.ofRows
private theorem box19941_0_gram136_right_eq : splitChild? row19941Orientation.signs box19941_0_gram114_right 0 0 3 11 (-81632157131557) true = box19941_0_gram136_right := by decide +kernel

private def box19941_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram136_left.bind (run row19941Orientation.signs 5 0x74bab051b73181b3b153))).map Grid.toRows)
private def box19941_0_gram137_run0 : Option (Grid 12) := box19941_0_gram137_run0Rows.map Grid.ofRows
private theorem box19941_0_gram137_run0_eq : (box19941_0_gram136_left.bind (run row19941Orientation.signs 5 0x74bab051b73181b3b153)) = box19941_0_gram137_run0 := by decide +kernel

private theorem box19941_0_gram137_run : box19941_0_gram136_left.bind (run row19941Orientation.signs 5 0x74bab051b73181b3b153) = box19941_0_gram137_run0 :=
  box19941_0_gram137_run0_eq

private def box19941_0_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram137_run0 0 0 4 11 (156381920337462) false).map Grid.toRows)
private def box19941_0_gram137_left : Option (Grid 12) := box19941_0_gram137_leftRows.map Grid.ofRows
private theorem box19941_0_gram137_left_eq : splitChild? row19941Orientation.signs box19941_0_gram137_run0 0 0 4 11 (156381920337462) false = box19941_0_gram137_left := by decide +kernel

private def box19941_0_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram137_run0 0 0 4 11 (156381920337462) true).map Grid.toRows)
private def box19941_0_gram137_right : Option (Grid 12) := box19941_0_gram137_rightRows.map Grid.ofRows
private theorem box19941_0_gram137_right_eq : splitChild? row19941Orientation.signs box19941_0_gram137_run0 0 0 4 11 (156381920337462) true = box19941_0_gram137_right := by decide +kernel

private theorem box19941_0_gram138_run : box19941_0_gram137_left.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram137_left :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram137_left

private def box19941_0_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram137_left 0 0 1 11 (145749448886183) false).map Grid.toRows)
private def box19941_0_gram138_left : Option (Grid 12) := box19941_0_gram138_leftRows.map Grid.ofRows
private theorem box19941_0_gram138_left_eq : splitChild? row19941Orientation.signs box19941_0_gram137_left 0 0 1 11 (145749448886183) false = box19941_0_gram138_left := by decide +kernel

private def box19941_0_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram137_left 0 0 1 11 (145749448886183) true).map Grid.toRows)
private def box19941_0_gram138_right : Option (Grid 12) := box19941_0_gram138_rightRows.map Grid.ofRows
private theorem box19941_0_gram138_right_eq : splitChild? row19941Orientation.signs box19941_0_gram137_left 0 0 1 11 (145749448886183) true = box19941_0_gram138_right := by decide +kernel

private def box19941_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram138_left.bind (run row19941Orientation.signs 32 0x612061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174bab4a764a7b7a46194b9749174b74174bab6a764a797b4b7a491a4a974a674a174b74174bab051b741))).map Grid.toRows)
private def box19941_0_gram139_run0 : Option (Grid 12) := box19941_0_gram139_run0Rows.map Grid.ofRows
private theorem box19941_0_gram139_run0_eq : (box19941_0_gram138_left.bind (run row19941Orientation.signs 32 0x612061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174bab4a764a7b7a46194b9749174b74174bab6a764a797b4b7a491a4a974a674a174b74174bab051b741)) = box19941_0_gram139_run0 := by decide +kernel

private def box19941_0_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram139_run0.bind (run row19941Orientation.signs 6 0x612061b960b9b6a7219661b4))).map Grid.toRows)
private def box19941_0_gram139_run32 : Option (Grid 12) := box19941_0_gram139_run32Rows.map Grid.ofRows
private theorem box19941_0_gram139_run32_eq : (box19941_0_gram139_run0.bind (run row19941Orientation.signs 6 0x612061b960b9b6a7219661b4)) = box19941_0_gram139_run32 := by decide +kernel

private theorem box19941_0_gram139_run : box19941_0_gram138_left.bind (run row19941Orientation.signs 38 0x612061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174bab4a764a7b7a46194b9749174b74174bab6a764a797b4b7a491a4a974a674a174b74174bab051b741) = box19941_0_gram139_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x612061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174bab4a764a7b7a46194b9749174b74174bab6a764a797b4b7a491a4a974a674a174b74174bab051b741 box19941_0_gram139_run0_eq (box19941_0_gram139_run32_eq)

def box19941_0_gram139 : Tree 12 := .close 38 0x612061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174bab4a764a7b7a46194b9749174b74174bab6a764a797b4b7a491a4a974a674a174b74174bab051b741
private theorem box19941_0_gram139_checked : box19941_0_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram138_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram139_run (by decide +kernel)

private def box19941_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram138_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_0_gram140_run0 : Option (Grid 12) := box19941_0_gram140_run0Rows.map Grid.ofRows
private theorem box19941_0_gram140_run0_eq : (box19941_0_gram138_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_0_gram140_run0 := by decide +kernel

private theorem box19941_0_gram140_run : box19941_0_gram138_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_0_gram140_run0 :=
  box19941_0_gram140_run0_eq

def box19941_0_gram140 : Tree 12 := .close 1 0xb031
private theorem box19941_0_gram140_checked : box19941_0_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram138_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram140_run (by decide +kernel)

def box19941_0_gram138 : Tree 12 := .split 0 0x0 1 11 (145749448886183) box19941_0_gram139 box19941_0_gram140
private theorem box19941_0_gram138_checked : box19941_0_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram137_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram138_run box19941_0_gram138_left_eq box19941_0_gram138_right_eq box19941_0_gram139_checked box19941_0_gram140_checked

private def box19941_0_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram137_right.bind (run row19941Orientation.signs 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0))).map Grid.toRows)
private def box19941_0_gram141_run0 : Option (Grid 12) := box19941_0_gram141_run0Rows.map Grid.ofRows
private theorem box19941_0_gram141_run0_eq : (box19941_0_gram137_right.bind (run row19941Orientation.signs 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0)) = box19941_0_gram141_run0 := by decide +kernel

private theorem box19941_0_gram141_run : box19941_0_gram137_right.bind (run row19941Orientation.signs 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0) = box19941_0_gram141_run0 :=
  box19941_0_gram141_run0_eq

def box19941_0_gram141 : Tree 12 := .close 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0
private theorem box19941_0_gram141_checked : box19941_0_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram137_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram141_run (by decide +kernel)

def box19941_0_gram137 : Tree 12 := .split 5 0x74bab051b73181b3b153 4 11 (156381920337462) box19941_0_gram138 box19941_0_gram141
private theorem box19941_0_gram137_checked : box19941_0_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram136_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram137_run box19941_0_gram137_left_eq box19941_0_gram137_right_eq box19941_0_gram138_checked box19941_0_gram141_checked

private def box19941_0_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram136_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_0_gram142_run0 : Option (Grid 12) := box19941_0_gram142_run0Rows.map Grid.ofRows
private theorem box19941_0_gram142_run0_eq : (box19941_0_gram136_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_0_gram142_run0 := by decide +kernel

private theorem box19941_0_gram142_run : box19941_0_gram136_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_0_gram142_run0 :=
  box19941_0_gram142_run0_eq

private def box19941_0_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram142_run0 0 0 1 11 (156381920337462) false).map Grid.toRows)
private def box19941_0_gram142_left : Option (Grid 12) := box19941_0_gram142_leftRows.map Grid.ofRows
private theorem box19941_0_gram142_left_eq : splitChild? row19941Orientation.signs box19941_0_gram142_run0 0 0 1 11 (156381920337462) false = box19941_0_gram142_left := by decide +kernel

private def box19941_0_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram142_run0 0 0 1 11 (156381920337462) true).map Grid.toRows)
private def box19941_0_gram142_right : Option (Grid 12) := box19941_0_gram142_rightRows.map Grid.ofRows
private theorem box19941_0_gram142_right_eq : splitChild? row19941Orientation.signs box19941_0_gram142_run0 0 0 1 11 (156381920337462) true = box19941_0_gram142_right := by decide +kernel

private def box19941_0_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram142_left.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74184b081b074bab051b721))).map Grid.toRows)
private def box19941_0_gram143_run0 : Option (Grid 12) := box19941_0_gram143_run0Rows.map Grid.ofRows
private theorem box19941_0_gram143_run0_eq : (box19941_0_gram142_left.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74184b081b074bab051b721)) = box19941_0_gram143_run0 := by decide +kernel

private theorem box19941_0_gram143_run : box19941_0_gram142_left.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74184b081b074bab051b721) = box19941_0_gram143_run0 :=
  box19941_0_gram143_run0_eq

private def box19941_0_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram143_run0 0 0 4 11 (156381920337462) false).map Grid.toRows)
private def box19941_0_gram143_left : Option (Grid 12) := box19941_0_gram143_leftRows.map Grid.ofRows
private theorem box19941_0_gram143_left_eq : splitChild? row19941Orientation.signs box19941_0_gram143_run0 0 0 4 11 (156381920337462) false = box19941_0_gram143_left := by decide +kernel

private def box19941_0_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram143_run0 0 0 4 11 (156381920337462) true).map Grid.toRows)
private def box19941_0_gram143_right : Option (Grid 12) := box19941_0_gram143_rightRows.map Grid.ofRows
private theorem box19941_0_gram143_right_eq : splitChild? row19941Orientation.signs box19941_0_gram143_run0 0 0 4 11 (156381920337462) true = box19941_0_gram143_right := by decide +kernel

private def box19941_0_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram143_left.bind (run row19941Orientation.signs 23 0x1094917490749783706393b263b290b260b29062b671b74174bab6a7b974a67492b393b2b741874074bab974b741))).map Grid.toRows)
private def box19941_0_gram144_run0 : Option (Grid 12) := box19941_0_gram144_run0Rows.map Grid.ofRows
private theorem box19941_0_gram144_run0_eq : (box19941_0_gram143_left.bind (run row19941Orientation.signs 23 0x1094917490749783706393b263b290b260b29062b671b74174bab6a7b974a67492b393b2b741874074bab974b741)) = box19941_0_gram144_run0 := by decide +kernel

private theorem box19941_0_gram144_run : box19941_0_gram143_left.bind (run row19941Orientation.signs 23 0x1094917490749783706393b263b290b260b29062b671b74174bab6a7b974a67492b393b2b741874074bab974b741) = box19941_0_gram144_run0 :=
  box19941_0_gram144_run0_eq

def box19941_0_gram144 : Tree 12 := .close 23 0x1094917490749783706393b263b290b260b29062b671b74174bab6a7b974a67492b393b2b741874074bab974b741
private theorem box19941_0_gram144_checked : box19941_0_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram144_run (by decide +kernel)

private def box19941_0_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram143_right.bind (run row19941Orientation.signs 24 0x907490629781748160814081867192718741904174ba6198b7a48194978491749783867393b28471b741874184b0b940))).map Grid.toRows)
private def box19941_0_gram145_run0 : Option (Grid 12) := box19941_0_gram145_run0Rows.map Grid.ofRows
private theorem box19941_0_gram145_run0_eq : (box19941_0_gram143_right.bind (run row19941Orientation.signs 24 0x907490629781748160814081867192718741904174ba6198b7a48194978491749783867393b28471b741874184b0b940)) = box19941_0_gram145_run0 := by decide +kernel

private theorem box19941_0_gram145_run : box19941_0_gram143_right.bind (run row19941Orientation.signs 24 0x907490629781748160814081867192718741904174ba6198b7a48194978491749783867393b28471b741874184b0b940) = box19941_0_gram145_run0 :=
  box19941_0_gram145_run0_eq

def box19941_0_gram145 : Tree 12 := .close 24 0x907490629781748160814081867192718741904174ba6198b7a48194978491749783867393b28471b741874184b0b940
private theorem box19941_0_gram145_checked : box19941_0_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram145_run (by decide +kernel)

def box19941_0_gram143 : Tree 12 := .split 11 0x74bab74174bab74174bab74184b081b074bab051b721 4 11 (156381920337462) box19941_0_gram144 box19941_0_gram145
private theorem box19941_0_gram143_checked : box19941_0_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram142_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram143_run box19941_0_gram143_left_eq box19941_0_gram143_right_eq box19941_0_gram144_checked box19941_0_gram145_checked

private def box19941_0_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram142_right.bind (run row19941Orientation.signs 12 0x81b2b0818731821081b2b721821082b3b25381b2b351b051))).map Grid.toRows)
private def box19941_0_gram146_run0 : Option (Grid 12) := box19941_0_gram146_run0Rows.map Grid.ofRows
private theorem box19941_0_gram146_run0_eq : (box19941_0_gram142_right.bind (run row19941Orientation.signs 12 0x81b2b0818731821081b2b721821082b3b25381b2b351b051)) = box19941_0_gram146_run0 := by decide +kernel

private theorem box19941_0_gram146_run : box19941_0_gram142_right.bind (run row19941Orientation.signs 12 0x81b2b0818731821081b2b721821082b3b25381b2b351b051) = box19941_0_gram146_run0 :=
  box19941_0_gram146_run0_eq

private def box19941_0_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram146_run0 0 0 4 11 (156381920337462) false).map Grid.toRows)
private def box19941_0_gram146_left : Option (Grid 12) := box19941_0_gram146_leftRows.map Grid.ofRows
private theorem box19941_0_gram146_left_eq : splitChild? row19941Orientation.signs box19941_0_gram146_run0 0 0 4 11 (156381920337462) false = box19941_0_gram146_left := by decide +kernel

private def box19941_0_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram146_run0 0 0 4 11 (156381920337462) true).map Grid.toRows)
private def box19941_0_gram146_right : Option (Grid 12) := box19941_0_gram146_rightRows.map Grid.ofRows
private theorem box19941_0_gram146_right_eq : splitChild? row19941Orientation.signs box19941_0_gram146_run0 0 0 4 11 (156381920337462) true = box19941_0_gram146_right := by decide +kernel

private def box19941_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram146_left.bind (run row19941Orientation.signs 7 0xa3b7b7307081b3414351a5b454b1))).map Grid.toRows)
private def box19941_0_gram147_run0 : Option (Grid 12) := box19941_0_gram147_run0Rows.map Grid.ofRows
private theorem box19941_0_gram147_run0_eq : (box19941_0_gram146_left.bind (run row19941Orientation.signs 7 0xa3b7b7307081b3414351a5b454b1)) = box19941_0_gram147_run0 := by decide +kernel

private theorem box19941_0_gram147_run : box19941_0_gram146_left.bind (run row19941Orientation.signs 7 0xa3b7b7307081b3414351a5b454b1) = box19941_0_gram147_run0 :=
  box19941_0_gram147_run0_eq

private def box19941_0_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram147_run0 0 0 3 11 (-42287686714124) false).map Grid.toRows)
private def box19941_0_gram147_left : Option (Grid 12) := box19941_0_gram147_leftRows.map Grid.ofRows
private theorem box19941_0_gram147_left_eq : splitChild? row19941Orientation.signs box19941_0_gram147_run0 0 0 3 11 (-42287686714124) false = box19941_0_gram147_left := by decide +kernel

private def box19941_0_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram147_run0 0 0 3 11 (-42287686714124) true).map Grid.toRows)
private def box19941_0_gram147_right : Option (Grid 12) := box19941_0_gram147_rightRows.map Grid.ofRows
private theorem box19941_0_gram147_right_eq : splitChild? row19941Orientation.signs box19941_0_gram147_run0 0 0 3 11 (-42287686714124) true = box19941_0_gram147_right := by decide +kernel

private def box19941_0_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram147_left.bind (run row19941Orientation.signs 14 0x5362635265a775a4a5b3a65354b1638174baa3b7a5b381b3b132b731))).map Grid.toRows)
private def box19941_0_gram148_run0 : Option (Grid 12) := box19941_0_gram148_run0Rows.map Grid.ofRows
private theorem box19941_0_gram148_run0_eq : (box19941_0_gram147_left.bind (run row19941Orientation.signs 14 0x5362635265a775a4a5b3a65354b1638174baa3b7a5b381b3b132b731)) = box19941_0_gram148_run0 := by decide +kernel

private theorem box19941_0_gram148_run : box19941_0_gram147_left.bind (run row19941Orientation.signs 14 0x5362635265a775a4a5b3a65354b1638174baa3b7a5b381b3b132b731) = box19941_0_gram148_run0 :=
  box19941_0_gram148_run0_eq

def box19941_0_gram148 : Tree 12 := .close 14 0x5362635265a775a4a5b3a65354b1638174baa3b7a5b381b3b132b731
private theorem box19941_0_gram148_checked : box19941_0_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram147_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram148_run (by decide +kernel)

private def box19941_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram147_right.bind (run row19941Orientation.signs 14 0x706363b260b2b682b062b6527081867187b382b381b3b683b083b253))).map Grid.toRows)
private def box19941_0_gram149_run0 : Option (Grid 12) := box19941_0_gram149_run0Rows.map Grid.ofRows
private theorem box19941_0_gram149_run0_eq : (box19941_0_gram147_right.bind (run row19941Orientation.signs 14 0x706363b260b2b682b062b6527081867187b382b381b3b683b083b253)) = box19941_0_gram149_run0 := by decide +kernel

private theorem box19941_0_gram149_run : box19941_0_gram147_right.bind (run row19941Orientation.signs 14 0x706363b260b2b682b062b6527081867187b382b381b3b683b083b253) = box19941_0_gram149_run0 :=
  box19941_0_gram149_run0_eq

def box19941_0_gram149 : Tree 12 := .close 14 0x706363b260b2b682b062b6527081867187b382b381b3b683b083b253
private theorem box19941_0_gram149_checked : box19941_0_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram147_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram149_run (by decide +kernel)

def box19941_0_gram147 : Tree 12 := .split 7 0xa3b7b7307081b3414351a5b454b1 3 11 (-42287686714124) box19941_0_gram148 box19941_0_gram149
private theorem box19941_0_gram147_checked : box19941_0_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram146_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram147_run box19941_0_gram147_left_eq box19941_0_gram147_right_eq box19941_0_gram148_checked box19941_0_gram149_checked

private def box19941_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram146_right.bind (run row19941Orientation.signs 32 0x863282916381867192718271826172619741874121306120321074ba72b92196b7a48194619491846084917492b3978393b2648186718471b7418741b94074bab7a490b27481b741874184b074bab7a492b3906274814081b74184b074bab9a492b3408184b0b940))).map Grid.toRows)
private def box19941_0_gram150_run0 : Option (Grid 12) := box19941_0_gram150_run0Rows.map Grid.ofRows
private theorem box19941_0_gram150_run0_eq : (box19941_0_gram146_right.bind (run row19941Orientation.signs 32 0x863282916381867192718271826172619741874121306120321074ba72b92196b7a48194619491846084917492b3978393b2648186718471b7418741b94074bab7a490b27481b741874184b074bab7a492b3906274814081b74184b074bab9a492b3408184b0b940)) = box19941_0_gram150_run0 := by decide +kernel

private def box19941_0_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram150_run0.bind (run row19941Orientation.signs 20 0x863282916381867192718271826172619741874121306120321074ba72b92196b7a4819461949184))).map Grid.toRows)
private def box19941_0_gram150_run32 : Option (Grid 12) := box19941_0_gram150_run32Rows.map Grid.ofRows
private theorem box19941_0_gram150_run32_eq : (box19941_0_gram150_run0.bind (run row19941Orientation.signs 20 0x863282916381867192718271826172619741874121306120321074ba72b92196b7a4819461949184)) = box19941_0_gram150_run32 := by decide +kernel

private theorem box19941_0_gram150_run : box19941_0_gram146_right.bind (run row19941Orientation.signs 52 0x863282916381867192718271826172619741874121306120321074ba72b92196b7a48194619491846084917492b3978393b2648186718471b7418741b94074bab7a490b27481b741874184b074bab7a492b3906274814081b74184b074bab9a492b3408184b0b940) = box19941_0_gram150_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x863282916381867192718271826172619741874121306120321074ba72b92196b7a48194619491846084917492b3978393b2648186718471b7418741b94074bab7a490b27481b741874184b074bab7a492b3906274814081b74184b074bab9a492b3408184b0b940 box19941_0_gram150_run0_eq (box19941_0_gram150_run32_eq)

def box19941_0_gram150 : Tree 12 := .close 52 0x863282916381867192718271826172619741874121306120321074ba72b92196b7a48194619491846084917492b3978393b2648186718471b7418741b94074bab7a490b27481b741874184b074bab7a492b3906274814081b74184b074bab9a492b3408184b0b940
private theorem box19941_0_gram150_checked : box19941_0_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram146_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram150_run (by decide +kernel)

def box19941_0_gram146 : Tree 12 := .split 12 0x81b2b0818731821081b2b721821082b3b25381b2b351b051 4 11 (156381920337462) box19941_0_gram147 box19941_0_gram150
private theorem box19941_0_gram146_checked : box19941_0_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram142_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram146_run box19941_0_gram146_left_eq box19941_0_gram146_right_eq box19941_0_gram147_checked box19941_0_gram150_checked

def box19941_0_gram142 : Tree 12 := .split 2 0xb083b253 1 11 (156381920337462) box19941_0_gram143 box19941_0_gram146
private theorem box19941_0_gram142_checked : box19941_0_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram136_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram142_run box19941_0_gram142_left_eq box19941_0_gram142_right_eq box19941_0_gram143_checked box19941_0_gram146_checked

def box19941_0_gram136 : Tree 12 := .split 0 0x0 3 11 (-81632157131557) box19941_0_gram137 box19941_0_gram142
private theorem box19941_0_gram136_checked : box19941_0_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram114_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram136_run box19941_0_gram136_left_eq box19941_0_gram136_right_eq box19941_0_gram137_checked box19941_0_gram142_checked

def box19941_0_gram114 : Tree 12 := .split 19 0x6532632061203210725321536052502182302130321021532130321021536032b35121303210 4 11 (108791239582945) box19941_0_gram115 box19941_0_gram136
theorem box19941_0_gram114_checked : box19941_0_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram114_run box19941_0_gram114_left_eq box19941_0_gram114_right_eq box19941_0_gram115_checked box19941_0_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
