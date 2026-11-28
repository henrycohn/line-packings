module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_14_gram654_run : box12112_14_gram400_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram400_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram400_right

private def box12112_14_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram400_right 0 0 2 8 (-113852626956645) false).map Grid.toRows)
private def box12112_14_gram654_left : Option (Grid 12) := box12112_14_gram654_leftRows.map Grid.ofRows
private theorem box12112_14_gram654_left_eq : splitChild? row12112Orientation.signs box12112_14_gram400_right 0 0 2 8 (-113852626956645) false = box12112_14_gram654_left := by decide +kernel

private def box12112_14_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram400_right 0 0 2 8 (-113852626956645) true).map Grid.toRows)
private def box12112_14_gram654_right : Option (Grid 12) := box12112_14_gram654_rightRows.map Grid.ofRows
private theorem box12112_14_gram654_right_eq : splitChild? row12112Orientation.signs box12112_14_gram400_right 0 0 2 8 (-113852626956645) true = box12112_14_gram654_right := by decide +kernel

private theorem box12112_14_gram655_run : box12112_14_gram654_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram654_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram654_left

private def box12112_14_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram654_left 0 0 2 3 (77708456753364) false).map Grid.toRows)
private def box12112_14_gram655_left : Option (Grid 12) := box12112_14_gram655_leftRows.map Grid.ofRows
private theorem box12112_14_gram655_left_eq : splitChild? row12112Orientation.signs box12112_14_gram654_left 0 0 2 3 (77708456753364) false = box12112_14_gram655_left := by decide +kernel

private def box12112_14_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram654_left 0 0 2 3 (77708456753364) true).map Grid.toRows)
private def box12112_14_gram655_right : Option (Grid 12) := box12112_14_gram655_rightRows.map Grid.ofRows
private theorem box12112_14_gram655_right_eq : splitChild? row12112Orientation.signs box12112_14_gram654_left 0 0 2 3 (77708456753364) true = box12112_14_gram655_right := by decide +kernel

private def box12112_14_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram655_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362))).map Grid.toRows)
private def box12112_14_gram656_run0 : Option (Grid 12) := box12112_14_gram656_run0Rows.map Grid.ofRows
private theorem box12112_14_gram656_run0_eq : (box12112_14_gram655_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362)) = box12112_14_gram656_run0 := by decide +kernel

private theorem box12112_14_gram656_run : box12112_14_gram655_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362) = box12112_14_gram656_run0 :=
  box12112_14_gram656_run0_eq

private def box12112_14_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram656_run0 0 0 3 6 (158695449561448) false).map Grid.toRows)
private def box12112_14_gram656_left : Option (Grid 12) := box12112_14_gram656_leftRows.map Grid.ofRows
private theorem box12112_14_gram656_left_eq : splitChild? row12112Orientation.signs box12112_14_gram656_run0 0 0 3 6 (158695449561448) false = box12112_14_gram656_left := by decide +kernel

private def box12112_14_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram656_run0 0 0 3 6 (158695449561448) true).map Grid.toRows)
private def box12112_14_gram656_right : Option (Grid 12) := box12112_14_gram656_rightRows.map Grid.ofRows
private theorem box12112_14_gram656_right_eq : splitChild? row12112Orientation.signs box12112_14_gram656_run0 0 0 3 6 (158695449561448) true = box12112_14_gram656_right := by decide +kernel

private def box12112_14_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram656_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b387b873b263b36232b6b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b173b263b362b387b873b263b362b387b873b263b362b387b873b2636130))).map Grid.toRows)
private def box12112_14_gram657_run0 : Option (Grid 12) := box12112_14_gram657_run0Rows.map Grid.ofRows
private theorem box12112_14_gram657_run0_eq : (box12112_14_gram656_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b387b873b263b36232b6b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b173b263b362b387b873b263b362b387b873b263b362b387b873b2636130)) = box12112_14_gram657_run0 := by decide +kernel

private def box12112_14_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram657_run0.bind (run row12112Orientation.signs 16 0xb38732b6b8738673b263b362b387b873b263b36232b6b263b362b38732b6b873))).map Grid.toRows)
private def box12112_14_gram657_run32 : Option (Grid 12) := box12112_14_gram657_run32Rows.map Grid.ofRows
private theorem box12112_14_gram657_run32_eq : (box12112_14_gram657_run0.bind (run row12112Orientation.signs 16 0xb38732b6b8738673b263b362b387b873b263b36232b6b263b362b38732b6b873)) = box12112_14_gram657_run32 := by decide +kernel

private theorem box12112_14_gram657_run : box12112_14_gram656_left.bind (run row12112Orientation.signs 48 0xb38732b6b8738673b263b362b387b873b263b36232b6b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b173b263b362b387b873b263b362b387b873b263b362b387b873b2636130) = box12112_14_gram657_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb38732b6b8738673b263b362b387b873b263b36232b6b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b173b263b362b387b873b263b362b387b873b263b362b387b873b2636130 box12112_14_gram657_run0_eq (box12112_14_gram657_run32_eq)

private def box12112_14_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram657_run32 0 0 2 8 (-160205639698577) false).map Grid.toRows)
private def box12112_14_gram657_left : Option (Grid 12) := box12112_14_gram657_leftRows.map Grid.ofRows
private theorem box12112_14_gram657_left_eq : splitChild? row12112Orientation.signs box12112_14_gram657_run32 0 0 2 8 (-160205639698577) false = box12112_14_gram657_left := by decide +kernel

private def box12112_14_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram657_run32 0 0 2 8 (-160205639698577) true).map Grid.toRows)
private def box12112_14_gram657_right : Option (Grid 12) := box12112_14_gram657_rightRows.map Grid.ofRows
private theorem box12112_14_gram657_right_eq : splitChild? row12112Orientation.signs box12112_14_gram657_run32 0 0 2 8 (-160205639698577) true = box12112_14_gram657_right := by decide +kernel

private def box12112_14_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram657_left.bind (run row12112Orientation.signs 21 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b63285b873b263b362))).map Grid.toRows)
private def box12112_14_gram658_run0 : Option (Grid 12) := box12112_14_gram658_run0Rows.map Grid.ofRows
private theorem box12112_14_gram658_run0_eq : (box12112_14_gram657_left.bind (run row12112Orientation.signs 21 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b63285b873b263b362)) = box12112_14_gram658_run0 := by decide +kernel

private theorem box12112_14_gram658_run : box12112_14_gram657_left.bind (run row12112Orientation.signs 21 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b63285b873b263b362) = box12112_14_gram658_run0 :=
  box12112_14_gram658_run0_eq

def box12112_14_gram658 : Tree 12 := .close 21 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b63285b873b263b362
private theorem box12112_14_gram658_checked : box12112_14_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram657_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram658_run (by decide +kernel)

private def box12112_14_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram657_right.bind (run row12112Orientation.signs 5 0xb387b873b2636582b362))).map Grid.toRows)
private def box12112_14_gram659_run0 : Option (Grid 12) := box12112_14_gram659_run0Rows.map Grid.ofRows
private theorem box12112_14_gram659_run0_eq : (box12112_14_gram657_right.bind (run row12112Orientation.signs 5 0xb387b873b2636582b362)) = box12112_14_gram659_run0 := by decide +kernel

private theorem box12112_14_gram659_run : box12112_14_gram657_right.bind (run row12112Orientation.signs 5 0xb387b873b2636582b362) = box12112_14_gram659_run0 :=
  box12112_14_gram659_run0_eq

private def box12112_14_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram659_run0 0 0 3 6 (134763848121917) false).map Grid.toRows)
private def box12112_14_gram659_left : Option (Grid 12) := box12112_14_gram659_leftRows.map Grid.ofRows
private theorem box12112_14_gram659_left_eq : splitChild? row12112Orientation.signs box12112_14_gram659_run0 0 0 3 6 (134763848121917) false = box12112_14_gram659_left := by decide +kernel

private def box12112_14_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram659_run0 0 0 3 6 (134763848121917) true).map Grid.toRows)
private def box12112_14_gram659_right : Option (Grid 12) := box12112_14_gram659_rightRows.map Grid.ofRows
private theorem box12112_14_gram659_right_eq : splitChild? row12112Orientation.signs box12112_14_gram659_run0 0 0 3 6 (134763848121917) true = box12112_14_gram659_right := by decide +kernel

private def box12112_14_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram659_left.bind (run row12112Orientation.signs 32 0xb1a2b172a152b1327132a251213051baa2b832b6a8b5a19472b3b583b873b563b263b3729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b36232b6b263b372b36232b65186728586737563b263816376326532613221305120b38732b6728576b372b3b8735063b3626032b38732b6b8737563b2637263b3626532b38732b67683b873b263b362))).map Grid.toRows)
private def box12112_14_gram660_run0 : Option (Grid 12) := box12112_14_gram660_run0Rows.map Grid.ofRows
private theorem box12112_14_gram660_run0_eq : (box12112_14_gram659_left.bind (run row12112Orientation.signs 32 0xb1a2b172a152b1327132a251213051baa2b832b6a8b5a19472b3b583b873b563b263b3729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b36232b6b263b372b36232b65186728586737563b263816376326532613221305120b38732b6728576b372b3b8735063b3626032b38732b6b8737563b2637263b3626532b38732b67683b873b263b362)) = box12112_14_gram660_run0 := by decide +kernel

private def box12112_14_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram660_run0.bind (run row12112Orientation.signs 32 0xb1a2b172a152b1327132a251213051baa2b832b6a8b5a19472b3b583b873b563b263b3729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b36232b6b263b372b36232b651867285))).map Grid.toRows)
private def box12112_14_gram660_run32 : Option (Grid 12) := box12112_14_gram660_run32Rows.map Grid.ofRows
private theorem box12112_14_gram660_run32_eq : (box12112_14_gram660_run0.bind (run row12112Orientation.signs 32 0xb1a2b172a152b1327132a251213051baa2b832b6a8b5a19472b3b583b873b563b263b3729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b36232b6b263b372b36232b651867285)) = box12112_14_gram660_run32 := by decide +kernel

private def box12112_14_gram660_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram660_run32.bind (run row12112Orientation.signs 11 0xb1a2b172a152b1327132a251213051baa2b832b6a8b5))).map Grid.toRows)
private def box12112_14_gram660_run64 : Option (Grid 12) := box12112_14_gram660_run64Rows.map Grid.ofRows
private theorem box12112_14_gram660_run64_eq : (box12112_14_gram660_run32.bind (run row12112Orientation.signs 11 0xb1a2b172a152b1327132a251213051baa2b832b6a8b5)) = box12112_14_gram660_run64 := by decide +kernel

private theorem box12112_14_gram660_run : box12112_14_gram659_left.bind (run row12112Orientation.signs 75 0xb1a2b172a152b1327132a251213051baa2b832b6a8b5a19472b3b583b873b563b263b3729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b36232b6b263b372b36232b65186728586737563b263816376326532613221305120b38732b6728576b372b3b8735063b3626032b38732b6b8737563b2637263b3626532b38732b67683b873b263b362) = box12112_14_gram660_run64 :=
  run_from_eq row12112Orientation.signs 32 43 0xb1a2b172a152b1327132a251213051baa2b832b6a8b5a19472b3b583b873b563b263b3729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b36232b6b263b372b36232b65186728586737563b263816376326532613221305120b38732b6728576b372b3b8735063b3626032b38732b6b8737563b2637263b3626532b38732b67683b873b263b362 box12112_14_gram660_run0_eq (run_from_eq row12112Orientation.signs 32 11 0xb1a2b172a152b1327132a251213051baa2b832b6a8b5a19472b3b583b873b563b263b3729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b36232b6b263b372b36232b651867285 box12112_14_gram660_run32_eq (box12112_14_gram660_run64_eq))

def box12112_14_gram660 : Tree 12 := .close 75 0xb1a2b172a152b1327132a251213051baa2b832b6a8b5a19472b3b583b873b563b263b3729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b36232b6b263b372b36232b65186728586737563b263816376326532613221305120b38732b6728576b372b3b8735063b3626032b38732b6b8737563b2637263b3626532b38732b67683b873b263b362
private theorem box12112_14_gram660_checked : box12112_14_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram659_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram660_run (by decide +kernel)

private def box12112_14_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram659_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_14_gram661_run0 : Option (Grid 12) := box12112_14_gram661_run0Rows.map Grid.ofRows
private theorem box12112_14_gram661_run0_eq : (box12112_14_gram659_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_14_gram661_run0 := by decide +kernel

private theorem box12112_14_gram661_run : box12112_14_gram659_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_14_gram661_run0 :=
  box12112_14_gram661_run0_eq

def box12112_14_gram661 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_14_gram661_checked : box12112_14_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram659_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram661_run (by decide +kernel)

def box12112_14_gram659 : Tree 12 := .split 5 0xb387b873b2636582b362 3 6 (134763848121917) box12112_14_gram660 box12112_14_gram661
private theorem box12112_14_gram659_checked : box12112_14_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram657_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram659_run box12112_14_gram659_left_eq box12112_14_gram659_right_eq box12112_14_gram660_checked box12112_14_gram661_checked

def box12112_14_gram657 : Tree 12 := .split 48 0xb38732b6b8738673b263b362b387b873b263b36232b6b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b173b263b362b387b873b263b362b387b873b263b362b387b873b2636130 2 8 (-160205639698577) box12112_14_gram658 box12112_14_gram659
private theorem box12112_14_gram657_checked : box12112_14_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram656_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram657_run box12112_14_gram657_left_eq box12112_14_gram657_right_eq box12112_14_gram658_checked box12112_14_gram659_checked

private def box12112_14_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram656_right.bind (run row12112Orientation.signs 10 0x865365826382865286328231213032b6b3866583))).map Grid.toRows)
private def box12112_14_gram662_run0 : Option (Grid 12) := box12112_14_gram662_run0Rows.map Grid.ofRows
private theorem box12112_14_gram662_run0_eq : (box12112_14_gram656_right.bind (run row12112Orientation.signs 10 0x865365826382865286328231213032b6b3866583)) = box12112_14_gram662_run0 := by decide +kernel

private theorem box12112_14_gram662_run : box12112_14_gram656_right.bind (run row12112Orientation.signs 10 0x865365826382865286328231213032b6b3866583) = box12112_14_gram662_run0 :=
  box12112_14_gram662_run0_eq

def box12112_14_gram662 : Tree 12 := .close 10 0x865365826382865286328231213032b6b3866583
private theorem box12112_14_gram662_checked : box12112_14_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram656_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram662_run (by decide +kernel)

def box12112_14_gram656 : Tree 12 := .split 5 0xb387b873b387b873b362 3 6 (158695449561448) box12112_14_gram657 box12112_14_gram662
private theorem box12112_14_gram656_checked : box12112_14_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram655_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram656_run box12112_14_gram656_left_eq box12112_14_gram656_right_eq box12112_14_gram657_checked box12112_14_gram662_checked

private def box12112_14_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram655_right.bind (run row12112Orientation.signs 19 0x3210213032102130321065828632813261328231213061203210728321303210425372302130))).map Grid.toRows)
private def box12112_14_gram663_run0 : Option (Grid 12) := box12112_14_gram663_run0Rows.map Grid.ofRows
private theorem box12112_14_gram663_run0_eq : (box12112_14_gram655_right.bind (run row12112Orientation.signs 19 0x3210213032102130321065828632813261328231213061203210728321303210425372302130)) = box12112_14_gram663_run0 := by decide +kernel

private theorem box12112_14_gram663_run : box12112_14_gram655_right.bind (run row12112Orientation.signs 19 0x3210213032102130321065828632813261328231213061203210728321303210425372302130) = box12112_14_gram663_run0 :=
  box12112_14_gram663_run0_eq

private def box12112_14_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram663_run0 0 0 3 6 (158695449561448) false).map Grid.toRows)
private def box12112_14_gram663_left : Option (Grid 12) := box12112_14_gram663_leftRows.map Grid.ofRows
private theorem box12112_14_gram663_left_eq : splitChild? row12112Orientation.signs box12112_14_gram663_run0 0 0 3 6 (158695449561448) false = box12112_14_gram663_left := by decide +kernel

private def box12112_14_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram663_run0 0 0 3 6 (158695449561448) true).map Grid.toRows)
private def box12112_14_gram663_right : Option (Grid 12) := box12112_14_gram663_rightRows.map Grid.ofRows
private theorem box12112_14_gram663_right_eq : splitChild? row12112Orientation.signs box12112_14_gram663_run0 0 0 3 6 (158695449561448) true = box12112_14_gram663_right := by decide +kernel

private def box12112_14_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram663_left.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b873b263b387b873b3629271b173b263))).map Grid.toRows)
private def box12112_14_gram664_run0 : Option (Grid 12) := box12112_14_gram664_run0Rows.map Grid.ofRows
private theorem box12112_14_gram664_run0_eq : (box12112_14_gram663_left.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b873b263b387b873b3629271b173b263)) = box12112_14_gram664_run0 := by decide +kernel

private theorem box12112_14_gram664_run : box12112_14_gram663_left.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b873b263b387b873b3629271b173b263) = box12112_14_gram664_run0 :=
  box12112_14_gram664_run0_eq

private def box12112_14_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram664_run0 0 0 3 6 (134763848121917) false).map Grid.toRows)
private def box12112_14_gram664_left : Option (Grid 12) := box12112_14_gram664_leftRows.map Grid.ofRows
private theorem box12112_14_gram664_left_eq : splitChild? row12112Orientation.signs box12112_14_gram664_run0 0 0 3 6 (134763848121917) false = box12112_14_gram664_left := by decide +kernel

private def box12112_14_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram664_run0 0 0 3 6 (134763848121917) true).map Grid.toRows)
private def box12112_14_gram664_right : Option (Grid 12) := box12112_14_gram664_rightRows.map Grid.ofRows
private theorem box12112_14_gram664_right_eq : splitChild? row12112Orientation.signs box12112_14_gram664_run0 0 0 3 6 (134763848121917) true = box12112_14_gram664_right := by decide +kernel

private def box12112_14_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram664_left.bind (run row12112Orientation.signs 13 0x4031439175217263936251325186768386739162516265326132))).map Grid.toRows)
private def box12112_14_gram665_run0 : Option (Grid 12) := box12112_14_gram665_run0Rows.map Grid.ofRows
private theorem box12112_14_gram665_run0_eq : (box12112_14_gram664_left.bind (run row12112Orientation.signs 13 0x4031439175217263936251325186768386739162516265326132)) = box12112_14_gram665_run0 := by decide +kernel

private theorem box12112_14_gram665_run : box12112_14_gram664_left.bind (run row12112Orientation.signs 13 0x4031439175217263936251325186768386739162516265326132) = box12112_14_gram665_run0 :=
  box12112_14_gram665_run0_eq

private def box12112_14_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram665_run0 0 0 2 8 (-133209956502482) false).map Grid.toRows)
private def box12112_14_gram665_left : Option (Grid 12) := box12112_14_gram665_leftRows.map Grid.ofRows
private theorem box12112_14_gram665_left_eq : splitChild? row12112Orientation.signs box12112_14_gram665_run0 0 0 2 8 (-133209956502482) false = box12112_14_gram665_left := by decide +kernel

private def box12112_14_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram665_run0 0 0 2 8 (-133209956502482) true).map Grid.toRows)
private def box12112_14_gram665_right : Option (Grid 12) := box12112_14_gram665_rightRows.map Grid.ofRows
private theorem box12112_14_gram665_right_eq : splitChild? row12112Orientation.signs box12112_14_gram665_run0 0 0 2 8 (-133209956502482) true = box12112_14_gram665_right := by decide +kernel

private def box12112_14_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram665_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_14_gram666_run0 : Option (Grid 12) := box12112_14_gram666_run0Rows.map Grid.ofRows
private theorem box12112_14_gram666_run0_eq : (box12112_14_gram665_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_14_gram666_run0 := by decide +kernel

private theorem box12112_14_gram666_run : box12112_14_gram665_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_14_gram666_run0 :=
  box12112_14_gram666_run0_eq

def box12112_14_gram666 : Tree 12 := .close 1 0x8032
private theorem box12112_14_gram666_checked : box12112_14_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram665_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram666_run (by decide +kernel)

private def box12112_14_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram665_right.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263))).map Grid.toRows)
private def box12112_14_gram667_run0 : Option (Grid 12) := box12112_14_gram667_run0Rows.map Grid.ofRows
private theorem box12112_14_gram667_run0_eq : (box12112_14_gram665_right.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263)) = box12112_14_gram667_run0 := by decide +kernel

private theorem box12112_14_gram667_run : box12112_14_gram665_right.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263) = box12112_14_gram667_run0 :=
  box12112_14_gram667_run0_eq

private def box12112_14_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram667_run0 0 0 2 3 (90060543648682) false).map Grid.toRows)
private def box12112_14_gram667_left : Option (Grid 12) := box12112_14_gram667_leftRows.map Grid.ofRows
private theorem box12112_14_gram667_left_eq : splitChild? row12112Orientation.signs box12112_14_gram667_run0 0 0 2 3 (90060543648682) false = box12112_14_gram667_left := by decide +kernel

private def box12112_14_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram667_run0 0 0 2 3 (90060543648682) true).map Grid.toRows)
private def box12112_14_gram667_right : Option (Grid 12) := box12112_14_gram667_rightRows.map Grid.ofRows
private theorem box12112_14_gram667_right_eq : splitChild? row12112Orientation.signs box12112_14_gram667_run0 0 0 2 3 (90060543648682) true = box12112_14_gram667_right := by decide +kernel

private def box12112_14_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram667_left.bind (run row12112Orientation.signs 32 0xb194b4a3a3b243b2b372b362a352b432a2514251a32153214321b98051baa3b8a2b8a8b572b3b583b873b563b263b063b372b172b962b362a152b13243919271a25165214210a2b8a8b5a19472b3b873b563b263b372b3629162906265326132513260322130))).map Grid.toRows)
private def box12112_14_gram668_run0 : Option (Grid 12) := box12112_14_gram668_run0Rows.map Grid.ofRows
private theorem box12112_14_gram668_run0_eq : (box12112_14_gram667_left.bind (run row12112Orientation.signs 32 0xb194b4a3a3b243b2b372b362a352b432a2514251a32153214321b98051baa3b8a2b8a8b572b3b583b873b563b263b063b372b172b962b362a152b13243919271a25165214210a2b8a8b5a19472b3b873b563b263b372b3629162906265326132513260322130)) = box12112_14_gram668_run0 := by decide +kernel

private def box12112_14_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram668_run0.bind (run row12112Orientation.signs 19 0xb194b4a3a3b243b2b372b362a352b432a2514251a32153214321b98051baa3b8a2b8a8b572b3))).map Grid.toRows)
private def box12112_14_gram668_run32 : Option (Grid 12) := box12112_14_gram668_run32Rows.map Grid.ofRows
private theorem box12112_14_gram668_run32_eq : (box12112_14_gram668_run0.bind (run row12112Orientation.signs 19 0xb194b4a3a3b243b2b372b362a352b432a2514251a32153214321b98051baa3b8a2b8a8b572b3)) = box12112_14_gram668_run32 := by decide +kernel

private theorem box12112_14_gram668_run : box12112_14_gram667_left.bind (run row12112Orientation.signs 51 0xb194b4a3a3b243b2b372b362a352b432a2514251a32153214321b98051baa3b8a2b8a8b572b3b583b873b563b263b063b372b172b962b362a152b13243919271a25165214210a2b8a8b5a19472b3b873b563b263b372b3629162906265326132513260322130) = box12112_14_gram668_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb194b4a3a3b243b2b372b362a352b432a2514251a32153214321b98051baa3b8a2b8a8b572b3b583b873b563b263b063b372b172b962b362a152b13243919271a25165214210a2b8a8b5a19472b3b873b563b263b372b3629162906265326132513260322130 box12112_14_gram668_run0_eq (box12112_14_gram668_run32_eq)

def box12112_14_gram668 : Tree 12 := .close 51 0xb194b4a3a3b243b2b372b362a352b432a2514251a32153214321b98051baa3b8a2b8a8b572b3b583b873b563b263b063b372b172b962b362a152b13243919271a25165214210a2b8a8b5a19472b3b873b563b263b372b3629162906265326132513260322130
private theorem box12112_14_gram668_checked : box12112_14_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram667_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram668_run (by decide +kernel)

private def box12112_14_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram667_right.bind (run row12112Orientation.signs 32 0x321021b7b1a4b263b372b362a152b4325132a2b142514321213042103210b2635182b372b172b36281324391425121303210a19472837183b2635182b362916281322130))).map Grid.toRows)
private def box12112_14_gram669_run0 : Option (Grid 12) := box12112_14_gram669_run0Rows.map Grid.ofRows
private theorem box12112_14_gram669_run0_eq : (box12112_14_gram667_right.bind (run row12112Orientation.signs 32 0x321021b7b1a4b263b372b362a152b4325132a2b142514321213042103210b2635182b372b172b36281324391425121303210a19472837183b2635182b362916281322130)) = box12112_14_gram669_run0 := by decide +kernel

private def box12112_14_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram669_run0.bind (run row12112Orientation.signs 2 0x321021b7))).map Grid.toRows)
private def box12112_14_gram669_run32 : Option (Grid 12) := box12112_14_gram669_run32Rows.map Grid.ofRows
private theorem box12112_14_gram669_run32_eq : (box12112_14_gram669_run0.bind (run row12112Orientation.signs 2 0x321021b7)) = box12112_14_gram669_run32 := by decide +kernel

private theorem box12112_14_gram669_run : box12112_14_gram667_right.bind (run row12112Orientation.signs 34 0x321021b7b1a4b263b372b362a152b4325132a2b142514321213042103210b2635182b372b172b36281324391425121303210a19472837183b2635182b362916281322130) = box12112_14_gram669_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x321021b7b1a4b263b372b362a152b4325132a2b142514321213042103210b2635182b372b172b36281324391425121303210a19472837183b2635182b362916281322130 box12112_14_gram669_run0_eq (box12112_14_gram669_run32_eq)

def box12112_14_gram669 : Tree 12 := .close 34 0x321021b7b1a4b263b372b362a152b4325132a2b142514321213042103210b2635182b372b172b36281324391425121303210a19472837183b2635182b362916281322130
private theorem box12112_14_gram669_checked : box12112_14_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram667_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram669_run (by decide +kernel)

def box12112_14_gram667 : Tree 12 := .split 17 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263 2 3 (90060543648682) box12112_14_gram668 box12112_14_gram669
private theorem box12112_14_gram667_checked : box12112_14_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram665_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram667_run box12112_14_gram667_left_eq box12112_14_gram667_right_eq box12112_14_gram668_checked box12112_14_gram669_checked

def box12112_14_gram665 : Tree 12 := .split 13 0x4031439175217263936251325186768386739162516265326132 2 8 (-133209956502482) box12112_14_gram666 box12112_14_gram667
private theorem box12112_14_gram665_checked : box12112_14_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram664_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram665_run box12112_14_gram665_left_eq box12112_14_gram665_right_eq box12112_14_gram666_checked box12112_14_gram667_checked

private def box12112_14_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram664_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b832b6a8b5b5839583b873b073b263b0638453b362432121304210b38793b632b6b5865386b286b87386734253b3624391403176216521b38793b65386b2867285b87386737563b36251324391726182317621b980b38793b651867683b8738673b2638163b063b36291625162b0629062653261326032))).map Grid.toRows)
private def box12112_14_gram670_run0 : Option (Grid 12) := box12112_14_gram670_run0Rows.map Grid.ofRows
private theorem box12112_14_gram670_run0_eq : (box12112_14_gram664_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b832b6a8b5b5839583b873b073b263b0638453b362432121304210b38793b632b6b5865386b286b87386734253b3624391403176216521b38793b65386b2867285b87386737563b36251324391726182317621b980b38793b651867683b8738673b2638163b063b36291625162b0629062653261326032)) = box12112_14_gram670_run0 := by decide +kernel

private def box12112_14_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram670_run0.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b832b6a8b5b5839583b873b073b263b0638453b362432121304210b38793b632b6b5865386b286b87386734253b3624391403176216521))).map Grid.toRows)
private def box12112_14_gram670_run32 : Option (Grid 12) := box12112_14_gram670_run32Rows.map Grid.ofRows
private theorem box12112_14_gram670_run32_eq : (box12112_14_gram670_run0.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b832b6a8b5b5839583b873b073b263b0638453b362432121304210b38793b632b6b5865386b286b87386734253b3624391403176216521)) = box12112_14_gram670_run32 := by decide +kernel

private def box12112_14_gram670_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram670_run32.bind (run row12112Orientation.signs 9 0xb1a4a194a953b1729162a152b13261325132))).map Grid.toRows)
private def box12112_14_gram670_run64 : Option (Grid 12) := box12112_14_gram670_run64Rows.map Grid.ofRows
private theorem box12112_14_gram670_run64_eq : (box12112_14_gram670_run32.bind (run row12112Orientation.signs 9 0xb1a4a194a953b1729162a152b13261325132)) = box12112_14_gram670_run64 := by decide +kernel

private theorem box12112_14_gram670_run : box12112_14_gram664_right.bind (run row12112Orientation.signs 73 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b832b6a8b5b5839583b873b073b263b0638453b362432121304210b38793b632b6b5865386b286b87386734253b3624391403176216521b38793b65386b2867285b87386737563b36251324391726182317621b980b38793b651867683b8738673b2638163b063b36291625162b0629062653261326032) = box12112_14_gram670_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b832b6a8b5b5839583b873b073b263b0638453b362432121304210b38793b632b6b5865386b286b87386734253b3624391403176216521b38793b65386b2867285b87386737563b36251324391726182317621b980b38793b651867683b8738673b2638163b063b36291625162b0629062653261326032 box12112_14_gram670_run0_eq (run_from_eq row12112Orientation.signs 32 9 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b832b6a8b5b5839583b873b073b263b0638453b362432121304210b38793b632b6b5865386b286b87386734253b3624391403176216521 box12112_14_gram670_run32_eq (box12112_14_gram670_run64_eq))

def box12112_14_gram670 : Tree 12 := .close 73 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b832b6a8b5b5839583b873b073b263b0638453b362432121304210b38793b632b6b5865386b286b87386734253b3624391403176216521b38793b65386b2867285b87386737563b36251324391726182317621b980b38793b651867683b8738673b2638163b063b36291625162b0629062653261326032
private theorem box12112_14_gram670_checked : box12112_14_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram664_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram670_run (by decide +kernel)

def box12112_14_gram664 : Tree 12 := .split 13 0xb387b873b263b362b387b873b263b387b873b3629271b173b263 3 6 (134763848121917) box12112_14_gram665 box12112_14_gram670
private theorem box12112_14_gram664_checked : box12112_14_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram663_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram664_run box12112_14_gram664_left_eq box12112_14_gram664_right_eq box12112_14_gram665_checked box12112_14_gram670_checked

private def box12112_14_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram663_right.bind (run row12112Orientation.signs 4 0x8652658386737621))).map Grid.toRows)
private def box12112_14_gram671_run0 : Option (Grid 12) := box12112_14_gram671_run0Rows.map Grid.ofRows
private theorem box12112_14_gram671_run0_eq : (box12112_14_gram663_right.bind (run row12112Orientation.signs 4 0x8652658386737621)) = box12112_14_gram671_run0 := by decide +kernel

private theorem box12112_14_gram671_run : box12112_14_gram663_right.bind (run row12112Orientation.signs 4 0x8652658386737621) = box12112_14_gram671_run0 :=
  box12112_14_gram671_run0_eq

def box12112_14_gram671 : Tree 12 := .close 4 0x8652658386737621
private theorem box12112_14_gram671_checked : box12112_14_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram663_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram671_run (by decide +kernel)

def box12112_14_gram663 : Tree 12 := .split 19 0x3210213032102130321065828632813261328231213061203210728321303210425372302130 3 6 (158695449561448) box12112_14_gram664 box12112_14_gram671
private theorem box12112_14_gram663_checked : box12112_14_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram655_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram663_run box12112_14_gram663_left_eq box12112_14_gram663_right_eq box12112_14_gram664_checked box12112_14_gram671_checked

def box12112_14_gram655 : Tree 12 := .split 0 0x0 2 3 (77708456753364) box12112_14_gram656 box12112_14_gram663
private theorem box12112_14_gram655_checked : box12112_14_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram654_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram655_run box12112_14_gram655_left_eq box12112_14_gram655_right_eq box12112_14_gram656_checked box12112_14_gram663_checked

private theorem box12112_14_gram672_run : box12112_14_gram654_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram654_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram654_right

private def box12112_14_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram654_right 0 0 2 3 (86464473139686) false).map Grid.toRows)
private def box12112_14_gram672_left : Option (Grid 12) := box12112_14_gram672_leftRows.map Grid.ofRows
private theorem box12112_14_gram672_left_eq : splitChild? row12112Orientation.signs box12112_14_gram654_right 0 0 2 3 (86464473139686) false = box12112_14_gram672_left := by decide +kernel

private def box12112_14_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram654_right 0 0 2 3 (86464473139686) true).map Grid.toRows)
private def box12112_14_gram672_right : Option (Grid 12) := box12112_14_gram672_rightRows.map Grid.ofRows
private theorem box12112_14_gram672_right_eq : splitChild? row12112Orientation.signs box12112_14_gram654_right 0 0 2 3 (86464473139686) true = box12112_14_gram672_right := by decide +kernel

private def box12112_14_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram672_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_14_gram673_run0 : Option (Grid 12) := box12112_14_gram673_run0Rows.map Grid.ofRows
private theorem box12112_14_gram673_run0_eq : (box12112_14_gram672_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_14_gram673_run0 := by decide +kernel

private theorem box12112_14_gram673_run : box12112_14_gram672_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_14_gram673_run0 :=
  box12112_14_gram673_run0_eq

private def box12112_14_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram673_run0 0 0 3 6 (158695449561448) false).map Grid.toRows)
private def box12112_14_gram673_left : Option (Grid 12) := box12112_14_gram673_leftRows.map Grid.ofRows
private theorem box12112_14_gram673_left_eq : splitChild? row12112Orientation.signs box12112_14_gram673_run0 0 0 3 6 (158695449561448) false = box12112_14_gram673_left := by decide +kernel

private def box12112_14_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram673_run0 0 0 3 6 (158695449561448) true).map Grid.toRows)
private def box12112_14_gram673_right : Option (Grid 12) := box12112_14_gram673_rightRows.map Grid.ofRows
private theorem box12112_14_gram673_right_eq : splitChild? row12112Orientation.signs box12112_14_gram673_run0 0 0 3 6 (158695449561448) true = box12112_14_gram673_right := by decide +kernel

private def box12112_14_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram673_left.bind (run row12112Orientation.signs 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3628673b2636130))).map Grid.toRows)
private def box12112_14_gram674_run0 : Option (Grid 12) := box12112_14_gram674_run0Rows.map Grid.ofRows
private theorem box12112_14_gram674_run0_eq : (box12112_14_gram673_left.bind (run row12112Orientation.signs 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3628673b2636130)) = box12112_14_gram674_run0 := by decide +kernel

private theorem box12112_14_gram674_run : box12112_14_gram673_left.bind (run row12112Orientation.signs 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3628673b2636130) = box12112_14_gram674_run0 :=
  box12112_14_gram674_run0_eq

private def box12112_14_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram674_run0 0 0 2 8 (-67499614214713) false).map Grid.toRows)
private def box12112_14_gram674_left : Option (Grid 12) := box12112_14_gram674_leftRows.map Grid.ofRows
private theorem box12112_14_gram674_left_eq : splitChild? row12112Orientation.signs box12112_14_gram674_run0 0 0 2 8 (-67499614214713) false = box12112_14_gram674_left := by decide +kernel

private def box12112_14_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram674_run0 0 0 2 8 (-67499614214713) true).map Grid.toRows)
private def box12112_14_gram674_right : Option (Grid 12) := box12112_14_gram674_rightRows.map Grid.ofRows
private theorem box12112_14_gram674_right_eq : splitChild? row12112Orientation.signs box12112_14_gram674_run0 0 0 2 8 (-67499614214713) true = box12112_14_gram674_right := by decide +kernel

private def box12112_14_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram674_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_14_gram675_run0 : Option (Grid 12) := box12112_14_gram675_run0Rows.map Grid.ofRows
private theorem box12112_14_gram675_run0_eq : (box12112_14_gram674_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_14_gram675_run0 := by decide +kernel

private theorem box12112_14_gram675_run : box12112_14_gram674_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_14_gram675_run0 :=
  box12112_14_gram675_run0_eq

private def box12112_14_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram675_run0 0 0 2 3 (53805537306233) false).map Grid.toRows)
private def box12112_14_gram675_left : Option (Grid 12) := box12112_14_gram675_leftRows.map Grid.ofRows
private theorem box12112_14_gram675_left_eq : splitChild? row12112Orientation.signs box12112_14_gram675_run0 0 0 2 3 (53805537306233) false = box12112_14_gram675_left := by decide +kernel

private def box12112_14_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram675_run0 0 0 2 3 (53805537306233) true).map Grid.toRows)
private def box12112_14_gram675_right : Option (Grid 12) := box12112_14_gram675_rightRows.map Grid.ofRows
private theorem box12112_14_gram675_right_eq : splitChild? row12112Orientation.signs box12112_14_gram675_run0 0 0 2 3 (53805537306233) true = box12112_14_gram675_right := by decide +kernel

private def box12112_14_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram675_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362))).map Grid.toRows)
private def box12112_14_gram676_run0 : Option (Grid 12) := box12112_14_gram676_run0Rows.map Grid.ofRows
private theorem box12112_14_gram676_run0_eq : (box12112_14_gram675_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362)) = box12112_14_gram676_run0 := by decide +kernel

private theorem box12112_14_gram676_run : box12112_14_gram675_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362) = box12112_14_gram676_run0 :=
  box12112_14_gram676_run0_eq

def box12112_14_gram676 : Tree 12 := .close 4 0x32b6b283b873b362
private theorem box12112_14_gram676_checked : box12112_14_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram675_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram676_run (by decide +kernel)

private def box12112_14_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram675_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b3877183b873b2635182b36292718130b387b873b173b263b3628062b2637263865381625162b06265326132603272302130))).map Grid.toRows)
private def box12112_14_gram677_run0 : Option (Grid 12) := box12112_14_gram677_run0Rows.map Grid.ofRows
private theorem box12112_14_gram677_run0_eq : (box12112_14_gram675_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b3877183b873b2635182b36292718130b387b873b173b263b3628062b2637263865381625162b06265326132603272302130)) = box12112_14_gram677_run0 := by decide +kernel

private def box12112_14_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram677_run0.bind (run row12112Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12112_14_gram677_run32 : Option (Grid 12) := box12112_14_gram677_run32Rows.map Grid.ofRows
private theorem box12112_14_gram677_run32_eq : (box12112_14_gram677_run0.bind (run row12112Orientation.signs 1 0xb387)) = box12112_14_gram677_run32 := by decide +kernel

private theorem box12112_14_gram677_run : box12112_14_gram675_right.bind (run row12112Orientation.signs 33 0xb387b873b263b362b387b873b263b362b3877183b873b2635182b36292718130b387b873b173b263b3628062b2637263865381625162b06265326132603272302130) = box12112_14_gram677_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb387b873b263b362b387b873b263b362b3877183b873b2635182b36292718130b387b873b173b263b3628062b2637263865381625162b06265326132603272302130 box12112_14_gram677_run0_eq (box12112_14_gram677_run32_eq)

private def box12112_14_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram677_run32 0 0 3 6 (134763848121917) false).map Grid.toRows)
private def box12112_14_gram677_left : Option (Grid 12) := box12112_14_gram677_leftRows.map Grid.ofRows
private theorem box12112_14_gram677_left_eq : splitChild? row12112Orientation.signs box12112_14_gram677_run32 0 0 3 6 (134763848121917) false = box12112_14_gram677_left := by decide +kernel

private def box12112_14_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram677_run32 0 0 3 6 (134763848121917) true).map Grid.toRows)
private def box12112_14_gram677_right : Option (Grid 12) := box12112_14_gram677_rightRows.map Grid.ofRows
private theorem box12112_14_gram677_right_eq : splitChild? row12112Orientation.signs box12112_14_gram677_run32 0 0 3 6 (134763848121917) true = box12112_14_gram677_right := by decide +kernel

private def box12112_14_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram677_left.bind (run row12112Orientation.signs 32 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362b0626032403132b6728582b372b3b873b263b372b362439193b6728582b372b3b873b263b372b3627521b980728582b372b3b873b263b063b372b3627521728572b3b263b36275219170b3877285b8737563b2637263b3629062513292719071b387518676837083b873b2637263706386536082b36291629062653261326032))).map Grid.toRows)
private def box12112_14_gram678_run0 : Option (Grid 12) := box12112_14_gram678_run0Rows.map Grid.ofRows
private theorem box12112_14_gram678_run0_eq : (box12112_14_gram677_left.bind (run row12112Orientation.signs 32 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362b0626032403132b6728582b372b3b873b263b372b362439193b6728582b372b3b873b263b372b3627521b980728582b372b3b873b263b063b372b3627521728572b3b263b36275219170b3877285b8737563b2637263b3629062513292719071b387518676837083b873b2637263706386536082b36291629062653261326032)) = box12112_14_gram678_run0 := by decide +kernel

private def box12112_14_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram678_run0.bind (run row12112Orientation.signs 32 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362b0626032403132b6728582b372b3b873b263b372b362439193b6728582b372b3b873b263b372b3627521b980728582b372b3b873b263b063b372b36275217285))).map Grid.toRows)
private def box12112_14_gram678_run32 : Option (Grid 12) := box12112_14_gram678_run32Rows.map Grid.ofRows
private theorem box12112_14_gram678_run32_eq : (box12112_14_gram678_run0.bind (run row12112Orientation.signs 32 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362b0626032403132b6728582b372b3b873b263b372b362439193b6728582b372b3b873b263b372b3627521b980728582b372b3b873b263b063b372b36275217285)) = box12112_14_gram678_run32 := by decide +kernel

private def box12112_14_gram678_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram678_run32.bind (run row12112Orientation.signs 32 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362))).map Grid.toRows)
private def box12112_14_gram678_run64 : Option (Grid 12) := box12112_14_gram678_run64Rows.map Grid.ofRows
private theorem box12112_14_gram678_run64_eq : (box12112_14_gram678_run32.bind (run row12112Orientation.signs 32 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362)) = box12112_14_gram678_run64 := by decide +kernel

private def box12112_14_gram678_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram678_run64.bind (run row12112Orientation.signs 12 0xb172b14242b14251b421b4802130421054ba51ba32b742a5))).map Grid.toRows)
private def box12112_14_gram678_run96 : Option (Grid 12) := box12112_14_gram678_run96Rows.map Grid.ofRows
private theorem box12112_14_gram678_run96_eq : (box12112_14_gram678_run64.bind (run row12112Orientation.signs 12 0xb172b14242b14251b421b4802130421054ba51ba32b742a5)) = box12112_14_gram678_run96 := by decide +kernel

private theorem box12112_14_gram678_run : box12112_14_gram677_left.bind (run row12112Orientation.signs 108 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362b0626032403132b6728582b372b3b873b263b372b362439193b6728582b372b3b873b263b372b3627521b980728582b372b3b873b263b063b372b3627521728572b3b263b36275219170b3877285b8737563b2637263b3629062513292719071b387518676837083b873b2637263706386536082b36291629062653261326032) = box12112_14_gram678_run96 :=
  run_from_eq row12112Orientation.signs 32 76 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362b0626032403132b6728582b372b3b873b263b372b362439193b6728582b372b3b873b263b372b3627521b980728582b372b3b873b263b063b372b3627521728572b3b263b36275219170b3877285b8737563b2637263b3629062513292719071b387518676837083b873b2637263706386536082b36291629062653261326032 box12112_14_gram678_run0_eq (run_from_eq row12112Orientation.signs 32 44 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362b0626032403132b6728582b372b3b873b263b372b362439193b6728582b372b3b873b263b372b3627521b980728582b372b3b873b263b063b372b36275217285 box12112_14_gram678_run32_eq (run_from_eq row12112Orientation.signs 32 12 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362 box12112_14_gram678_run64_eq (box12112_14_gram678_run96_eq)))

def box12112_14_gram678 : Tree 12 := .close 108 0xb172b14242b14251b421b4802130421054ba51ba32b742a57285b1a4a19482b3b583b283b873b563b263b372b1729172b362a1526532b4802130a2b832b6a8b5728582b372b3b583b873b563b263b06351826082b372b362b0626032403132b6728582b372b3b873b263b372b362439193b6728582b372b3b873b263b372b3627521b980728582b372b3b873b263b063b372b3627521728572b3b263b36275219170b3877285b8737563b2637263b3629062513292719071b387518676837083b873b2637263706386536082b36291629062653261326032
private theorem box12112_14_gram678_checked : box12112_14_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram677_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram678_run (by decide +kernel)

private def box12112_14_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram677_right.bind (run row12112Orientation.signs 15 0x728572838231752172308130213032b65186708370638653806261326032))).map Grid.toRows)
private def box12112_14_gram679_run0 : Option (Grid 12) := box12112_14_gram679_run0Rows.map Grid.ofRows
private theorem box12112_14_gram679_run0_eq : (box12112_14_gram677_right.bind (run row12112Orientation.signs 15 0x728572838231752172308130213032b65186708370638653806261326032)) = box12112_14_gram679_run0 := by decide +kernel

private theorem box12112_14_gram679_run : box12112_14_gram677_right.bind (run row12112Orientation.signs 15 0x728572838231752172308130213032b65186708370638653806261326032) = box12112_14_gram679_run0 :=
  box12112_14_gram679_run0_eq

def box12112_14_gram679 : Tree 12 := .close 15 0x728572838231752172308130213032b65186708370638653806261326032
private theorem box12112_14_gram679_checked : box12112_14_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram677_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram679_run (by decide +kernel)

def box12112_14_gram677 : Tree 12 := .split 33 0xb387b873b263b362b387b873b263b362b3877183b873b2635182b36292718130b387b873b173b263b3628062b2637263865381625162b06265326132603272302130 3 6 (134763848121917) box12112_14_gram678 box12112_14_gram679
private theorem box12112_14_gram677_checked : box12112_14_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram675_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram677_run box12112_14_gram677_left_eq box12112_14_gram677_right_eq box12112_14_gram678_checked box12112_14_gram679_checked

def box12112_14_gram675 : Tree 12 := .split 1 0x6582 2 3 (53805537306233) box12112_14_gram676 box12112_14_gram677
private theorem box12112_14_gram675_checked : box12112_14_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram674_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram675_run box12112_14_gram675_left_eq box12112_14_gram675_right_eq box12112_14_gram676_checked box12112_14_gram677_checked

private def box12112_14_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram674_right.bind (run row12112Orientation.signs 7 0xb28682b3b283b863b263b3628620))).map Grid.toRows)
private def box12112_14_gram680_run0 : Option (Grid 12) := box12112_14_gram680_run0Rows.map Grid.ofRows
private theorem box12112_14_gram680_run0_eq : (box12112_14_gram674_right.bind (run row12112Orientation.signs 7 0xb28682b3b283b863b263b3628620)) = box12112_14_gram680_run0 := by decide +kernel

private theorem box12112_14_gram680_run : box12112_14_gram674_right.bind (run row12112Orientation.signs 7 0xb28682b3b283b863b263b3628620) = box12112_14_gram680_run0 :=
  box12112_14_gram680_run0_eq

def box12112_14_gram680 : Tree 12 := .close 7 0xb28682b3b283b863b263b3628620
private theorem box12112_14_gram680_checked : box12112_14_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram674_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram680_run (by decide +kernel)

def box12112_14_gram674 : Tree 12 := .split 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3628673b2636130 2 8 (-67499614214713) box12112_14_gram675 box12112_14_gram680
private theorem box12112_14_gram674_checked : box12112_14_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram673_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram674_run box12112_14_gram674_left_eq box12112_14_gram674_right_eq box12112_14_gram675_checked box12112_14_gram680_checked

private def box12112_14_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram673_right.bind (run row12112Orientation.signs 23 0x53215130213053205120508732b6b386759370837063806250622130b38793b632b67683658360838673b8637630))).map Grid.toRows)
private def box12112_14_gram681_run0 : Option (Grid 12) := box12112_14_gram681_run0Rows.map Grid.ofRows
private theorem box12112_14_gram681_run0_eq : (box12112_14_gram673_right.bind (run row12112Orientation.signs 23 0x53215130213053205120508732b6b386759370837063806250622130b38793b632b67683658360838673b8637630)) = box12112_14_gram681_run0 := by decide +kernel

private theorem box12112_14_gram681_run : box12112_14_gram673_right.bind (run row12112Orientation.signs 23 0x53215130213053205120508732b6b386759370837063806250622130b38793b632b67683658360838673b8637630) = box12112_14_gram681_run0 :=
  box12112_14_gram681_run0_eq

def box12112_14_gram681 : Tree 12 := .close 23 0x53215130213053205120508732b6b386759370837063806250622130b38793b632b67683658360838673b8637630
private theorem box12112_14_gram681_checked : box12112_14_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram673_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram681_run (by decide +kernel)

def box12112_14_gram673 : Tree 12 := .split 1 0x6032 3 6 (158695449561448) box12112_14_gram674 box12112_14_gram681
private theorem box12112_14_gram673_checked : box12112_14_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram672_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram673_run box12112_14_gram673_left_eq box12112_14_gram673_right_eq box12112_14_gram674_checked box12112_14_gram681_checked

private def box12112_14_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram672_right.bind (run row12112Orientation.signs 22 0x8162213032108673762121303210728382312130321081626132213061203210867321303210425372302130))).map Grid.toRows)
private def box12112_14_gram682_run0 : Option (Grid 12) := box12112_14_gram682_run0Rows.map Grid.ofRows
private theorem box12112_14_gram682_run0_eq : (box12112_14_gram672_right.bind (run row12112Orientation.signs 22 0x8162213032108673762121303210728382312130321081626132213061203210867321303210425372302130)) = box12112_14_gram682_run0 := by decide +kernel

private theorem box12112_14_gram682_run : box12112_14_gram672_right.bind (run row12112Orientation.signs 22 0x8162213032108673762121303210728382312130321081626132213061203210867321303210425372302130) = box12112_14_gram682_run0 :=
  box12112_14_gram682_run0_eq

private def box12112_14_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram682_run0 0 0 3 6 (158695449561448) false).map Grid.toRows)
private def box12112_14_gram682_left : Option (Grid 12) := box12112_14_gram682_leftRows.map Grid.ofRows
private theorem box12112_14_gram682_left_eq : splitChild? row12112Orientation.signs box12112_14_gram682_run0 0 0 3 6 (158695449561448) false = box12112_14_gram682_left := by decide +kernel

private def box12112_14_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram682_run0 0 0 3 6 (158695449561448) true).map Grid.toRows)
private def box12112_14_gram682_right : Option (Grid 12) := box12112_14_gram682_rightRows.map Grid.ofRows
private theorem box12112_14_gram682_right_eq : splitChild? row12112Orientation.signs box12112_14_gram682_run0 0 0 3 6 (158695449561448) true = box12112_14_gram682_right := by decide +kernel

private def box12112_14_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram682_left.bind (run row12112Orientation.signs 32 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b387b873b263b362403143214210b387b873b263618260829162906243918231723170314031b120b3877183b873b063706361826082b36293629162816243919271823172318621a19476837183b263726361829362916281626132603292718231))).map Grid.toRows)
private def box12112_14_gram683_run0 : Option (Grid 12) := box12112_14_gram683_run0Rows.map Grid.ofRows
private theorem box12112_14_gram683_run0_eq : (box12112_14_gram682_left.bind (run row12112Orientation.signs 32 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b387b873b263b362403143214210b387b873b263618260829162906243918231723170314031b120b3877183b873b063706361826082b36293629162816243919271823172318621a19476837183b263726361829362916281626132603292718231)) = box12112_14_gram683_run0 := by decide +kernel

private def box12112_14_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram683_run0.bind (run row12112Orientation.signs 32 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b387b873b263b362403143214210b387b873b2636182608291629062439182317231))).map Grid.toRows)
private def box12112_14_gram683_run32 : Option (Grid 12) := box12112_14_gram683_run32Rows.map Grid.ofRows
private theorem box12112_14_gram683_run32_eq : (box12112_14_gram683_run0.bind (run row12112Orientation.signs 32 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b387b873b263b362403143214210b387b873b2636182608291629062439182317231)) = box12112_14_gram683_run32 := by decide +kernel

private def box12112_14_gram683_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram683_run32.bind (run row12112Orientation.signs 32 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b362))).map Grid.toRows)
private def box12112_14_gram683_run64 : Option (Grid 12) := box12112_14_gram683_run64Rows.map Grid.ofRows
private theorem box12112_14_gram683_run64_eq : (box12112_14_gram683_run32.bind (run row12112Orientation.signs 32 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b362)) = box12112_14_gram683_run64 := by decide +kernel

private def box12112_14_gram683_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram683_run64.bind (run row12112Orientation.signs 7 0xb271b2417231429671b2b172b142))).map Grid.toRows)
private def box12112_14_gram683_run96 : Option (Grid 12) := box12112_14_gram683_run96Rows.map Grid.ofRows
private theorem box12112_14_gram683_run96_eq : (box12112_14_gram683_run64.bind (run row12112Orientation.signs 7 0xb271b2417231429671b2b172b142)) = box12112_14_gram683_run96 := by decide +kernel

private theorem box12112_14_gram683_run : box12112_14_gram682_left.bind (run row12112Orientation.signs 103 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b387b873b263b362403143214210b387b873b263618260829162906243918231723170314031b120b3877183b873b063706361826082b36293629162816243919271823172318621a19476837183b263726361829362916281626132603292718231) = box12112_14_gram683_run96 :=
  run_from_eq row12112Orientation.signs 32 71 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b387b873b263b362403143214210b387b873b263618260829162906243918231723170314031b120b3877183b873b063706361826082b36293629162816243919271823172318621a19476837183b263726361829362916281626132603292718231 box12112_14_gram683_run0_eq (run_from_eq row12112Orientation.signs 32 39 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b387b873b263b362403143214210b387b873b2636182608291629062439182317231 box12112_14_gram683_run32_eq (run_from_eq row12112Orientation.signs 32 7 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b362 box12112_14_gram683_run64_eq (box12112_14_gram683_run96_eq)))

def box12112_14_gram683 : Tree 12 := .close 103 0xb271b2417231429671b2b172b142b432b261642143214230b3874296b1a4b873b172a14264324031b421432142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b387b873b263b362403143214210b387b873b263618260829162906243918231723170314031b120b3877183b873b063706361826082b36293629162816243919271823172318621a19476837183b263726361829362916281626132603292718231
private theorem box12112_14_gram683_checked : box12112_14_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram682_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram683_run (by decide +kernel)

private def box12112_14_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram682_right.bind (run row12112Orientation.signs 6 0x862060838673806286326032))).map Grid.toRows)
private def box12112_14_gram684_run0 : Option (Grid 12) := box12112_14_gram684_run0Rows.map Grid.ofRows
private theorem box12112_14_gram684_run0_eq : (box12112_14_gram682_right.bind (run row12112Orientation.signs 6 0x862060838673806286326032)) = box12112_14_gram684_run0 := by decide +kernel

private theorem box12112_14_gram684_run : box12112_14_gram682_right.bind (run row12112Orientation.signs 6 0x862060838673806286326032) = box12112_14_gram684_run0 :=
  box12112_14_gram684_run0_eq

def box12112_14_gram684 : Tree 12 := .close 6 0x862060838673806286326032
private theorem box12112_14_gram684_checked : box12112_14_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram682_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram684_run (by decide +kernel)

def box12112_14_gram682 : Tree 12 := .split 22 0x8162213032108673762121303210728382312130321081626132213061203210867321303210425372302130 3 6 (158695449561448) box12112_14_gram683 box12112_14_gram684
private theorem box12112_14_gram682_checked : box12112_14_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram672_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram682_run box12112_14_gram682_left_eq box12112_14_gram682_right_eq box12112_14_gram683_checked box12112_14_gram684_checked

def box12112_14_gram672 : Tree 12 := .split 0 0x0 2 3 (86464473139686) box12112_14_gram673 box12112_14_gram682
private theorem box12112_14_gram672_checked : box12112_14_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram654_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram672_run box12112_14_gram672_left_eq box12112_14_gram672_right_eq box12112_14_gram673_checked box12112_14_gram682_checked

def box12112_14_gram654 : Tree 12 := .split 0 0x0 2 8 (-113852626956645) box12112_14_gram655 box12112_14_gram672
theorem box12112_14_gram654_checked : box12112_14_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram400_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram654_run box12112_14_gram654_left_eq box12112_14_gram654_right_eq box12112_14_gram655_checked box12112_14_gram672_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
