module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram658_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_18_gram704_run0 : Option (Grid 12) := box12112_18_gram704_run0Rows.map Grid.ofRows
private theorem box12112_18_gram704_run0_eq : (box12112_18_gram658_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_18_gram704_run0 := by decide +kernel

private theorem box12112_18_gram704_run : box12112_18_gram658_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_18_gram704_run0 :=
  box12112_18_gram704_run0_eq

private def box12112_18_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram704_run0 0 0 2 8 (-69312436210029) false).map Grid.toRows)
private def box12112_18_gram704_left : Option (Grid 12) := box12112_18_gram704_leftRows.map Grid.ofRows
private theorem box12112_18_gram704_left_eq : splitChild? row12112Orientation.signs box12112_18_gram704_run0 0 0 2 8 (-69312436210029) false = box12112_18_gram704_left := by decide +kernel

private def box12112_18_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram704_run0 0 0 2 8 (-69312436210029) true).map Grid.toRows)
private def box12112_18_gram704_right : Option (Grid 12) := box12112_18_gram704_rightRows.map Grid.ofRows
private theorem box12112_18_gram704_right_eq : splitChild? row12112Orientation.signs box12112_18_gram704_run0 0 0 2 8 (-69312436210029) true = box12112_18_gram704_right := by decide +kernel

private def box12112_18_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram704_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_18_gram705_run0 : Option (Grid 12) := box12112_18_gram705_run0Rows.map Grid.ofRows
private theorem box12112_18_gram705_run0_eq : (box12112_18_gram704_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_18_gram705_run0 := by decide +kernel

private theorem box12112_18_gram705_run : box12112_18_gram704_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_18_gram705_run0 :=
  box12112_18_gram705_run0_eq

private def box12112_18_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram705_run0 0 0 2 3 (55705598872568) false).map Grid.toRows)
private def box12112_18_gram705_left : Option (Grid 12) := box12112_18_gram705_leftRows.map Grid.ofRows
private theorem box12112_18_gram705_left_eq : splitChild? row12112Orientation.signs box12112_18_gram705_run0 0 0 2 3 (55705598872568) false = box12112_18_gram705_left := by decide +kernel

private def box12112_18_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram705_run0 0 0 2 3 (55705598872568) true).map Grid.toRows)
private def box12112_18_gram705_right : Option (Grid 12) := box12112_18_gram705_rightRows.map Grid.ofRows
private theorem box12112_18_gram705_right_eq : splitChild? row12112Orientation.signs box12112_18_gram705_run0 0 0 2 3 (55705598872568) true = box12112_18_gram705_right := by decide +kernel

private def box12112_18_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram705_left.bind (run row12112Orientation.signs 5 0x72857563768386326532))).map Grid.toRows)
private def box12112_18_gram706_run0 : Option (Grid 12) := box12112_18_gram706_run0Rows.map Grid.ofRows
private theorem box12112_18_gram706_run0_eq : (box12112_18_gram705_left.bind (run row12112Orientation.signs 5 0x72857563768386326532)) = box12112_18_gram706_run0 := by decide +kernel

private theorem box12112_18_gram706_run : box12112_18_gram705_left.bind (run row12112Orientation.signs 5 0x72857563768386326532) = box12112_18_gram706_run0 :=
  box12112_18_gram706_run0_eq

private def box12112_18_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram706_run0 0 0 3 6 (88208937866328) false).map Grid.toRows)
private def box12112_18_gram706_left : Option (Grid 12) := box12112_18_gram706_leftRows.map Grid.ofRows
private theorem box12112_18_gram706_left_eq : splitChild? row12112Orientation.signs box12112_18_gram706_run0 0 0 3 6 (88208937866328) false = box12112_18_gram706_left := by decide +kernel

private def box12112_18_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram706_run0 0 0 3 6 (88208937866328) true).map Grid.toRows)
private def box12112_18_gram706_right : Option (Grid 12) := box12112_18_gram706_rightRows.map Grid.ofRows
private theorem box12112_18_gram706_right_eq : splitChild? row12112Orientation.signs box12112_18_gram706_run0 0 0 3 6 (88208937866328) true = box12112_18_gram706_right := by decide +kernel

private def box12112_18_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram706_left.bind (run row12112Orientation.signs 6 0x327676837283826386528632))).map Grid.toRows)
private def box12112_18_gram707_run0 : Option (Grid 12) := box12112_18_gram707_run0Rows.map Grid.ofRows
private theorem box12112_18_gram707_run0_eq : (box12112_18_gram706_left.bind (run row12112Orientation.signs 6 0x327676837283826386528632)) = box12112_18_gram707_run0 := by decide +kernel

private theorem box12112_18_gram707_run : box12112_18_gram706_left.bind (run row12112Orientation.signs 6 0x327676837283826386528632) = box12112_18_gram707_run0 :=
  box12112_18_gram707_run0_eq

def box12112_18_gram707 : Tree 12 := .close 6 0x327676837283826386528632
private theorem box12112_18_gram707_checked : box12112_18_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram706_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram707_run (by decide +kernel)

private def box12112_18_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram706_right.bind (run row12112Orientation.signs 8 0x32767683728376327285756372636532))).map Grid.toRows)
private def box12112_18_gram708_run0 : Option (Grid 12) := box12112_18_gram708_run0Rows.map Grid.ofRows
private theorem box12112_18_gram708_run0_eq : (box12112_18_gram706_right.bind (run row12112Orientation.signs 8 0x32767683728376327285756372636532)) = box12112_18_gram708_run0 := by decide +kernel

private theorem box12112_18_gram708_run : box12112_18_gram706_right.bind (run row12112Orientation.signs 8 0x32767683728376327285756372636532) = box12112_18_gram708_run0 :=
  box12112_18_gram708_run0_eq

def box12112_18_gram708 : Tree 12 := .close 8 0x32767683728376327285756372636532
private theorem box12112_18_gram708_checked : box12112_18_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram706_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram708_run (by decide +kernel)

def box12112_18_gram706 : Tree 12 := .split 5 0x72857563768386326532 3 6 (88208937866328) box12112_18_gram707 box12112_18_gram708
private theorem box12112_18_gram706_checked : box12112_18_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram705_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram706_run box12112_18_gram706_left_eq box12112_18_gram706_right_eq box12112_18_gram707_checked box12112_18_gram708_checked

private def box12112_18_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram705_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_18_gram709_run0 : Option (Grid 12) := box12112_18_gram709_run0Rows.map Grid.ofRows
private theorem box12112_18_gram709_run0_eq : (box12112_18_gram705_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_18_gram709_run0 := by decide +kernel

private theorem box12112_18_gram709_run : box12112_18_gram705_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_18_gram709_run0 :=
  box12112_18_gram709_run0_eq

private def box12112_18_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram709_run0 0 0 3 6 (88208937866328) false).map Grid.toRows)
private def box12112_18_gram709_left : Option (Grid 12) := box12112_18_gram709_leftRows.map Grid.ofRows
private theorem box12112_18_gram709_left_eq : splitChild? row12112Orientation.signs box12112_18_gram709_run0 0 0 3 6 (88208937866328) false = box12112_18_gram709_left := by decide +kernel

private def box12112_18_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram709_run0 0 0 3 6 (88208937866328) true).map Grid.toRows)
private def box12112_18_gram709_right : Option (Grid 12) := box12112_18_gram709_rightRows.map Grid.ofRows
private theorem box12112_18_gram709_right_eq : splitChild? row12112Orientation.signs box12112_18_gram709_run0 0 0 3 6 (88208937866328) true = box12112_18_gram709_right := by decide +kernel

private def box12112_18_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram709_left.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_18_gram710_run0 : Option (Grid 12) := box12112_18_gram710_run0Rows.map Grid.ofRows
private theorem box12112_18_gram710_run0_eq : (box12112_18_gram709_left.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_18_gram710_run0 := by decide +kernel

private theorem box12112_18_gram710_run : box12112_18_gram709_left.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_18_gram710_run0 :=
  box12112_18_gram710_run0_eq

private def box12112_18_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram710_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram710_left : Option (Grid 12) := box12112_18_gram710_leftRows.map Grid.ofRows
private theorem box12112_18_gram710_left_eq : splitChild? row12112Orientation.signs box12112_18_gram710_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram710_left := by decide +kernel

private def box12112_18_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram710_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram710_right : Option (Grid 12) := box12112_18_gram710_rightRows.map Grid.ofRows
private theorem box12112_18_gram710_right_eq : splitChild? row12112Orientation.signs box12112_18_gram710_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram710_right := by decide +kernel

private theorem box12112_18_gram711_run : box12112_18_gram710_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram710_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram710_left

private def box12112_18_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram710_left 0 0 2 3 (71899694877895) false).map Grid.toRows)
private def box12112_18_gram711_left : Option (Grid 12) := box12112_18_gram711_leftRows.map Grid.ofRows
private theorem box12112_18_gram711_left_eq : splitChild? row12112Orientation.signs box12112_18_gram710_left 0 0 2 3 (71899694877895) false = box12112_18_gram711_left := by decide +kernel

private def box12112_18_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram710_left 0 0 2 3 (71899694877895) true).map Grid.toRows)
private def box12112_18_gram711_right : Option (Grid 12) := box12112_18_gram711_rightRows.map Grid.ofRows
private theorem box12112_18_gram711_right_eq : splitChild? row12112Orientation.signs box12112_18_gram710_left 0 0 2 3 (71899694877895) true = box12112_18_gram711_right := by decide +kernel

private def box12112_18_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram711_left.bind (run row12112Orientation.signs 7 0x8652863265326382538286526532))).map Grid.toRows)
private def box12112_18_gram712_run0 : Option (Grid 12) := box12112_18_gram712_run0Rows.map Grid.ofRows
private theorem box12112_18_gram712_run0_eq : (box12112_18_gram711_left.bind (run row12112Orientation.signs 7 0x8652863265326382538286526532)) = box12112_18_gram712_run0 := by decide +kernel

private theorem box12112_18_gram712_run : box12112_18_gram711_left.bind (run row12112Orientation.signs 7 0x8652863265326382538286526532) = box12112_18_gram712_run0 :=
  box12112_18_gram712_run0_eq

def box12112_18_gram712 : Tree 12 := .close 7 0x8652863265326382538286526532
private theorem box12112_18_gram712_checked : box12112_18_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram711_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram712_run (by decide +kernel)

private def box12112_18_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram711_right.bind (run row12112Orientation.signs 8 0x9271b160728575637263b06361322130))).map Grid.toRows)
private def box12112_18_gram713_run0 : Option (Grid 12) := box12112_18_gram713_run0Rows.map Grid.ofRows
private theorem box12112_18_gram713_run0_eq : (box12112_18_gram711_right.bind (run row12112Orientation.signs 8 0x9271b160728575637263b06361322130)) = box12112_18_gram713_run0 := by decide +kernel

private theorem box12112_18_gram713_run : box12112_18_gram711_right.bind (run row12112Orientation.signs 8 0x9271b160728575637263b06361322130) = box12112_18_gram713_run0 :=
  box12112_18_gram713_run0_eq

private def box12112_18_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram713_run0 0 0 3 6 (76300079227523) false).map Grid.toRows)
private def box12112_18_gram713_left : Option (Grid 12) := box12112_18_gram713_leftRows.map Grid.ofRows
private theorem box12112_18_gram713_left_eq : splitChild? row12112Orientation.signs box12112_18_gram713_run0 0 0 3 6 (76300079227523) false = box12112_18_gram713_left := by decide +kernel

private def box12112_18_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram713_run0 0 0 3 6 (76300079227523) true).map Grid.toRows)
private def box12112_18_gram713_right : Option (Grid 12) := box12112_18_gram713_rightRows.map Grid.ofRows
private theorem box12112_18_gram713_right_eq : splitChild? row12112Orientation.signs box12112_18_gram713_run0 0 0 3 6 (76300079227523) true = box12112_18_gram713_right := by decide +kernel

private def box12112_18_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram713_left.bind (run row12112Orientation.signs 11 0x40314391756372639362927176837263916265326132))).map Grid.toRows)
private def box12112_18_gram714_run0 : Option (Grid 12) := box12112_18_gram714_run0Rows.map Grid.ofRows
private theorem box12112_18_gram714_run0_eq : (box12112_18_gram713_left.bind (run row12112Orientation.signs 11 0x40314391756372639362927176837263916265326132)) = box12112_18_gram714_run0 := by decide +kernel

private theorem box12112_18_gram714_run : box12112_18_gram713_left.bind (run row12112Orientation.signs 11 0x40314391756372639362927176837263916265326132) = box12112_18_gram714_run0 :=
  box12112_18_gram714_run0_eq

private def box12112_18_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram714_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram714_left : Option (Grid 12) := box12112_18_gram714_leftRows.map Grid.ofRows
private theorem box12112_18_gram714_left_eq : splitChild? row12112Orientation.signs box12112_18_gram714_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram714_left := by decide +kernel

private def box12112_18_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram714_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram714_right : Option (Grid 12) := box12112_18_gram714_rightRows.map Grid.ofRows
private theorem box12112_18_gram714_right_eq : splitChild? row12112Orientation.signs box12112_18_gram714_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram714_right := by decide +kernel

private def box12112_18_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram714_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_18_gram715_run0 : Option (Grid 12) := box12112_18_gram715_run0Rows.map Grid.ofRows
private theorem box12112_18_gram715_run0_eq : (box12112_18_gram714_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_18_gram715_run0 := by decide +kernel

private theorem box12112_18_gram715_run : box12112_18_gram714_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_18_gram715_run0 :=
  box12112_18_gram715_run0_eq

private def box12112_18_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram715_run0 0 0 2 3 (79996742880558) false).map Grid.toRows)
private def box12112_18_gram715_left : Option (Grid 12) := box12112_18_gram715_leftRows.map Grid.ofRows
private theorem box12112_18_gram715_left_eq : splitChild? row12112Orientation.signs box12112_18_gram715_run0 0 0 2 3 (79996742880558) false = box12112_18_gram715_left := by decide +kernel

private def box12112_18_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram715_run0 0 0 2 3 (79996742880558) true).map Grid.toRows)
private def box12112_18_gram715_right : Option (Grid 12) := box12112_18_gram715_rightRows.map Grid.ofRows
private theorem box12112_18_gram715_right_eq : splitChild? row12112Orientation.signs box12112_18_gram715_run0 0 0 2 3 (79996742880558) true = box12112_18_gram715_right := by decide +kernel

private def box12112_18_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram715_left.bind (run row12112Orientation.signs 15 0xb273b263b372b321b1a5a1947283b5635382b372b1729162653251322130))).map Grid.toRows)
private def box12112_18_gram716_run0 : Option (Grid 12) := box12112_18_gram716_run0Rows.map Grid.ofRows
private theorem box12112_18_gram716_run0_eq : (box12112_18_gram715_left.bind (run row12112Orientation.signs 15 0xb273b263b372b321b1a5a1947283b5635382b372b1729162653251322130)) = box12112_18_gram716_run0 := by decide +kernel

private theorem box12112_18_gram716_run : box12112_18_gram715_left.bind (run row12112Orientation.signs 15 0xb273b263b372b321b1a5a1947283b5635382b372b1729162653251322130) = box12112_18_gram716_run0 :=
  box12112_18_gram716_run0_eq

def box12112_18_gram716 : Tree 12 := .close 15 0xb273b263b372b321b1a5a1947283b5635382b372b1729162653251322130
private theorem box12112_18_gram716_checked : box12112_18_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram715_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram716_run (by decide +kernel)

private def box12112_18_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram715_right.bind (run row12112Orientation.signs 19 0x63216194645154bab563b372b43243214210728572837563b2634253b3726532613251322130))).map Grid.toRows)
private def box12112_18_gram717_run0 : Option (Grid 12) := box12112_18_gram717_run0Rows.map Grid.ofRows
private theorem box12112_18_gram717_run0_eq : (box12112_18_gram715_right.bind (run row12112Orientation.signs 19 0x63216194645154bab563b372b43243214210728572837563b2634253b3726532613251322130)) = box12112_18_gram717_run0 := by decide +kernel

private theorem box12112_18_gram717_run : box12112_18_gram715_right.bind (run row12112Orientation.signs 19 0x63216194645154bab563b372b43243214210728572837563b2634253b3726532613251322130) = box12112_18_gram717_run0 :=
  box12112_18_gram717_run0_eq

def box12112_18_gram717 : Tree 12 := .close 19 0x63216194645154bab563b372b43243214210728572837563b2634253b3726532613251322130
private theorem box12112_18_gram717_checked : box12112_18_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram715_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram717_run (by decide +kernel)

def box12112_18_gram715 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (79996742880558) box12112_18_gram716 box12112_18_gram717
private theorem box12112_18_gram715_checked : box12112_18_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram714_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram715_run box12112_18_gram715_left_eq box12112_18_gram715_right_eq box12112_18_gram716_checked box12112_18_gram717_checked

private def box12112_18_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram714_right.bind (run row12112Orientation.signs 16 0xb1a5a194b56365825182b372b172653281327132513281307283b26353828032))).map Grid.toRows)
private def box12112_18_gram718_run0 : Option (Grid 12) := box12112_18_gram718_run0Rows.map Grid.ofRows
private theorem box12112_18_gram718_run0_eq : (box12112_18_gram714_right.bind (run row12112Orientation.signs 16 0xb1a5a194b56365825182b372b172653281327132513281307283b26353828032)) = box12112_18_gram718_run0 := by decide +kernel

private theorem box12112_18_gram718_run : box12112_18_gram714_right.bind (run row12112Orientation.signs 16 0xb1a5a194b56365825182b372b172653281327132513281307283b26353828032) = box12112_18_gram718_run0 :=
  box12112_18_gram718_run0_eq

def box12112_18_gram718 : Tree 12 := .close 16 0xb1a5a194b56365825182b372b172653281327132513281307283b26353828032
private theorem box12112_18_gram718_checked : box12112_18_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram714_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram718_run (by decide +kernel)

def box12112_18_gram714 : Tree 12 := .split 11 0x40314391756372639362927176837263916265326132 2 8 (-103808708221116) box12112_18_gram715 box12112_18_gram718
private theorem box12112_18_gram714_checked : box12112_18_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram713_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram714_run box12112_18_gram714_left_eq box12112_18_gram714_right_eq box12112_18_gram715_checked box12112_18_gram718_checked

private def box12112_18_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram713_right.bind (run row12112Orientation.signs 32 0xb241b421423042636453b4324321421054ba4296b172b4324031432164304210b563b263b372403143214210b263b3724391403172857563b2637263b372936243919271728576837563b263726393629162653261326032))).map Grid.toRows)
private def box12112_18_gram719_run0 : Option (Grid 12) := box12112_18_gram719_run0Rows.map Grid.ofRows
private theorem box12112_18_gram719_run0_eq : (box12112_18_gram713_right.bind (run row12112Orientation.signs 32 0xb241b421423042636453b4324321421054ba4296b172b4324031432164304210b563b263b372403143214210b263b3724391403172857563b2637263b372936243919271728576837563b263726393629162653261326032)) = box12112_18_gram719_run0 := by decide +kernel

private def box12112_18_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram719_run0.bind (run row12112Orientation.signs 12 0xb241b421423042636453b4324321421054ba4296b172b432))).map Grid.toRows)
private def box12112_18_gram719_run32 : Option (Grid 12) := box12112_18_gram719_run32Rows.map Grid.ofRows
private theorem box12112_18_gram719_run32_eq : (box12112_18_gram719_run0.bind (run row12112Orientation.signs 12 0xb241b421423042636453b4324321421054ba4296b172b432)) = box12112_18_gram719_run32 := by decide +kernel

private theorem box12112_18_gram719_run : box12112_18_gram713_right.bind (run row12112Orientation.signs 44 0xb241b421423042636453b4324321421054ba4296b172b4324031432164304210b563b263b372403143214210b263b3724391403172857563b2637263b372936243919271728576837563b263726393629162653261326032) = box12112_18_gram719_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb241b421423042636453b4324321421054ba4296b172b4324031432164304210b563b263b372403143214210b263b3724391403172857563b2637263b372936243919271728576837563b263726393629162653261326032 box12112_18_gram719_run0_eq (box12112_18_gram719_run32_eq)

def box12112_18_gram719 : Tree 12 := .close 44 0xb241b421423042636453b4324321421054ba4296b172b4324031432164304210b563b263b372403143214210b263b3724391403172857563b2637263b372936243919271728576837563b263726393629162653261326032
private theorem box12112_18_gram719_checked : box12112_18_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram713_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram719_run (by decide +kernel)

def box12112_18_gram713 : Tree 12 := .split 8 0x9271b160728575637263b06361322130 3 6 (76300079227523) box12112_18_gram714 box12112_18_gram719
private theorem box12112_18_gram713_checked : box12112_18_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram711_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram713_run box12112_18_gram713_left_eq box12112_18_gram713_right_eq box12112_18_gram714_checked box12112_18_gram719_checked

def box12112_18_gram711 : Tree 12 := .split 0 0x0 2 3 (71899694877895) box12112_18_gram712 box12112_18_gram713
private theorem box12112_18_gram711_checked : box12112_18_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram710_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram711_run box12112_18_gram711_left_eq box12112_18_gram711_right_eq box12112_18_gram712_checked box12112_18_gram713_checked

private def box12112_18_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram710_right.bind (run row12112Orientation.signs 4 0x8263638286528632))).map Grid.toRows)
private def box12112_18_gram720_run0 : Option (Grid 12) := box12112_18_gram720_run0Rows.map Grid.ofRows
private theorem box12112_18_gram720_run0_eq : (box12112_18_gram710_right.bind (run row12112Orientation.signs 4 0x8263638286528632)) = box12112_18_gram720_run0 := by decide +kernel

private theorem box12112_18_gram720_run : box12112_18_gram710_right.bind (run row12112Orientation.signs 4 0x8263638286528632) = box12112_18_gram720_run0 :=
  box12112_18_gram720_run0_eq

def box12112_18_gram720 : Tree 12 := .close 4 0x8263638286528632
private theorem box12112_18_gram720_checked : box12112_18_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram710_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram720_run (by decide +kernel)

def box12112_18_gram710 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-92309950884087) box12112_18_gram711 box12112_18_gram720
private theorem box12112_18_gram710_checked : box12112_18_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram709_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram710_run box12112_18_gram710_left_eq box12112_18_gram710_right_eq box12112_18_gram711_checked box12112_18_gram720_checked

private def box12112_18_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram709_right.bind (run row12112Orientation.signs 10 0xb120512076837263b06350638652653261326032))).map Grid.toRows)
private def box12112_18_gram721_run0 : Option (Grid 12) := box12112_18_gram721_run0Rows.map Grid.ofRows
private theorem box12112_18_gram721_run0_eq : (box12112_18_gram709_right.bind (run row12112Orientation.signs 10 0xb120512076837263b06350638652653261326032)) = box12112_18_gram721_run0 := by decide +kernel

private theorem box12112_18_gram721_run : box12112_18_gram709_right.bind (run row12112Orientation.signs 10 0xb120512076837263b06350638652653261326032) = box12112_18_gram721_run0 :=
  box12112_18_gram721_run0_eq

private def box12112_18_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram721_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram721_left : Option (Grid 12) := box12112_18_gram721_leftRows.map Grid.ofRows
private theorem box12112_18_gram721_left_eq : splitChild? row12112Orientation.signs box12112_18_gram721_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram721_left := by decide +kernel

private def box12112_18_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram721_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram721_right : Option (Grid 12) := box12112_18_gram721_rightRows.map Grid.ofRows
private theorem box12112_18_gram721_right_eq : splitChild? row12112Orientation.signs box12112_18_gram721_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram721_right := by decide +kernel

private def box12112_18_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram721_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_18_gram722_run0 : Option (Grid 12) := box12112_18_gram722_run0Rows.map Grid.ofRows
private theorem box12112_18_gram722_run0_eq : (box12112_18_gram721_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_18_gram722_run0 := by decide +kernel

private theorem box12112_18_gram722_run : box12112_18_gram721_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_18_gram722_run0 :=
  box12112_18_gram722_run0_eq

private def box12112_18_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram722_run0 0 0 2 3 (71899694877895) false).map Grid.toRows)
private def box12112_18_gram722_left : Option (Grid 12) := box12112_18_gram722_leftRows.map Grid.ofRows
private theorem box12112_18_gram722_left_eq : splitChild? row12112Orientation.signs box12112_18_gram722_run0 0 0 2 3 (71899694877895) false = box12112_18_gram722_left := by decide +kernel

private def box12112_18_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram722_run0 0 0 2 3 (71899694877895) true).map Grid.toRows)
private def box12112_18_gram722_right : Option (Grid 12) := box12112_18_gram722_rightRows.map Grid.ofRows
private theorem box12112_18_gram722_right_eq : splitChild? row12112Orientation.signs box12112_18_gram722_run0 0 0 2 3 (71899694877895) true = box12112_18_gram722_right := by decide +kernel

private def box12112_18_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram722_left.bind (run row12112Orientation.signs 6 0x218381628152863251322130))).map Grid.toRows)
private def box12112_18_gram723_run0 : Option (Grid 12) := box12112_18_gram723_run0Rows.map Grid.ofRows
private theorem box12112_18_gram723_run0_eq : (box12112_18_gram722_left.bind (run row12112Orientation.signs 6 0x218381628152863251322130)) = box12112_18_gram723_run0 := by decide +kernel

private theorem box12112_18_gram723_run : box12112_18_gram722_left.bind (run row12112Orientation.signs 6 0x218381628152863251322130) = box12112_18_gram723_run0 :=
  box12112_18_gram723_run0_eq

def box12112_18_gram723 : Tree 12 := .close 6 0x218381628152863251322130
private theorem box12112_18_gram723_checked : box12112_18_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram722_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram723_run (by decide +kernel)

private def box12112_18_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram722_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b3624210b263b3724031b263b37243917285b263b3729362927175217285a1947563b263726391626132513292712130))).map Grid.toRows)
private def box12112_18_gram724_run0 : Option (Grid 12) := box12112_18_gram724_run0Rows.map Grid.ofRows
private theorem box12112_18_gram724_run0_eq : (box12112_18_gram722_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b3624210b263b3724031b263b37243917285b263b3729362927175217285a1947563b263726391626132513292712130)) = box12112_18_gram724_run0 := by decide +kernel

private theorem box12112_18_gram724_run : box12112_18_gram722_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b3624210b263b3724031b263b37243917285b263b3729362927175217285a1947563b263726391626132513292712130) = box12112_18_gram724_run0 :=
  box12112_18_gram724_run0_eq

private def box12112_18_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram724_run0 0 0 3 6 (100117796505132) false).map Grid.toRows)
private def box12112_18_gram724_left : Option (Grid 12) := box12112_18_gram724_leftRows.map Grid.ofRows
private theorem box12112_18_gram724_left_eq : splitChild? row12112Orientation.signs box12112_18_gram724_run0 0 0 3 6 (100117796505132) false = box12112_18_gram724_left := by decide +kernel

private def box12112_18_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram724_run0 0 0 3 6 (100117796505132) true).map Grid.toRows)
private def box12112_18_gram724_right : Option (Grid 12) := box12112_18_gram724_rightRows.map Grid.ofRows
private theorem box12112_18_gram724_right_eq : splitChild? row12112Orientation.signs box12112_18_gram724_run0 0 0 3 6 (100117796505132) true = box12112_18_gram724_right := by decide +kernel

private def box12112_18_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram724_left.bind (run row12112Orientation.signs 30 0xb241b4214296b263b453b13264514351425154bab563b372b172b362b4324321b2637263b3724391728576837563b2637263b3729362916265326132))).map Grid.toRows)
private def box12112_18_gram725_run0 : Option (Grid 12) := box12112_18_gram725_run0Rows.map Grid.ofRows
private theorem box12112_18_gram725_run0_eq : (box12112_18_gram724_left.bind (run row12112Orientation.signs 30 0xb241b4214296b263b453b13264514351425154bab563b372b172b362b4324321b2637263b3724391728576837563b2637263b3729362916265326132)) = box12112_18_gram725_run0 := by decide +kernel

private theorem box12112_18_gram725_run : box12112_18_gram724_left.bind (run row12112Orientation.signs 30 0xb241b4214296b263b453b13264514351425154bab563b372b172b362b4324321b2637263b3724391728576837563b2637263b3729362916265326132) = box12112_18_gram725_run0 :=
  box12112_18_gram725_run0_eq

def box12112_18_gram725 : Tree 12 := .close 30 0xb241b4214296b263b453b13264514351425154bab563b372b172b362b4324321b2637263b3724391728576837563b2637263b3729362916265326132
private theorem box12112_18_gram725_checked : box12112_18_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram724_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram725_run (by decide +kernel)

private def box12112_18_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram724_right.bind (run row12112Orientation.signs 32 0x54b1b451b52154ba51bab1a4b582b172a152b4324321a2b8a8b572b3b873b563b263b372b362439172857563b26372635182b372b36293629162816265326132))).map Grid.toRows)
private def box12112_18_gram726_run0 : Option (Grid 12) := box12112_18_gram726_run0Rows.map Grid.ofRows
private theorem box12112_18_gram726_run0_eq : (box12112_18_gram724_right.bind (run row12112Orientation.signs 32 0x54b1b451b52154ba51bab1a4b582b172a152b4324321a2b8a8b572b3b873b563b263b372b362439172857563b26372635182b372b36293629162816265326132)) = box12112_18_gram726_run0 := by decide +kernel

private theorem box12112_18_gram726_run : box12112_18_gram724_right.bind (run row12112Orientation.signs 32 0x54b1b451b52154ba51bab1a4b582b172a152b4324321a2b8a8b572b3b873b563b263b372b362439172857563b26372635182b372b36293629162816265326132) = box12112_18_gram726_run0 :=
  box12112_18_gram726_run0_eq

def box12112_18_gram726 : Tree 12 := .close 32 0x54b1b451b52154ba51bab1a4b582b172a152b4324321a2b8a8b572b3b873b563b263b372b362439172857563b26372635182b372b36293629162816265326132
private theorem box12112_18_gram726_checked : box12112_18_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram724_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram726_run (by decide +kernel)

def box12112_18_gram724 : Tree 12 := .split 28 0xb263b372b263b372b3624210b263b3724031b263b37243917285b263b3729362927175217285a1947563b263726391626132513292712130 3 6 (100117796505132) box12112_18_gram725 box12112_18_gram726
private theorem box12112_18_gram724_checked : box12112_18_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram722_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram724_run box12112_18_gram724_left_eq box12112_18_gram724_right_eq box12112_18_gram725_checked box12112_18_gram726_checked

def box12112_18_gram722 : Tree 12 := .split 1 0x7285 2 3 (71899694877895) box12112_18_gram723 box12112_18_gram724
private theorem box12112_18_gram722_checked : box12112_18_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram721_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram722_run box12112_18_gram722_left_eq box12112_18_gram722_right_eq box12112_18_gram723_checked box12112_18_gram724_checked

private def box12112_18_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram721_right.bind (run row12112Orientation.signs 3 0x218381628632))).map Grid.toRows)
private def box12112_18_gram727_run0 : Option (Grid 12) := box12112_18_gram727_run0Rows.map Grid.ofRows
private theorem box12112_18_gram727_run0_eq : (box12112_18_gram721_right.bind (run row12112Orientation.signs 3 0x218381628632)) = box12112_18_gram727_run0 := by decide +kernel

private theorem box12112_18_gram727_run : box12112_18_gram721_right.bind (run row12112Orientation.signs 3 0x218381628632) = box12112_18_gram727_run0 :=
  box12112_18_gram727_run0_eq

def box12112_18_gram727 : Tree 12 := .close 3 0x218381628632
private theorem box12112_18_gram727_checked : box12112_18_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram721_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram727_run (by decide +kernel)

def box12112_18_gram721 : Tree 12 := .split 10 0xb120512076837263b06350638652653261326032 2 8 (-92309950884087) box12112_18_gram722 box12112_18_gram727
private theorem box12112_18_gram721_checked : box12112_18_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram709_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram721_run box12112_18_gram721_left_eq box12112_18_gram721_right_eq box12112_18_gram722_checked box12112_18_gram727_checked

def box12112_18_gram709 : Tree 12 := .split 1 0x2130 3 6 (88208937866328) box12112_18_gram710 box12112_18_gram721
private theorem box12112_18_gram709_checked : box12112_18_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram705_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram709_run box12112_18_gram709_left_eq box12112_18_gram709_right_eq box12112_18_gram710_checked box12112_18_gram721_checked

def box12112_18_gram705 : Tree 12 := .split 1 0x6582 2 3 (55705598872568) box12112_18_gram706 box12112_18_gram709
private theorem box12112_18_gram705_checked : box12112_18_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram704_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram705_run box12112_18_gram705_left_eq box12112_18_gram705_right_eq box12112_18_gram706_checked box12112_18_gram709_checked

private def box12112_18_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram704_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_18_gram728_run0 : Option (Grid 12) := box12112_18_gram728_run0Rows.map Grid.ofRows
private theorem box12112_18_gram728_run0_eq : (box12112_18_gram704_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_18_gram728_run0 := by decide +kernel

private theorem box12112_18_gram728_run : box12112_18_gram704_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_18_gram728_run0 :=
  box12112_18_gram728_run0_eq

private def box12112_18_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram728_run0 0 0 2 3 (55705598872568) false).map Grid.toRows)
private def box12112_18_gram728_left : Option (Grid 12) := box12112_18_gram728_leftRows.map Grid.ofRows
private theorem box12112_18_gram728_left_eq : splitChild? row12112Orientation.signs box12112_18_gram728_run0 0 0 2 3 (55705598872568) false = box12112_18_gram728_left := by decide +kernel

private def box12112_18_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram728_run0 0 0 2 3 (55705598872568) true).map Grid.toRows)
private def box12112_18_gram728_right : Option (Grid 12) := box12112_18_gram728_rightRows.map Grid.ofRows
private theorem box12112_18_gram728_right_eq : splitChild? row12112Orientation.signs box12112_18_gram728_run0 0 0 2 3 (55705598872568) true = box12112_18_gram728_right := by decide +kernel

private def box12112_18_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram728_left.bind (run row12112Orientation.signs 10 0x8276728372637682635286207263658286326032))).map Grid.toRows)
private def box12112_18_gram729_run0 : Option (Grid 12) := box12112_18_gram729_run0Rows.map Grid.ofRows
private theorem box12112_18_gram729_run0_eq : (box12112_18_gram728_left.bind (run row12112Orientation.signs 10 0x8276728372637682635286207263658286326032)) = box12112_18_gram729_run0 := by decide +kernel

private theorem box12112_18_gram729_run : box12112_18_gram728_left.bind (run row12112Orientation.signs 10 0x8276728372637682635286207263658286326032) = box12112_18_gram729_run0 :=
  box12112_18_gram729_run0_eq

def box12112_18_gram729 : Tree 12 := .close 10 0x8276728372637682635286207263658286326032
private theorem box12112_18_gram729_checked : box12112_18_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram728_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram729_run (by decide +kernel)

private def box12112_18_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram728_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_18_gram730_run0 : Option (Grid 12) := box12112_18_gram730_run0Rows.map Grid.ofRows
private theorem box12112_18_gram730_run0_eq : (box12112_18_gram728_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_18_gram730_run0 := by decide +kernel

private theorem box12112_18_gram730_run : box12112_18_gram728_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_18_gram730_run0 :=
  box12112_18_gram730_run0_eq

def box12112_18_gram730 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_18_gram730_checked : box12112_18_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram728_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram730_run (by decide +kernel)

def box12112_18_gram728 : Tree 12 := .split 1 0x7285 2 3 (55705598872568) box12112_18_gram729 box12112_18_gram730
private theorem box12112_18_gram728_checked : box12112_18_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram704_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram728_run box12112_18_gram728_left_eq box12112_18_gram728_right_eq box12112_18_gram729_checked box12112_18_gram730_checked

def box12112_18_gram704 : Tree 12 := .split 2 0x61308673 2 8 (-69312436210029) box12112_18_gram705 box12112_18_gram728
theorem box12112_18_gram704_checked : box12112_18_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram658_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram704_run box12112_18_gram704_left_eq box12112_18_gram704_right_eq box12112_18_gram705_checked box12112_18_gram728_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
