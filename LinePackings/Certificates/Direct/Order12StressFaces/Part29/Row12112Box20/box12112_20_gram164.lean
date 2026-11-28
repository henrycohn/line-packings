module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_20_gram164_run : box12112_20_gram163_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram163_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram163_left

private def box12112_20_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram163_left 0 0 3 6 (-6172800511338) false).map Grid.toRows)
private def box12112_20_gram164_left : Option (Grid 12) := box12112_20_gram164_leftRows.map Grid.ofRows
private theorem box12112_20_gram164_left_eq : splitChild? row12112Orientation.signs box12112_20_gram163_left 0 0 3 6 (-6172800511338) false = box12112_20_gram164_left := by decide +kernel

private def box12112_20_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram163_left 0 0 3 6 (-6172800511338) true).map Grid.toRows)
private def box12112_20_gram164_right : Option (Grid 12) := box12112_20_gram164_rightRows.map Grid.ofRows
private theorem box12112_20_gram164_right_eq : splitChild? row12112Orientation.signs box12112_20_gram163_left 0 0 3 6 (-6172800511338) true = box12112_20_gram164_right := by decide +kernel

private theorem box12112_20_gram165_run : box12112_20_gram164_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram164_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram164_left

private def box12112_20_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram164_left 0 0 2 3 (47574847511677) false).map Grid.toRows)
private def box12112_20_gram165_left : Option (Grid 12) := box12112_20_gram165_leftRows.map Grid.ofRows
private theorem box12112_20_gram165_left_eq : splitChild? row12112Orientation.signs box12112_20_gram164_left 0 0 2 3 (47574847511677) false = box12112_20_gram165_left := by decide +kernel

private def box12112_20_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram164_left 0 0 2 3 (47574847511677) true).map Grid.toRows)
private def box12112_20_gram165_right : Option (Grid 12) := box12112_20_gram165_rightRows.map Grid.ofRows
private theorem box12112_20_gram165_right_eq : splitChild? row12112Orientation.signs box12112_20_gram164_left 0 0 2 3 (47574847511677) true = box12112_20_gram165_right := by decide +kernel

private theorem box12112_20_gram166_run : box12112_20_gram165_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram165_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram165_left

private def box12112_20_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram165_left 0 0 2 8 (-184085241467683) false).map Grid.toRows)
private def box12112_20_gram166_left : Option (Grid 12) := box12112_20_gram166_leftRows.map Grid.ofRows
private theorem box12112_20_gram166_left_eq : splitChild? row12112Orientation.signs box12112_20_gram165_left 0 0 2 8 (-184085241467683) false = box12112_20_gram166_left := by decide +kernel

private def box12112_20_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram165_left 0 0 2 8 (-184085241467683) true).map Grid.toRows)
private def box12112_20_gram166_right : Option (Grid 12) := box12112_20_gram166_rightRows.map Grid.ofRows
private theorem box12112_20_gram166_right_eq : splitChild? row12112Orientation.signs box12112_20_gram165_left 0 0 2 8 (-184085241467683) true = box12112_20_gram166_right := by decide +kernel

private def box12112_20_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram166_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram167_run0 : Option (Grid 12) := box12112_20_gram167_run0Rows.map Grid.ofRows
private theorem box12112_20_gram167_run0_eq : (box12112_20_gram166_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram167_run0 := by decide +kernel

private theorem box12112_20_gram167_run : box12112_20_gram166_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram167_run0 :=
  box12112_20_gram167_run0_eq

def box12112_20_gram167 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram167_checked : box12112_20_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram166_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram167_run (by decide +kernel)

private theorem box12112_20_gram168_run : box12112_20_gram166_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram166_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram166_right

private def box12112_20_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram166_right 0 0 3 6 (-18052787215374) false).map Grid.toRows)
private def box12112_20_gram168_left : Option (Grid 12) := box12112_20_gram168_leftRows.map Grid.ofRows
private theorem box12112_20_gram168_left_eq : splitChild? row12112Orientation.signs box12112_20_gram166_right 0 0 3 6 (-18052787215374) false = box12112_20_gram168_left := by decide +kernel

private def box12112_20_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram166_right 0 0 3 6 (-18052787215374) true).map Grid.toRows)
private def box12112_20_gram168_right : Option (Grid 12) := box12112_20_gram168_rightRows.map Grid.ofRows
private theorem box12112_20_gram168_right_eq : splitChild? row12112Orientation.signs box12112_20_gram166_right 0 0 3 6 (-18052787215374) true = box12112_20_gram168_right := by decide +kernel

private def box12112_20_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram168_left.bind (run row12112Orientation.signs 1 0x9285))).map Grid.toRows)
private def box12112_20_gram169_run0 : Option (Grid 12) := box12112_20_gram169_run0Rows.map Grid.ofRows
private theorem box12112_20_gram169_run0_eq : (box12112_20_gram168_left.bind (run row12112Orientation.signs 1 0x9285)) = box12112_20_gram169_run0 := by decide +kernel

private theorem box12112_20_gram169_run : box12112_20_gram168_left.bind (run row12112Orientation.signs 1 0x9285) = box12112_20_gram169_run0 :=
  box12112_20_gram169_run0_eq

private def box12112_20_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram169_run0 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram169_left : Option (Grid 12) := box12112_20_gram169_leftRows.map Grid.ofRows
private theorem box12112_20_gram169_left_eq : splitChild? row12112Orientation.signs box12112_20_gram169_run0 0 0 2 3 (35990283187963) false = box12112_20_gram169_left := by decide +kernel

private def box12112_20_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram169_run0 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram169_right : Option (Grid 12) := box12112_20_gram169_rightRows.map Grid.ofRows
private theorem box12112_20_gram169_right_eq : splitChild? row12112Orientation.signs box12112_20_gram169_run0 0 0 2 3 (35990283187963) true = box12112_20_gram169_right := by decide +kernel

private def box12112_20_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram169_left.bind (run row12112Orientation.signs 4 0x7283863251322130))).map Grid.toRows)
private def box12112_20_gram170_run0 : Option (Grid 12) := box12112_20_gram170_run0Rows.map Grid.ofRows
private theorem box12112_20_gram170_run0_eq : (box12112_20_gram169_left.bind (run row12112Orientation.signs 4 0x7283863251322130)) = box12112_20_gram170_run0 := by decide +kernel

private theorem box12112_20_gram170_run : box12112_20_gram169_left.bind (run row12112Orientation.signs 4 0x7283863251322130) = box12112_20_gram170_run0 :=
  box12112_20_gram170_run0_eq

private def box12112_20_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram170_run0 0 0 2 8 (-172968445652363) false).map Grid.toRows)
private def box12112_20_gram170_left : Option (Grid 12) := box12112_20_gram170_leftRows.map Grid.ofRows
private theorem box12112_20_gram170_left_eq : splitChild? row12112Orientation.signs box12112_20_gram170_run0 0 0 2 8 (-172968445652363) false = box12112_20_gram170_left := by decide +kernel

private def box12112_20_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram170_run0 0 0 2 8 (-172968445652363) true).map Grid.toRows)
private def box12112_20_gram170_right : Option (Grid 12) := box12112_20_gram170_rightRows.map Grid.ofRows
private theorem box12112_20_gram170_right_eq : splitChild? row12112Orientation.signs box12112_20_gram170_run0 0 0 2 8 (-172968445652363) true = box12112_20_gram170_right := by decide +kernel

private def box12112_20_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram170_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram171_run0 : Option (Grid 12) := box12112_20_gram171_run0Rows.map Grid.ofRows
private theorem box12112_20_gram171_run0_eq : (box12112_20_gram170_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram171_run0 := by decide +kernel

private theorem box12112_20_gram171_run : box12112_20_gram170_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram171_run0 :=
  box12112_20_gram171_run0_eq

def box12112_20_gram171 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram171_checked : box12112_20_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram170_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram171_run (by decide +kernel)

private def box12112_20_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram170_right.bind (run row12112Orientation.signs 3 0x936595826532))).map Grid.toRows)
private def box12112_20_gram172_run0 : Option (Grid 12) := box12112_20_gram172_run0Rows.map Grid.ofRows
private theorem box12112_20_gram172_run0_eq : (box12112_20_gram170_right.bind (run row12112Orientation.signs 3 0x936595826532)) = box12112_20_gram172_run0 := by decide +kernel

private theorem box12112_20_gram172_run : box12112_20_gram170_right.bind (run row12112Orientation.signs 3 0x936595826532) = box12112_20_gram172_run0 :=
  box12112_20_gram172_run0_eq

private def box12112_20_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram172_run0 0 0 3 6 (-23992780567392) false).map Grid.toRows)
private def box12112_20_gram172_left : Option (Grid 12) := box12112_20_gram172_leftRows.map Grid.ofRows
private theorem box12112_20_gram172_left_eq : splitChild? row12112Orientation.signs box12112_20_gram172_run0 0 0 3 6 (-23992780567392) false = box12112_20_gram172_left := by decide +kernel

private def box12112_20_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram172_run0 0 0 3 6 (-23992780567392) true).map Grid.toRows)
private def box12112_20_gram172_right : Option (Grid 12) := box12112_20_gram172_rightRows.map Grid.ofRows
private theorem box12112_20_gram172_right_eq : splitChild? row12112Orientation.signs box12112_20_gram172_run0 0 0 3 6 (-23992780567392) true = box12112_20_gram172_right := by decide +kernel

private def box12112_20_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram172_left.bind (run row12112Orientation.signs 12 0x6197a1947132917672857683918375638163863276326132))).map Grid.toRows)
private def box12112_20_gram173_run0 : Option (Grid 12) := box12112_20_gram173_run0Rows.map Grid.ofRows
private theorem box12112_20_gram173_run0_eq : (box12112_20_gram172_left.bind (run row12112Orientation.signs 12 0x6197a1947132917672857683918375638163863276326132)) = box12112_20_gram173_run0 := by decide +kernel

private theorem box12112_20_gram173_run : box12112_20_gram172_left.bind (run row12112Orientation.signs 12 0x6197a1947132917672857683918375638163863276326132) = box12112_20_gram173_run0 :=
  box12112_20_gram173_run0_eq

private def box12112_20_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram173_run0 0 0 2 3 (30198001026106) false).map Grid.toRows)
private def box12112_20_gram173_left : Option (Grid 12) := box12112_20_gram173_leftRows.map Grid.ofRows
private theorem box12112_20_gram173_left_eq : splitChild? row12112Orientation.signs box12112_20_gram173_run0 0 0 2 3 (30198001026106) false = box12112_20_gram173_left := by decide +kernel

private def box12112_20_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram173_run0 0 0 2 3 (30198001026106) true).map Grid.toRows)
private def box12112_20_gram173_right : Option (Grid 12) := box12112_20_gram173_rightRows.map Grid.ofRows
private theorem box12112_20_gram173_right_eq : splitChild? row12112Orientation.signs box12112_20_gram173_run0 0 0 2 3 (30198001026106) true = box12112_20_gram173_right := by decide +kernel

private def box12112_20_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram173_left.bind (run row12112Orientation.signs 32 0xa253a243a372a3424263a2536432a341423143214398a3b74263b372a17264814361a721849064804310421043986197b37693659065958240819271907140316532713270328491439192869176a285728572837563b263816353829062506286527632653271326132803260322130))).map Grid.toRows)
private def box12112_20_gram174_run0 : Option (Grid 12) := box12112_20_gram174_run0Rows.map Grid.ofRows
private theorem box12112_20_gram174_run0_eq : (box12112_20_gram173_left.bind (run row12112Orientation.signs 32 0xa253a243a372a3424263a2536432a341423143214398a3b74263b372a17264814361a721849064804310421043986197b37693659065958240819271907140316532713270328491439192869176a285728572837563b263816353829062506286527632653271326132803260322130)) = box12112_20_gram174_run0 := by decide +kernel

private def box12112_20_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram174_run0.bind (run row12112Orientation.signs 24 0xa253a243a372a3424263a2536432a341423143214398a3b74263b372a17264814361a721849064804310421043986197))).map Grid.toRows)
private def box12112_20_gram174_run32 : Option (Grid 12) := box12112_20_gram174_run32Rows.map Grid.ofRows
private theorem box12112_20_gram174_run32_eq : (box12112_20_gram174_run0.bind (run row12112Orientation.signs 24 0xa253a243a372a3424263a2536432a341423143214398a3b74263b372a17264814361a721849064804310421043986197)) = box12112_20_gram174_run32 := by decide +kernel

private theorem box12112_20_gram174_run : box12112_20_gram173_left.bind (run row12112Orientation.signs 56 0xa253a243a372a3424263a2536432a341423143214398a3b74263b372a17264814361a721849064804310421043986197b37693659065958240819271907140316532713270328491439192869176a285728572837563b263816353829062506286527632653271326132803260322130) = box12112_20_gram174_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xa253a243a372a3424263a2536432a341423143214398a3b74263b372a17264814361a721849064804310421043986197b37693659065958240819271907140316532713270328491439192869176a285728572837563b263816353829062506286527632653271326132803260322130 box12112_20_gram174_run0_eq (box12112_20_gram174_run32_eq)

def box12112_20_gram174 : Tree 12 := .close 56 0xa253a243a372a3424263a2536432a341423143214398a3b74263b372a17264814361a721849064804310421043986197b37693659065958240819271907140316532713270328491439192869176a285728572837563b263816353829062506286527632653271326132803260322130
private theorem box12112_20_gram174_checked : box12112_20_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram174_run (by decide +kernel)

private def box12112_20_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram173_right.bind (run row12112Orientation.signs 5 0x71967683863261322130))).map Grid.toRows)
private def box12112_20_gram175_run0 : Option (Grid 12) := box12112_20_gram175_run0Rows.map Grid.ofRows
private theorem box12112_20_gram175_run0_eq : (box12112_20_gram173_right.bind (run row12112Orientation.signs 5 0x71967683863261322130)) = box12112_20_gram175_run0 := by decide +kernel

private theorem box12112_20_gram175_run : box12112_20_gram173_right.bind (run row12112Orientation.signs 5 0x71967683863261322130) = box12112_20_gram175_run0 :=
  box12112_20_gram175_run0_eq

def box12112_20_gram175 : Tree 12 := .close 5 0x71967683863261322130
private theorem box12112_20_gram175_checked : box12112_20_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram173_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram175_run (by decide +kernel)

def box12112_20_gram173 : Tree 12 := .split 12 0x6197a1947132917672857683918375638163863276326132 2 3 (30198001026106) box12112_20_gram174 box12112_20_gram175
private theorem box12112_20_gram173_checked : box12112_20_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram172_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram173_run box12112_20_gram173_left_eq box12112_20_gram173_right_eq box12112_20_gram174_checked box12112_20_gram175_checked

private def box12112_20_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram172_right.bind (run row12112Orientation.signs 14 0x6197a194b263b3769176763271327285756376839183816365326132))).map Grid.toRows)
private def box12112_20_gram176_run0 : Option (Grid 12) := box12112_20_gram176_run0Rows.map Grid.ofRows
private theorem box12112_20_gram176_run0_eq : (box12112_20_gram172_right.bind (run row12112Orientation.signs 14 0x6197a194b263b3769176763271327285756376839183816365326132)) = box12112_20_gram176_run0 := by decide +kernel

private theorem box12112_20_gram176_run : box12112_20_gram172_right.bind (run row12112Orientation.signs 14 0x6197a194b263b3769176763271327285756376839183816365326132) = box12112_20_gram176_run0 :=
  box12112_20_gram176_run0_eq

private def box12112_20_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram176_run0 0 0 2 3 (30198001026106) false).map Grid.toRows)
private def box12112_20_gram176_left : Option (Grid 12) := box12112_20_gram176_leftRows.map Grid.ofRows
private theorem box12112_20_gram176_left_eq : splitChild? row12112Orientation.signs box12112_20_gram176_run0 0 0 2 3 (30198001026106) false = box12112_20_gram176_left := by decide +kernel

private def box12112_20_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram176_run0 0 0 2 3 (30198001026106) true).map Grid.toRows)
private def box12112_20_gram176_right : Option (Grid 12) := box12112_20_gram176_rightRows.map Grid.ofRows
private theorem box12112_20_gram176_right_eq : splitChild? row12112Orientation.signs box12112_20_gram176_run0 0 0 2 3 (30198001026106) true = box12112_20_gram176_right := by decide +kernel

private def box12112_20_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram176_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a72151bab1a5a285b563b2635163b3726197a8b59783b863b563b263b372b132b263b163b372b263b372a1727132a2857285a8759365a1947563b2639582b37276326532a72192869176a285728572837563b2635382b37286526532613292712130))).map Grid.toRows)
private def box12112_20_gram177_run0 : Option (Grid 12) := box12112_20_gram177_run0Rows.map Grid.ofRows
private theorem box12112_20_gram177_run0_eq : (box12112_20_gram176_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a72151bab1a5a285b563b2635163b3726197a8b59783b863b563b263b372b132b263b163b372b263b372a1727132a2857285a8759365a1947563b2639582b37276326532a72192869176a285728572837563b2635382b37286526532613292712130)) = box12112_20_gram177_run0 := by decide +kernel

private def box12112_20_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram177_run0.bind (run row12112Orientation.signs 22 0x51baa1b7b1a5b563b372a72151bab1a5a285b563b2635163b3726197a8b59783b863b563b263b372b132b263))).map Grid.toRows)
private def box12112_20_gram177_run32 : Option (Grid 12) := box12112_20_gram177_run32Rows.map Grid.ofRows
private theorem box12112_20_gram177_run32_eq : (box12112_20_gram177_run0.bind (run row12112Orientation.signs 22 0x51baa1b7b1a5b563b372a72151bab1a5a285b563b2635163b3726197a8b59783b863b563b263b372b132b263)) = box12112_20_gram177_run32 := by decide +kernel

private theorem box12112_20_gram177_run : box12112_20_gram176_left.bind (run row12112Orientation.signs 54 0x51baa1b7b1a5b563b372a72151bab1a5a285b563b2635163b3726197a8b59783b863b563b263b372b132b263b163b372b263b372a1727132a2857285a8759365a1947563b2639582b37276326532a72192869176a285728572837563b2635382b37286526532613292712130) = box12112_20_gram177_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x51baa1b7b1a5b563b372a72151bab1a5a285b563b2635163b3726197a8b59783b863b563b263b372b132b263b163b372b263b372a1727132a2857285a8759365a1947563b2639582b37276326532a72192869176a285728572837563b2635382b37286526532613292712130 box12112_20_gram177_run0_eq (box12112_20_gram177_run32_eq)

def box12112_20_gram177 : Tree 12 := .close 54 0x51baa1b7b1a5b563b372a72151bab1a5a285b563b2635163b3726197a8b59783b863b563b263b372b132b263b163b372b263b372a1727132a2857285a8759365a1947563b2639582b37276326532a72192869176a285728572837563b2635382b37286526532613292712130
private theorem box12112_20_gram177_checked : box12112_20_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram176_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram177_run (by decide +kernel)

private def box12112_20_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram176_right.bind (run row12112Orientation.signs 6 0x819686738632813261322130))).map Grid.toRows)
private def box12112_20_gram178_run0 : Option (Grid 12) := box12112_20_gram178_run0Rows.map Grid.ofRows
private theorem box12112_20_gram178_run0_eq : (box12112_20_gram176_right.bind (run row12112Orientation.signs 6 0x819686738632813261322130)) = box12112_20_gram178_run0 := by decide +kernel

private theorem box12112_20_gram178_run : box12112_20_gram176_right.bind (run row12112Orientation.signs 6 0x819686738632813261322130) = box12112_20_gram178_run0 :=
  box12112_20_gram178_run0_eq

def box12112_20_gram178 : Tree 12 := .close 6 0x819686738632813261322130
private theorem box12112_20_gram178_checked : box12112_20_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram176_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram178_run (by decide +kernel)

def box12112_20_gram176 : Tree 12 := .split 14 0x6197a194b263b3769176763271327285756376839183816365326132 2 3 (30198001026106) box12112_20_gram177 box12112_20_gram178
private theorem box12112_20_gram176_checked : box12112_20_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram172_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram176_run box12112_20_gram176_left_eq box12112_20_gram176_right_eq box12112_20_gram177_checked box12112_20_gram178_checked

def box12112_20_gram172 : Tree 12 := .split 3 0x936595826532 3 6 (-23992780567392) box12112_20_gram173 box12112_20_gram176
private theorem box12112_20_gram172_checked : box12112_20_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram170_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram172_run box12112_20_gram172_left_eq box12112_20_gram172_right_eq box12112_20_gram173_checked box12112_20_gram176_checked

def box12112_20_gram170 : Tree 12 := .split 4 0x7283863251322130 2 8 (-172968445652363) box12112_20_gram171 box12112_20_gram172
private theorem box12112_20_gram170_checked : box12112_20_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram169_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram170_run box12112_20_gram170_left_eq box12112_20_gram170_right_eq box12112_20_gram171_checked box12112_20_gram172_checked

private def box12112_20_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram169_right.bind (run row12112Orientation.signs 8 0x71967683918393628632813261322130))).map Grid.toRows)
private def box12112_20_gram179_run0 : Option (Grid 12) := box12112_20_gram179_run0Rows.map Grid.ofRows
private theorem box12112_20_gram179_run0_eq : (box12112_20_gram169_right.bind (run row12112Orientation.signs 8 0x71967683918393628632813261322130)) = box12112_20_gram179_run0 := by decide +kernel

private theorem box12112_20_gram179_run : box12112_20_gram169_right.bind (run row12112Orientation.signs 8 0x71967683918393628632813261322130) = box12112_20_gram179_run0 :=
  box12112_20_gram179_run0_eq

def box12112_20_gram179 : Tree 12 := .close 8 0x71967683918393628632813261322130
private theorem box12112_20_gram179_checked : box12112_20_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram169_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram179_run (by decide +kernel)

def box12112_20_gram169 : Tree 12 := .split 1 0x9285 2 3 (35990283187963) box12112_20_gram170 box12112_20_gram179
private theorem box12112_20_gram169_checked : box12112_20_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram168_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram169_run box12112_20_gram169_left_eq box12112_20_gram169_right_eq box12112_20_gram170_checked box12112_20_gram179_checked

private def box12112_20_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram168_right.bind (run row12112Orientation.signs 1 0x9285))).map Grid.toRows)
private def box12112_20_gram180_run0 : Option (Grid 12) := box12112_20_gram180_run0Rows.map Grid.ofRows
private theorem box12112_20_gram180_run0_eq : (box12112_20_gram168_right.bind (run row12112Orientation.signs 1 0x9285)) = box12112_20_gram180_run0 := by decide +kernel

private theorem box12112_20_gram180_run : box12112_20_gram168_right.bind (run row12112Orientation.signs 1 0x9285) = box12112_20_gram180_run0 :=
  box12112_20_gram180_run0_eq

private def box12112_20_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram180_run0 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram180_left : Option (Grid 12) := box12112_20_gram180_leftRows.map Grid.ofRows
private theorem box12112_20_gram180_left_eq : splitChild? row12112Orientation.signs box12112_20_gram180_run0 0 0 2 3 (35990283187963) false = box12112_20_gram180_left := by decide +kernel

private def box12112_20_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram180_run0 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram180_right : Option (Grid 12) := box12112_20_gram180_rightRows.map Grid.ofRows
private theorem box12112_20_gram180_right_eq : splitChild? row12112Orientation.signs box12112_20_gram180_run0 0 0 2 3 (35990283187963) true = box12112_20_gram180_right := by decide +kernel

private def box12112_20_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram180_left.bind (run row12112Orientation.signs 5 0x72838632653251322130))).map Grid.toRows)
private def box12112_20_gram181_run0 : Option (Grid 12) := box12112_20_gram181_run0Rows.map Grid.ofRows
private theorem box12112_20_gram181_run0_eq : (box12112_20_gram180_left.bind (run row12112Orientation.signs 5 0x72838632653251322130)) = box12112_20_gram181_run0 := by decide +kernel

private theorem box12112_20_gram181_run : box12112_20_gram180_left.bind (run row12112Orientation.signs 5 0x72838632653251322130) = box12112_20_gram181_run0 :=
  box12112_20_gram181_run0_eq

private def box12112_20_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram181_run0 0 0 2 8 (-172968445652363) false).map Grid.toRows)
private def box12112_20_gram181_left : Option (Grid 12) := box12112_20_gram181_leftRows.map Grid.ofRows
private theorem box12112_20_gram181_left_eq : splitChild? row12112Orientation.signs box12112_20_gram181_run0 0 0 2 8 (-172968445652363) false = box12112_20_gram181_left := by decide +kernel

private def box12112_20_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram181_run0 0 0 2 8 (-172968445652363) true).map Grid.toRows)
private def box12112_20_gram181_right : Option (Grid 12) := box12112_20_gram181_rightRows.map Grid.ofRows
private theorem box12112_20_gram181_right_eq : splitChild? row12112Orientation.signs box12112_20_gram181_run0 0 0 2 8 (-172968445652363) true = box12112_20_gram181_right := by decide +kernel

private def box12112_20_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram181_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram182_run0 : Option (Grid 12) := box12112_20_gram182_run0Rows.map Grid.ofRows
private theorem box12112_20_gram182_run0_eq : (box12112_20_gram181_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram182_run0 := by decide +kernel

private theorem box12112_20_gram182_run : box12112_20_gram181_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram182_run0 :=
  box12112_20_gram182_run0_eq

def box12112_20_gram182 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram182_checked : box12112_20_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram181_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram182_run (by decide +kernel)

private def box12112_20_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram181_right.bind (run row12112Orientation.signs 5 0x93659586538250828652))).map Grid.toRows)
private def box12112_20_gram183_run0 : Option (Grid 12) := box12112_20_gram183_run0Rows.map Grid.ofRows
private theorem box12112_20_gram183_run0_eq : (box12112_20_gram181_right.bind (run row12112Orientation.signs 5 0x93659586538250828652)) = box12112_20_gram183_run0 := by decide +kernel

private theorem box12112_20_gram183_run : box12112_20_gram181_right.bind (run row12112Orientation.signs 5 0x93659586538250828652) = box12112_20_gram183_run0 :=
  box12112_20_gram183_run0_eq

private def box12112_20_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram183_run0 0 0 3 6 (-12112793863356) false).map Grid.toRows)
private def box12112_20_gram183_left : Option (Grid 12) := box12112_20_gram183_leftRows.map Grid.ofRows
private theorem box12112_20_gram183_left_eq : splitChild? row12112Orientation.signs box12112_20_gram183_run0 0 0 3 6 (-12112793863356) false = box12112_20_gram183_left := by decide +kernel

private def box12112_20_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram183_run0 0 0 3 6 (-12112793863356) true).map Grid.toRows)
private def box12112_20_gram183_right : Option (Grid 12) := box12112_20_gram183_rightRows.map Grid.ofRows
private theorem box12112_20_gram183_right_eq : splitChild? row12112Orientation.signs box12112_20_gram183_run0 0 0 3 6 (-12112793863356) true = box12112_20_gram183_right := by decide +kernel

private def box12112_20_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram183_left.bind (run row12112Orientation.signs 32 0xa8b5a285b863b263b372a172a8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b3729365a194b2639582b3729271928691768673b26376327132b37672857563763272857683918375638163516350628632763265326132))).map Grid.toRows)
private def box12112_20_gram184_run0 : Option (Grid 12) := box12112_20_gram184_run0Rows.map Grid.ofRows
private theorem box12112_20_gram184_run0_eq : (box12112_20_gram183_left.bind (run row12112Orientation.signs 32 0xa8b5a285b863b263b372a172a8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b3729365a194b2639582b3729271928691768673b26376327132b37672857563763272857683918375638163516350628632763265326132)) = box12112_20_gram184_run0 := by decide +kernel

private def box12112_20_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram184_run0.bind (run row12112Orientation.signs 22 0xa8b5a285b863b263b372a172a8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_20_gram184_run32 : Option (Grid 12) := box12112_20_gram184_run32Rows.map Grid.ofRows
private theorem box12112_20_gram184_run32_eq : (box12112_20_gram184_run0.bind (run row12112Orientation.signs 22 0xa8b5a285b863b263b372a172a8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372)) = box12112_20_gram184_run32 := by decide +kernel

private theorem box12112_20_gram184_run : box12112_20_gram183_left.bind (run row12112Orientation.signs 54 0xa8b5a285b863b263b372a172a8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b3729365a194b2639582b3729271928691768673b26376327132b37672857563763272857683918375638163516350628632763265326132) = box12112_20_gram184_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xa8b5a285b863b263b372a172a8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b3729365a194b2639582b3729271928691768673b26376327132b37672857563763272857683918375638163516350628632763265326132 box12112_20_gram184_run0_eq (box12112_20_gram184_run32_eq)

private def box12112_20_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram184_run32 0 0 2 3 (30198001026106) false).map Grid.toRows)
private def box12112_20_gram184_left : Option (Grid 12) := box12112_20_gram184_leftRows.map Grid.ofRows
private theorem box12112_20_gram184_left_eq : splitChild? row12112Orientation.signs box12112_20_gram184_run32 0 0 2 3 (30198001026106) false = box12112_20_gram184_left := by decide +kernel

private def box12112_20_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram184_run32 0 0 2 3 (30198001026106) true).map Grid.toRows)
private def box12112_20_gram184_right : Option (Grid 12) := box12112_20_gram184_rightRows.map Grid.ofRows
private theorem box12112_20_gram184_right_eq : splitChild? row12112Orientation.signs box12112_20_gram184_run32 0 0 2 3 (30198001026106) true = box12112_20_gram184_right := by decide +kernel

private def box12112_20_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram184_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b5635163b372917265327132a721a15051baa0b8a0b79286a8b5b1a5a2857285a19472839183b863b5637563b26381635163b06370635382b372a17250628652863276326532b13271326132b03280326032a051a7212130))).map Grid.toRows)
private def box12112_20_gram185_run0 : Option (Grid 12) := box12112_20_gram185_run0Rows.map Grid.ofRows
private theorem box12112_20_gram185_run0_eq : (box12112_20_gram184_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b5635163b372917265327132a721a15051baa0b8a0b79286a8b5b1a5a2857285a19472839183b863b5637563b26381635163b06370635382b372a17250628652863276326532b13271326132b03280326032a051a7212130)) = box12112_20_gram185_run0 := by decide +kernel

private def box12112_20_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram185_run0.bind (run row12112Orientation.signs 16 0x51baa1b7b1a5a194b5635163b372917265327132a721a15051baa0b8a0b79286))).map Grid.toRows)
private def box12112_20_gram185_run32 : Option (Grid 12) := box12112_20_gram185_run32Rows.map Grid.ofRows
private theorem box12112_20_gram185_run32_eq : (box12112_20_gram185_run0.bind (run row12112Orientation.signs 16 0x51baa1b7b1a5a194b5635163b372917265327132a721a15051baa0b8a0b79286)) = box12112_20_gram185_run32 := by decide +kernel

private theorem box12112_20_gram185_run : box12112_20_gram184_left.bind (run row12112Orientation.signs 48 0x51baa1b7b1a5a194b5635163b372917265327132a721a15051baa0b8a0b79286a8b5b1a5a2857285a19472839183b863b5637563b26381635163b06370635382b372a17250628652863276326532b13271326132b03280326032a051a7212130) = box12112_20_gram185_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x51baa1b7b1a5a194b5635163b372917265327132a721a15051baa0b8a0b79286a8b5b1a5a2857285a19472839183b863b5637563b26381635163b06370635382b372a17250628652863276326532b13271326132b03280326032a051a7212130 box12112_20_gram185_run0_eq (box12112_20_gram185_run32_eq)

def box12112_20_gram185 : Tree 12 := .close 48 0x51baa1b7b1a5a194b5635163b372917265327132a721a15051baa0b8a0b79286a8b5b1a5a2857285a19472839183b863b5637563b26381635163b06370635382b372a17250628652863276326532b13271326132b03280326032a051a7212130
private theorem box12112_20_gram185_checked : box12112_20_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram184_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram185_run (by decide +kernel)

private def box12112_20_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram184_right.bind (run row12112Orientation.signs 6 0x619881968632813261322130))).map Grid.toRows)
private def box12112_20_gram186_run0 : Option (Grid 12) := box12112_20_gram186_run0Rows.map Grid.ofRows
private theorem box12112_20_gram186_run0_eq : (box12112_20_gram184_right.bind (run row12112Orientation.signs 6 0x619881968632813261322130)) = box12112_20_gram186_run0 := by decide +kernel

private theorem box12112_20_gram186_run : box12112_20_gram184_right.bind (run row12112Orientation.signs 6 0x619881968632813261322130) = box12112_20_gram186_run0 :=
  box12112_20_gram186_run0_eq

def box12112_20_gram186 : Tree 12 := .close 6 0x619881968632813261322130
private theorem box12112_20_gram186_checked : box12112_20_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram184_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram186_run (by decide +kernel)

def box12112_20_gram184 : Tree 12 := .split 54 0xa8b5a285b863b263b372a172a8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b3729365a194b2639582b3729271928691768673b26376327132b37672857563763272857683918375638163516350628632763265326132 2 3 (30198001026106) box12112_20_gram185 box12112_20_gram186
private theorem box12112_20_gram184_checked : box12112_20_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram184_run box12112_20_gram184_left_eq box12112_20_gram184_right_eq box12112_20_gram185_checked box12112_20_gram186_checked

private def box12112_20_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram183_right.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b863b563b263b372b263b372b263b372a194b263b372b263b372917292868673b263b3727632713272857563b263b376b16576835163506265326132))).map Grid.toRows)
private def box12112_20_gram187_run0 : Option (Grid 12) := box12112_20_gram187_run0Rows.map Grid.ofRows
private theorem box12112_20_gram187_run0_eq : (box12112_20_gram183_right.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b863b563b263b372b263b372b263b372a194b263b372b263b372917292868673b263b3727632713272857563b263b376b16576835163506265326132)) = box12112_20_gram187_run0 := by decide +kernel

private def box12112_20_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram187_run0.bind (run row12112Orientation.signs 2 0xa285b263))).map Grid.toRows)
private def box12112_20_gram187_run32 : Option (Grid 12) := box12112_20_gram187_run32Rows.map Grid.ofRows
private theorem box12112_20_gram187_run32_eq : (box12112_20_gram187_run0.bind (run row12112Orientation.signs 2 0xa285b263)) = box12112_20_gram187_run32 := by decide +kernel

private theorem box12112_20_gram187_run : box12112_20_gram183_right.bind (run row12112Orientation.signs 34 0xa285b263b372a8b5b863b563b263b372b263b372b263b372a194b263b372b263b372917292868673b263b3727632713272857563b263b376b16576835163506265326132) = box12112_20_gram187_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xa285b263b372a8b5b863b563b263b372b263b372b263b372a194b263b372b263b372917292868673b263b3727632713272857563b263b376b16576835163506265326132 box12112_20_gram187_run0_eq (box12112_20_gram187_run32_eq)

private def box12112_20_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram187_run32 0 0 2 3 (30198001026106) false).map Grid.toRows)
private def box12112_20_gram187_left : Option (Grid 12) := box12112_20_gram187_leftRows.map Grid.ofRows
private theorem box12112_20_gram187_left_eq : splitChild? row12112Orientation.signs box12112_20_gram187_run32 0 0 2 3 (30198001026106) false = box12112_20_gram187_left := by decide +kernel

private def box12112_20_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram187_run32 0 0 2 3 (30198001026106) true).map Grid.toRows)
private def box12112_20_gram187_right : Option (Grid 12) := box12112_20_gram187_rightRows.map Grid.ofRows
private theorem box12112_20_gram187_right_eq : splitChild? row12112Orientation.signs box12112_20_gram187_run32 0 0 2 3 (30198001026106) true = box12112_20_gram187_right := by decide +kernel

private def box12112_20_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram187_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b5635163b372917265327132a15051baa0b89286a8b5b1a57285a085a1947283b863b5637563b2635163b0635382b372a17291725062865286326532b1327132613280326032a0512130))).map Grid.toRows)
private def box12112_20_gram188_run0 : Option (Grid 12) := box12112_20_gram188_run0Rows.map Grid.ofRows
private theorem box12112_20_gram188_run0_eq : (box12112_20_gram187_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b5635163b372917265327132a15051baa0b89286a8b5b1a57285a085a1947283b863b5637563b2635163b0635382b372a17291725062865286326532b1327132613280326032a0512130)) = box12112_20_gram188_run0 := by decide +kernel

private def box12112_20_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram188_run0.bind (run row12112Orientation.signs 8 0x51bab1a5a194b5635163b37291726532))).map Grid.toRows)
private def box12112_20_gram188_run32 : Option (Grid 12) := box12112_20_gram188_run32Rows.map Grid.ofRows
private theorem box12112_20_gram188_run32_eq : (box12112_20_gram188_run0.bind (run row12112Orientation.signs 8 0x51bab1a5a194b5635163b37291726532)) = box12112_20_gram188_run32 := by decide +kernel

private theorem box12112_20_gram188_run : box12112_20_gram187_left.bind (run row12112Orientation.signs 40 0x51bab1a5a194b5635163b372917265327132a15051baa0b89286a8b5b1a57285a085a1947283b863b5637563b2635163b0635382b372a17291725062865286326532b1327132613280326032a0512130) = box12112_20_gram188_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51bab1a5a194b5635163b372917265327132a15051baa0b89286a8b5b1a57285a085a1947283b863b5637563b2635163b0635382b372a17291725062865286326532b1327132613280326032a0512130 box12112_20_gram188_run0_eq (box12112_20_gram188_run32_eq)

def box12112_20_gram188 : Tree 12 := .close 40 0x51bab1a5a194b5635163b372917265327132a15051baa0b89286a8b5b1a57285a085a1947283b863b5637563b2635163b0635382b372a17291725062865286326532b1327132613280326032a0512130
private theorem box12112_20_gram188_checked : box12112_20_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram188_run (by decide +kernel)

private def box12112_20_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram187_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563516353826532b1328132613251322130))).map Grid.toRows)
private def box12112_20_gram189_run0 : Option (Grid 12) := box12112_20_gram189_run0Rows.map Grid.ofRows
private theorem box12112_20_gram189_run0_eq : (box12112_20_gram187_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563516353826532b1328132613251322130)) = box12112_20_gram189_run0 := by decide +kernel

private theorem box12112_20_gram189_run : box12112_20_gram187_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563516353826532b1328132613251322130) = box12112_20_gram189_run0 :=
  box12112_20_gram189_run0_eq

def box12112_20_gram189 : Tree 12 := .close 12 0xb1a5a1949183b563516353826532b1328132613251322130
private theorem box12112_20_gram189_checked : box12112_20_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram189_run (by decide +kernel)

def box12112_20_gram187 : Tree 12 := .split 34 0xa285b263b372a8b5b863b563b263b372b263b372b263b372a194b263b372b263b372917292868673b263b3727632713272857563b263b376b16576835163506265326132 2 3 (30198001026106) box12112_20_gram188 box12112_20_gram189
private theorem box12112_20_gram187_checked : box12112_20_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram187_run box12112_20_gram187_left_eq box12112_20_gram187_right_eq box12112_20_gram188_checked box12112_20_gram189_checked

def box12112_20_gram183 : Tree 12 := .split 5 0x93659586538250828652 3 6 (-12112793863356) box12112_20_gram184 box12112_20_gram187
private theorem box12112_20_gram183_checked : box12112_20_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram183_run box12112_20_gram183_left_eq box12112_20_gram183_right_eq box12112_20_gram184_checked box12112_20_gram187_checked

def box12112_20_gram181 : Tree 12 := .split 5 0x72838632653251322130 2 8 (-172968445652363) box12112_20_gram182 box12112_20_gram183
private theorem box12112_20_gram181_checked : box12112_20_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram181_run box12112_20_gram181_left_eq box12112_20_gram181_right_eq box12112_20_gram182_checked box12112_20_gram183_checked

private def box12112_20_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram180_right.bind (run row12112Orientation.signs 8 0x71967683918393628632813261322130))).map Grid.toRows)
private def box12112_20_gram190_run0 : Option (Grid 12) := box12112_20_gram190_run0Rows.map Grid.ofRows
private theorem box12112_20_gram190_run0_eq : (box12112_20_gram180_right.bind (run row12112Orientation.signs 8 0x71967683918393628632813261322130)) = box12112_20_gram190_run0 := by decide +kernel

private theorem box12112_20_gram190_run : box12112_20_gram180_right.bind (run row12112Orientation.signs 8 0x71967683918393628632813261322130) = box12112_20_gram190_run0 :=
  box12112_20_gram190_run0_eq

def box12112_20_gram190 : Tree 12 := .close 8 0x71967683918393628632813261322130
private theorem box12112_20_gram190_checked : box12112_20_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram180_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram190_run (by decide +kernel)

def box12112_20_gram180 : Tree 12 := .split 1 0x9285 2 3 (35990283187963) box12112_20_gram181 box12112_20_gram190
private theorem box12112_20_gram180_checked : box12112_20_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram168_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram180_run box12112_20_gram180_left_eq box12112_20_gram180_right_eq box12112_20_gram181_checked box12112_20_gram190_checked

def box12112_20_gram168 : Tree 12 := .split 0 0x0 3 6 (-18052787215374) box12112_20_gram169 box12112_20_gram180
private theorem box12112_20_gram168_checked : box12112_20_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram166_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram168_run box12112_20_gram168_left_eq box12112_20_gram168_right_eq box12112_20_gram169_checked box12112_20_gram180_checked

def box12112_20_gram166 : Tree 12 := .split 0 0x0 2 8 (-184085241467683) box12112_20_gram167 box12112_20_gram168
private theorem box12112_20_gram166_checked : box12112_20_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram165_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram166_run box12112_20_gram166_left_eq box12112_20_gram166_right_eq box12112_20_gram167_checked box12112_20_gram168_checked

private def box12112_20_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram165_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram191_run0 : Option (Grid 12) := box12112_20_gram191_run0Rows.map Grid.ofRows
private theorem box12112_20_gram191_run0_eq : (box12112_20_gram165_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram191_run0 := by decide +kernel

private theorem box12112_20_gram191_run : box12112_20_gram165_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram191_run0 :=
  box12112_20_gram191_run0_eq

def box12112_20_gram191 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram191_checked : box12112_20_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram191_run (by decide +kernel)

def box12112_20_gram165 : Tree 12 := .split 0 0x0 2 3 (47574847511677) box12112_20_gram166 box12112_20_gram191
private theorem box12112_20_gram165_checked : box12112_20_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram164_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram165_run box12112_20_gram165_left_eq box12112_20_gram165_right_eq box12112_20_gram166_checked box12112_20_gram191_checked

private theorem box12112_20_gram192_run : box12112_20_gram164_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram164_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram164_right

private def box12112_20_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram164_right 0 0 2 3 (47574847511677) false).map Grid.toRows)
private def box12112_20_gram192_left : Option (Grid 12) := box12112_20_gram192_leftRows.map Grid.ofRows
private theorem box12112_20_gram192_left_eq : splitChild? row12112Orientation.signs box12112_20_gram164_right 0 0 2 3 (47574847511677) false = box12112_20_gram192_left := by decide +kernel

private def box12112_20_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram164_right 0 0 2 3 (47574847511677) true).map Grid.toRows)
private def box12112_20_gram192_right : Option (Grid 12) := box12112_20_gram192_rightRows.map Grid.ofRows
private theorem box12112_20_gram192_right_eq : splitChild? row12112Orientation.signs box12112_20_gram164_right 0 0 2 3 (47574847511677) true = box12112_20_gram192_right := by decide +kernel

private theorem box12112_20_gram193_run : box12112_20_gram192_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram192_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram192_left

private def box12112_20_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram192_left 0 0 2 8 (-184759304999175) false).map Grid.toRows)
private def box12112_20_gram193_left : Option (Grid 12) := box12112_20_gram193_leftRows.map Grid.ofRows
private theorem box12112_20_gram193_left_eq : splitChild? row12112Orientation.signs box12112_20_gram192_left 0 0 2 8 (-184759304999175) false = box12112_20_gram193_left := by decide +kernel

private def box12112_20_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram192_left 0 0 2 8 (-184759304999175) true).map Grid.toRows)
private def box12112_20_gram193_right : Option (Grid 12) := box12112_20_gram193_rightRows.map Grid.ofRows
private theorem box12112_20_gram193_right_eq : splitChild? row12112Orientation.signs box12112_20_gram192_left 0 0 2 8 (-184759304999175) true = box12112_20_gram193_right := by decide +kernel

private def box12112_20_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram193_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram194_run0 : Option (Grid 12) := box12112_20_gram194_run0Rows.map Grid.ofRows
private theorem box12112_20_gram194_run0_eq : (box12112_20_gram193_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram194_run0 := by decide +kernel

private theorem box12112_20_gram194_run : box12112_20_gram193_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram194_run0 :=
  box12112_20_gram194_run0_eq

def box12112_20_gram194 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram194_checked : box12112_20_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram193_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram194_run (by decide +kernel)

private theorem box12112_20_gram195_run : box12112_20_gram193_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram193_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram193_right

private def box12112_20_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram193_right 0 0 3 6 (5707186192698) false).map Grid.toRows)
private def box12112_20_gram195_left : Option (Grid 12) := box12112_20_gram195_leftRows.map Grid.ofRows
private theorem box12112_20_gram195_left_eq : splitChild? row12112Orientation.signs box12112_20_gram193_right 0 0 3 6 (5707186192698) false = box12112_20_gram195_left := by decide +kernel

private def box12112_20_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram193_right 0 0 3 6 (5707186192698) true).map Grid.toRows)
private def box12112_20_gram195_right : Option (Grid 12) := box12112_20_gram195_rightRows.map Grid.ofRows
private theorem box12112_20_gram195_right_eq : splitChild? row12112Orientation.signs box12112_20_gram193_right 0 0 3 6 (5707186192698) true = box12112_20_gram195_right := by decide +kernel

private def box12112_20_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram195_left.bind (run row12112Orientation.signs 4 0x7285756376836532))).map Grid.toRows)
private def box12112_20_gram196_run0 : Option (Grid 12) := box12112_20_gram196_run0Rows.map Grid.ofRows
private theorem box12112_20_gram196_run0_eq : (box12112_20_gram195_left.bind (run row12112Orientation.signs 4 0x7285756376836532)) = box12112_20_gram196_run0 := by decide +kernel

private theorem box12112_20_gram196_run : box12112_20_gram195_left.bind (run row12112Orientation.signs 4 0x7285756376836532) = box12112_20_gram196_run0 :=
  box12112_20_gram196_run0_eq

private def box12112_20_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram196_run0 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram196_left : Option (Grid 12) := box12112_20_gram196_leftRows.map Grid.ofRows
private theorem box12112_20_gram196_left_eq : splitChild? row12112Orientation.signs box12112_20_gram196_run0 0 0 2 3 (35990283187963) false = box12112_20_gram196_left := by decide +kernel

private def box12112_20_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram196_run0 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram196_right : Option (Grid 12) := box12112_20_gram196_rightRows.map Grid.ofRows
private theorem box12112_20_gram196_right_eq : splitChild? row12112Orientation.signs box12112_20_gram196_run0 0 0 2 3 (35990283187963) true = box12112_20_gram196_right := by decide +kernel

private def box12112_20_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram196_left.bind (run row12112Orientation.signs 10 0xb2634210b38776837283b8638632613251322130))).map Grid.toRows)
private def box12112_20_gram197_run0 : Option (Grid 12) := box12112_20_gram197_run0Rows.map Grid.ofRows
private theorem box12112_20_gram197_run0_eq : (box12112_20_gram196_left.bind (run row12112Orientation.signs 10 0xb2634210b38776837283b8638632613251322130)) = box12112_20_gram197_run0 := by decide +kernel

private theorem box12112_20_gram197_run : box12112_20_gram196_left.bind (run row12112Orientation.signs 10 0xb2634210b38776837283b8638632613251322130) = box12112_20_gram197_run0 :=
  box12112_20_gram197_run0_eq

private def box12112_20_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram197_run0 0 0 2 8 (-173305477418109) false).map Grid.toRows)
private def box12112_20_gram197_left : Option (Grid 12) := box12112_20_gram197_leftRows.map Grid.ofRows
private theorem box12112_20_gram197_left_eq : splitChild? row12112Orientation.signs box12112_20_gram197_run0 0 0 2 8 (-173305477418109) false = box12112_20_gram197_left := by decide +kernel

private def box12112_20_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram197_run0 0 0 2 8 (-173305477418109) true).map Grid.toRows)
private def box12112_20_gram197_right : Option (Grid 12) := box12112_20_gram197_rightRows.map Grid.ofRows
private theorem box12112_20_gram197_right_eq : splitChild? row12112Orientation.signs box12112_20_gram197_run0 0 0 2 8 (-173305477418109) true = box12112_20_gram197_right := by decide +kernel

private def box12112_20_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram197_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram198_run0 : Option (Grid 12) := box12112_20_gram198_run0Rows.map Grid.ofRows
private theorem box12112_20_gram198_run0_eq : (box12112_20_gram197_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram198_run0 := by decide +kernel

private theorem box12112_20_gram198_run : box12112_20_gram197_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram198_run0 :=
  box12112_20_gram198_run0_eq

def box12112_20_gram198 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram198_checked : box12112_20_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram197_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram198_run (by decide +kernel)

private def box12112_20_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram197_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3727285b263b163b372b263b372b263b3727532728575635082))).map Grid.toRows)
private def box12112_20_gram199_run0 : Option (Grid 12) := box12112_20_gram199_run0Rows.map Grid.ofRows
private theorem box12112_20_gram199_run0_eq : (box12112_20_gram197_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3727285b263b163b372b263b372b263b3727532728575635082)) = box12112_20_gram199_run0 := by decide +kernel

private theorem box12112_20_gram199_run : box12112_20_gram197_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3727285b263b163b372b263b372b263b3727532728575635082) = box12112_20_gram199_run0 :=
  box12112_20_gram199_run0_eq

private def box12112_20_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram199_run0 0 0 3 6 (-232807159320) false).map Grid.toRows)
private def box12112_20_gram199_left : Option (Grid 12) := box12112_20_gram199_leftRows.map Grid.ofRows
private theorem box12112_20_gram199_left_eq : splitChild? row12112Orientation.signs box12112_20_gram199_run0 0 0 3 6 (-232807159320) false = box12112_20_gram199_left := by decide +kernel

private def box12112_20_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram199_run0 0 0 3 6 (-232807159320) true).map Grid.toRows)
private def box12112_20_gram199_right : Option (Grid 12) := box12112_20_gram199_rightRows.map Grid.ofRows
private theorem box12112_20_gram199_right_eq : splitChild? row12112Orientation.signs box12112_20_gram199_run0 0 0 3 6 (-232807159320) true = box12112_20_gram199_right := by decide +kernel

private def box12112_20_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram199_left.bind (run row12112Orientation.signs 10 0xa8b57285b863b5637563b2637683b37286326532))).map Grid.toRows)
private def box12112_20_gram200_run0 : Option (Grid 12) := box12112_20_gram200_run0Rows.map Grid.ofRows
private theorem box12112_20_gram200_run0_eq : (box12112_20_gram199_left.bind (run row12112Orientation.signs 10 0xa8b57285b863b5637563b2637683b37286326532)) = box12112_20_gram200_run0 := by decide +kernel

private theorem box12112_20_gram200_run : box12112_20_gram199_left.bind (run row12112Orientation.signs 10 0xa8b57285b863b5637563b2637683b37286326532) = box12112_20_gram200_run0 :=
  box12112_20_gram200_run0_eq

private def box12112_20_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram200_run0 0 0 2 3 (30198001026106) false).map Grid.toRows)
private def box12112_20_gram200_left : Option (Grid 12) := box12112_20_gram200_leftRows.map Grid.ofRows
private theorem box12112_20_gram200_left_eq : splitChild? row12112Orientation.signs box12112_20_gram200_run0 0 0 2 3 (30198001026106) false = box12112_20_gram200_left := by decide +kernel

private def box12112_20_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram200_run0 0 0 2 3 (30198001026106) true).map Grid.toRows)
private def box12112_20_gram200_right : Option (Grid 12) := box12112_20_gram200_rightRows.map Grid.ofRows
private theorem box12112_20_gram200_right_eq : splitChild? row12112Orientation.signs box12112_20_gram200_run0 0 0 2 3 (30198001026106) true = box12112_20_gram200_right := by decide +kernel

private def box12112_20_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram200_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b863b563b37291726532b1327132a150a0b89286a8b57285a0857283b863b5637563b26381635163b0635382b37250628652863265326132803260322130))).map Grid.toRows)
private def box12112_20_gram201_run0 : Option (Grid 12) := box12112_20_gram201_run0Rows.map Grid.ofRows
private theorem box12112_20_gram201_run0_eq : (box12112_20_gram200_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b863b563b37291726532b1327132a150a0b89286a8b57285a0857283b863b5637563b26381635163b0635382b37250628652863265326132803260322130)) = box12112_20_gram201_run0 := by decide +kernel

private def box12112_20_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram201_run0.bind (run row12112Orientation.signs 4 0x51baa1b8a8b5b1a5))).map Grid.toRows)
private def box12112_20_gram201_run32 : Option (Grid 12) := box12112_20_gram201_run32Rows.map Grid.ofRows
private theorem box12112_20_gram201_run32_eq : (box12112_20_gram201_run0.bind (run row12112Orientation.signs 4 0x51baa1b8a8b5b1a5)) = box12112_20_gram201_run32 := by decide +kernel

private theorem box12112_20_gram201_run : box12112_20_gram200_left.bind (run row12112Orientation.signs 36 0x51baa1b8a8b5b1a5a194b863b563b37291726532b1327132a150a0b89286a8b57285a0857283b863b5637563b26381635163b0635382b37250628652863265326132803260322130) = box12112_20_gram201_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa1b8a8b5b1a5a194b863b563b37291726532b1327132a150a0b89286a8b57285a0857283b863b5637563b26381635163b0635382b37250628652863265326132803260322130 box12112_20_gram201_run0_eq (box12112_20_gram201_run32_eq)

def box12112_20_gram201 : Tree 12 := .close 36 0x51baa1b8a8b5b1a5a194b863b563b37291726532b1327132a150a0b89286a8b57285a0857283b863b5637563b26381635163b0635382b37250628652863265326132803260322130
private theorem box12112_20_gram201_checked : box12112_20_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram200_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram201_run (by decide +kernel)

private def box12112_20_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram200_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183516353829362b1328132613292712130))).map Grid.toRows)
private def box12112_20_gram202_run0 : Option (Grid 12) := box12112_20_gram202_run0Rows.map Grid.ofRows
private theorem box12112_20_gram202_run0_eq : (box12112_20_gram200_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183516353829362b1328132613292712130)) = box12112_20_gram202_run0 := by decide +kernel

private theorem box12112_20_gram202_run : box12112_20_gram200_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183516353829362b1328132613292712130) = box12112_20_gram202_run0 :=
  box12112_20_gram202_run0_eq

def box12112_20_gram202 : Tree 12 := .close 11 0xb1a5a1949183516353829362b1328132613292712130
private theorem box12112_20_gram202_checked : box12112_20_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram200_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram202_run (by decide +kernel)

def box12112_20_gram200 : Tree 12 := .split 10 0xa8b57285b863b5637563b2637683b37286326532 2 3 (30198001026106) box12112_20_gram201 box12112_20_gram202
private theorem box12112_20_gram200_checked : box12112_20_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram199_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram200_run box12112_20_gram200_left_eq box12112_20_gram200_right_eq box12112_20_gram201_checked box12112_20_gram202_checked

private def box12112_20_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram199_right.bind (run row12112Orientation.signs 32 0x91749164615474835163645374b29172b4327432431054ba849642969286619486737632b4326431423140316450431054ba43b2b372b432927142514051431054bab563b263b3729172b432713242514051431054bab563b263b372405154ba92867285b5637563b2635163b37253867285768386737563b263b37250627632653261326032))).map Grid.toRows)
private def box12112_20_gram203_run0 : Option (Grid 12) := box12112_20_gram203_run0Rows.map Grid.ofRows
private theorem box12112_20_gram203_run0_eq : (box12112_20_gram199_right.bind (run row12112Orientation.signs 32 0x91749164615474835163645374b29172b4327432431054ba849642969286619486737632b4326431423140316450431054ba43b2b372b432927142514051431054bab563b263b3729172b432713242514051431054bab563b263b372405154ba92867285b5637563b2635163b37253867285768386737563b263b37250627632653261326032)) = box12112_20_gram203_run0 := by decide +kernel

private def box12112_20_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram203_run0.bind (run row12112Orientation.signs 32 0x91749164615474835163645374b29172b4327432431054ba849642969286619486737632b4326431423140316450431054ba43b2b372b432927142514051431054bab563b263))).map Grid.toRows)
private def box12112_20_gram203_run32 : Option (Grid 12) := box12112_20_gram203_run32Rows.map Grid.ofRows
private theorem box12112_20_gram203_run32_eq : (box12112_20_gram203_run0.bind (run row12112Orientation.signs 32 0x91749164615474835163645374b29172b4327432431054ba849642969286619486737632b4326431423140316450431054ba43b2b372b432927142514051431054bab563b263)) = box12112_20_gram203_run32 := by decide +kernel

private def box12112_20_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram203_run32.bind (run row12112Orientation.signs 3 0x917491646154))).map Grid.toRows)
private def box12112_20_gram203_run64 : Option (Grid 12) := box12112_20_gram203_run64Rows.map Grid.ofRows
private theorem box12112_20_gram203_run64_eq : (box12112_20_gram203_run32.bind (run row12112Orientation.signs 3 0x917491646154)) = box12112_20_gram203_run64 := by decide +kernel

private theorem box12112_20_gram203_run : box12112_20_gram199_right.bind (run row12112Orientation.signs 67 0x91749164615474835163645374b29172b4327432431054ba849642969286619486737632b4326431423140316450431054ba43b2b372b432927142514051431054bab563b263b3729172b432713242514051431054bab563b263b372405154ba92867285b5637563b2635163b37253867285768386737563b263b37250627632653261326032) = box12112_20_gram203_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x91749164615474835163645374b29172b4327432431054ba849642969286619486737632b4326431423140316450431054ba43b2b372b432927142514051431054bab563b263b3729172b432713242514051431054bab563b263b372405154ba92867285b5637563b2635163b37253867285768386737563b263b37250627632653261326032 box12112_20_gram203_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x91749164615474835163645374b29172b4327432431054ba849642969286619486737632b4326431423140316450431054ba43b2b372b432927142514051431054bab563b263 box12112_20_gram203_run32_eq (box12112_20_gram203_run64_eq))

def box12112_20_gram203 : Tree 12 := .close 67 0x91749164615474835163645374b29172b4327432431054ba849642969286619486737632b4326431423140316450431054ba43b2b372b432927142514051431054bab563b263b3729172b432713242514051431054bab563b263b372405154ba92867285b5637563b2635163b37253867285768386737563b263b37250627632653261326032
private theorem box12112_20_gram203_checked : box12112_20_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram199_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram203_run (by decide +kernel)

def box12112_20_gram199 : Tree 12 := .split 16 0xb263b372b263b3727285b263b163b372b263b372b263b3727532728575635082 3 6 (-232807159320) box12112_20_gram200 box12112_20_gram203
private theorem box12112_20_gram199_checked : box12112_20_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram199_run box12112_20_gram199_left_eq box12112_20_gram199_right_eq box12112_20_gram200_checked box12112_20_gram203_checked

def box12112_20_gram197 : Tree 12 := .split 10 0xb2634210b38776837283b8638632613251322130 2 8 (-173305477418109) box12112_20_gram198 box12112_20_gram199
private theorem box12112_20_gram197_checked : box12112_20_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram197_run box12112_20_gram197_left_eq box12112_20_gram197_right_eq box12112_20_gram198_checked box12112_20_gram199_checked

private def box12112_20_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram196_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130))).map Grid.toRows)
private def box12112_20_gram204_run0 : Option (Grid 12) := box12112_20_gram204_run0Rows.map Grid.ofRows
private theorem box12112_20_gram204_run0_eq : (box12112_20_gram196_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130)) = box12112_20_gram204_run0 := by decide +kernel

private theorem box12112_20_gram204_run : box12112_20_gram196_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130) = box12112_20_gram204_run0 :=
  box12112_20_gram204_run0_eq

def box12112_20_gram204 : Tree 12 := .close 8 0x81969183936286328132613292712130
private theorem box12112_20_gram204_checked : box12112_20_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram204_run (by decide +kernel)

def box12112_20_gram196 : Tree 12 := .split 4 0x7285756376836532 2 3 (35990283187963) box12112_20_gram197 box12112_20_gram204
private theorem box12112_20_gram196_checked : box12112_20_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram195_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram196_run box12112_20_gram196_left_eq box12112_20_gram196_right_eq box12112_20_gram197_checked box12112_20_gram204_checked

private def box12112_20_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram195_right.bind (run row12112Orientation.signs 4 0x7285756376836532))).map Grid.toRows)
private def box12112_20_gram205_run0 : Option (Grid 12) := box12112_20_gram205_run0Rows.map Grid.ofRows
private theorem box12112_20_gram205_run0_eq : (box12112_20_gram195_right.bind (run row12112Orientation.signs 4 0x7285756376836532)) = box12112_20_gram205_run0 := by decide +kernel

private theorem box12112_20_gram205_run : box12112_20_gram195_right.bind (run row12112Orientation.signs 4 0x7285756376836532) = box12112_20_gram205_run0 :=
  box12112_20_gram205_run0_eq

private def box12112_20_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram205_run0 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram205_left : Option (Grid 12) := box12112_20_gram205_leftRows.map Grid.ofRows
private theorem box12112_20_gram205_left_eq : splitChild? row12112Orientation.signs box12112_20_gram205_run0 0 0 2 3 (35990283187963) false = box12112_20_gram205_left := by decide +kernel

private def box12112_20_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram205_run0 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram205_right : Option (Grid 12) := box12112_20_gram205_rightRows.map Grid.ofRows
private theorem box12112_20_gram205_right_eq : splitChild? row12112Orientation.signs box12112_20_gram205_run0 0 0 2 3 (35990283187963) true = box12112_20_gram205_right := by decide +kernel

private def box12112_20_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram205_left.bind (run row12112Orientation.signs 5 0x42107283863251322130))).map Grid.toRows)
private def box12112_20_gram206_run0 : Option (Grid 12) := box12112_20_gram206_run0Rows.map Grid.ofRows
private theorem box12112_20_gram206_run0_eq : (box12112_20_gram205_left.bind (run row12112Orientation.signs 5 0x42107283863251322130)) = box12112_20_gram206_run0 := by decide +kernel

private theorem box12112_20_gram206_run : box12112_20_gram205_left.bind (run row12112Orientation.signs 5 0x42107283863251322130) = box12112_20_gram206_run0 :=
  box12112_20_gram206_run0_eq

private def box12112_20_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram206_run0 0 0 2 8 (-173305477418109) false).map Grid.toRows)
private def box12112_20_gram206_left : Option (Grid 12) := box12112_20_gram206_leftRows.map Grid.ofRows
private theorem box12112_20_gram206_left_eq : splitChild? row12112Orientation.signs box12112_20_gram206_run0 0 0 2 8 (-173305477418109) false = box12112_20_gram206_left := by decide +kernel

private def box12112_20_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram206_run0 0 0 2 8 (-173305477418109) true).map Grid.toRows)
private def box12112_20_gram206_right : Option (Grid 12) := box12112_20_gram206_rightRows.map Grid.ofRows
private theorem box12112_20_gram206_right_eq : splitChild? row12112Orientation.signs box12112_20_gram206_run0 0 0 2 8 (-173305477418109) true = box12112_20_gram206_right := by decide +kernel

private def box12112_20_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram206_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram207_run0 : Option (Grid 12) := box12112_20_gram207_run0Rows.map Grid.ofRows
private theorem box12112_20_gram207_run0_eq : (box12112_20_gram206_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram207_run0 := by decide +kernel

private theorem box12112_20_gram207_run : box12112_20_gram206_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram207_run0 :=
  box12112_20_gram207_run0_eq

def box12112_20_gram207 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram207_checked : box12112_20_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram206_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram207_run (by decide +kernel)

private def box12112_20_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram206_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b3727285b263753272855082))).map Grid.toRows)
private def box12112_20_gram208_run0 : Option (Grid 12) := box12112_20_gram208_run0Rows.map Grid.ofRows
private theorem box12112_20_gram208_run0_eq : (box12112_20_gram206_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b3727285b263753272855082)) = box12112_20_gram208_run0 := by decide +kernel

private theorem box12112_20_gram208_run : box12112_20_gram206_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b3727285b263753272855082) = box12112_20_gram208_run0 :=
  box12112_20_gram208_run0_eq

private def box12112_20_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram208_run0 0 0 3 6 (11647179544716) false).map Grid.toRows)
private def box12112_20_gram208_left : Option (Grid 12) := box12112_20_gram208_leftRows.map Grid.ofRows
private theorem box12112_20_gram208_left_eq : splitChild? row12112Orientation.signs box12112_20_gram208_run0 0 0 3 6 (11647179544716) false = box12112_20_gram208_left := by decide +kernel

private def box12112_20_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram208_run0 0 0 3 6 (11647179544716) true).map Grid.toRows)
private def box12112_20_gram208_right : Option (Grid 12) := box12112_20_gram208_rightRows.map Grid.ofRows
private theorem box12112_20_gram208_right_eq : splitChild? row12112Orientation.signs box12112_20_gram208_run0 0 0 3 6 (11647179544716) true = box12112_20_gram208_right := by decide +kernel

private def box12112_20_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram208_left.bind (run row12112Orientation.signs 32 0x81966194917474b29172b4327432743142314310429643b2b372b4327132645142514051645054ba92867285926586737632b43242514310b5637563b26381635163b372405154ba95865386728576838673b5637563b2635163b372506286327632653261326032))).map Grid.toRows)
private def box12112_20_gram209_run0 : Option (Grid 12) := box12112_20_gram209_run0Rows.map Grid.ofRows
private theorem box12112_20_gram209_run0_eq : (box12112_20_gram208_left.bind (run row12112Orientation.signs 32 0x81966194917474b29172b4327432743142314310429643b2b372b4327132645142514051645054ba92867285926586737632b43242514310b5637563b26381635163b372405154ba95865386728576838673b5637563b2635163b372506286327632653261326032)) = box12112_20_gram209_run0 := by decide +kernel

private def box12112_20_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram209_run0.bind (run row12112Orientation.signs 20 0x81966194917474b29172b4327432743142314310429643b2b372b4327132645142514051645054ba))).map Grid.toRows)
private def box12112_20_gram209_run32 : Option (Grid 12) := box12112_20_gram209_run32Rows.map Grid.ofRows
private theorem box12112_20_gram209_run32_eq : (box12112_20_gram209_run0.bind (run row12112Orientation.signs 20 0x81966194917474b29172b4327432743142314310429643b2b372b4327132645142514051645054ba)) = box12112_20_gram209_run32 := by decide +kernel

private theorem box12112_20_gram209_run : box12112_20_gram208_left.bind (run row12112Orientation.signs 52 0x81966194917474b29172b4327432743142314310429643b2b372b4327132645142514051645054ba92867285926586737632b43242514310b5637563b26381635163b372405154ba95865386728576838673b5637563b2635163b372506286327632653261326032) = box12112_20_gram209_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x81966194917474b29172b4327432743142314310429643b2b372b4327132645142514051645054ba92867285926586737632b43242514310b5637563b26381635163b372405154ba95865386728576838673b5637563b2635163b372506286327632653261326032 box12112_20_gram209_run0_eq (box12112_20_gram209_run32_eq)

def box12112_20_gram209 : Tree 12 := .close 52 0x81966194917474b29172b4327432743142314310429643b2b372b4327132645142514051645054ba92867285926586737632b43242514310b5637563b26381635163b372405154ba95865386728576838673b5637563b2635163b372506286327632653261326032
private theorem box12112_20_gram209_checked : box12112_20_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram209_run (by decide +kernel)

private def box12112_20_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram208_right.bind (run row12112Orientation.signs 32 0x81966194917474b29172b43274327431423143104296928692658673b26343b2b3727632b4327132645142514051645054ba9586b432431072854251405154bab5637563b26381635163b37250628652763265326132))).map Grid.toRows)
private def box12112_20_gram210_run0 : Option (Grid 12) := box12112_20_gram210_run0Rows.map Grid.ofRows
private theorem box12112_20_gram210_run0_eq : (box12112_20_gram208_right.bind (run row12112Orientation.signs 32 0x81966194917474b29172b43274327431423143104296928692658673b26343b2b3727632b4327132645142514051645054ba9586b432431072854251405154bab5637563b26381635163b37250628652763265326132)) = box12112_20_gram210_run0 := by decide +kernel

private def box12112_20_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram210_run0.bind (run row12112Orientation.signs 11 0x81966194917474b29172b43274327431423143104296))).map Grid.toRows)
private def box12112_20_gram210_run32 : Option (Grid 12) := box12112_20_gram210_run32Rows.map Grid.ofRows
private theorem box12112_20_gram210_run32_eq : (box12112_20_gram210_run0.bind (run row12112Orientation.signs 11 0x81966194917474b29172b43274327431423143104296)) = box12112_20_gram210_run32 := by decide +kernel

private theorem box12112_20_gram210_run : box12112_20_gram208_right.bind (run row12112Orientation.signs 43 0x81966194917474b29172b43274327431423143104296928692658673b26343b2b3727632b4327132645142514051645054ba9586b432431072854251405154bab5637563b26381635163b37250628652763265326132) = box12112_20_gram210_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x81966194917474b29172b43274327431423143104296928692658673b26343b2b3727632b4327132645142514051645054ba9586b432431072854251405154bab5637563b26381635163b37250628652763265326132 box12112_20_gram210_run0_eq (box12112_20_gram210_run32_eq)

def box12112_20_gram210 : Tree 12 := .close 43 0x81966194917474b29172b43274327431423143104296928692658673b26343b2b3727632b4327132645142514051645054ba9586b432431072854251405154bab5637563b26381635163b37250628652763265326132
private theorem box12112_20_gram210_checked : box12112_20_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram210_run (by decide +kernel)

def box12112_20_gram208 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b3727285b263753272855082 3 6 (11647179544716) box12112_20_gram209 box12112_20_gram210
private theorem box12112_20_gram208_checked : box12112_20_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram206_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram208_run box12112_20_gram208_left_eq box12112_20_gram208_right_eq box12112_20_gram209_checked box12112_20_gram210_checked

def box12112_20_gram206 : Tree 12 := .split 5 0x42107283863251322130 2 8 (-173305477418109) box12112_20_gram207 box12112_20_gram208
private theorem box12112_20_gram206_checked : box12112_20_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram205_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram206_run box12112_20_gram206_left_eq box12112_20_gram206_right_eq box12112_20_gram207_checked box12112_20_gram208_checked

private def box12112_20_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram205_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130))).map Grid.toRows)
private def box12112_20_gram211_run0 : Option (Grid 12) := box12112_20_gram211_run0Rows.map Grid.ofRows
private theorem box12112_20_gram211_run0_eq : (box12112_20_gram205_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130)) = box12112_20_gram211_run0 := by decide +kernel

private theorem box12112_20_gram211_run : box12112_20_gram205_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130) = box12112_20_gram211_run0 :=
  box12112_20_gram211_run0_eq

def box12112_20_gram211 : Tree 12 := .close 8 0x81969183936286328132613292712130
private theorem box12112_20_gram211_checked : box12112_20_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram205_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram211_run (by decide +kernel)

def box12112_20_gram205 : Tree 12 := .split 4 0x7285756376836532 2 3 (35990283187963) box12112_20_gram206 box12112_20_gram211
private theorem box12112_20_gram205_checked : box12112_20_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram195_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram205_run box12112_20_gram205_left_eq box12112_20_gram205_right_eq box12112_20_gram206_checked box12112_20_gram211_checked

def box12112_20_gram195 : Tree 12 := .split 0 0x0 3 6 (5707186192698) box12112_20_gram196 box12112_20_gram205
private theorem box12112_20_gram195_checked : box12112_20_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram193_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram195_run box12112_20_gram195_left_eq box12112_20_gram195_right_eq box12112_20_gram196_checked box12112_20_gram205_checked

def box12112_20_gram193 : Tree 12 := .split 0 0x0 2 8 (-184759304999175) box12112_20_gram194 box12112_20_gram195
private theorem box12112_20_gram193_checked : box12112_20_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram192_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram193_run box12112_20_gram193_left_eq box12112_20_gram193_right_eq box12112_20_gram194_checked box12112_20_gram195_checked

private def box12112_20_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram192_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram212_run0 : Option (Grid 12) := box12112_20_gram212_run0Rows.map Grid.ofRows
private theorem box12112_20_gram212_run0_eq : (box12112_20_gram192_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram212_run0 := by decide +kernel

private theorem box12112_20_gram212_run : box12112_20_gram192_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram212_run0 :=
  box12112_20_gram212_run0_eq

def box12112_20_gram212 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram212_checked : box12112_20_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram212_run (by decide +kernel)

def box12112_20_gram192 : Tree 12 := .split 0 0x0 2 3 (47574847511677) box12112_20_gram193 box12112_20_gram212
private theorem box12112_20_gram192_checked : box12112_20_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram164_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram192_run box12112_20_gram192_left_eq box12112_20_gram192_right_eq box12112_20_gram193_checked box12112_20_gram212_checked

def box12112_20_gram164 : Tree 12 := .split 0 0x0 3 6 (-6172800511338) box12112_20_gram165 box12112_20_gram192
theorem box12112_20_gram164_checked : box12112_20_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram163_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram164_run box12112_20_gram164_left_eq box12112_20_gram164_right_eq box12112_20_gram165_checked box12112_20_gram192_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
