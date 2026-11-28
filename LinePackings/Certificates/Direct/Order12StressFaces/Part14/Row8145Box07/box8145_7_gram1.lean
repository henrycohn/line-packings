module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box07.Bounds

/-! # Gram checks for row 8145 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_7_gram1_run : box8145_7_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram0_left

private def box8145_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram0_left 0 0 5 6 (110825637912519) false).map Grid.toRows)
private def box8145_7_gram1_left : Option (Grid 12) := box8145_7_gram1_leftRows.map Grid.ofRows
private theorem box8145_7_gram1_left_eq : splitChild? row8145Orientation.signs box8145_7_gram0_left 0 0 5 6 (110825637912519) false = box8145_7_gram1_left := by decide +kernel

private def box8145_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram0_left 0 0 5 6 (110825637912519) true).map Grid.toRows)
private def box8145_7_gram1_right : Option (Grid 12) := box8145_7_gram1_rightRows.map Grid.ofRows
private theorem box8145_7_gram1_right_eq : splitChild? row8145Orientation.signs box8145_7_gram0_left 0 0 5 6 (110825637912519) true = box8145_7_gram1_right := by decide +kernel

private theorem box8145_7_gram2_run : box8145_7_gram1_left.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram1_left :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram1_left

private def box8145_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram1_left 0 0 1 5 (-14508053941138) false).map Grid.toRows)
private def box8145_7_gram2_left : Option (Grid 12) := box8145_7_gram2_leftRows.map Grid.ofRows
private theorem box8145_7_gram2_left_eq : splitChild? row8145Orientation.signs box8145_7_gram1_left 0 0 1 5 (-14508053941138) false = box8145_7_gram2_left := by decide +kernel

private def box8145_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram1_left 0 0 1 5 (-14508053941138) true).map Grid.toRows)
private def box8145_7_gram2_right : Option (Grid 12) := box8145_7_gram2_rightRows.map Grid.ofRows
private theorem box8145_7_gram2_right_eq : splitChild? row8145Orientation.signs box8145_7_gram1_left 0 0 1 5 (-14508053941138) true = box8145_7_gram2_right := by decide +kernel

private def box8145_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram2_left.bind (run row8145Orientation.signs 6 0xa19581949154215454616521))).map Grid.toRows)
private def box8145_7_gram3_run0 : Option (Grid 12) := box8145_7_gram3_run0Rows.map Grid.ofRows
private theorem box8145_7_gram3_run0_eq : (box8145_7_gram2_left.bind (run row8145Orientation.signs 6 0xa19581949154215454616521)) = box8145_7_gram3_run0 := by decide +kernel

private theorem box8145_7_gram3_run : box8145_7_gram2_left.bind (run row8145Orientation.signs 6 0xa19581949154215454616521) = box8145_7_gram3_run0 :=
  box8145_7_gram3_run0_eq

private def box8145_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram3_run0 0 0 5 6 (69956847879049) false).map Grid.toRows)
private def box8145_7_gram3_left : Option (Grid 12) := box8145_7_gram3_leftRows.map Grid.ofRows
private theorem box8145_7_gram3_left_eq : splitChild? row8145Orientation.signs box8145_7_gram3_run0 0 0 5 6 (69956847879049) false = box8145_7_gram3_left := by decide +kernel

private def box8145_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram3_run0 0 0 5 6 (69956847879049) true).map Grid.toRows)
private def box8145_7_gram3_right : Option (Grid 12) := box8145_7_gram3_rightRows.map Grid.ofRows
private theorem box8145_7_gram3_right_eq : splitChild? row8145Orientation.signs box8145_7_gram3_run0 0 0 5 6 (69956847879049) true = box8145_7_gram3_right := by decide +kernel

private def box8145_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram3_left.bind (run row8145Orientation.signs 27 0x85a285418241542182a681a651a621a661a5a1652165a184615465a2a452514286515421a2658165218465a2824182a6a26581658651))).map Grid.toRows)
private def box8145_7_gram4_run0 : Option (Grid 12) := box8145_7_gram4_run0Rows.map Grid.ofRows
private theorem box8145_7_gram4_run0_eq : (box8145_7_gram3_left.bind (run row8145Orientation.signs 27 0x85a285418241542182a681a651a621a661a5a1652165a184615465a2a452514286515421a2658165218465a2824182a6a26581658651)) = box8145_7_gram4_run0 := by decide +kernel

private theorem box8145_7_gram4_run : box8145_7_gram3_left.bind (run row8145Orientation.signs 27 0x85a285418241542182a681a651a621a661a5a1652165a184615465a2a452514286515421a2658165218465a2824182a6a26581658651) = box8145_7_gram4_run0 :=
  box8145_7_gram4_run0_eq

def box8145_7_gram4 : Tree 12 := .close 27 0x85a285418241542182a681a651a621a661a5a1652165a184615465a2a452514286515421a2658165218465a2824182a6a26581658651
private theorem box8145_7_gram4_checked : box8145_7_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram4_run (by decide +kernel)

private def box8145_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram3_right.bind (run row8145Orientation.signs 9 0x61a5a184a461a16581655164865461545461))).map Grid.toRows)
private def box8145_7_gram5_run0 : Option (Grid 12) := box8145_7_gram5_run0Rows.map Grid.ofRows
private theorem box8145_7_gram5_run0_eq : (box8145_7_gram3_right.bind (run row8145Orientation.signs 9 0x61a5a184a461a16581655164865461545461)) = box8145_7_gram5_run0 := by decide +kernel

private theorem box8145_7_gram5_run : box8145_7_gram3_right.bind (run row8145Orientation.signs 9 0x61a5a184a461a16581655164865461545461) = box8145_7_gram5_run0 :=
  box8145_7_gram5_run0_eq

def box8145_7_gram5 : Tree 12 := .close 9 0x61a5a184a461a16581655164865461545461
private theorem box8145_7_gram5_checked : box8145_7_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram5_run (by decide +kernel)

def box8145_7_gram3 : Tree 12 := .split 6 0xa19581949154215454616521 5 6 (69956847879049) box8145_7_gram4 box8145_7_gram5
private theorem box8145_7_gram3_checked : box8145_7_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram3_run box8145_7_gram3_left_eq box8145_7_gram3_right_eq box8145_7_gram4_checked box8145_7_gram5_checked

private theorem box8145_7_gram6_run : box8145_7_gram2_right.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram2_right :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram2_right

private def box8145_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram2_right 0 0 4 5 (85365309649998) false).map Grid.toRows)
private def box8145_7_gram6_left : Option (Grid 12) := box8145_7_gram6_leftRows.map Grid.ofRows
private theorem box8145_7_gram6_left_eq : splitChild? row8145Orientation.signs box8145_7_gram2_right 0 0 4 5 (85365309649998) false = box8145_7_gram6_left := by decide +kernel

private def box8145_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram2_right 0 0 4 5 (85365309649998) true).map Grid.toRows)
private def box8145_7_gram6_right : Option (Grid 12) := box8145_7_gram6_rightRows.map Grid.ofRows
private theorem box8145_7_gram6_right_eq : splitChild? row8145Orientation.signs box8145_7_gram2_right 0 0 4 5 (85365309649998) true = box8145_7_gram6_right := by decide +kernel

private theorem box8145_7_gram7_run : box8145_7_gram6_left.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram6_left :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram6_left

private def box8145_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram6_left 0 0 5 6 (65986119692649) false).map Grid.toRows)
private def box8145_7_gram7_left : Option (Grid 12) := box8145_7_gram7_leftRows.map Grid.ofRows
private theorem box8145_7_gram7_left_eq : splitChild? row8145Orientation.signs box8145_7_gram6_left 0 0 5 6 (65986119692649) false = box8145_7_gram7_left := by decide +kernel

private def box8145_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram6_left 0 0 5 6 (65986119692649) true).map Grid.toRows)
private def box8145_7_gram7_right : Option (Grid 12) := box8145_7_gram7_rightRows.map Grid.ofRows
private theorem box8145_7_gram7_right_eq : splitChild? row8145Orientation.signs box8145_7_gram6_left 0 0 5 6 (65986119692649) true = box8145_7_gram7_right := by decide +kernel

private def box8145_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram7_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box8145_7_gram8_run0 : Option (Grid 12) := box8145_7_gram8_run0Rows.map Grid.ofRows
private theorem box8145_7_gram8_run0_eq : (box8145_7_gram7_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265)) = box8145_7_gram8_run0 := by decide +kernel

private theorem box8145_7_gram8_run : box8145_7_gram7_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265) = box8145_7_gram8_run0 :=
  box8145_7_gram8_run0_eq

def box8145_7_gram8 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box8145_7_gram8_checked : box8145_7_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram8_run (by decide +kernel)

private def box8145_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram7_right.bind (run row8145Orientation.signs 2 0xa2658654))).map Grid.toRows)
private def box8145_7_gram9_run0 : Option (Grid 12) := box8145_7_gram9_run0Rows.map Grid.ofRows
private theorem box8145_7_gram9_run0_eq : (box8145_7_gram7_right.bind (run row8145Orientation.signs 2 0xa2658654)) = box8145_7_gram9_run0 := by decide +kernel

private theorem box8145_7_gram9_run : box8145_7_gram7_right.bind (run row8145Orientation.signs 2 0xa2658654) = box8145_7_gram9_run0 :=
  box8145_7_gram9_run0_eq

private def box8145_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram9_run0 0 0 1 5 (22367183448047) false).map Grid.toRows)
private def box8145_7_gram9_left : Option (Grid 12) := box8145_7_gram9_leftRows.map Grid.ofRows
private theorem box8145_7_gram9_left_eq : splitChild? row8145Orientation.signs box8145_7_gram9_run0 0 0 1 5 (22367183448047) false = box8145_7_gram9_left := by decide +kernel

private def box8145_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram9_run0 0 0 1 5 (22367183448047) true).map Grid.toRows)
private def box8145_7_gram9_right : Option (Grid 12) := box8145_7_gram9_rightRows.map Grid.ofRows
private theorem box8145_7_gram9_right_eq : splitChild? row8145Orientation.signs box8145_7_gram9_run0 0 0 1 5 (22367183448047) true = box8145_7_gram9_right := by decide +kernel

private def box8145_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram9_left.bind (run row8145Orientation.signs 2 0x8165a152))).map Grid.toRows)
private def box8145_7_gram10_run0 : Option (Grid 12) := box8145_7_gram10_run0Rows.map Grid.ofRows
private theorem box8145_7_gram10_run0_eq : (box8145_7_gram9_left.bind (run row8145Orientation.signs 2 0x8165a152)) = box8145_7_gram10_run0 := by decide +kernel

private theorem box8145_7_gram10_run : box8145_7_gram9_left.bind (run row8145Orientation.signs 2 0x8165a152) = box8145_7_gram10_run0 :=
  box8145_7_gram10_run0_eq

private def box8145_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram10_run0 0 0 4 5 (53255955561389) false).map Grid.toRows)
private def box8145_7_gram10_left : Option (Grid 12) := box8145_7_gram10_leftRows.map Grid.ofRows
private theorem box8145_7_gram10_left_eq : splitChild? row8145Orientation.signs box8145_7_gram10_run0 0 0 4 5 (53255955561389) false = box8145_7_gram10_left := by decide +kernel

private def box8145_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram10_run0 0 0 4 5 (53255955561389) true).map Grid.toRows)
private def box8145_7_gram10_right : Option (Grid 12) := box8145_7_gram10_rightRows.map Grid.ofRows
private theorem box8145_7_gram10_right_eq : splitChild? row8145Orientation.signs box8145_7_gram10_run0 0 0 4 5 (53255955561389) true = box8145_7_gram10_right := by decide +kernel

private def box8145_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram10_left.bind (run row8145Orientation.signs 27 0x65818561865185a681a686a5a1848651854181a6a18486518654a46185418165a1848654a461854186b9a16581659654865461548541))).map Grid.toRows)
private def box8145_7_gram11_run0 : Option (Grid 12) := box8145_7_gram11_run0Rows.map Grid.ofRows
private theorem box8145_7_gram11_run0_eq : (box8145_7_gram10_left.bind (run row8145Orientation.signs 27 0x65818561865185a681a686a5a1848651854181a6a18486518654a46185418165a1848654a461854186b9a16581659654865461548541)) = box8145_7_gram11_run0 := by decide +kernel

private theorem box8145_7_gram11_run : box8145_7_gram10_left.bind (run row8145Orientation.signs 27 0x65818561865185a681a686a5a1848651854181a6a18486518654a46185418165a1848654a461854186b9a16581659654865461548541) = box8145_7_gram11_run0 :=
  box8145_7_gram11_run0_eq

def box8145_7_gram11 : Tree 12 := .close 27 0x65818561865185a681a686a5a1848651854181a6a18486518654a46185418165a1848654a461854186b9a16581659654865461548541
private theorem box8145_7_gram11_checked : box8145_7_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram11_run (by decide +kernel)

private def box8145_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram10_right.bind (run row8145Orientation.signs 13 0x61a8a19881a6a1848691a46186b9a16581949164965491546154))).map Grid.toRows)
private def box8145_7_gram12_run0 : Option (Grid 12) := box8145_7_gram12_run0Rows.map Grid.ofRows
private theorem box8145_7_gram12_run0_eq : (box8145_7_gram10_right.bind (run row8145Orientation.signs 13 0x61a8a19881a6a1848691a46186b9a16581949164965491546154)) = box8145_7_gram12_run0 := by decide +kernel

private theorem box8145_7_gram12_run : box8145_7_gram10_right.bind (run row8145Orientation.signs 13 0x61a8a19881a6a1848691a46186b9a16581949164965491546154) = box8145_7_gram12_run0 :=
  box8145_7_gram12_run0_eq

def box8145_7_gram12 : Tree 12 := .close 13 0x61a8a19881a6a1848691a46186b9a16581949164965491546154
private theorem box8145_7_gram12_checked : box8145_7_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram12_run (by decide +kernel)

def box8145_7_gram10 : Tree 12 := .split 2 0x8165a152 4 5 (53255955561389) box8145_7_gram11 box8145_7_gram12
private theorem box8145_7_gram10_checked : box8145_7_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram10_run box8145_7_gram10_left_eq box8145_7_gram10_right_eq box8145_7_gram11_checked box8145_7_gram12_checked

private def box8145_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram9_right.bind (run row8145Orientation.signs 1 0xa152))).map Grid.toRows)
private def box8145_7_gram13_run0 : Option (Grid 12) := box8145_7_gram13_run0Rows.map Grid.ofRows
private theorem box8145_7_gram13_run0_eq : (box8145_7_gram9_right.bind (run row8145Orientation.signs 1 0xa152)) = box8145_7_gram13_run0 := by decide +kernel

private theorem box8145_7_gram13_run : box8145_7_gram9_right.bind (run row8145Orientation.signs 1 0xa152) = box8145_7_gram13_run0 :=
  box8145_7_gram13_run0_eq

private def box8145_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram13_run0 0 0 4 5 (53255955561389) false).map Grid.toRows)
private def box8145_7_gram13_left : Option (Grid 12) := box8145_7_gram13_leftRows.map Grid.ofRows
private theorem box8145_7_gram13_left_eq : splitChild? row8145Orientation.signs box8145_7_gram13_run0 0 0 4 5 (53255955561389) false = box8145_7_gram13_left := by decide +kernel

private def box8145_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram13_run0 0 0 4 5 (53255955561389) true).map Grid.toRows)
private def box8145_7_gram13_right : Option (Grid 12) := box8145_7_gram13_rightRows.map Grid.ofRows
private theorem box8145_7_gram13_right_eq : splitChild? row8145Orientation.signs box8145_7_gram13_run0 0 0 4 5 (53255955561389) true = box8145_7_gram13_right := by decide +kernel

private def box8145_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram13_left.bind (run row8145Orientation.signs 7 0x213032102130321086b996542154))).map Grid.toRows)
private def box8145_7_gram14_run0 : Option (Grid 12) := box8145_7_gram14_run0Rows.map Grid.ofRows
private theorem box8145_7_gram14_run0_eq : (box8145_7_gram13_left.bind (run row8145Orientation.signs 7 0x213032102130321086b996542154)) = box8145_7_gram14_run0 := by decide +kernel

private theorem box8145_7_gram14_run : box8145_7_gram13_left.bind (run row8145Orientation.signs 7 0x213032102130321086b996542154) = box8145_7_gram14_run0 :=
  box8145_7_gram14_run0_eq

private def box8145_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram14_run0 0 0 5 6 (88405878802584) false).map Grid.toRows)
private def box8145_7_gram14_left : Option (Grid 12) := box8145_7_gram14_leftRows.map Grid.ofRows
private theorem box8145_7_gram14_left_eq : splitChild? row8145Orientation.signs box8145_7_gram14_run0 0 0 5 6 (88405878802584) false = box8145_7_gram14_left := by decide +kernel

private def box8145_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram14_run0 0 0 5 6 (88405878802584) true).map Grid.toRows)
private def box8145_7_gram14_right : Option (Grid 12) := box8145_7_gram14_rightRows.map Grid.ofRows
private theorem box8145_7_gram14_right_eq : splitChild? row8145Orientation.signs box8145_7_gram14_run0 0 0 5 6 (88405878802584) true = box8145_7_gram14_right := by decide +kernel

private def box8145_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram14_left.bind (run row8145Orientation.signs 32 0x218421737143438283428241432121303210729882a621a686a5a1848654854182412130321081a621a6a18472648654854174a8a46581658654a4528541a265a1658165))).map Grid.toRows)
private def box8145_7_gram15_run0 : Option (Grid 12) := box8145_7_gram15_run0Rows.map Grid.ofRows
private theorem box8145_7_gram15_run0_eq : (box8145_7_gram14_left.bind (run row8145Orientation.signs 32 0x218421737143438283428241432121303210729882a621a686a5a1848654854182412130321081a621a6a18472648654854174a8a46581658654a4528541a265a1658165)) = box8145_7_gram15_run0 := by decide +kernel

private def box8145_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram15_run0.bind (run row8145Orientation.signs 2 0x21842173))).map Grid.toRows)
private def box8145_7_gram15_run32 : Option (Grid 12) := box8145_7_gram15_run32Rows.map Grid.ofRows
private theorem box8145_7_gram15_run32_eq : (box8145_7_gram15_run0.bind (run row8145Orientation.signs 2 0x21842173)) = box8145_7_gram15_run32 := by decide +kernel

private theorem box8145_7_gram15_run : box8145_7_gram14_left.bind (run row8145Orientation.signs 34 0x218421737143438283428241432121303210729882a621a686a5a1848654854182412130321081a621a6a18472648654854174a8a46581658654a4528541a265a1658165) = box8145_7_gram15_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0x218421737143438283428241432121303210729882a621a686a5a1848654854182412130321081a621a6a18472648654854174a8a46581658654a4528541a265a1658165 box8145_7_gram15_run0_eq (box8145_7_gram15_run32_eq)

def box8145_7_gram15 : Tree 12 := .close 34 0x218421737143438283428241432121303210729882a621a686a5a1848654854182412130321081a621a6a18472648654854174a8a46581658654a4528541a265a1658165
private theorem box8145_7_gram15_checked : box8145_7_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram15_run (by decide +kernel)

private def box8145_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram14_right.bind (run row8145Orientation.signs 26 0x82a5854182412130321085a642a681a621a686a5a465a165a1848654a45281526152854182412130321082a6a265816521658654))).map Grid.toRows)
private def box8145_7_gram16_run0 : Option (Grid 12) := box8145_7_gram16_run0Rows.map Grid.ofRows
private theorem box8145_7_gram16_run0_eq : (box8145_7_gram14_right.bind (run row8145Orientation.signs 26 0x82a5854182412130321085a642a681a621a686a5a465a165a1848654a45281526152854182412130321082a6a265816521658654)) = box8145_7_gram16_run0 := by decide +kernel

private theorem box8145_7_gram16_run : box8145_7_gram14_right.bind (run row8145Orientation.signs 26 0x82a5854182412130321085a642a681a621a686a5a465a165a1848654a45281526152854182412130321082a6a265816521658654) = box8145_7_gram16_run0 :=
  box8145_7_gram16_run0_eq

def box8145_7_gram16 : Tree 12 := .close 26 0x82a5854182412130321085a642a681a621a686a5a465a165a1848654a45281526152854182412130321082a6a265816521658654
private theorem box8145_7_gram16_checked : box8145_7_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram16_run (by decide +kernel)

def box8145_7_gram14 : Tree 12 := .split 7 0x213032102130321086b996542154 5 6 (88405878802584) box8145_7_gram15 box8145_7_gram16
private theorem box8145_7_gram14_checked : box8145_7_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram14_run box8145_7_gram14_left_eq box8145_7_gram14_right_eq box8145_7_gram15_checked box8145_7_gram16_checked

private def box8145_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram13_right.bind (run row8145Orientation.signs 32 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a5218486548142829185412130321082a681a6a18421848654a152a4618541432121303210a38782a6a184218486548192a152834291428291a4618541432121304310321081a6a1842184819286918291a46193415341402121304310321082a982a6a184218481928691829186b9a4b882a6b465a16581947564965486549254915461542154a452))).map Grid.toRows)
private def box8145_7_gram17_run0 : Option (Grid 12) := box8145_7_gram17_run0Rows.map Grid.ofRows
private theorem box8145_7_gram17_run0_eq : (box8145_7_gram13_right.bind (run row8145Orientation.signs 32 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a5218486548142829185412130321082a681a6a18421848654a152a4618541432121303210a38782a6a184218486548192a152834291428291a4618541432121304310321081a6a1842184819286918291a46193415341402121304310321082a982a6a184218481928691829186b9a4b882a6b465a16581947564965486549254915461542154a452)) = box8145_7_gram17_run0 := by decide +kernel

private def box8145_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram17_run0.bind (run row8145Orientation.signs 32 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a5218486548142829185412130321082a681a6a18421848654a152a4618541432121303210a38782a6a184218486548192a152834291428291a4618541432121304310321081a6a184))).map Grid.toRows)
private def box8145_7_gram17_run32 : Option (Grid 12) := box8145_7_gram17_run32Rows.map Grid.ofRows
private theorem box8145_7_gram17_run32_eq : (box8145_7_gram17_run0.bind (run row8145Orientation.signs 32 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a5218486548142829185412130321082a681a6a18421848654a152a4618541432121303210a38782a6a184218486548192a152834291428291a4618541432121304310321081a6a184)) = box8145_7_gram17_run32 := by decide +kernel

private def box8145_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram17_run32.bind (run row8145Orientation.signs 32 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a52184865481428291))).map Grid.toRows)
private def box8145_7_gram17_run64 : Option (Grid 12) := box8145_7_gram17_run64Rows.map Grid.ofRows
private theorem box8145_7_gram17_run64_eq : (box8145_7_gram17_run32.bind (run row8145Orientation.signs 32 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a52184865481428291)) = box8145_7_gram17_run64 := by decide +kernel

private def box8145_7_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram17_run64.bind (run row8145Orientation.signs 22 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b46521848654))).map Grid.toRows)
private def box8145_7_gram17_run96 : Option (Grid 12) := box8145_7_gram17_run96Rows.map Grid.ofRows
private theorem box8145_7_gram17_run96_eq : (box8145_7_gram17_run64.bind (run row8145Orientation.signs 22 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b46521848654)) = box8145_7_gram17_run96 := by decide +kernel

private theorem box8145_7_gram17_run : box8145_7_gram13_right.bind (run row8145Orientation.signs 118 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a5218486548142829185412130321082a681a6a18421848654a152a4618541432121303210a38782a6a184218486548192a152834291428291a4618541432121304310321081a6a1842184819286918291a46193415341402121304310321082a982a6a184218481928691829186b9a4b882a6b465a16581947564965486549254915461542154a452) = box8145_7_gram17_run96 :=
  run_from_eq row8145Orientation.signs 32 86 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a5218486548142829185412130321082a681a6a18421848654a152a4618541432121303210a38782a6a184218486548192a152834291428291a4618541432121304310321081a6a1842184819286918291a46193415341402121304310321082a982a6a184218481928691829186b9a4b882a6b465a16581947564965486549254915461542154a452 box8145_7_gram17_run0_eq (run_from_eq row8145Orientation.signs 32 54 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a5218486548142829185412130321082a681a6a18421848654a152a4618541432121303210a38782a6a184218486548192a152834291428291a4618541432121304310321081a6a184 box8145_7_gram17_run32_eq (run_from_eq row8145Orientation.signs 32 22 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a52184865481428291 box8145_7_gram17_run64_eq (box8145_7_gram17_run96_eq)))

def box8145_7_gram17 : Tree 12 := .close 118 0x93b7b397b3879387b35497a3a3924382a36283428241932121303210b5989387538782a686a5b4652184865443828542834291428291854163215321213063203210b598759882a686a52184865443828542834281426051854150212130321082a686a5218486548142829185412130321082a681a6a18421848654a152a4618541432121303210a38782a6a184218486548192a152834291428291a4618541432121304310321081a6a1842184819286918291a46193415341402121304310321082a982a6a184218481928691829186b9a4b882a6b465a16581947564965486549254915461542154a452
private theorem box8145_7_gram17_checked : box8145_7_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram17_run (by decide +kernel)

def box8145_7_gram13 : Tree 12 := .split 1 0xa152 4 5 (53255955561389) box8145_7_gram14 box8145_7_gram17
private theorem box8145_7_gram13_checked : box8145_7_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram13_run box8145_7_gram13_left_eq box8145_7_gram13_right_eq box8145_7_gram14_checked box8145_7_gram17_checked

def box8145_7_gram9 : Tree 12 := .split 2 0xa2658654 1 5 (22367183448047) box8145_7_gram10 box8145_7_gram13
private theorem box8145_7_gram9_checked : box8145_7_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram9_run box8145_7_gram9_left_eq box8145_7_gram9_right_eq box8145_7_gram10_checked box8145_7_gram13_checked

def box8145_7_gram7 : Tree 12 := .split 0 0x0 5 6 (65986119692649) box8145_7_gram8 box8145_7_gram9
private theorem box8145_7_gram7_checked : box8145_7_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram7_run box8145_7_gram7_left_eq box8145_7_gram7_right_eq box8145_7_gram8_checked box8145_7_gram9_checked

private def box8145_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram6_right.bind (run row8145Orientation.signs 3 0xa152a2656541))).map Grid.toRows)
private def box8145_7_gram18_run0 : Option (Grid 12) := box8145_7_gram18_run0Rows.map Grid.ofRows
private theorem box8145_7_gram18_run0_eq : (box8145_7_gram6_right.bind (run row8145Orientation.signs 3 0xa152a2656541)) = box8145_7_gram18_run0 := by decide +kernel

private theorem box8145_7_gram18_run : box8145_7_gram6_right.bind (run row8145Orientation.signs 3 0xa152a2656541) = box8145_7_gram18_run0 :=
  box8145_7_gram18_run0_eq

private def box8145_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram18_run0 0 0 5 6 (57374634786564) false).map Grid.toRows)
private def box8145_7_gram18_left : Option (Grid 12) := box8145_7_gram18_leftRows.map Grid.ofRows
private theorem box8145_7_gram18_left_eq : splitChild? row8145Orientation.signs box8145_7_gram18_run0 0 0 5 6 (57374634786564) false = box8145_7_gram18_left := by decide +kernel

private def box8145_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram18_run0 0 0 5 6 (57374634786564) true).map Grid.toRows)
private def box8145_7_gram18_right : Option (Grid 12) := box8145_7_gram18_rightRows.map Grid.ofRows
private theorem box8145_7_gram18_right_eq : splitChild? row8145Orientation.signs box8145_7_gram18_run0 0 0 5 6 (57374634786564) true = box8145_7_gram18_right := by decide +kernel

private def box8145_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram18_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_7_gram19_run0 : Option (Grid 12) := box8145_7_gram19_run0Rows.map Grid.ofRows
private theorem box8145_7_gram19_run0_eq : (box8145_7_gram18_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_7_gram19_run0 := by decide +kernel

private theorem box8145_7_gram19_run : box8145_7_gram18_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_7_gram19_run0 :=
  box8145_7_gram19_run0_eq

def box8145_7_gram19 : Tree 12 := .close 1 0xa652
private theorem box8145_7_gram19_checked : box8145_7_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram19_run (by decide +kernel)

private def box8145_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram18_right.bind (run row8145Orientation.signs 26 0x21737261321071a97298a198a184218481649154914281428291a461925182a681a6a16521658194516486549154615421545461))).map Grid.toRows)
private def box8145_7_gram20_run0 : Option (Grid 12) := box8145_7_gram20_run0Rows.map Grid.ofRows
private theorem box8145_7_gram20_run0_eq : (box8145_7_gram18_right.bind (run row8145Orientation.signs 26 0x21737261321071a97298a198a184218481649154914281428291a461925182a681a6a16521658194516486549154615421545461)) = box8145_7_gram20_run0 := by decide +kernel

private theorem box8145_7_gram20_run : box8145_7_gram18_right.bind (run row8145Orientation.signs 26 0x21737261321071a97298a198a184218481649154914281428291a461925182a681a6a16521658194516486549154615421545461) = box8145_7_gram20_run0 :=
  box8145_7_gram20_run0_eq

def box8145_7_gram20 : Tree 12 := .close 26 0x21737261321071a97298a198a184218481649154914281428291a461925182a681a6a16521658194516486549154615421545461
private theorem box8145_7_gram20_checked : box8145_7_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram20_run (by decide +kernel)

def box8145_7_gram18 : Tree 12 := .split 3 0xa152a2656541 5 6 (57374634786564) box8145_7_gram19 box8145_7_gram20
private theorem box8145_7_gram18_checked : box8145_7_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram18_run box8145_7_gram18_left_eq box8145_7_gram18_right_eq box8145_7_gram19_checked box8145_7_gram20_checked

def box8145_7_gram6 : Tree 12 := .split 0 0x0 4 5 (85365309649998) box8145_7_gram7 box8145_7_gram18
private theorem box8145_7_gram6_checked : box8145_7_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram6_run box8145_7_gram6_left_eq box8145_7_gram6_right_eq box8145_7_gram7_checked box8145_7_gram18_checked

def box8145_7_gram2 : Tree 12 := .split 0 0x0 1 5 (-14508053941138) box8145_7_gram3 box8145_7_gram6
private theorem box8145_7_gram2_checked : box8145_7_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram2_run box8145_7_gram2_left_eq box8145_7_gram2_right_eq box8145_7_gram3_checked box8145_7_gram6_checked

private def box8145_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram1_right.bind (run row8145Orientation.signs 8 0xb194a4b8a195b4659164516496545461))).map Grid.toRows)
private def box8145_7_gram21_run0 : Option (Grid 12) := box8145_7_gram21_run0Rows.map Grid.ofRows
private theorem box8145_7_gram21_run0_eq : (box8145_7_gram1_right.bind (run row8145Orientation.signs 8 0xb194a4b8a195b4659164516496545461)) = box8145_7_gram21_run0 := by decide +kernel

private theorem box8145_7_gram21_run : box8145_7_gram1_right.bind (run row8145Orientation.signs 8 0xb194a4b8a195b4659164516496545461) = box8145_7_gram21_run0 :=
  box8145_7_gram21_run0_eq

private def box8145_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram21_run0 0 0 1 5 (22095229230087) false).map Grid.toRows)
private def box8145_7_gram21_left : Option (Grid 12) := box8145_7_gram21_leftRows.map Grid.ofRows
private theorem box8145_7_gram21_left_eq : splitChild? row8145Orientation.signs box8145_7_gram21_run0 0 0 1 5 (22095229230087) false = box8145_7_gram21_left := by decide +kernel

private def box8145_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram21_run0 0 0 1 5 (22095229230087) true).map Grid.toRows)
private def box8145_7_gram21_right : Option (Grid 12) := box8145_7_gram21_rightRows.map Grid.ofRows
private theorem box8145_7_gram21_right_eq : splitChild? row8145Orientation.signs box8145_7_gram21_run0 0 0 1 5 (22095229230087) true = box8145_7_gram21_right := by decide +kernel

private def box8145_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram21_left.bind (run row8145Orientation.signs 13 0x61a5a165a1846184865461548541654186b981b5b154b5615461))).map Grid.toRows)
private def box8145_7_gram22_run0 : Option (Grid 12) := box8145_7_gram22_run0Rows.map Grid.ofRows
private theorem box8145_7_gram22_run0_eq : (box8145_7_gram21_left.bind (run row8145Orientation.signs 13 0x61a5a165a1846184865461548541654186b981b5b154b5615461)) = box8145_7_gram22_run0 := by decide +kernel

private theorem box8145_7_gram22_run : box8145_7_gram21_left.bind (run row8145Orientation.signs 13 0x61a5a165a1846184865461548541654186b981b5b154b5615461) = box8145_7_gram22_run0 :=
  box8145_7_gram22_run0_eq

def box8145_7_gram22 : Tree 12 := .close 13 0x61a5a165a1846184865461548541654186b981b5b154b5615461
private theorem box8145_7_gram22_checked : box8145_7_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram22_run (by decide +kernel)

private def box8145_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram21_right.bind (run row8145Orientation.signs 12 0xa18481b585b9b154b561b154b56186b996548654b1545461))).map Grid.toRows)
private def box8145_7_gram23_run0 : Option (Grid 12) := box8145_7_gram23_run0Rows.map Grid.ofRows
private theorem box8145_7_gram23_run0_eq : (box8145_7_gram21_right.bind (run row8145Orientation.signs 12 0xa18481b585b9b154b561b154b56186b996548654b1545461)) = box8145_7_gram23_run0 := by decide +kernel

private theorem box8145_7_gram23_run : box8145_7_gram21_right.bind (run row8145Orientation.signs 12 0xa18481b585b9b154b561b154b56186b996548654b1545461) = box8145_7_gram23_run0 :=
  box8145_7_gram23_run0_eq

private def box8145_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram23_run0 0 0 5 6 (145134076982338) false).map Grid.toRows)
private def box8145_7_gram23_left : Option (Grid 12) := box8145_7_gram23_leftRows.map Grid.ofRows
private theorem box8145_7_gram23_left_eq : splitChild? row8145Orientation.signs box8145_7_gram23_run0 0 0 5 6 (145134076982338) false = box8145_7_gram23_left := by decide +kernel

private def box8145_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram23_run0 0 0 5 6 (145134076982338) true).map Grid.toRows)
private def box8145_7_gram23_right : Option (Grid 12) := box8145_7_gram23_rightRows.map Grid.ofRows
private theorem box8145_7_gram23_right_eq : splitChild? row8145Orientation.signs box8145_7_gram23_run0 0 0 5 6 (145134076982338) true = box8145_7_gram23_right := by decide +kernel

private def box8145_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram23_left.bind (run row8145Orientation.signs 18 0x65212130321051a621a6a265a18481526152824165212130321085a682a621a6a265a165))).map Grid.toRows)
private def box8145_7_gram24_run0 : Option (Grid 12) := box8145_7_gram24_run0Rows.map Grid.ofRows
private theorem box8145_7_gram24_run0_eq : (box8145_7_gram23_left.bind (run row8145Orientation.signs 18 0x65212130321051a621a6a265a18481526152824165212130321085a682a621a6a265a165)) = box8145_7_gram24_run0 := by decide +kernel

private theorem box8145_7_gram24_run : box8145_7_gram23_left.bind (run row8145Orientation.signs 18 0x65212130321051a621a6a265a18481526152824165212130321085a682a621a6a265a165) = box8145_7_gram24_run0 :=
  box8145_7_gram24_run0_eq

def box8145_7_gram24 : Tree 12 := .close 18 0x65212130321051a621a6a265a18481526152824165212130321085a682a621a6a265a165
private theorem box8145_7_gram24_checked : box8145_7_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram24_run (by decide +kernel)

private def box8145_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram23_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_7_gram25_run0 : Option (Grid 12) := box8145_7_gram25_run0Rows.map Grid.ofRows
private theorem box8145_7_gram25_run0_eq : (box8145_7_gram23_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_7_gram25_run0 := by decide +kernel

private theorem box8145_7_gram25_run : box8145_7_gram23_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_7_gram25_run0 :=
  box8145_7_gram25_run0_eq

def box8145_7_gram25 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_7_gram25_checked : box8145_7_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram25_run (by decide +kernel)

def box8145_7_gram23 : Tree 12 := .split 12 0xa18481b585b9b154b561b154b56186b996548654b1545461 5 6 (145134076982338) box8145_7_gram24 box8145_7_gram25
private theorem box8145_7_gram23_checked : box8145_7_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram23_run box8145_7_gram23_left_eq box8145_7_gram23_right_eq box8145_7_gram24_checked box8145_7_gram25_checked

def box8145_7_gram21 : Tree 12 := .split 8 0xb194a4b8a195b4659164516496545461 1 5 (22095229230087) box8145_7_gram22 box8145_7_gram23
private theorem box8145_7_gram21_checked : box8145_7_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram21_run box8145_7_gram21_left_eq box8145_7_gram21_right_eq box8145_7_gram22_checked box8145_7_gram23_checked

def box8145_7_gram1 : Tree 12 := .split 0 0x0 5 6 (110825637912519) box8145_7_gram2 box8145_7_gram21
theorem box8145_7_gram1_checked : box8145_7_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram1_run box8145_7_gram1_left_eq box8145_7_gram1_right_eq box8145_7_gram2_checked box8145_7_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
