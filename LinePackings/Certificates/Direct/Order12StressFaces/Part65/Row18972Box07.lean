module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18972 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18972_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18972Pattern row18972Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box18972_7_start : Option (Grid 12) := box18972_7_startRows.map Grid.ofRows
private theorem box18972_7_start_eq : (some (angleStart row18972Pattern row18972Cuts (209329421742506, 209698857649439))) = box18972_7_start := by decide +kernel

private def box18972_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_start.bind (run row18972Orientation.signs 13 0x215342512130321072a543859563765321535471437121303210))).map Grid.toRows)
private def box18972_7_gram0_run0 : Option (Grid 12) := box18972_7_gram0_run0Rows.map Grid.ofRows
private theorem box18972_7_gram0_run0_eq : (box18972_7_start.bind (run row18972Orientation.signs 13 0x215342512130321072a543859563765321535471437121303210)) = box18972_7_gram0_run0 := by decide +kernel

private theorem box18972_7_gram0_run : box18972_7_start.bind (run row18972Orientation.signs 13 0x215342512130321072a543859563765321535471437121303210) = box18972_7_gram0_run0 :=
  box18972_7_gram0_run0_eq

private def box18972_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram0_run0 0 0 1 10 (125999189600044) false).map Grid.toRows)
private def box18972_7_gram0_left : Option (Grid 12) := box18972_7_gram0_leftRows.map Grid.ofRows
private theorem box18972_7_gram0_left_eq : splitChild? row18972Orientation.signs box18972_7_gram0_run0 0 0 1 10 (125999189600044) false = box18972_7_gram0_left := by decide +kernel

private def box18972_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram0_run0 0 0 1 10 (125999189600044) true).map Grid.toRows)
private def box18972_7_gram0_right : Option (Grid 12) := box18972_7_gram0_rightRows.map Grid.ofRows
private theorem box18972_7_gram0_right_eq : splitChild? row18972Orientation.signs box18972_7_gram0_run0 0 0 1 10 (125999189600044) true = box18972_7_gram0_right := by decide +kernel

private def box18972_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram0_left.bind (run row18972Orientation.signs 27 0x2130321093a7a397a3212130321093a7a3977253b352a152b2a14231a3212130321093a76475a1526532a3212130321021a521303210))).map Grid.toRows)
private def box18972_7_gram1_run0 : Option (Grid 12) := box18972_7_gram1_run0Rows.map Grid.ofRows
private theorem box18972_7_gram1_run0_eq : (box18972_7_gram0_left.bind (run row18972Orientation.signs 27 0x2130321093a7a397a3212130321093a7a3977253b352a152b2a14231a3212130321093a76475a1526532a3212130321021a521303210)) = box18972_7_gram1_run0 := by decide +kernel

private theorem box18972_7_gram1_run : box18972_7_gram0_left.bind (run row18972Orientation.signs 27 0x2130321093a7a397a3212130321093a7a3977253b352a152b2a14231a3212130321093a76475a1526532a3212130321021a521303210) = box18972_7_gram1_run0 :=
  box18972_7_gram1_run0_eq

private def box18972_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram1_run0 0 0 3 10 (-87480774071374) false).map Grid.toRows)
private def box18972_7_gram1_left : Option (Grid 12) := box18972_7_gram1_leftRows.map Grid.ofRows
private theorem box18972_7_gram1_left_eq : splitChild? row18972Orientation.signs box18972_7_gram1_run0 0 0 3 10 (-87480774071374) false = box18972_7_gram1_left := by decide +kernel

private def box18972_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram1_run0 0 0 3 10 (-87480774071374) true).map Grid.toRows)
private def box18972_7_gram1_right : Option (Grid 12) := box18972_7_gram1_rightRows.map Grid.ofRows
private theorem box18972_7_gram1_right_eq : splitChild? row18972Orientation.signs box18972_7_gram1_run0 0 0 3 10 (-87480774071374) true = box18972_7_gram1_right := by decide +kernel

private def box18972_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram1_left.bind (run row18972Orientation.signs 24 0x21949184986464934293926392438143439264329132432143b993a7a3974296647592a376939263427193a7a39772a3))).map Grid.toRows)
private def box18972_7_gram2_run0 : Option (Grid 12) := box18972_7_gram2_run0Rows.map Grid.ofRows
private theorem box18972_7_gram2_run0_eq : (box18972_7_gram1_left.bind (run row18972Orientation.signs 24 0x21949184986464934293926392438143439264329132432143b993a7a3974296647592a376939263427193a7a39772a3)) = box18972_7_gram2_run0 := by decide +kernel

private theorem box18972_7_gram2_run : box18972_7_gram1_left.bind (run row18972Orientation.signs 24 0x21949184986464934293926392438143439264329132432143b993a7a3974296647592a376939263427193a7a39772a3) = box18972_7_gram2_run0 :=
  box18972_7_gram2_run0_eq

def box18972_7_gram2 : Tree 12 := .close 24 0x21949184986464934293926392438143439264329132432143b993a7a3974296647592a376939263427193a7a39772a3
private theorem box18972_7_gram2_checked : box18972_7_gram2.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box18972_7_gram2_run (by decide +kernel)

private def box18972_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram1_right.bind (run row18972Orientation.signs 15 0xb432b341b4214321429692a39263643242b193a74296b1a592a39263a132))).map Grid.toRows)
private def box18972_7_gram3_run0 : Option (Grid 12) := box18972_7_gram3_run0Rows.map Grid.ofRows
private theorem box18972_7_gram3_run0_eq : (box18972_7_gram1_right.bind (run row18972Orientation.signs 15 0xb432b341b4214321429692a39263643242b193a74296b1a592a39263a132)) = box18972_7_gram3_run0 := by decide +kernel

private theorem box18972_7_gram3_run : box18972_7_gram1_right.bind (run row18972Orientation.signs 15 0xb432b341b4214321429692a39263643242b193a74296b1a592a39263a132) = box18972_7_gram3_run0 :=
  box18972_7_gram3_run0_eq

def box18972_7_gram3 : Tree 12 := .close 15 0xb432b341b4214321429692a39263643242b193a74296b1a592a39263a132
private theorem box18972_7_gram3_checked : box18972_7_gram3.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box18972_7_gram3_run (by decide +kernel)

def box18972_7_gram1 : Tree 12 := .split 27 0x2130321093a7a397a3212130321093a7a3977253b352a152b2a14231a3212130321093a76475a1526532a3212130321021a521303210 3 10 (-87480774071374) box18972_7_gram2 box18972_7_gram3
private theorem box18972_7_gram1_checked : box18972_7_gram1.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box18972_7_gram1_run box18972_7_gram1_left_eq box18972_7_gram1_right_eq box18972_7_gram2_checked box18972_7_gram3_checked

private def box18972_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram0_right.bind (run row18972Orientation.signs 17 0x32107253215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18972_7_gram4_run0 : Option (Grid 12) := box18972_7_gram4_run0Rows.map Grid.ofRows
private theorem box18972_7_gram4_run0_eq : (box18972_7_gram0_right.bind (run row18972Orientation.signs 17 0x32107253215321303210215321303210215321303210215321303210215321303210)) = box18972_7_gram4_run0 := by decide +kernel

private theorem box18972_7_gram4_run : box18972_7_gram0_right.bind (run row18972Orientation.signs 17 0x32107253215321303210215321303210215321303210215321303210215321303210) = box18972_7_gram4_run0 :=
  box18972_7_gram4_run0_eq

private def box18972_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram4_run0 0 0 3 10 (-75741680864403) false).map Grid.toRows)
private def box18972_7_gram4_left : Option (Grid 12) := box18972_7_gram4_leftRows.map Grid.ofRows
private theorem box18972_7_gram4_left_eq : splitChild? row18972Orientation.signs box18972_7_gram4_run0 0 0 3 10 (-75741680864403) false = box18972_7_gram4_left := by decide +kernel

private def box18972_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram4_run0 0 0 3 10 (-75741680864403) true).map Grid.toRows)
private def box18972_7_gram4_right : Option (Grid 12) := box18972_7_gram4_rightRows.map Grid.ofRows
private theorem box18972_7_gram4_right_eq : splitChild? row18972Orientation.signs box18972_7_gram4_run0 0 0 3 10 (-75741680864403) true = box18972_7_gram4_right := by decide +kernel

private def box18972_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram4_left.bind (run row18972Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18972_7_gram5_run0 : Option (Grid 12) := box18972_7_gram5_run0Rows.map Grid.ofRows
private theorem box18972_7_gram5_run0_eq : (box18972_7_gram4_left.bind (run row18972Orientation.signs 1 0xa031)) = box18972_7_gram5_run0 := by decide +kernel

private theorem box18972_7_gram5_run : box18972_7_gram4_left.bind (run row18972Orientation.signs 1 0xa031) = box18972_7_gram5_run0 :=
  box18972_7_gram5_run0_eq

def box18972_7_gram5 : Tree 12 := .close 1 0xa031
private theorem box18972_7_gram5_checked : box18972_7_gram5.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box18972_7_gram5_run (by decide +kernel)

private def box18972_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram4_right.bind (run row18972Orientation.signs 5 0x4271423143b193a7b3a5))).map Grid.toRows)
private def box18972_7_gram6_run0 : Option (Grid 12) := box18972_7_gram6_run0Rows.map Grid.ofRows
private theorem box18972_7_gram6_run0_eq : (box18972_7_gram4_right.bind (run row18972Orientation.signs 5 0x4271423143b193a7b3a5)) = box18972_7_gram6_run0 := by decide +kernel

private theorem box18972_7_gram6_run : box18972_7_gram4_right.bind (run row18972Orientation.signs 5 0x4271423143b193a7b3a5) = box18972_7_gram6_run0 :=
  box18972_7_gram6_run0_eq

private def box18972_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram6_run0 0 0 1 10 (163405550409793) false).map Grid.toRows)
private def box18972_7_gram6_left : Option (Grid 12) := box18972_7_gram6_leftRows.map Grid.ofRows
private theorem box18972_7_gram6_left_eq : splitChild? row18972Orientation.signs box18972_7_gram6_run0 0 0 1 10 (163405550409793) false = box18972_7_gram6_left := by decide +kernel

private def box18972_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram6_run0 0 0 1 10 (163405550409793) true).map Grid.toRows)
private def box18972_7_gram6_right : Option (Grid 12) := box18972_7_gram6_rightRows.map Grid.ofRows
private theorem box18972_7_gram6_right_eq : splitChild? row18972Orientation.signs box18972_7_gram6_run0 0 0 1 10 (163405550409793) true = box18972_7_gram6_right := by decide +kernel

private def box18972_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram6_left.bind (run row18972Orientation.signs 5 0x54a1a4b142b1b251b1a5))).map Grid.toRows)
private def box18972_7_gram7_run0 : Option (Grid 12) := box18972_7_gram7_run0Rows.map Grid.ofRows
private theorem box18972_7_gram7_run0_eq : (box18972_7_gram6_left.bind (run row18972Orientation.signs 5 0x54a1a4b142b1b251b1a5)) = box18972_7_gram7_run0 := by decide +kernel

private theorem box18972_7_gram7_run : box18972_7_gram6_left.bind (run row18972Orientation.signs 5 0x54a1a4b142b1b251b1a5) = box18972_7_gram7_run0 :=
  box18972_7_gram7_run0_eq

private def box18972_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram7_run0 0 0 3 10 (-52809026409003) false).map Grid.toRows)
private def box18972_7_gram7_left : Option (Grid 12) := box18972_7_gram7_leftRows.map Grid.ofRows
private theorem box18972_7_gram7_left_eq : splitChild? row18972Orientation.signs box18972_7_gram7_run0 0 0 3 10 (-52809026409003) false = box18972_7_gram7_left := by decide +kernel

private def box18972_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram7_run0 0 0 3 10 (-52809026409003) true).map Grid.toRows)
private def box18972_7_gram7_right : Option (Grid 12) := box18972_7_gram7_rightRows.map Grid.ofRows
private theorem box18972_7_gram7_right_eq : splitChild? row18972Orientation.signs box18972_7_gram7_run0 0 0 3 10 (-52809026409003) true = box18972_7_gram7_right := by decide +kernel

private def box18972_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram7_left.bind (run row18972Orientation.signs 32 0xb421b4a0b240213032104296b4a5b1a521b492a3a4939263b043a142b042a042543242b1a051b341b2414031a4214321502121303210429621b492a39263b05242b1b241502121303210429621b492a3926342b1b2412130321021b4429692a3926343b1649893a7b3a598a3))).map Grid.toRows)
private def box18972_7_gram8_run0 : Option (Grid 12) := box18972_7_gram8_run0Rows.map Grid.ofRows
private theorem box18972_7_gram8_run0_eq : (box18972_7_gram7_left.bind (run row18972Orientation.signs 32 0xb421b4a0b240213032104296b4a5b1a521b492a3a4939263b043a142b042a042543242b1a051b341b2414031a4214321502121303210429621b492a39263b05242b1b241502121303210429621b492a3926342b1b2412130321021b4429692a3926343b1649893a7b3a598a3)) = box18972_7_gram8_run0 := by decide +kernel

private def box18972_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram8_run0.bind (run row18972Orientation.signs 22 0xb421b4a0b240213032104296b4a5b1a521b492a3a4939263b043a142b042a042543242b1a051b341b2414031))).map Grid.toRows)
private def box18972_7_gram8_run32 : Option (Grid 12) := box18972_7_gram8_run32Rows.map Grid.ofRows
private theorem box18972_7_gram8_run32_eq : (box18972_7_gram8_run0.bind (run row18972Orientation.signs 22 0xb421b4a0b240213032104296b4a5b1a521b492a3a4939263b043a142b042a042543242b1a051b341b2414031)) = box18972_7_gram8_run32 := by decide +kernel

private theorem box18972_7_gram8_run : box18972_7_gram7_left.bind (run row18972Orientation.signs 54 0xb421b4a0b240213032104296b4a5b1a521b492a3a4939263b043a142b042a042543242b1a051b341b2414031a4214321502121303210429621b492a39263b05242b1b241502121303210429621b492a3926342b1b2412130321021b4429692a3926343b1649893a7b3a598a3) = box18972_7_gram8_run32 :=
  run_from_eq row18972Orientation.signs 32 22 0xb421b4a0b240213032104296b4a5b1a521b492a3a4939263b043a142b042a042543242b1a051b341b2414031a4214321502121303210429621b492a39263b05242b1b241502121303210429621b492a3926342b1b2412130321021b4429692a3926343b1649893a7b3a598a3 box18972_7_gram8_run0_eq (box18972_7_gram8_run32_eq)

def box18972_7_gram8 : Tree 12 := .close 54 0xb421b4a0b240213032104296b4a5b1a521b492a3a4939263b043a142b042a042543242b1a051b341b2414031a4214321502121303210429621b492a39263b05242b1b241502121303210429621b492a3926342b1b2412130321021b4429692a3926343b1649893a7b3a598a3
private theorem box18972_7_gram8_checked : box18972_7_gram8.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box18972_7_gram8_run (by decide +kernel)

private def box18972_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram7_right.bind (run row18972Orientation.signs 10 0x937595a3a893649893a7b3a5937598a395a365a3))).map Grid.toRows)
private def box18972_7_gram9_run0 : Option (Grid 12) := box18972_7_gram9_run0Rows.map Grid.ofRows
private theorem box18972_7_gram9_run0_eq : (box18972_7_gram7_right.bind (run row18972Orientation.signs 10 0x937595a3a893649893a7b3a5937598a395a365a3)) = box18972_7_gram9_run0 := by decide +kernel

private theorem box18972_7_gram9_run : box18972_7_gram7_right.bind (run row18972Orientation.signs 10 0x937595a3a893649893a7b3a5937598a395a365a3) = box18972_7_gram9_run0 :=
  box18972_7_gram9_run0_eq

private def box18972_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram9_run0 0 0 1 10 (144702370004918) false).map Grid.toRows)
private def box18972_7_gram9_left : Option (Grid 12) := box18972_7_gram9_leftRows.map Grid.ofRows
private theorem box18972_7_gram9_left_eq : splitChild? row18972Orientation.signs box18972_7_gram9_run0 0 0 1 10 (144702370004918) false = box18972_7_gram9_left := by decide +kernel

private def box18972_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram9_run0 0 0 1 10 (144702370004918) true).map Grid.toRows)
private def box18972_7_gram9_right : Option (Grid 12) := box18972_7_gram9_rightRows.map Grid.ofRows
private theorem box18972_7_gram9_right_eq : splitChild? row18972Orientation.signs box18972_7_gram9_run0 0 0 1 10 (144702370004918) true = box18972_7_gram9_right := by decide +kernel

private def box18972_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram9_left.bind (run row18972Orientation.signs 32 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532a432a0515341403143215021a8402130321076a974a94276649595a372a3a263725363a243a2a6326532a432a05153414031432150212130321076a974a95496429692b5b2a57695649592a3a26343a2a6326532a43254a142a143212130321043a9429692b5649591b492a3a2636532a4b154a1b25121303210b1a521a5a4b1))).map Grid.toRows)
private def box18972_7_gram10_run0 : Option (Grid 12) := box18972_7_gram10_run0Rows.map Grid.ofRows
private theorem box18972_7_gram10_run0_eq : (box18972_7_gram9_left.bind (run row18972Orientation.signs 32 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532a432a0515341403143215021a8402130321076a974a94276649595a372a3a263725363a243a2a6326532a432a05153414031432150212130321076a974a95496429692b5b2a57695649592a3a26343a2a6326532a43254a142a143212130321043a9429692b5649591b492a3a2636532a4b154a1b25121303210b1a521a5a4b1)) = box18972_7_gram10_run0 := by decide +kernel

private def box18972_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram10_run0.bind (run row18972Orientation.signs 32 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532a432a0515341403143215021a8402130321076a974a94276649595a372a3a263725363a243a2a6326532a432a05153414031432150212130321076a974a95496))).map Grid.toRows)
private def box18972_7_gram10_run32 : Option (Grid 12) := box18972_7_gram10_run32Rows.map Grid.ofRows
private theorem box18972_7_gram10_run32_eq : (box18972_7_gram10_run0.bind (run row18972Orientation.signs 32 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532a432a0515341403143215021a8402130321076a974a94276649595a372a3a263725363a243a2a6326532a432a05153414031432150212130321076a974a95496)) = box18972_7_gram10_run32 := by decide +kernel

private def box18972_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram10_run32.bind (run row18972Orientation.signs 32 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532))).map Grid.toRows)
private def box18972_7_gram10_run64 : Option (Grid 12) := box18972_7_gram10_run64Rows.map Grid.ofRows
private theorem box18972_7_gram10_run64_eq : (box18972_7_gram10_run32.bind (run row18972Orientation.signs 32 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532)) = box18972_7_gram10_run64 := by decide +kernel

private def box18972_7_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram10_run64.bind (run row18972Orientation.signs 32 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174))).map Grid.toRows)
private def box18972_7_gram10_run96 : Option (Grid 12) := box18972_7_gram10_run96Rows.map Grid.ofRows
private theorem box18972_7_gram10_run96_eq : (box18972_7_gram10_run64.bind (run row18972Orientation.signs 32 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174)) = box18972_7_gram10_run96 := by decide +kernel

private def box18972_7_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram10_run96.bind (run row18972Orientation.signs 22 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184))).map Grid.toRows)
private def box18972_7_gram10_run128 : Option (Grid 12) := box18972_7_gram10_run128Rows.map Grid.ofRows
private theorem box18972_7_gram10_run128_eq : (box18972_7_gram10_run96.bind (run row18972Orientation.signs 22 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184)) = box18972_7_gram10_run128 := by decide +kernel

private theorem box18972_7_gram10_run : box18972_7_gram9_left.bind (run row18972Orientation.signs 150 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532a432a0515341403143215021a8402130321076a974a94276649595a372a3a263725363a243a2a6326532a432a05153414031432150212130321076a974a95496429692b5b2a57695649592a3a26343a2a6326532a43254a142a143212130321043a9429692b5649591b492a3a2636532a4b154a1b25121303210b1a521a5a4b1) = box18972_7_gram10_run128 :=
  run_from_eq row18972Orientation.signs 32 118 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532a432a0515341403143215021a8402130321076a974a94276649595a372a3a263725363a243a2a6326532a432a05153414031432150212130321076a974a95496429692b5b2a57695649592a3a26343a2a6326532a43254a142a143212130321043a9429692b5649591b492a3a2636532a4b154a1b25121303210b1a521a5a4b1 box18972_7_gram10_run0_eq (run_from_eq row18972Orientation.signs 32 86 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532a432a0515341403143215021a8402130321076a974a94276649595a372a3a263725363a243a2a6326532a432a05153414031432150212130321076a974a95496 box18972_7_gram10_run32_eq (run_from_eq row18972Orientation.signs 32 54 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532 box18972_7_gram10_run64_eq (run_from_eq row18972Orientation.signs 32 22 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174 box18972_7_gram10_run96_eq (box18972_7_gram10_run128_eq))))

def box18972_7_gram10 : Tree 12 := .close 150 0x643242b13261b2414231b4216321432143a0a480213061203210219640864276b2a561a57695916591a46184608495a365a392a380a3a2639263a25372538143a04363a243a2a0626532603253417241403143216480a84021306320321074a9427681a561a5937560846174217495a380a37253a04363a243a2a062a432603242a15341724140314321a8402130321076a974a964a942766495608472a380a3a26363a243a2a042a6326532a432a0515341403143215021a8402130321076a974a94276649595a372a3a263725363a243a2a6326532a432a05153414031432150212130321076a974a95496429692b5b2a57695649592a3a26343a2a6326532a43254a142a143212130321043a9429692b5649591b492a3a2636532a4b154a1b25121303210b1a521a5a4b1
private theorem box18972_7_gram10_checked : box18972_7_gram10.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box18972_7_gram10_run (by decide +kernel)

private def box18972_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram9_right.bind (run row18972Orientation.signs 16 0x32a064956532a0515021213032a054a1a0515021213074a9a4b143b1b1a581a5))).map Grid.toRows)
private def box18972_7_gram11_run0 : Option (Grid 12) := box18972_7_gram11_run0Rows.map Grid.ofRows
private theorem box18972_7_gram11_run0_eq : (box18972_7_gram9_right.bind (run row18972Orientation.signs 16 0x32a064956532a0515021213032a054a1a0515021213074a9a4b143b1b1a581a5)) = box18972_7_gram11_run0 := by decide +kernel

private theorem box18972_7_gram11_run : box18972_7_gram9_right.bind (run row18972Orientation.signs 16 0x32a064956532a0515021213032a054a1a0515021213074a9a4b143b1b1a581a5) = box18972_7_gram11_run0 :=
  box18972_7_gram11_run0_eq

private def box18972_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram11_run0 0 0 3 10 (-41342699181303) false).map Grid.toRows)
private def box18972_7_gram11_left : Option (Grid 12) := box18972_7_gram11_leftRows.map Grid.ofRows
private theorem box18972_7_gram11_left_eq : splitChild? row18972Orientation.signs box18972_7_gram11_run0 0 0 3 10 (-41342699181303) false = box18972_7_gram11_left := by decide +kernel

private def box18972_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_7_gram11_run0 0 0 3 10 (-41342699181303) true).map Grid.toRows)
private def box18972_7_gram11_right : Option (Grid 12) := box18972_7_gram11_rightRows.map Grid.ofRows
private theorem box18972_7_gram11_right_eq : splitChild? row18972Orientation.signs box18972_7_gram11_run0 0 0 3 10 (-41342699181303) true = box18972_7_gram11_right := by decide +kernel

private def box18972_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram11_left.bind (run row18972Orientation.signs 8 0xa142a421429692a3926332a093a7a031))).map Grid.toRows)
private def box18972_7_gram12_run0 : Option (Grid 12) := box18972_7_gram12_run0Rows.map Grid.ofRows
private theorem box18972_7_gram12_run0_eq : (box18972_7_gram11_left.bind (run row18972Orientation.signs 8 0xa142a421429692a3926332a093a7a031)) = box18972_7_gram12_run0 := by decide +kernel

private theorem box18972_7_gram12_run : box18972_7_gram11_left.bind (run row18972Orientation.signs 8 0xa142a421429692a3926332a093a7a031) = box18972_7_gram12_run0 :=
  box18972_7_gram12_run0_eq

def box18972_7_gram12 : Tree 12 := .close 8 0xa142a421429692a3926332a093a7a031
private theorem box18972_7_gram12_checked : box18972_7_gram12.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box18972_7_gram12_run (by decide +kernel)

private def box18972_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram11_right.bind (run row18972Orientation.signs 32 0x806480a36483a063a84363a243a2a06260525042a43254a142a160315031403143212130321043a953a732a621a65476427661a5769564956184817487a395a375a365a372a3a483a263a653a2537253653232a02130))).map Grid.toRows)
private def box18972_7_gram13_run0 : Option (Grid 12) := box18972_7_gram13_run0Rows.map Grid.ofRows
private theorem box18972_7_gram13_run0_eq : (box18972_7_gram11_right.bind (run row18972Orientation.signs 32 0x806480a36483a063a84363a243a2a06260525042a43254a142a160315031403143212130321043a953a732a621a65476427661a5769564956184817487a395a375a365a372a3a483a263a653a2537253653232a02130)) = box18972_7_gram13_run0 := by decide +kernel

private def box18972_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram13_run0.bind (run row18972Orientation.signs 11 0x806480a36483a063a84363a243a2a06260525042a432))).map Grid.toRows)
private def box18972_7_gram13_run32 : Option (Grid 12) := box18972_7_gram13_run32Rows.map Grid.ofRows
private theorem box18972_7_gram13_run32_eq : (box18972_7_gram13_run0.bind (run row18972Orientation.signs 11 0x806480a36483a063a84363a243a2a06260525042a432)) = box18972_7_gram13_run32 := by decide +kernel

private theorem box18972_7_gram13_run : box18972_7_gram11_right.bind (run row18972Orientation.signs 43 0x806480a36483a063a84363a243a2a06260525042a43254a142a160315031403143212130321043a953a732a621a65476427661a5769564956184817487a395a375a365a372a3a483a263a653a2537253653232a02130) = box18972_7_gram13_run32 :=
  run_from_eq row18972Orientation.signs 32 11 0x806480a36483a063a84363a243a2a06260525042a43254a142a160315031403143212130321043a953a732a621a65476427661a5769564956184817487a395a375a365a372a3a483a263a653a2537253653232a02130 box18972_7_gram13_run0_eq (box18972_7_gram13_run32_eq)

def box18972_7_gram13 : Tree 12 := .close 43 0x806480a36483a063a84363a243a2a06260525042a43254a142a160315031403143212130321043a953a732a621a65476427661a5769564956184817487a395a375a365a372a3a483a263a653a2537253653232a02130
private theorem box18972_7_gram13_checked : box18972_7_gram13.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box18972_7_gram13_run (by decide +kernel)

def box18972_7_gram11 : Tree 12 := .split 16 0x32a064956532a0515021213032a054a1a0515021213074a9a4b143b1b1a581a5 3 10 (-41342699181303) box18972_7_gram12 box18972_7_gram13
private theorem box18972_7_gram11_checked : box18972_7_gram11.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box18972_7_gram11_run box18972_7_gram11_left_eq box18972_7_gram11_right_eq box18972_7_gram12_checked box18972_7_gram13_checked

def box18972_7_gram9 : Tree 12 := .split 10 0x937595a3a893649893a7b3a5937598a395a365a3 1 10 (144702370004918) box18972_7_gram10 box18972_7_gram11
private theorem box18972_7_gram9_checked : box18972_7_gram9.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box18972_7_gram9_run box18972_7_gram9_left_eq box18972_7_gram9_right_eq box18972_7_gram10_checked box18972_7_gram11_checked

def box18972_7_gram7 : Tree 12 := .split 5 0x54a1a4b142b1b251b1a5 3 10 (-52809026409003) box18972_7_gram8 box18972_7_gram9
private theorem box18972_7_gram7_checked : box18972_7_gram7.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box18972_7_gram7_run box18972_7_gram7_left_eq box18972_7_gram7_right_eq box18972_7_gram8_checked box18972_7_gram9_checked

private def box18972_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_7_gram6_right.bind (run row18972Orientation.signs 29 0x4086608480a360a2a062a361a03160314031a84064a8a175619443b1a471a3714371a03174a964a891a7b3a5b1a591a595a371a361a3a471a351))).map Grid.toRows)
private def box18972_7_gram14_run0 : Option (Grid 12) := box18972_7_gram14_run0Rows.map Grid.ofRows
private theorem box18972_7_gram14_run0_eq : (box18972_7_gram6_right.bind (run row18972Orientation.signs 29 0x4086608480a360a2a062a361a03160314031a84064a8a175619443b1a471a3714371a03174a964a891a7b3a5b1a591a595a371a361a3a471a351)) = box18972_7_gram14_run0 := by decide +kernel

private theorem box18972_7_gram14_run : box18972_7_gram6_right.bind (run row18972Orientation.signs 29 0x4086608480a360a2a062a361a03160314031a84064a8a175619443b1a471a3714371a03174a964a891a7b3a5b1a591a595a371a361a3a471a351) = box18972_7_gram14_run0 :=
  box18972_7_gram14_run0_eq

def box18972_7_gram14 : Tree 12 := .close 29 0x4086608480a360a2a062a361a03160314031a84064a8a175619443b1a471a3714371a03174a964a891a7b3a5b1a591a595a371a361a3a471a351
private theorem box18972_7_gram14_checked : box18972_7_gram14.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box18972_7_gram14_run (by decide +kernel)

def box18972_7_gram6 : Tree 12 := .split 5 0x4271423143b193a7b3a5 1 10 (163405550409793) box18972_7_gram7 box18972_7_gram14
private theorem box18972_7_gram6_checked : box18972_7_gram6.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box18972_7_gram6_run box18972_7_gram6_left_eq box18972_7_gram6_right_eq box18972_7_gram7_checked box18972_7_gram14_checked

def box18972_7_gram4 : Tree 12 := .split 17 0x32107253215321303210215321303210215321303210215321303210215321303210 3 10 (-75741680864403) box18972_7_gram5 box18972_7_gram6
private theorem box18972_7_gram4_checked : box18972_7_gram4.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box18972_7_gram4_run box18972_7_gram4_left_eq box18972_7_gram4_right_eq box18972_7_gram5_checked box18972_7_gram6_checked

def box18972_7_gram0 : Tree 12 := .split 13 0x215342512130321072a543859563765321535471437121303210 1 10 (125999189600044) box18972_7_gram1 box18972_7_gram4
private theorem box18972_7_gram0_checked : box18972_7_gram0.checkToFrom row18972Orientation.signs (fun _ => false) box18972_7_start = true :=
  Tree.checkToFrom_split_eq box18972_7_gram0_run box18972_7_gram0_left_eq box18972_7_gram0_right_eq box18972_7_gram1_checked box18972_7_gram4_checked

def box18972_7 : CoherenceTree 12 := .box box18972_7_gram0

theorem box18972_7_checked : box18972_7.withAngles row18972Pattern row18972Orientation.signs row18972Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18972Pattern) (s := row18972Orientation.signs) (cuts := row18972Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18972_7_gram0)
    box18972_7_start_eq box18972_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
