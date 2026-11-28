module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds

/-! # Gram checks for row 23860 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_22_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram99_right.bind (run row23860Orientation.signs 6 0x21b5b26161b5654054b1b251))).map Grid.toRows)
private def box23860_22_gram117_run0 : Option (Grid 12) := box23860_22_gram117_run0Rows.map Grid.ofRows
private theorem box23860_22_gram117_run0_eq : (box23860_22_gram99_right.bind (run row23860Orientation.signs 6 0x21b5b26161b5654054b1b251)) = box23860_22_gram117_run0 := by decide +kernel

private theorem box23860_22_gram117_run : box23860_22_gram99_right.bind (run row23860Orientation.signs 6 0x21b5b26161b5654054b1b251) = box23860_22_gram117_run0 :=
  box23860_22_gram117_run0_eq

private def box23860_22_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram117_run0 0 0 0 5 (187560549554205) false).map Grid.toRows)
private def box23860_22_gram117_left : Option (Grid 12) := box23860_22_gram117_leftRows.map Grid.ofRows
private theorem box23860_22_gram117_left_eq : splitChild? row23860Orientation.signs box23860_22_gram117_run0 0 0 0 5 (187560549554205) false = box23860_22_gram117_left := by decide +kernel

private def box23860_22_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram117_run0 0 0 0 5 (187560549554205) true).map Grid.toRows)
private def box23860_22_gram117_right : Option (Grid 12) := box23860_22_gram117_rightRows.map Grid.ofRows
private theorem box23860_22_gram117_right_eq : splitChild? row23860Orientation.signs box23860_22_gram117_run0 0 0 0 5 (187560549554205) true = box23860_22_gram117_right := by decide +kernel

private def box23860_22_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram117_left.bind (run row23860Orientation.signs 10 0x521021b5b26121b0612021b56052b261b0512150))).map Grid.toRows)
private def box23860_22_gram118_run0 : Option (Grid 12) := box23860_22_gram118_run0Rows.map Grid.ofRows
private theorem box23860_22_gram118_run0_eq : (box23860_22_gram117_left.bind (run row23860Orientation.signs 10 0x521021b5b26121b0612021b56052b261b0512150)) = box23860_22_gram118_run0 := by decide +kernel

private theorem box23860_22_gram118_run : box23860_22_gram117_left.bind (run row23860Orientation.signs 10 0x521021b5b26121b0612021b56052b261b0512150) = box23860_22_gram118_run0 :=
  box23860_22_gram118_run0_eq

def box23860_22_gram118 : Tree 12 := .close 10 0x521021b5b26121b0612021b56052b261b0512150
private theorem box23860_22_gram118_checked : box23860_22_gram118.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram117_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram118_run (by decide +kernel)

private def box23860_22_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram117_right.bind (run row23860Orientation.signs 26 0x21b5b26121b52153b261321061b521b5215365b2b261321061b521b5215365b2b261321021b57385b2532153b261b35153103210))).map Grid.toRows)
private def box23860_22_gram119_run0 : Option (Grid 12) := box23860_22_gram119_run0Rows.map Grid.ofRows
private theorem box23860_22_gram119_run0_eq : (box23860_22_gram117_right.bind (run row23860Orientation.signs 26 0x21b5b26121b52153b261321061b521b5215365b2b261321061b521b5215365b2b261321021b57385b2532153b261b35153103210)) = box23860_22_gram119_run0 := by decide +kernel

private theorem box23860_22_gram119_run : box23860_22_gram117_right.bind (run row23860Orientation.signs 26 0x21b5b26121b52153b261321061b521b5215365b2b261321061b521b5215365b2b261321021b57385b2532153b261b35153103210) = box23860_22_gram119_run0 :=
  box23860_22_gram119_run0_eq

private def box23860_22_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram119_run0 0 0 1 11 (148086291762163) false).map Grid.toRows)
private def box23860_22_gram119_left : Option (Grid 12) := box23860_22_gram119_leftRows.map Grid.ofRows
private theorem box23860_22_gram119_left_eq : splitChild? row23860Orientation.signs box23860_22_gram119_run0 0 0 1 11 (148086291762163) false = box23860_22_gram119_left := by decide +kernel

private def box23860_22_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram119_run0 0 0 1 11 (148086291762163) true).map Grid.toRows)
private def box23860_22_gram119_right : Option (Grid 12) := box23860_22_gram119_rightRows.map Grid.ofRows
private theorem box23860_22_gram119_right_eq : splitChild? row23860Orientation.signs box23860_22_gram119_run0 0 0 1 11 (148086291762163) true = box23860_22_gram119_right := by decide +kernel

private def box23860_22_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram119_left.bind (run row23860Orientation.signs 32 0xa1b4a0b3a372a0727032a2b1b321ba40321021b5a1b4b2532153a072a2b1b261b321ba40a0727032a2b13210a1b4b2532153b321ba40321021b5a0727032b261b2532153a243a3724231b32143214260321021b5ba64b2532153a243a3726052b26143514251405164b04260321061b521b5215354b1b261b0513210))).map Grid.toRows)
private def box23860_22_gram120_run0 : Option (Grid 12) := box23860_22_gram120_run0Rows.map Grid.ofRows
private theorem box23860_22_gram120_run0_eq : (box23860_22_gram119_left.bind (run row23860Orientation.signs 32 0xa1b4a0b3a372a0727032a2b1b321ba40321021b5a1b4b2532153a072a2b1b261b321ba40a0727032a2b13210a1b4b2532153b321ba40321021b5a0727032b261b2532153a243a3724231b32143214260321021b5ba64b2532153a243a3726052b26143514251405164b04260321061b521b5215354b1b261b0513210)) = box23860_22_gram120_run0 := by decide +kernel

private def box23860_22_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram120_run0.bind (run row23860Orientation.signs 30 0xa1b4a0b3a372a0727032a2b1b321ba40321021b5a1b4b2532153a072a2b1b261b321ba40a0727032a2b13210a1b4b2532153b321ba40321021b5a072))).map Grid.toRows)
private def box23860_22_gram120_run32 : Option (Grid 12) := box23860_22_gram120_run32Rows.map Grid.ofRows
private theorem box23860_22_gram120_run32_eq : (box23860_22_gram120_run0.bind (run row23860Orientation.signs 30 0xa1b4a0b3a372a0727032a2b1b321ba40321021b5a1b4b2532153a072a2b1b261b321ba40a0727032a2b13210a1b4b2532153b321ba40321021b5a072)) = box23860_22_gram120_run32 := by decide +kernel

private theorem box23860_22_gram120_run : box23860_22_gram119_left.bind (run row23860Orientation.signs 62 0xa1b4a0b3a372a0727032a2b1b321ba40321021b5a1b4b2532153a072a2b1b261b321ba40a0727032a2b13210a1b4b2532153b321ba40321021b5a0727032b261b2532153a243a3724231b32143214260321021b5ba64b2532153a243a3726052b26143514251405164b04260321061b521b5215354b1b261b0513210) = box23860_22_gram120_run32 :=
  run_from_eq row23860Orientation.signs 32 30 0xa1b4a0b3a372a0727032a2b1b321ba40321021b5a1b4b2532153a072a2b1b261b321ba40a0727032a2b13210a1b4b2532153b321ba40321021b5a0727032b261b2532153a243a3724231b32143214260321021b5ba64b2532153a243a3726052b26143514251405164b04260321061b521b5215354b1b261b0513210 box23860_22_gram120_run0_eq (box23860_22_gram120_run32_eq)

private def box23860_22_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram120_run32 0 0 0 5 (197798472811222) false).map Grid.toRows)
private def box23860_22_gram120_left : Option (Grid 12) := box23860_22_gram120_leftRows.map Grid.ofRows
private theorem box23860_22_gram120_left_eq : splitChild? row23860Orientation.signs box23860_22_gram120_run32 0 0 0 5 (197798472811222) false = box23860_22_gram120_left := by decide +kernel

private def box23860_22_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram120_run32 0 0 0 5 (197798472811222) true).map Grid.toRows)
private def box23860_22_gram120_right : Option (Grid 12) := box23860_22_gram120_rightRows.map Grid.ofRows
private theorem box23860_22_gram120_right_eq : splitChild? row23860Orientation.signs box23860_22_gram120_run32 0 0 0 5 (197798472811222) true = box23860_22_gram120_right := by decide +kernel

private def box23860_22_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram120_left.bind (run row23860Orientation.signs 11 0xb052b261b02121b06120b21021b56052b261b0512150))).map Grid.toRows)
private def box23860_22_gram121_run0 : Option (Grid 12) := box23860_22_gram121_run0Rows.map Grid.ofRows
private theorem box23860_22_gram121_run0_eq : (box23860_22_gram120_left.bind (run row23860Orientation.signs 11 0xb052b261b02121b06120b21021b56052b261b0512150)) = box23860_22_gram121_run0 := by decide +kernel

private theorem box23860_22_gram121_run : box23860_22_gram120_left.bind (run row23860Orientation.signs 11 0xb052b261b02121b06120b21021b56052b261b0512150) = box23860_22_gram121_run0 :=
  box23860_22_gram121_run0_eq

def box23860_22_gram121 : Tree 12 := .close 11 0xb052b261b02121b06120b21021b56052b261b0512150
private theorem box23860_22_gram121_checked : box23860_22_gram121.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram120_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram121_run (by decide +kernel)

private def box23860_22_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram120_right.bind (run row23860Orientation.signs 32 0x43a943a5a395a3549453a5439543a532432194a04260a3403210a3b9957621b597a576a5a675a2532153a5439543a043904365b2a07295626052a532b261762194b0a2b092b094a0a690b960ba40a34071203210a3b9a0b961b592b390b32153a54365b2a072605275327132a2b1b960ba403210a0b921b57385a1b490b3b253215365b2a0b1b261b3514351b0514051b960ba405310))).map Grid.toRows)
private def box23860_22_gram122_run0 : Option (Grid 12) := box23860_22_gram122_run0Rows.map Grid.ofRows
private theorem box23860_22_gram122_run0_eq : (box23860_22_gram120_right.bind (run row23860Orientation.signs 32 0x43a943a5a395a3549453a5439543a532432194a04260a3403210a3b9957621b597a576a5a675a2532153a5439543a043904365b2a07295626052a532b261762194b0a2b092b094a0a690b960ba40a34071203210a3b9a0b961b592b390b32153a54365b2a072605275327132a2b1b960ba403210a0b921b57385a1b490b3b253215365b2a0b1b261b3514351b0514051b960ba405310)) = box23860_22_gram122_run0 := by decide +kernel

private def box23860_22_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram122_run0.bind (run row23860Orientation.signs 32 0x43a943a5a395a3549453a5439543a532432194a04260a3403210a3b9957621b597a576a5a675a2532153a5439543a043904365b2a07295626052a532b261762194b0a2b092b094a0a690b960ba40a34071203210a3b9))).map Grid.toRows)
private def box23860_22_gram122_run32 : Option (Grid 12) := box23860_22_gram122_run32Rows.map Grid.ofRows
private theorem box23860_22_gram122_run32_eq : (box23860_22_gram122_run0.bind (run row23860Orientation.signs 32 0x43a943a5a395a3549453a5439543a532432194a04260a3403210a3b9957621b597a576a5a675a2532153a5439543a043904365b2a07295626052a532b261762194b0a2b092b094a0a690b960ba40a34071203210a3b9)) = box23860_22_gram122_run32 := by decide +kernel

private def box23860_22_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram122_run32.bind (run row23860Orientation.signs 11 0x43a943a5a395a3549453a5439543a532432194a04260))).map Grid.toRows)
private def box23860_22_gram122_run64 : Option (Grid 12) := box23860_22_gram122_run64Rows.map Grid.ofRows
private theorem box23860_22_gram122_run64_eq : (box23860_22_gram122_run32.bind (run row23860Orientation.signs 11 0x43a943a5a395a3549453a5439543a532432194a04260)) = box23860_22_gram122_run64 := by decide +kernel

private theorem box23860_22_gram122_run : box23860_22_gram120_right.bind (run row23860Orientation.signs 75 0x43a943a5a395a3549453a5439543a532432194a04260a3403210a3b9957621b597a576a5a675a2532153a5439543a043904365b2a07295626052a532b261762194b0a2b092b094a0a690b960ba40a34071203210a3b9a0b961b592b390b32153a54365b2a072605275327132a2b1b960ba403210a0b921b57385a1b490b3b253215365b2a0b1b261b3514351b0514051b960ba405310) = box23860_22_gram122_run64 :=
  run_from_eq row23860Orientation.signs 32 43 0x43a943a5a395a3549453a5439543a532432194a04260a3403210a3b9957621b597a576a5a675a2532153a5439543a043904365b2a07295626052a532b261762194b0a2b092b094a0a690b960ba40a34071203210a3b9a0b961b592b390b32153a54365b2a072605275327132a2b1b960ba403210a0b921b57385a1b490b3b253215365b2a0b1b261b3514351b0514051b960ba405310 box23860_22_gram122_run0_eq (run_from_eq row23860Orientation.signs 32 11 0x43a943a5a395a3549453a5439543a532432194a04260a3403210a3b9957621b597a576a5a675a2532153a5439543a043904365b2a07295626052a532b261762194b0a2b092b094a0a690b960ba40a34071203210a3b9 box23860_22_gram122_run32_eq (box23860_22_gram122_run64_eq))

def box23860_22_gram122 : Tree 12 := .close 75 0x43a943a5a395a3549453a5439543a532432194a04260a3403210a3b9957621b597a576a5a675a2532153a5439543a043904365b2a07295626052a532b261762194b0a2b092b094a0a690b960ba40a34071203210a3b9a0b961b592b390b32153a54365b2a072605275327132a2b1b960ba403210a0b921b57385a1b490b3b253215365b2a0b1b261b3514351b0514051b960ba405310
private theorem box23860_22_gram122_checked : box23860_22_gram122.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram120_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram122_run (by decide +kernel)

def box23860_22_gram120 : Tree 12 := .split 62 0xa1b4a0b3a372a0727032a2b1b321ba40321021b5a1b4b2532153a072a2b1b261b321ba40a0727032a2b13210a1b4b2532153b321ba40321021b5a0727032b261b2532153a243a3724231b32143214260321021b5ba64b2532153a243a3726052b26143514251405164b04260321061b521b5215354b1b261b0513210 0 5 (197798472811222) box23860_22_gram121 box23860_22_gram122
private theorem box23860_22_gram120_checked : box23860_22_gram120.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram119_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram120_run box23860_22_gram120_left_eq box23860_22_gram120_right_eq box23860_22_gram121_checked box23860_22_gram122_checked

private def box23860_22_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram119_right.bind (run row23860Orientation.signs 17 0x502121b021b6b253b352b2613251b3215321b02121b0612021b5b253b261b351b051))).map Grid.toRows)
private def box23860_22_gram123_run0 : Option (Grid 12) := box23860_22_gram123_run0Rows.map Grid.ofRows
private theorem box23860_22_gram123_run0_eq : (box23860_22_gram119_right.bind (run row23860Orientation.signs 17 0x502121b021b6b253b352b2613251b3215321b02121b0612021b5b253b261b351b051)) = box23860_22_gram123_run0 := by decide +kernel

private theorem box23860_22_gram123_run : box23860_22_gram119_right.bind (run row23860Orientation.signs 17 0x502121b021b6b253b352b2613251b3215321b02121b0612021b5b253b261b351b051) = box23860_22_gram123_run0 :=
  box23860_22_gram123_run0_eq

def box23860_22_gram123 : Tree 12 := .close 17 0x502121b021b6b253b352b2613251b3215321b02121b0612021b5b253b261b351b051
private theorem box23860_22_gram123_checked : box23860_22_gram123.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram119_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram123_run (by decide +kernel)

def box23860_22_gram119 : Tree 12 := .split 26 0x21b5b26121b52153b261321061b521b5215365b2b261321061b521b5215365b2b261321021b57385b2532153b261b35153103210 1 11 (148086291762163) box23860_22_gram120 box23860_22_gram123
private theorem box23860_22_gram119_checked : box23860_22_gram119.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram117_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram119_run box23860_22_gram119_left_eq box23860_22_gram119_right_eq box23860_22_gram120_checked box23860_22_gram123_checked

def box23860_22_gram117 : Tree 12 := .split 6 0x21b5b26161b5654054b1b251 0 5 (187560549554205) box23860_22_gram118 box23860_22_gram119
theorem box23860_22_gram117_checked : box23860_22_gram117.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram99_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram117_run box23860_22_gram117_left_eq box23860_22_gram117_right_eq box23860_22_gram118_checked box23860_22_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
