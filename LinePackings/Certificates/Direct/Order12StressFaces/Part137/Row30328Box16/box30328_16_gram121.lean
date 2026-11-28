module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_16_gram121_run : box30328_16_gram120_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram120_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram120_left

private def box30328_16_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram120_left 0 0 0 5 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram121_left : Option (Grid 12) := box30328_16_gram121_leftRows.map Grid.ofRows
private theorem box30328_16_gram121_left_eq : splitChild? row30328Orientation.signs box30328_16_gram120_left 0 0 0 5 (137666693116435) false = box30328_16_gram121_left := by decide +kernel

private def box30328_16_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram120_left 0 0 0 5 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram121_right : Option (Grid 12) := box30328_16_gram121_rightRows.map Grid.ofRows
private theorem box30328_16_gram121_right_eq : splitChild? row30328Orientation.signs box30328_16_gram120_left 0 0 0 5 (137666693116435) true = box30328_16_gram121_right := by decide +kernel

private def box30328_16_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram121_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_16_gram122_run0 : Option (Grid 12) := box30328_16_gram122_run0Rows.map Grid.ofRows
private theorem box30328_16_gram122_run0_eq : (box30328_16_gram121_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_16_gram122_run0 := by decide +kernel

private theorem box30328_16_gram122_run : box30328_16_gram121_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_16_gram122_run0 :=
  box30328_16_gram122_run0_eq

private def box30328_16_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram122_run0 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram122_left : Option (Grid 12) := box30328_16_gram122_leftRows.map Grid.ofRows
private theorem box30328_16_gram122_left_eq : splitChild? row30328Orientation.signs box30328_16_gram122_run0 0 0 5 7 (-185323202973695) false = box30328_16_gram122_left := by decide +kernel

private def box30328_16_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram122_run0 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram122_right : Option (Grid 12) := box30328_16_gram122_rightRows.map Grid.ofRows
private theorem box30328_16_gram122_right_eq : splitChild? row30328Orientation.signs box30328_16_gram122_run0 0 0 5 7 (-185323202973695) true = box30328_16_gram122_right := by decide +kernel

private def box30328_16_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram122_left.bind (run row30328Orientation.signs 32 0x43b8a6b0b37031b792a671b0b3a0a672a3726072b07172a032a0ba70a67071a5a0726072a051a1b071b072b5b073a072b052b27171b0b3a072a0a37071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram123_run0 : Option (Grid 12) := box30328_16_gram123_run0Rows.map Grid.ofRows
private theorem box30328_16_gram123_run0_eq : (box30328_16_gram122_left.bind (run row30328Orientation.signs 32 0x43b8a6b0b37031b792a671b0b3a0a672a3726072b07172a032a0ba70a67071a5a0726072a051a1b071b072b5b073a072b052b27171b0b3a072a0a37071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75)) = box30328_16_gram123_run0 := by decide +kernel

private def box30328_16_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram123_run0.bind (run row30328Orientation.signs 8 0x43b8a6b0b37031b792a671b0b3a0a672))).map Grid.toRows)
private def box30328_16_gram123_run32 : Option (Grid 12) := box30328_16_gram123_run32Rows.map Grid.ofRows
private theorem box30328_16_gram123_run32_eq : (box30328_16_gram123_run0.bind (run row30328Orientation.signs 8 0x43b8a6b0b37031b792a671b0b3a0a672)) = box30328_16_gram123_run32 := by decide +kernel

private theorem box30328_16_gram123_run : box30328_16_gram122_left.bind (run row30328Orientation.signs 40 0x43b8a6b0b37031b792a671b0b3a0a672a3726072b07172a032a0ba70a67071a5a0726072a051a1b071b072b5b073a072b052b27171b0b3a072a0a37071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75) = box30328_16_gram123_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x43b8a6b0b37031b792a671b0b3a0a672a3726072b07172a032a0ba70a67071a5a0726072a051a1b071b072b5b073a072b052b27171b0b3a072a0a37071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75 box30328_16_gram123_run0_eq (box30328_16_gram123_run32_eq)

private def box30328_16_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram123_run32 0 0 0 7 (79948863757263) false).map Grid.toRows)
private def box30328_16_gram123_left : Option (Grid 12) := box30328_16_gram123_leftRows.map Grid.ofRows
private theorem box30328_16_gram123_left_eq : splitChild? row30328Orientation.signs box30328_16_gram123_run32 0 0 0 7 (79948863757263) false = box30328_16_gram123_left := by decide +kernel

private def box30328_16_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram123_run32 0 0 0 7 (79948863757263) true).map Grid.toRows)
private def box30328_16_gram123_right : Option (Grid 12) := box30328_16_gram123_rightRows.map Grid.ofRows
private theorem box30328_16_gram123_right_eq : splitChild? row30328Orientation.signs box30328_16_gram123_run32 0 0 0 7 (79948863757263) true = box30328_16_gram123_right := by decide +kernel

private def box30328_16_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram123_left.bind (run row30328Orientation.signs 32 0x71966194918497a29872917261728732643187b076b097a03170813061a963b882b680b692a6865390a2a672637291726172a07260726052a6b076b065b0a1b071b097a0b2a072a0321053b792a690a2a672a0726072b071a6b071b072a0ba70b370a270b1703170))).map Grid.toRows)
private def box30328_16_gram124_run0 : Option (Grid 12) := box30328_16_gram124_run0Rows.map Grid.ofRows
private theorem box30328_16_gram124_run0_eq : (box30328_16_gram123_left.bind (run row30328Orientation.signs 32 0x71966194918497a29872917261728732643187b076b097a03170813061a963b882b680b692a6865390a2a672637291726172a07260726052a6b076b065b0a1b071b097a0b2a072a0321053b792a690a2a672a0726072b071a6b071b072a0ba70b370a270b1703170)) = box30328_16_gram124_run0 := by decide +kernel

private def box30328_16_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram124_run0.bind (run row30328Orientation.signs 20 0x71966194918497a29872917261728732643187b076b097a03170813061a963b882b680b692a68653))).map Grid.toRows)
private def box30328_16_gram124_run32 : Option (Grid 12) := box30328_16_gram124_run32Rows.map Grid.ofRows
private theorem box30328_16_gram124_run32_eq : (box30328_16_gram124_run0.bind (run row30328Orientation.signs 20 0x71966194918497a29872917261728732643187b076b097a03170813061a963b882b680b692a68653)) = box30328_16_gram124_run32 := by decide +kernel

private theorem box30328_16_gram124_run : box30328_16_gram123_left.bind (run row30328Orientation.signs 52 0x71966194918497a29872917261728732643187b076b097a03170813061a963b882b680b692a6865390a2a672637291726172a07260726052a6b076b065b0a1b071b097a0b2a072a0321053b792a690a2a672a0726072b071a6b071b072a0ba70b370a270b1703170) = box30328_16_gram124_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x71966194918497a29872917261728732643187b076b097a03170813061a963b882b680b692a6865390a2a672637291726172a07260726052a6b076b065b0a1b071b097a0b2a072a0321053b792a690a2a672a0726072b071a6b071b072a0ba70b370a270b1703170 box30328_16_gram124_run0_eq (box30328_16_gram124_run32_eq)

def box30328_16_gram124 : Tree 12 := .close 52 0x71966194918497a29872917261728732643187b076b097a03170813061a963b882b680b692a6865390a2a672637291726172a07260726052a6b076b065b0a1b071b097a0b2a072a0321053b792a690a2a672a0726072b071a6b071b072a0ba70b370a270b1703170
private theorem box30328_16_gram124_checked : box30328_16_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram123_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram124_run (by decide +kernel)

private def box30328_16_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram123_right.bind (run row30328Orientation.signs 2 0x53b73170))).map Grid.toRows)
private def box30328_16_gram125_run0 : Option (Grid 12) := box30328_16_gram125_run0Rows.map Grid.ofRows
private theorem box30328_16_gram125_run0_eq : (box30328_16_gram123_right.bind (run row30328Orientation.signs 2 0x53b73170)) = box30328_16_gram125_run0 := by decide +kernel

private theorem box30328_16_gram125_run : box30328_16_gram123_right.bind (run row30328Orientation.signs 2 0x53b73170) = box30328_16_gram125_run0 :=
  box30328_16_gram125_run0_eq

private def box30328_16_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram125_run0 0 0 0 5 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram125_left : Option (Grid 12) := box30328_16_gram125_leftRows.map Grid.ofRows
private theorem box30328_16_gram125_left_eq : splitChild? row30328Orientation.signs box30328_16_gram125_run0 0 0 0 5 (126123127244601) false = box30328_16_gram125_left := by decide +kernel

private def box30328_16_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram125_run0 0 0 0 5 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram125_right : Option (Grid 12) := box30328_16_gram125_rightRows.map Grid.ofRows
private theorem box30328_16_gram125_right_eq : splitChild? row30328Orientation.signs box30328_16_gram125_run0 0 0 0 5 (126123127244601) true = box30328_16_gram125_right := by decide +kernel

private def box30328_16_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram125_left.bind (run row30328Orientation.signs 32 0x42a34263438263727632643164a963b84296827686538253637261728732a6326532a43272a063b843b882b692a64296865364a963b8a43242714231a6b065b071b0b250b4107410421086ba92a6a853a253a3726372a0726072b0714031a6b071b072a0ba70ba50532031203210b052a0512150))).map Grid.toRows)
private def box30328_16_gram126_run0 : Option (Grid 12) := box30328_16_gram126_run0Rows.map Grid.ofRows
private theorem box30328_16_gram126_run0_eq : (box30328_16_gram125_left.bind (run row30328Orientation.signs 32 0x42a34263438263727632643164a963b84296827686538253637261728732a6326532a43272a063b843b882b692a64296865364a963b8a43242714231a6b065b071b0b250b4107410421086ba92a6a853a253a3726372a0726072b0714031a6b071b072a0ba70ba50532031203210b052a0512150)) = box30328_16_gram126_run0 := by decide +kernel

private def box30328_16_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram126_run0.bind (run row30328Orientation.signs 26 0x42a34263438263727632643164a963b84296827686538253637261728732a6326532a43272a063b843b882b692a64296865364a9))).map Grid.toRows)
private def box30328_16_gram126_run32 : Option (Grid 12) := box30328_16_gram126_run32Rows.map Grid.ofRows
private theorem box30328_16_gram126_run32_eq : (box30328_16_gram126_run0.bind (run row30328Orientation.signs 26 0x42a34263438263727632643164a963b84296827686538253637261728732a6326532a43272a063b843b882b692a64296865364a9)) = box30328_16_gram126_run32 := by decide +kernel

private theorem box30328_16_gram126_run : box30328_16_gram125_left.bind (run row30328Orientation.signs 58 0x42a34263438263727632643164a963b84296827686538253637261728732a6326532a43272a063b843b882b692a64296865364a963b8a43242714231a6b065b071b0b250b4107410421086ba92a6a853a253a3726372a0726072b0714031a6b071b072a0ba70ba50532031203210b052a0512150) = box30328_16_gram126_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x42a34263438263727632643164a963b84296827686538253637261728732a6326532a43272a063b843b882b692a64296865364a963b8a43242714231a6b065b071b0b250b4107410421086ba92a6a853a253a3726372a0726072b0714031a6b071b072a0ba70ba50532031203210b052a0512150 box30328_16_gram126_run0_eq (box30328_16_gram126_run32_eq)

def box30328_16_gram126 : Tree 12 := .close 58 0x42a34263438263727632643164a963b84296827686538253637261728732a6326532a43272a063b843b882b692a64296865364a963b8a43242714231a6b065b071b0b250b4107410421086ba92a6a853a253a3726372a0726072b0714031a6b071b072a0ba70ba50532031203210b052a0512150
private theorem box30328_16_gram126_checked : box30328_16_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram125_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram126_run (by decide +kernel)

private def box30328_16_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram125_right.bind (run row30328Orientation.signs 26 0x92a6a253a3726072a6b072a086baa853a253a372a0726072b071a6b071b072a0ba5053b7ba70b3703210b052a05165a021505310))).map Grid.toRows)
private def box30328_16_gram127_run0 : Option (Grid 12) := box30328_16_gram127_run0Rows.map Grid.ofRows
private theorem box30328_16_gram127_run0_eq : (box30328_16_gram125_right.bind (run row30328Orientation.signs 26 0x92a6a253a3726072a6b072a086baa853a253a372a0726072b071a6b071b072a0ba5053b7ba70b3703210b052a05165a021505310)) = box30328_16_gram127_run0 := by decide +kernel

private theorem box30328_16_gram127_run : box30328_16_gram125_right.bind (run row30328Orientation.signs 26 0x92a6a253a3726072a6b072a086baa853a253a372a0726072b071a6b071b072a0ba5053b7ba70b3703210b052a05165a021505310) = box30328_16_gram127_run0 :=
  box30328_16_gram127_run0_eq

private def box30328_16_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram127_run0 0 0 5 7 (-196125645660569) false).map Grid.toRows)
private def box30328_16_gram127_left : Option (Grid 12) := box30328_16_gram127_leftRows.map Grid.ofRows
private theorem box30328_16_gram127_left_eq : splitChild? row30328Orientation.signs box30328_16_gram127_run0 0 0 5 7 (-196125645660569) false = box30328_16_gram127_left := by decide +kernel

private def box30328_16_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram127_run0 0 0 5 7 (-196125645660569) true).map Grid.toRows)
private def box30328_16_gram127_right : Option (Grid 12) := box30328_16_gram127_rightRows.map Grid.ofRows
private theorem box30328_16_gram127_right_eq : splitChild? row30328Orientation.signs box30328_16_gram127_run0 0 0 5 7 (-196125645660569) true = box30328_16_gram127_right := by decide +kernel

private def box30328_16_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram127_left.bind (run row30328Orientation.signs 32 0x6321316061a963b891848653987263729172817261728762605287326532a6b072a05310321063b882b692a665838653a253825397a2a672a37263726072a6b065b0a1b071b072a03170823063b853b772b5a0b571a5b0a5ba7580738753))).map Grid.toRows)
private def box30328_16_gram128_run0 : Option (Grid 12) := box30328_16_gram128_run0Rows.map Grid.ofRows
private theorem box30328_16_gram128_run0_eq : (box30328_16_gram127_left.bind (run row30328Orientation.signs 32 0x6321316061a963b891848653987263729172817261728762605287326532a6b072a05310321063b882b692a665838653a253825397a2a672a37263726072a6b065b0a1b071b072a03170823063b853b772b5a0b571a5b0a5ba7580738753)) = box30328_16_gram128_run0 := by decide +kernel

private def box30328_16_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram128_run0.bind (run row30328Orientation.signs 15 0x6321316061a963b891848653987263729172817261728762605287326532))).map Grid.toRows)
private def box30328_16_gram128_run32 : Option (Grid 12) := box30328_16_gram128_run32Rows.map Grid.ofRows
private theorem box30328_16_gram128_run32_eq : (box30328_16_gram128_run0.bind (run row30328Orientation.signs 15 0x6321316061a963b891848653987263729172817261728762605287326532)) = box30328_16_gram128_run32 := by decide +kernel

private theorem box30328_16_gram128_run : box30328_16_gram127_left.bind (run row30328Orientation.signs 47 0x6321316061a963b891848653987263729172817261728762605287326532a6b072a05310321063b882b692a665838653a253825397a2a672a37263726072a6b065b0a1b071b072a03170823063b853b772b5a0b571a5b0a5ba7580738753) = box30328_16_gram128_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x6321316061a963b891848653987263729172817261728762605287326532a6b072a05310321063b882b692a665838653a253825397a2a672a37263726072a6b065b0a1b071b072a03170823063b853b772b5a0b571a5b0a5ba7580738753 box30328_16_gram128_run0_eq (box30328_16_gram128_run32_eq)

def box30328_16_gram128 : Tree 12 := .close 47 0x6321316061a963b891848653987263729172817261728762605287326532a6b072a05310321063b882b692a665838653a253825397a2a672a37263726072a6b065b0a1b071b072a03170823063b853b772b5a0b571a5b0a5ba7580738753
private theorem box30328_16_gram128_checked : box30328_16_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram127_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram128_run (by decide +kernel)

private def box30328_16_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram127_right.bind (run row30328Orientation.signs 20 0x658385635362635265325310321063b8658386536572637265b0317086ba53b7b0a772b571a5ba75))).map Grid.toRows)
private def box30328_16_gram129_run0 : Option (Grid 12) := box30328_16_gram129_run0Rows.map Grid.ofRows
private theorem box30328_16_gram129_run0_eq : (box30328_16_gram127_right.bind (run row30328Orientation.signs 20 0x658385635362635265325310321063b8658386536572637265b0317086ba53b7b0a772b571a5ba75)) = box30328_16_gram129_run0 := by decide +kernel

private theorem box30328_16_gram129_run : box30328_16_gram127_right.bind (run row30328Orientation.signs 20 0x658385635362635265325310321063b8658386536572637265b0317086ba53b7b0a772b571a5ba75) = box30328_16_gram129_run0 :=
  box30328_16_gram129_run0_eq

def box30328_16_gram129 : Tree 12 := .close 20 0x658385635362635265325310321063b8658386536572637265b0317086ba53b7b0a772b571a5ba75
private theorem box30328_16_gram129_checked : box30328_16_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram127_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram129_run (by decide +kernel)

def box30328_16_gram127 : Tree 12 := .split 26 0x92a6a253a3726072a6b072a086baa853a253a372a0726072b071a6b071b072a0ba5053b7ba70b3703210b052a05165a021505310 5 7 (-196125645660569) box30328_16_gram128 box30328_16_gram129
private theorem box30328_16_gram127_checked : box30328_16_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram127_run box30328_16_gram127_left_eq box30328_16_gram127_right_eq box30328_16_gram128_checked box30328_16_gram129_checked

def box30328_16_gram125 : Tree 12 := .split 2 0x53b73170 0 5 (126123127244601) box30328_16_gram126 box30328_16_gram127
private theorem box30328_16_gram125_checked : box30328_16_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram123_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram125_run box30328_16_gram125_left_eq box30328_16_gram125_right_eq box30328_16_gram126_checked box30328_16_gram127_checked

def box30328_16_gram123 : Tree 12 := .split 40 0x43b8a6b0b37031b792a671b0b3a0a672a3726072b07172a032a0ba70a67071a5a0726072a051a1b071b072b5b073a072b052b27171b0b3a072a0a37071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75 0 7 (79948863757263) box30328_16_gram124 box30328_16_gram125
private theorem box30328_16_gram123_checked : box30328_16_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram122_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram123_run box30328_16_gram123_left_eq box30328_16_gram123_right_eq box30328_16_gram124_checked box30328_16_gram125_checked

private def box30328_16_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram122_right.bind (run row30328Orientation.signs 32 0x8563637253627632653232a05376638565838653a372637286b176b065b053a072a032a053b7a3726172a0726072b07171b0b3a072a032a0a270b17072b571a5a372b052b271b071a0513270a1207210b0a771a5a172a072a0517120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_16_gram130_run0 : Option (Grid 12) := box30328_16_gram130_run0Rows.map Grid.ofRows
private theorem box30328_16_gram130_run0_eq : (box30328_16_gram122_right.bind (run row30328Orientation.signs 32 0x8563637253627632653232a05376638565838653a372637286b176b065b053a072a032a053b7a3726172a0726072b07171b0b3a072a032a0a270b17072b571a5a372b052b271b071a0513270a1207210b0a771a5a172a072a0517120721072b5b2a571a5ba75)) = box30328_16_gram130_run0 := by decide +kernel

private def box30328_16_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram130_run0.bind (run row30328Orientation.signs 19 0x8563637253627632653232a05376638565838653a372637286b176b065b053a072a032a053b7))).map Grid.toRows)
private def box30328_16_gram130_run32 : Option (Grid 12) := box30328_16_gram130_run32Rows.map Grid.ofRows
private theorem box30328_16_gram130_run32_eq : (box30328_16_gram130_run0.bind (run row30328Orientation.signs 19 0x8563637253627632653232a05376638565838653a372637286b176b065b053a072a032a053b7)) = box30328_16_gram130_run32 := by decide +kernel

private theorem box30328_16_gram130_run : box30328_16_gram122_right.bind (run row30328Orientation.signs 51 0x8563637253627632653232a05376638565838653a372637286b176b065b053a072a032a053b7a3726172a0726072b07171b0b3a072a032a0a270b17072b571a5a372b052b271b071a0513270a1207210b0a771a5a172a072a0517120721072b5b2a571a5ba75) = box30328_16_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x8563637253627632653232a05376638565838653a372637286b176b065b053a072a032a053b7a3726172a0726072b07171b0b3a072a032a0a270b17072b571a5a372b052b271b071a0513270a1207210b0a771a5a172a072a0517120721072b5b2a571a5ba75 box30328_16_gram130_run0_eq (box30328_16_gram130_run32_eq)

def box30328_16_gram130 : Tree 12 := .close 51 0x8563637253627632653232a05376638565838653a372637286b176b065b053a072a032a053b7a3726172a0726072b07171b0b3a072a032a0a270b17072b571a5a372b052b271b071a0513270a1207210b0a771a5a172a072a0517120721072b5b2a571a5ba75
private theorem box30328_16_gram130_checked : box30328_16_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram122_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram130_run (by decide +kernel)

def box30328_16_gram122 : Tree 12 := .split 1 0x2150 5 7 (-185323202973695) box30328_16_gram123 box30328_16_gram130
private theorem box30328_16_gram122_checked : box30328_16_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram121_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram122_run box30328_16_gram122_left_eq box30328_16_gram122_right_eq box30328_16_gram123_checked box30328_16_gram130_checked

private def box30328_16_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram121_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_16_gram131_run0 : Option (Grid 12) := box30328_16_gram131_run0Rows.map Grid.ofRows
private theorem box30328_16_gram131_run0_eq : (box30328_16_gram121_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_16_gram131_run0 := by decide +kernel

private theorem box30328_16_gram131_run : box30328_16_gram121_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_16_gram131_run0 :=
  box30328_16_gram131_run0_eq

private def box30328_16_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram131_run0 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram131_left : Option (Grid 12) := box30328_16_gram131_leftRows.map Grid.ofRows
private theorem box30328_16_gram131_left_eq : splitChild? row30328Orientation.signs box30328_16_gram131_run0 0 0 5 7 (-185323202973695) false = box30328_16_gram131_left := by decide +kernel

private def box30328_16_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram131_run0 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram131_right : Option (Grid 12) := box30328_16_gram131_rightRows.map Grid.ofRows
private theorem box30328_16_gram131_right_eq : splitChild? row30328Orientation.signs box30328_16_gram131_run0 0 0 5 7 (-185323202973695) true = box30328_16_gram131_right := by decide +kernel

private def box30328_16_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram131_left.bind (run row30328Orientation.signs 19 0xa372607272a032a072b571a5a051a1b071b0b2a0a370a0b571a5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram132_run0 : Option (Grid 12) := box30328_16_gram132_run0Rows.map Grid.ofRows
private theorem box30328_16_gram132_run0_eq : (box30328_16_gram131_left.bind (run row30328Orientation.signs 19 0xa372607272a032a072b571a5a051a1b071b0b2a0a370a0b571a5b0a5b052a051a1b5b2a5ba75)) = box30328_16_gram132_run0 := by decide +kernel

private theorem box30328_16_gram132_run : box30328_16_gram131_left.bind (run row30328Orientation.signs 19 0xa372607272a032a072b571a5a051a1b071b0b2a0a370a0b571a5b0a5b052a051a1b5b2a5ba75) = box30328_16_gram132_run0 :=
  box30328_16_gram132_run0_eq

private def box30328_16_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram132_run0 0 0 0 5 (149210258988269) false).map Grid.toRows)
private def box30328_16_gram132_left : Option (Grid 12) := box30328_16_gram132_leftRows.map Grid.ofRows
private theorem box30328_16_gram132_left_eq : splitChild? row30328Orientation.signs box30328_16_gram132_run0 0 0 0 5 (149210258988269) false = box30328_16_gram132_left := by decide +kernel

private def box30328_16_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram132_run0 0 0 0 5 (149210258988269) true).map Grid.toRows)
private def box30328_16_gram132_right : Option (Grid 12) := box30328_16_gram132_rightRows.map Grid.ofRows
private theorem box30328_16_gram132_right_eq : splitChild? row30328Orientation.signs box30328_16_gram132_run0 0 0 0 5 (149210258988269) true = box30328_16_gram132_right := by decide +kernel

private def box30328_16_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram132_left.bind (run row30328Orientation.signs 32 0x86baa853a372637232a0a37232a05310a372a6b065b0317053b731b7607271b065a072a032a0b370ba50a8b5a0b5b0a5a672a372a6b0b3a072a032a0ba70a0b5b0a5a372b052a05132a02150))).map Grid.toRows)
private def box30328_16_gram133_run0 : Option (Grid 12) := box30328_16_gram133_run0Rows.map Grid.ofRows
private theorem box30328_16_gram133_run0_eq : (box30328_16_gram132_left.bind (run row30328Orientation.signs 32 0x86baa853a372637232a0a37232a05310a372a6b065b0317053b731b7607271b065a072a032a0b370ba50a8b5a0b5b0a5a672a372a6b0b3a072a032a0ba70a0b5b0a5a372b052a05132a02150)) = box30328_16_gram133_run0 := by decide +kernel

private def box30328_16_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram133_run0.bind (run row30328Orientation.signs 6 0x86baa853a372637232a0a372))).map Grid.toRows)
private def box30328_16_gram133_run32 : Option (Grid 12) := box30328_16_gram133_run32Rows.map Grid.ofRows
private theorem box30328_16_gram133_run32_eq : (box30328_16_gram133_run0.bind (run row30328Orientation.signs 6 0x86baa853a372637232a0a372)) = box30328_16_gram133_run32 := by decide +kernel

private theorem box30328_16_gram133_run : box30328_16_gram132_left.bind (run row30328Orientation.signs 38 0x86baa853a372637232a0a37232a05310a372a6b065b0317053b731b7607271b065a072a032a0b370ba50a8b5a0b5b0a5a672a372a6b0b3a072a032a0ba70a0b5b0a5a372b052a05132a02150) = box30328_16_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x86baa853a372637232a0a37232a05310a372a6b065b0317053b731b7607271b065a072a032a0b370ba50a8b5a0b5b0a5a672a372a6b0b3a072a032a0ba70a0b5b0a5a372b052a05132a02150 box30328_16_gram133_run0_eq (box30328_16_gram133_run32_eq)

private def box30328_16_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram133_run32 0 0 0 7 (79948863757263) false).map Grid.toRows)
private def box30328_16_gram133_left : Option (Grid 12) := box30328_16_gram133_leftRows.map Grid.ofRows
private theorem box30328_16_gram133_left_eq : splitChild? row30328Orientation.signs box30328_16_gram133_run32 0 0 0 7 (79948863757263) false = box30328_16_gram133_left := by decide +kernel

private def box30328_16_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram133_run32 0 0 0 7 (79948863757263) true).map Grid.toRows)
private def box30328_16_gram133_right : Option (Grid 12) := box30328_16_gram133_rightRows.map Grid.ofRows
private theorem box30328_16_gram133_right_eq : splitChild? row30328Orientation.signs box30328_16_gram133_run32 0 0 0 7 (79948863757263) true = box30328_16_gram133_right := by decide +kernel

private def box30328_16_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram133_left.bind (run row30328Orientation.signs 32 0x9184987291728172873287b097a072a082b680b692a6807387538653a25390a2a672a3726372a6b076b065b071b0b2a072a0a250b1505310321053b790a792a6a0b5b0a56072a6b072a0ba70b3703170))).map Grid.toRows)
private def box30328_16_gram134_run0 : Option (Grid 12) := box30328_16_gram134_run0Rows.map Grid.ofRows
private theorem box30328_16_gram134_run0_eq : (box30328_16_gram133_left.bind (run row30328Orientation.signs 32 0x9184987291728172873287b097a072a082b680b692a6807387538653a25390a2a672a3726372a6b076b065b071b0b2a072a0a250b1505310321053b790a792a6a0b5b0a56072a6b072a0ba70b3703170)) = box30328_16_gram134_run0 := by decide +kernel

private def box30328_16_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram134_run0.bind (run row30328Orientation.signs 8 0x9184987291728172873287b097a072a0))).map Grid.toRows)
private def box30328_16_gram134_run32 : Option (Grid 12) := box30328_16_gram134_run32Rows.map Grid.ofRows
private theorem box30328_16_gram134_run32_eq : (box30328_16_gram134_run0.bind (run row30328Orientation.signs 8 0x9184987291728172873287b097a072a0)) = box30328_16_gram134_run32 := by decide +kernel

private theorem box30328_16_gram134_run : box30328_16_gram133_left.bind (run row30328Orientation.signs 40 0x9184987291728172873287b097a072a082b680b692a6807387538653a25390a2a672a3726372a6b076b065b071b0b2a072a0a250b1505310321053b790a792a6a0b5b0a56072a6b072a0ba70b3703170) = box30328_16_gram134_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x9184987291728172873287b097a072a082b680b692a6807387538653a25390a2a672a3726372a6b076b065b071b0b2a072a0a250b1505310321053b790a792a6a0b5b0a56072a6b072a0ba70b3703170 box30328_16_gram134_run0_eq (box30328_16_gram134_run32_eq)

def box30328_16_gram134 : Tree 12 := .close 40 0x9184987291728172873287b097a072a082b680b692a6807387538653a25390a2a672a3726372a6b076b065b071b0b2a072a0a250b1505310321053b790a792a6a0b5b0a56072a6b072a0ba70b3703170
private theorem box30328_16_gram134_checked : box30328_16_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram133_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram134_run (by decide +kernel)

private def box30328_16_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram133_right.bind (run row30328Orientation.signs 32 0x61a99184987291726172a6328730813063b882b6807397a2867287628052873282b692a68653a2538253a37286a072a063b8867382738073a8538753a253a3725310321063b853b787b3b37063703170))).map Grid.toRows)
private def box30328_16_gram135_run0 : Option (Grid 12) := box30328_16_gram135_run0Rows.map Grid.ofRows
private theorem box30328_16_gram135_run0_eq : (box30328_16_gram133_right.bind (run row30328Orientation.signs 32 0x61a99184987291726172a6328730813063b882b6807397a2867287628052873282b692a68653a2538253a37286a072a063b8867382738073a8538753a253a3725310321063b853b787b3b37063703170)) = box30328_16_gram135_run0 := by decide +kernel

private def box30328_16_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram135_run0.bind (run row30328Orientation.signs 8 0x61a99184987291726172a63287308130))).map Grid.toRows)
private def box30328_16_gram135_run32 : Option (Grid 12) := box30328_16_gram135_run32Rows.map Grid.ofRows
private theorem box30328_16_gram135_run32_eq : (box30328_16_gram135_run0.bind (run row30328Orientation.signs 8 0x61a99184987291726172a63287308130)) = box30328_16_gram135_run32 := by decide +kernel

private theorem box30328_16_gram135_run : box30328_16_gram133_right.bind (run row30328Orientation.signs 40 0x61a99184987291726172a6328730813063b882b6807397a2867287628052873282b692a68653a2538253a37286a072a063b8867382738073a8538753a253a3725310321063b853b787b3b37063703170) = box30328_16_gram135_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x61a99184987291726172a6328730813063b882b6807397a2867287628052873282b692a68653a2538253a37286a072a063b8867382738073a8538753a253a3725310321063b853b787b3b37063703170 box30328_16_gram135_run0_eq (box30328_16_gram135_run32_eq)

def box30328_16_gram135 : Tree 12 := .close 40 0x61a99184987291726172a6328730813063b882b6807397a2867287628052873282b692a68653a2538253a37286a072a063b8867382738073a8538753a253a3725310321063b853b787b3b37063703170
private theorem box30328_16_gram135_checked : box30328_16_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram133_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram135_run (by decide +kernel)

def box30328_16_gram133 : Tree 12 := .split 38 0x86baa853a372637232a0a37232a05310a372a6b065b0317053b731b7607271b065a072a032a0b370ba50a8b5a0b5b0a5a672a372a6b0b3a072a032a0ba70a0b5b0a5a372b052a05132a02150 0 7 (79948863757263) box30328_16_gram134 box30328_16_gram135
private theorem box30328_16_gram133_checked : box30328_16_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram132_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram133_run box30328_16_gram133_left_eq box30328_16_gram133_right_eq box30328_16_gram134_checked box30328_16_gram135_checked

private def box30328_16_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram132_right.bind (run row30328Orientation.signs 27 0x32a0a3726072b052b2a072a032a0a0b5b0a565b2a3726372b052a051a1b071b0b3a0b2a032a0a0b5b0a5a372b052b271a05132a02150))).map Grid.toRows)
private def box30328_16_gram136_run0 : Option (Grid 12) := box30328_16_gram136_run0Rows.map Grid.ofRows
private theorem box30328_16_gram136_run0_eq : (box30328_16_gram132_right.bind (run row30328Orientation.signs 27 0x32a0a3726072b052b2a072a032a0a0b5b0a565b2a3726372b052a051a1b071b0b3a0b2a032a0a0b5b0a5a372b052b271a05132a02150)) = box30328_16_gram136_run0 := by decide +kernel

private theorem box30328_16_gram136_run : box30328_16_gram132_right.bind (run row30328Orientation.signs 27 0x32a0a3726072b052b2a072a032a0a0b5b0a565b2a3726372b052a051a1b071b0b3a0b2a032a0a0b5b0a5a372b052b271a05132a02150) = box30328_16_gram136_run0 :=
  box30328_16_gram136_run0_eq

private def box30328_16_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram136_run0 0 0 0 7 (79948863757263) false).map Grid.toRows)
private def box30328_16_gram136_left : Option (Grid 12) := box30328_16_gram136_leftRows.map Grid.ofRows
private theorem box30328_16_gram136_left_eq : splitChild? row30328Orientation.signs box30328_16_gram136_run0 0 0 0 7 (79948863757263) false = box30328_16_gram136_left := by decide +kernel

private def box30328_16_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram136_run0 0 0 0 7 (79948863757263) true).map Grid.toRows)
private def box30328_16_gram136_right : Option (Grid 12) := box30328_16_gram136_rightRows.map Grid.ofRows
private theorem box30328_16_gram136_right_eq : splitChild? row30328Orientation.signs box30328_16_gram136_run0 0 0 0 7 (79948863757263) true = box30328_16_gram136_right := by decide +kernel

private def box30328_16_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram136_left.bind (run row30328Orientation.signs 32 0x91849872917281728762873271b072a032a082b68653a253825397a2a37263b892a6867382738753a253a051a6b065b0a1b072a0a37063705310321053b7a0b5b0a5a6726072ba70b37031703120))).map Grid.toRows)
private def box30328_16_gram137_run0 : Option (Grid 12) := box30328_16_gram137_run0Rows.map Grid.ofRows
private theorem box30328_16_gram137_run0_eq : (box30328_16_gram136_left.bind (run row30328Orientation.signs 32 0x91849872917281728762873271b072a032a082b68653a253825397a2a37263b892a6867382738753a253a051a6b065b0a1b072a0a37063705310321053b7a0b5b0a5a6726072ba70b37031703120)) = box30328_16_gram137_run0 := by decide +kernel

private def box30328_16_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram137_run0.bind (run row30328Orientation.signs 7 0x91849872917281728762873271b0))).map Grid.toRows)
private def box30328_16_gram137_run32 : Option (Grid 12) := box30328_16_gram137_run32Rows.map Grid.ofRows
private theorem box30328_16_gram137_run32_eq : (box30328_16_gram137_run0.bind (run row30328Orientation.signs 7 0x91849872917281728762873271b0)) = box30328_16_gram137_run32 := by decide +kernel

private theorem box30328_16_gram137_run : box30328_16_gram136_left.bind (run row30328Orientation.signs 39 0x91849872917281728762873271b072a032a082b68653a253825397a2a37263b892a6867382738753a253a051a6b065b0a1b072a0a37063705310321053b7a0b5b0a5a6726072ba70b37031703120) = box30328_16_gram137_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x91849872917281728762873271b072a032a082b68653a253825397a2a37263b892a6867382738753a253a051a6b065b0a1b072a0a37063705310321053b7a0b5b0a5a6726072ba70b37031703120 box30328_16_gram137_run0_eq (box30328_16_gram137_run32_eq)

def box30328_16_gram137 : Tree 12 := .close 39 0x91849872917281728762873271b072a032a082b68653a253825397a2a37263b892a6867382738753a253a051a6b065b0a1b072a0a37063705310321053b7a0b5b0a5a6726072ba70b37031703120
private theorem box30328_16_gram137_checked : box30328_16_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram136_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram137_run (by decide +kernel)

private def box30328_16_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram136_right.bind (run row30328Orientation.signs 30 0x80738052875082b686728052873282b68653825365b086708230531063b853b787b38673807387536372607232a0b370a37063705370317072503120))).map Grid.toRows)
private def box30328_16_gram138_run0 : Option (Grid 12) := box30328_16_gram138_run0Rows.map Grid.ofRows
private theorem box30328_16_gram138_run0_eq : (box30328_16_gram136_right.bind (run row30328Orientation.signs 30 0x80738052875082b686728052873282b68653825365b086708230531063b853b787b38673807387536372607232a0b370a37063705370317072503120)) = box30328_16_gram138_run0 := by decide +kernel

private theorem box30328_16_gram138_run : box30328_16_gram136_right.bind (run row30328Orientation.signs 30 0x80738052875082b686728052873282b68653825365b086708230531063b853b787b38673807387536372607232a0b370a37063705370317072503120) = box30328_16_gram138_run0 :=
  box30328_16_gram138_run0_eq

def box30328_16_gram138 : Tree 12 := .close 30 0x80738052875082b686728052873282b68653825365b086708230531063b853b787b38673807387536372607232a0b370a37063705370317072503120
private theorem box30328_16_gram138_checked : box30328_16_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram136_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram138_run (by decide +kernel)

def box30328_16_gram136 : Tree 12 := .split 27 0x32a0a3726072b052b2a072a032a0a0b5b0a565b2a3726372b052a051a1b071b0b3a0b2a032a0a0b5b0a5a372b052b271a05132a02150 0 7 (79948863757263) box30328_16_gram137 box30328_16_gram138
private theorem box30328_16_gram136_checked : box30328_16_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram132_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram136_run box30328_16_gram136_left_eq box30328_16_gram136_right_eq box30328_16_gram137_checked box30328_16_gram138_checked

def box30328_16_gram132 : Tree 12 := .split 19 0xa372607272a032a072b571a5a051a1b071b0b2a0a370a0b571a5b0a5b052a051a1b5b2a5ba75 0 5 (149210258988269) box30328_16_gram133 box30328_16_gram136
private theorem box30328_16_gram132_checked : box30328_16_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram131_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram132_run box30328_16_gram132_left_eq box30328_16_gram132_right_eq box30328_16_gram133_checked box30328_16_gram136_checked

private def box30328_16_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram131_right.bind (run row30328Orientation.signs 32 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b78765a6726572a372a0726072b071a05165b0a1b071b065a072a032a0ba70b3703170a3723172a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a072b571a5a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a072b052a051a1b0b2a072a0b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram139_run0 : Option (Grid 12) := box30328_16_gram139_run0Rows.map Grid.ofRows
private theorem box30328_16_gram139_run0_eq : (box30328_16_gram131_right.bind (run row30328Orientation.signs 32 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b78765a6726572a372a0726072b071a05165b0a1b071b065a072a032a0ba70b3703170a3723172a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a072b571a5a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a072b052a051a1b0b2a072a0b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_16_gram139_run0 := by decide +kernel

private def box30328_16_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram139_run0.bind (run row30328Orientation.signs 32 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b78765a6726572a372a0726072b071a05165b0a1b071b065a072a032a0ba70b3703170a3723172a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a072b5))).map Grid.toRows)
private def box30328_16_gram139_run32 : Option (Grid 12) := box30328_16_gram139_run32Rows.map Grid.ofRows
private theorem box30328_16_gram139_run32_eq : (box30328_16_gram139_run0.bind (run row30328Orientation.signs 32 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b78765a6726572a372a0726072b071a05165b0a1b071b065a072a032a0ba70b3703170a3723172a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a072b5)) = box30328_16_gram139_run32 := by decide +kernel

private def box30328_16_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram139_run32.bind (run row30328Orientation.signs 32 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b7))).map Grid.toRows)
private def box30328_16_gram139_run64 : Option (Grid 12) := box30328_16_gram139_run64Rows.map Grid.ofRows
private theorem box30328_16_gram139_run64_eq : (box30328_16_gram139_run32.bind (run row30328Orientation.signs 32 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b7)) = box30328_16_gram139_run64 := by decide +kernel

private def box30328_16_gram139_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram139_run64.bind (run row30328Orientation.signs 8 0x32767685638572856573865353828732))).map Grid.toRows)
private def box30328_16_gram139_run96 : Option (Grid 12) := box30328_16_gram139_run96Rows.map Grid.ofRows
private theorem box30328_16_gram139_run96_eq : (box30328_16_gram139_run64.bind (run row30328Orientation.signs 8 0x32767685638572856573865353828732)) = box30328_16_gram139_run96 := by decide +kernel

private theorem box30328_16_gram139_run : box30328_16_gram131_right.bind (run row30328Orientation.signs 104 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b78765a6726572a372a0726072b071a05165b0a1b071b065a072a032a0ba70b3703170a3723172a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a072b571a5a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a072b052a051a1b0b2a072a0b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_16_gram139_run96 :=
  run_from_eq row30328Orientation.signs 32 72 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b78765a6726572a372a0726072b071a05165b0a1b071b065a072a032a0ba70b3703170a3723172a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a072b571a5a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a072b052a051a1b0b2a072a0b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75 box30328_16_gram139_run0_eq (run_from_eq row30328Orientation.signs 32 40 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b78765a6726572a372a0726072b071a05165b0a1b071b065a072a032a0ba70b3703170a3723172a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a072b5 box30328_16_gram139_run32_eq (run_from_eq row30328Orientation.signs 32 8 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b7 box30328_16_gram139_run64_eq (box30328_16_gram139_run96_eq)))

def box30328_16_gram139 : Tree 12 := .close 104 0x327676856385728565738653538287328532653263b8658782768275827386538732653287b032a0873063b882b680b6865363b88673a372637263b8876565b086a072a032a08073a8535310a8b753b78765a6726572a372a0726072b071a05165b0a1b071b065a072a032a0ba70b3703170a3723172a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a072b571a5a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a072b052a051a1b0b2a072a0b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75
private theorem box30328_16_gram139_checked : box30328_16_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram131_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram139_run (by decide +kernel)

def box30328_16_gram131 : Tree 12 := .split 3 0xb052a0512150 5 7 (-185323202973695) box30328_16_gram132 box30328_16_gram139
private theorem box30328_16_gram131_checked : box30328_16_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram121_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram131_run box30328_16_gram131_left_eq box30328_16_gram131_right_eq box30328_16_gram132_checked box30328_16_gram139_checked

def box30328_16_gram121 : Tree 12 := .split 0 0x0 0 5 (137666693116435) box30328_16_gram122 box30328_16_gram131
theorem box30328_16_gram121_checked : box30328_16_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram120_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram121_run box30328_16_gram121_left_eq box30328_16_gram121_right_eq box30328_16_gram122_checked box30328_16_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
