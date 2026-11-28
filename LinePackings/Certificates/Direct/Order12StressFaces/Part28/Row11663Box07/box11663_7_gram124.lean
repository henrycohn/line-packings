module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.Bounds

/-! # Gram checks for row 11663 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_7_gram124_run : box11663_7_gram118_right.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram118_right :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram118_right

private def box11663_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram118_right 0 0 8 11 (-69182799113855) false).map Grid.toRows)
private def box11663_7_gram124_left : Option (Grid 12) := box11663_7_gram124_leftRows.map Grid.ofRows
private theorem box11663_7_gram124_left_eq : splitChild? row11663Orientation.signs box11663_7_gram118_right 0 0 8 11 (-69182799113855) false = box11663_7_gram124_left := by decide +kernel

private def box11663_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram118_right 0 0 8 11 (-69182799113855) true).map Grid.toRows)
private def box11663_7_gram124_right : Option (Grid 12) := box11663_7_gram124_rightRows.map Grid.ofRows
private theorem box11663_7_gram124_right_eq : splitChild? row11663Orientation.signs box11663_7_gram118_right 0 0 8 11 (-69182799113855) true = box11663_7_gram124_right := by decide +kernel

private def box11663_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram124_left.bind (run row11663Orientation.signs 6 0xba73b3a7ba7396b8a3b8b863))).map Grid.toRows)
private def box11663_7_gram125_run0 : Option (Grid 12) := box11663_7_gram125_run0Rows.map Grid.ofRows
private theorem box11663_7_gram125_run0_eq : (box11663_7_gram124_left.bind (run row11663Orientation.signs 6 0xba73b3a7ba7396b8a3b8b863)) = box11663_7_gram125_run0 := by decide +kernel

private theorem box11663_7_gram125_run : box11663_7_gram124_left.bind (run row11663Orientation.signs 6 0xba73b3a7ba7396b8a3b8b863) = box11663_7_gram125_run0 :=
  box11663_7_gram125_run0_eq

private def box11663_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram125_run0 0 0 0 11 (169868133004790) false).map Grid.toRows)
private def box11663_7_gram125_left : Option (Grid 12) := box11663_7_gram125_leftRows.map Grid.ofRows
private theorem box11663_7_gram125_left_eq : splitChild? row11663Orientation.signs box11663_7_gram125_run0 0 0 0 11 (169868133004790) false = box11663_7_gram125_left := by decide +kernel

private def box11663_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram125_run0 0 0 0 11 (169868133004790) true).map Grid.toRows)
private def box11663_7_gram125_right : Option (Grid 12) := box11663_7_gram125_rightRows.map Grid.ofRows
private theorem box11663_7_gram125_right_eq : splitChild? row11663Orientation.signs box11663_7_gram125_run0 0 0 0 11 (169868133004790) true = box11663_7_gram125_right := by decide +kernel

private def box11663_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram125_left.bind (run row11663Orientation.signs 4 0x91baa18381b3b130))).map Grid.toRows)
private def box11663_7_gram126_run0 : Option (Grid 12) := box11663_7_gram126_run0Rows.map Grid.ofRows
private theorem box11663_7_gram126_run0_eq : (box11663_7_gram125_left.bind (run row11663Orientation.signs 4 0x91baa18381b3b130)) = box11663_7_gram126_run0 := by decide +kernel

private theorem box11663_7_gram126_run : box11663_7_gram125_left.bind (run row11663Orientation.signs 4 0x91baa18381b3b130) = box11663_7_gram126_run0 :=
  box11663_7_gram126_run0_eq

private def box11663_7_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram126_run0 0 0 3 11 (139127144999664) false).map Grid.toRows)
private def box11663_7_gram126_left : Option (Grid 12) := box11663_7_gram126_leftRows.map Grid.ofRows
private theorem box11663_7_gram126_left_eq : splitChild? row11663Orientation.signs box11663_7_gram126_run0 0 0 3 11 (139127144999664) false = box11663_7_gram126_left := by decide +kernel

private def box11663_7_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram126_run0 0 0 3 11 (139127144999664) true).map Grid.toRows)
private def box11663_7_gram126_right : Option (Grid 12) := box11663_7_gram126_rightRows.map Grid.ofRows
private theorem box11663_7_gram126_right_eq : splitChild? row11663Orientation.signs box11663_7_gram126_run0 0 0 3 11 (139127144999664) true = box11663_7_gram126_right := by decide +kernel

private def box11663_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram126_left.bind (run row11663Orientation.signs 5 0x619876b381b360b3b130))).map Grid.toRows)
private def box11663_7_gram127_run0 : Option (Grid 12) := box11663_7_gram127_run0Rows.map Grid.ofRows
private theorem box11663_7_gram127_run0_eq : (box11663_7_gram126_left.bind (run row11663Orientation.signs 5 0x619876b381b360b3b130)) = box11663_7_gram127_run0 := by decide +kernel

private theorem box11663_7_gram127_run : box11663_7_gram126_left.bind (run row11663Orientation.signs 5 0x619876b381b360b3b130) = box11663_7_gram127_run0 :=
  box11663_7_gram127_run0_eq

private def box11663_7_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram127_run0 0 0 8 11 (-89832660962689) false).map Grid.toRows)
private def box11663_7_gram127_left : Option (Grid 12) := box11663_7_gram127_leftRows.map Grid.ofRows
private theorem box11663_7_gram127_left_eq : splitChild? row11663Orientation.signs box11663_7_gram127_run0 0 0 8 11 (-89832660962689) false = box11663_7_gram127_left := by decide +kernel

private def box11663_7_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram127_run0 0 0 8 11 (-89832660962689) true).map Grid.toRows)
private def box11663_7_gram127_right : Option (Grid 12) := box11663_7_gram127_rightRows.map Grid.ofRows
private theorem box11663_7_gram127_right_eq : splitChild? row11663Orientation.signs box11663_7_gram127_run0 0 0 8 11 (-89832660962689) true = box11663_7_gram127_right := by decide +kernel

private def box11663_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram127_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_7_gram128_run0 : Option (Grid 12) := box11663_7_gram128_run0Rows.map Grid.ofRows
private theorem box11663_7_gram128_run0_eq : (box11663_7_gram127_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_7_gram128_run0 := by decide +kernel

private theorem box11663_7_gram128_run : box11663_7_gram127_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_7_gram128_run0 :=
  box11663_7_gram128_run0_eq

def box11663_7_gram128 : Tree 12 := .close 1 0xb083
private theorem box11663_7_gram128_checked : box11663_7_gram128.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram127_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram128_run (by decide +kernel)

private def box11663_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram127_right.bind (run row11663Orientation.signs 23 0x64934391b263913232b061302130b263926332b0b26332b0b26332b0b26332b060b892b6b26332b064b996b893b8))).map Grid.toRows)
private def box11663_7_gram129_run0 : Option (Grid 12) := box11663_7_gram129_run0Rows.map Grid.ofRows
private theorem box11663_7_gram129_run0_eq : (box11663_7_gram127_right.bind (run row11663Orientation.signs 23 0x64934391b263913232b061302130b263926332b0b26332b0b26332b0b26332b060b892b6b26332b064b996b893b8)) = box11663_7_gram129_run0 := by decide +kernel

private theorem box11663_7_gram129_run : box11663_7_gram127_right.bind (run row11663Orientation.signs 23 0x64934391b263913232b061302130b263926332b0b26332b0b26332b0b26332b060b892b6b26332b064b996b893b8) = box11663_7_gram129_run0 :=
  box11663_7_gram129_run0_eq

private def box11663_7_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram129_run0 0 0 0 11 (151430514310197) false).map Grid.toRows)
private def box11663_7_gram129_left : Option (Grid 12) := box11663_7_gram129_leftRows.map Grid.ofRows
private theorem box11663_7_gram129_left_eq : splitChild? row11663Orientation.signs box11663_7_gram129_run0 0 0 0 11 (151430514310197) false = box11663_7_gram129_left := by decide +kernel

private def box11663_7_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram129_run0 0 0 0 11 (151430514310197) true).map Grid.toRows)
private def box11663_7_gram129_right : Option (Grid 12) := box11663_7_gram129_rightRows.map Grid.ofRows
private theorem box11663_7_gram129_right_eq : splitChild? row11663Orientation.signs box11663_7_gram129_run0 0 0 0 11 (151430514310197) true = box11663_7_gram129_right := by decide +kernel

private def box11663_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram129_left.bind (run row11663Orientation.signs 32 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b143615341904140317521432132b09380b4306430813021304310421090b853a780b6b28672b36493429371632163406364326132603276b140317521432182b072b032b09380213090b680b6b28642a551946493a2934293a07392637163216361326032436182b032b093806130213091b861b890b860b890b680b6b28681b370b37263603282b032b0b130))).map Grid.toRows)
private def box11663_7_gram130_run0 : Option (Grid 12) := box11663_7_gram130_run0Rows.map Grid.ofRows
private theorem box11663_7_gram130_run0_eq : (box11663_7_gram129_left.bind (run row11663Orientation.signs 32 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b143615341904140317521432132b09380b4306430813021304310421090b853a780b6b28672b36493429371632163406364326132603276b140317521432182b072b032b09380213090b680b6b28642a551946493a2934293a07392637163216361326032436182b032b093806130213091b861b890b860b890b680b6b28681b370b37263603282b032b0b130)) = box11663_7_gram130_run0 := by decide +kernel

private def box11663_7_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram130_run0.bind (run row11663Orientation.signs 32 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b143615341904140317521432132b09380b4306430813021304310421090b853a780b6b28672b36493429371632163406364326132603276b140317521432182b072b032b09380213090b680b6))).map Grid.toRows)
private def box11663_7_gram130_run32 : Option (Grid 12) := box11663_7_gram130_run32Rows.map Grid.ofRows
private theorem box11663_7_gram130_run32_eq : (box11663_7_gram130_run0.bind (run row11663Orientation.signs 32 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b143615341904140317521432132b09380b4306430813021304310421090b853a780b6b28672b36493429371632163406364326132603276b140317521432182b072b032b09380213090b680b6)) = box11663_7_gram130_run32 := by decide +kernel

private def box11663_7_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram130_run32.bind (run row11663Orientation.signs 32 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b1436153419041403175214321))).map Grid.toRows)
private def box11663_7_gram130_run64 : Option (Grid 12) := box11663_7_gram130_run64Rows.map Grid.ofRows
private theorem box11663_7_gram130_run64_eq : (box11663_7_gram130_run32.bind (run row11663Orientation.signs 32 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b1436153419041403175214321)) = box11663_7_gram130_run64 := by decide +kernel

private def box11663_7_gram130_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram130_run64.bind (run row11663Orientation.signs 9 0x40a5a495a09550945064a483956364539543))).map Grid.toRows)
private def box11663_7_gram130_run96 : Option (Grid 12) := box11663_7_gram130_run96Rows.map Grid.ofRows
private theorem box11663_7_gram130_run96_eq : (box11663_7_gram130_run64.bind (run row11663Orientation.signs 9 0x40a5a495a09550945064a483956364539543)) = box11663_7_gram130_run96 := by decide +kernel

private theorem box11663_7_gram130_run : box11663_7_gram129_left.bind (run row11663Orientation.signs 105 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b143615341904140317521432132b09380b4306430813021304310421090b853a780b6b28672b36493429371632163406364326132603276b140317521432182b072b032b09380213090b680b6b28642a551946493a2934293a07392637163216361326032436182b032b093806130213091b861b890b860b890b680b6b28681b370b37263603282b032b0b130) = box11663_7_gram130_run96 :=
  run_from_eq row11663Orientation.signs 32 73 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b143615341904140317521432132b09380b4306430813021304310421090b853a780b6b28672b36493429371632163406364326132603276b140317521432182b072b032b09380213090b680b6b28642a551946493a2934293a07392637163216361326032436182b032b093806130213091b861b890b860b890b680b6b28681b370b37263603282b032b0b130 box11663_7_gram130_run0_eq (run_from_eq row11663Orientation.signs 32 41 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b143615341904140317521432132b09380b4306430813021304310421090b853a780b6b28672b36493429371632163406364326132603276b140317521432182b072b032b09380213090b680b6 box11663_7_gram130_run32_eq (run_from_eq row11663Orientation.signs 32 9 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b1436153419041403175214321 box11663_7_gram130_run64_eq (box11663_7_gram130_run96_eq)))

def box11663_7_gram130 : Tree 12 := .close 105 0x40a5a495a09550945064a4839563645395436543a092506250426532a07143619041843140319380431084b961b853a753646493a183426371634063653264326132603276b143615341904140317521432132b09380b4306430813021304310421090b853a780b6b28672b36493429371632163406364326132603276b140317521432182b072b032b09380213090b680b6b28642a551946493a2934293a07392637163216361326032436182b032b093806130213091b861b890b860b890b680b6b28681b370b37263603282b032b0b130
private theorem box11663_7_gram130_checked : box11663_7_gram130.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram129_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram130_run (by decide +kernel)

private def box11663_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram129_right.bind (run row11663Orientation.signs 32 0x219491544263516342536543534295326532436153419321432132b06430b230421061b853a792b6b286b376519464934293216381326132603276b14361823140317521432132b0213091b861b892b6b28642a551946493a2934293218372637163643291328132613276b14361823132b0b28081306130213061b821b860b8619892b682b680b642a581b3a293b263926371636132603232b0b230b130))).map Grid.toRows)
private def box11663_7_gram131_run0 : Option (Grid 12) := box11663_7_gram131_run0Rows.map Grid.ofRows
private theorem box11663_7_gram131_run0_eq : (box11663_7_gram129_right.bind (run row11663Orientation.signs 32 0x219491544263516342536543534295326532436153419321432132b06430b230421061b853a792b6b286b376519464934293216381326132603276b14361823140317521432132b0213091b861b892b6b28642a551946493a2934293218372637163643291328132613276b14361823132b0b28081306130213061b821b860b8619892b682b680b642a581b3a293b263926371636132603232b0b230b130)) = box11663_7_gram131_run0 := by decide +kernel

private def box11663_7_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram131_run0.bind (run row11663Orientation.signs 32 0x219491544263516342536543534295326532436153419321432132b06430b230421061b853a792b6b286b376519464934293216381326132603276b14361823140317521432132b0213091b861b892b6b28642a551946493a29342932183))).map Grid.toRows)
private def box11663_7_gram131_run32 : Option (Grid 12) := box11663_7_gram131_run32Rows.map Grid.ofRows
private theorem box11663_7_gram131_run32_eq : (box11663_7_gram131_run0.bind (run row11663Orientation.signs 32 0x219491544263516342536543534295326532436153419321432132b06430b230421061b853a792b6b286b376519464934293216381326132603276b14361823140317521432132b0213091b861b892b6b28642a551946493a29342932183)) = box11663_7_gram131_run32 := by decide +kernel

private def box11663_7_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram131_run32.bind (run row11663Orientation.signs 15 0x219491544263516342536543534295326532436153419321432132b06430))).map Grid.toRows)
private def box11663_7_gram131_run64 : Option (Grid 12) := box11663_7_gram131_run64Rows.map Grid.ofRows
private theorem box11663_7_gram131_run64_eq : (box11663_7_gram131_run32.bind (run row11663Orientation.signs 15 0x219491544263516342536543534295326532436153419321432132b06430)) = box11663_7_gram131_run64 := by decide +kernel

private theorem box11663_7_gram131_run : box11663_7_gram129_right.bind (run row11663Orientation.signs 79 0x219491544263516342536543534295326532436153419321432132b06430b230421061b853a792b6b286b376519464934293216381326132603276b14361823140317521432132b0213091b861b892b6b28642a551946493a2934293218372637163643291328132613276b14361823132b0b28081306130213061b821b860b8619892b682b680b642a581b3a293b263926371636132603232b0b230b130) = box11663_7_gram131_run64 :=
  run_from_eq row11663Orientation.signs 32 47 0x219491544263516342536543534295326532436153419321432132b06430b230421061b853a792b6b286b376519464934293216381326132603276b14361823140317521432132b0213091b861b892b6b28642a551946493a2934293218372637163643291328132613276b14361823132b0b28081306130213061b821b860b8619892b682b680b642a581b3a293b263926371636132603232b0b230b130 box11663_7_gram131_run0_eq (run_from_eq row11663Orientation.signs 32 15 0x219491544263516342536543534295326532436153419321432132b06430b230421061b853a792b6b286b376519464934293216381326132603276b14361823140317521432132b0213091b861b892b6b28642a551946493a29342932183 box11663_7_gram131_run32_eq (box11663_7_gram131_run64_eq))

def box11663_7_gram131 : Tree 12 := .close 79 0x219491544263516342536543534295326532436153419321432132b06430b230421061b853a792b6b286b376519464934293216381326132603276b14361823140317521432132b0213091b861b892b6b28642a551946493a2934293218372637163643291328132613276b14361823132b0b28081306130213061b821b860b8619892b682b680b642a581b3a293b263926371636132603232b0b230b130
private theorem box11663_7_gram131_checked : box11663_7_gram131.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram129_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram131_run (by decide +kernel)

def box11663_7_gram129 : Tree 12 := .split 23 0x64934391b263913232b061302130b263926332b0b26332b0b26332b0b26332b060b892b6b26332b064b996b893b8 0 11 (151430514310197) box11663_7_gram130 box11663_7_gram131
private theorem box11663_7_gram129_checked : box11663_7_gram129.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram127_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram129_run box11663_7_gram129_left_eq box11663_7_gram129_right_eq box11663_7_gram130_checked box11663_7_gram131_checked

def box11663_7_gram127 : Tree 12 := .split 5 0x619876b381b360b3b130 8 11 (-89832660962689) box11663_7_gram128 box11663_7_gram129
private theorem box11663_7_gram127_checked : box11663_7_gram127.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram126_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram127_run box11663_7_gram127_left_eq box11663_7_gram127_right_eq box11663_7_gram128_checked box11663_7_gram129_checked

private def box11663_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram126_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_7_gram132_run0 : Option (Grid 12) := box11663_7_gram132_run0Rows.map Grid.ofRows
private theorem box11663_7_gram132_run0_eq : (box11663_7_gram126_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_7_gram132_run0 := by decide +kernel

private theorem box11663_7_gram132_run : box11663_7_gram126_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_7_gram132_run0 :=
  box11663_7_gram132_run0_eq

def box11663_7_gram132 : Tree 12 := .close 1 0xb083
private theorem box11663_7_gram132_checked : box11663_7_gram132.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram126_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram132_run (by decide +kernel)

def box11663_7_gram126 : Tree 12 := .split 4 0x91baa18381b3b130 3 11 (139127144999664) box11663_7_gram127 box11663_7_gram132
private theorem box11663_7_gram126_checked : box11663_7_gram126.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram125_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram126_run box11663_7_gram126_left_eq box11663_7_gram126_right_eq box11663_7_gram127_checked box11663_7_gram132_checked

private theorem box11663_7_gram133_run : box11663_7_gram125_right.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram125_right :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram125_right

private def box11663_7_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram125_right 0 0 3 11 (139127144999664) false).map Grid.toRows)
private def box11663_7_gram133_left : Option (Grid 12) := box11663_7_gram133_leftRows.map Grid.ofRows
private theorem box11663_7_gram133_left_eq : splitChild? row11663Orientation.signs box11663_7_gram125_right 0 0 3 11 (139127144999664) false = box11663_7_gram133_left := by decide +kernel

private def box11663_7_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram125_right 0 0 3 11 (139127144999664) true).map Grid.toRows)
private def box11663_7_gram133_right : Option (Grid 12) := box11663_7_gram133_rightRows.map Grid.ofRows
private theorem box11663_7_gram133_right_eq : splitChild? row11663Orientation.signs box11663_7_gram125_right 0 0 3 11 (139127144999664) true = box11663_7_gram133_right := by decide +kernel

private def box11663_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram133_left.bind (run row11663Orientation.signs 17 0x60826032823121303210218321303210218332b0213082b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_7_gram134_run0 : Option (Grid 12) := box11663_7_gram134_run0Rows.map Grid.ofRows
private theorem box11663_7_gram134_run0_eq : (box11663_7_gram133_left.bind (run row11663Orientation.signs 17 0x60826032823121303210218321303210218332b0213082b681b3b26332b0b230b130)) = box11663_7_gram134_run0 := by decide +kernel

private theorem box11663_7_gram134_run : box11663_7_gram133_left.bind (run row11663Orientation.signs 17 0x60826032823121303210218321303210218332b0213082b681b3b26332b0b230b130) = box11663_7_gram134_run0 :=
  box11663_7_gram134_run0_eq

def box11663_7_gram134 : Tree 12 := .close 17 0x60826032823121303210218321303210218332b0213082b681b3b26332b0b230b130
private theorem box11663_7_gram134_checked : box11663_7_gram134.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram133_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram134_run (by decide +kernel)

private def box11663_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram133_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_7_gram135_run0 : Option (Grid 12) := box11663_7_gram135_run0Rows.map Grid.ofRows
private theorem box11663_7_gram135_run0_eq : (box11663_7_gram133_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_7_gram135_run0 := by decide +kernel

private theorem box11663_7_gram135_run : box11663_7_gram133_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_7_gram135_run0 :=
  box11663_7_gram135_run0_eq

def box11663_7_gram135 : Tree 12 := .close 1 0xb083
private theorem box11663_7_gram135_checked : box11663_7_gram135.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram133_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram135_run (by decide +kernel)

def box11663_7_gram133 : Tree 12 := .split 0 0x0 3 11 (139127144999664) box11663_7_gram134 box11663_7_gram135
private theorem box11663_7_gram133_checked : box11663_7_gram133.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram125_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram133_run box11663_7_gram133_left_eq box11663_7_gram133_right_eq box11663_7_gram134_checked box11663_7_gram135_checked

def box11663_7_gram125 : Tree 12 := .split 6 0xba73b3a7ba7396b8a3b8b863 0 11 (169868133004790) box11663_7_gram126 box11663_7_gram133
private theorem box11663_7_gram125_checked : box11663_7_gram125.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram124_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram125_run box11663_7_gram125_left_eq box11663_7_gram125_right_eq box11663_7_gram126_checked box11663_7_gram133_checked

private def box11663_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram124_right.bind (run row11663Orientation.signs 10 0x96b8b89696b890b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_7_gram136_run0 : Option (Grid 12) := box11663_7_gram136_run0Rows.map Grid.ofRows
private theorem box11663_7_gram136_run0_eq : (box11663_7_gram124_right.bind (run row11663Orientation.signs 10 0x96b8b89696b890b8b89696b8b89696b8b89696b8)) = box11663_7_gram136_run0 := by decide +kernel

private theorem box11663_7_gram136_run : box11663_7_gram124_right.bind (run row11663Orientation.signs 10 0x96b8b89696b890b8b89696b8b89696b8b89696b8) = box11663_7_gram136_run0 :=
  box11663_7_gram136_run0_eq

private def box11663_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram136_run0 0 0 0 11 (169868133004790) false).map Grid.toRows)
private def box11663_7_gram136_left : Option (Grid 12) := box11663_7_gram136_leftRows.map Grid.ofRows
private theorem box11663_7_gram136_left_eq : splitChild? row11663Orientation.signs box11663_7_gram136_run0 0 0 0 11 (169868133004790) false = box11663_7_gram136_left := by decide +kernel

private def box11663_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram136_run0 0 0 0 11 (169868133004790) true).map Grid.toRows)
private def box11663_7_gram136_right : Option (Grid 12) := box11663_7_gram136_rightRows.map Grid.ofRows
private theorem box11663_7_gram136_right_eq : splitChild? row11663Orientation.signs box11663_7_gram136_run0 0 0 0 11 (169868133004790) true = box11663_7_gram136_right := by decide +kernel

private def box11663_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram136_left.bind (run row11663Orientation.signs 32 0x6130a3b893b890b860b880b6b89664937063a092603243613260613096b893b890b860b880b6b89664939263603243613260613096b893b860b892b680b6b8966493603243613260613064b996b893b860b880b6b89693866493a293603243913260913096b893b8a0b860b892b690b680b6b8966032326064b996b860b8609890b6b8966032))).map Grid.toRows)
private def box11663_7_gram137_run0 : Option (Grid 12) := box11663_7_gram137_run0Rows.map Grid.ofRows
private theorem box11663_7_gram137_run0_eq : (box11663_7_gram136_left.bind (run row11663Orientation.signs 32 0x6130a3b893b890b860b880b6b89664937063a092603243613260613096b893b890b860b880b6b89664939263603243613260613096b893b860b892b680b6b8966493603243613260613064b996b893b860b880b6b89693866493a293603243913260913096b893b8a0b860b892b690b680b6b8966032326064b996b860b8609890b6b8966032)) = box11663_7_gram137_run0 := by decide +kernel

private def box11663_7_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram137_run0.bind (run row11663Orientation.signs 32 0x6130a3b893b890b860b880b6b89664937063a092603243613260613096b893b890b860b880b6b89664939263603243613260613096b893b860b892b680b6b896649360324361))).map Grid.toRows)
private def box11663_7_gram137_run32 : Option (Grid 12) := box11663_7_gram137_run32Rows.map Grid.ofRows
private theorem box11663_7_gram137_run32_eq : (box11663_7_gram137_run0.bind (run row11663Orientation.signs 32 0x6130a3b893b890b860b880b6b89664937063a092603243613260613096b893b890b860b880b6b89664939263603243613260613096b893b860b892b680b6b896649360324361)) = box11663_7_gram137_run32 := by decide +kernel

private def box11663_7_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram137_run32.bind (run row11663Orientation.signs 3 0x6130a3b893b8))).map Grid.toRows)
private def box11663_7_gram137_run64 : Option (Grid 12) := box11663_7_gram137_run64Rows.map Grid.ofRows
private theorem box11663_7_gram137_run64_eq : (box11663_7_gram137_run32.bind (run row11663Orientation.signs 3 0x6130a3b893b8)) = box11663_7_gram137_run64 := by decide +kernel

private theorem box11663_7_gram137_run : box11663_7_gram136_left.bind (run row11663Orientation.signs 67 0x6130a3b893b890b860b880b6b89664937063a092603243613260613096b893b890b860b880b6b89664939263603243613260613096b893b860b892b680b6b8966493603243613260613064b996b893b860b880b6b89693866493a293603243913260913096b893b8a0b860b892b690b680b6b8966032326064b996b860b8609890b6b8966032) = box11663_7_gram137_run64 :=
  run_from_eq row11663Orientation.signs 32 35 0x6130a3b893b890b860b880b6b89664937063a092603243613260613096b893b890b860b880b6b89664939263603243613260613096b893b860b892b680b6b8966493603243613260613064b996b893b860b880b6b89693866493a293603243913260913096b893b8a0b860b892b690b680b6b8966032326064b996b860b8609890b6b8966032 box11663_7_gram137_run0_eq (run_from_eq row11663Orientation.signs 32 3 0x6130a3b893b890b860b880b6b89664937063a092603243613260613096b893b890b860b880b6b89664939263603243613260613096b893b860b892b680b6b896649360324361 box11663_7_gram137_run32_eq (box11663_7_gram137_run64_eq))

private def box11663_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram137_run64 0 0 3 11 (142908064752498) false).map Grid.toRows)
private def box11663_7_gram137_left : Option (Grid 12) := box11663_7_gram137_leftRows.map Grid.ofRows
private theorem box11663_7_gram137_left_eq : splitChild? row11663Orientation.signs box11663_7_gram137_run64 0 0 3 11 (142908064752498) false = box11663_7_gram137_left := by decide +kernel

private def box11663_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram137_run64 0 0 3 11 (142908064752498) true).map Grid.toRows)
private def box11663_7_gram137_right : Option (Grid 12) := box11663_7_gram137_rightRows.map Grid.ofRows
private theorem box11663_7_gram137_right_eq : splitChild? row11663Orientation.signs box11663_7_gram137_run64 0 0 3 11 (142908064752498) true = box11663_7_gram137_right := by decide +kernel

private def box11663_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram137_left.bind (run row11663Orientation.signs 6 0xa073403176b370b3ba734361))).map Grid.toRows)
private def box11663_7_gram138_run0 : Option (Grid 12) := box11663_7_gram138_run0Rows.map Grid.ofRows
private theorem box11663_7_gram138_run0_eq : (box11663_7_gram137_left.bind (run row11663Orientation.signs 6 0xa073403176b370b3ba734361)) = box11663_7_gram138_run0 := by decide +kernel

private theorem box11663_7_gram138_run : box11663_7_gram137_left.bind (run row11663Orientation.signs 6 0xa073403176b370b3ba734361) = box11663_7_gram138_run0 :=
  box11663_7_gram138_run0_eq

private def box11663_7_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram138_run0 0 0 0 11 (151430514310197) false).map Grid.toRows)
private def box11663_7_gram138_left : Option (Grid 12) := box11663_7_gram138_leftRows.map Grid.ofRows
private theorem box11663_7_gram138_left_eq : splitChild? row11663Orientation.signs box11663_7_gram138_run0 0 0 0 11 (151430514310197) false = box11663_7_gram138_left := by decide +kernel

private def box11663_7_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram138_run0 0 0 0 11 (151430514310197) true).map Grid.toRows)
private def box11663_7_gram138_right : Option (Grid 12) := box11663_7_gram138_rightRows.map Grid.ofRows
private theorem box11663_7_gram138_right_eq : splitChild? row11663Orientation.signs box11663_7_gram138_run0 0 0 0 11 (151430514310197) true = box11663_7_gram138_right := by decide +kernel

private def box11663_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram138_left.bind (run row11663Orientation.signs 32 0x63426432436132b0642061b8609890b680b6b286b37642a5a2546493a293926342634063a4526132603276b143619041403182b032b0a490938081302130431061b890b8609890b680b6b28642a56493a29342934093a073926371637063a0926132603276b1436182b032b0a490938081306130213064b961b890b86198609892b690b680b6b28681b370b3603282b032b0b4a0b260b130))).map Grid.toRows)
private def box11663_7_gram139_run0 : Option (Grid 12) := box11663_7_gram139_run0Rows.map Grid.ofRows
private theorem box11663_7_gram139_run0_eq : (box11663_7_gram138_left.bind (run row11663Orientation.signs 32 0x63426432436132b0642061b8609890b680b6b286b37642a5a2546493a293926342634063a4526132603276b143619041403182b032b0a490938081302130431061b890b8609890b680b6b28642a56493a29342934093a073926371637063a0926132603276b1436182b032b0a490938081306130213064b961b890b86198609892b690b680b6b28681b370b3603282b032b0b4a0b260b130)) = box11663_7_gram139_run0 := by decide +kernel

private def box11663_7_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram139_run0.bind (run row11663Orientation.signs 32 0x63426432436132b0642061b8609890b680b6b286b37642a5a2546493a293926342634063a4526132603276b143619041403182b032b0a490938081302130431061b890b8609890b680b6b28642a56493a29342934093a073))).map Grid.toRows)
private def box11663_7_gram139_run32 : Option (Grid 12) := box11663_7_gram139_run32Rows.map Grid.ofRows
private theorem box11663_7_gram139_run32_eq : (box11663_7_gram139_run0.bind (run row11663Orientation.signs 32 0x63426432436132b0642061b8609890b680b6b286b37642a5a2546493a293926342634063a4526132603276b143619041403182b032b0a490938081302130431061b890b8609890b680b6b28642a56493a29342934093a073)) = box11663_7_gram139_run32 := by decide +kernel

private def box11663_7_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram139_run32.bind (run row11663Orientation.signs 12 0x63426432436132b0642061b8609890b680b6b286b37642a5))).map Grid.toRows)
private def box11663_7_gram139_run64 : Option (Grid 12) := box11663_7_gram139_run64Rows.map Grid.ofRows
private theorem box11663_7_gram139_run64_eq : (box11663_7_gram139_run32.bind (run row11663Orientation.signs 12 0x63426432436132b0642061b8609890b680b6b286b37642a5)) = box11663_7_gram139_run64 := by decide +kernel

private theorem box11663_7_gram139_run : box11663_7_gram138_left.bind (run row11663Orientation.signs 76 0x63426432436132b0642061b8609890b680b6b286b37642a5a2546493a293926342634063a4526132603276b143619041403182b032b0a490938081302130431061b890b8609890b680b6b28642a56493a29342934093a073926371637063a0926132603276b1436182b032b0a490938081306130213064b961b890b86198609892b690b680b6b28681b370b3603282b032b0b4a0b260b130) = box11663_7_gram139_run64 :=
  run_from_eq row11663Orientation.signs 32 44 0x63426432436132b0642061b8609890b680b6b286b37642a5a2546493a293926342634063a4526132603276b143619041403182b032b0a490938081302130431061b890b8609890b680b6b28642a56493a29342934093a073926371637063a0926132603276b1436182b032b0a490938081306130213064b961b890b86198609892b690b680b6b28681b370b3603282b032b0b4a0b260b130 box11663_7_gram139_run0_eq (run_from_eq row11663Orientation.signs 32 12 0x63426432436132b0642061b8609890b680b6b286b37642a5a2546493a293926342634063a4526132603276b143619041403182b032b0a490938081302130431061b890b8609890b680b6b28642a56493a29342934093a073 box11663_7_gram139_run32_eq (box11663_7_gram139_run64_eq))

def box11663_7_gram139 : Tree 12 := .close 76 0x63426432436132b0642061b8609890b680b6b286b37642a5a2546493a293926342634063a4526132603276b143619041403182b032b0a490938081302130431061b890b8609890b680b6b28642a56493a29342934093a073926371637063a0926132603276b1436182b032b0a490938081306130213064b961b890b86198609892b690b680b6b28681b370b3603282b032b0b4a0b260b130
private theorem box11663_7_gram139_checked : box11663_7_gram139.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram138_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram139_run (by decide +kernel)

private def box11663_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram138_right.bind (run row11663Orientation.signs 32 0x63426432436132b0b260b230642061b86098b37642a5649376b1436140314021a490a29093808130213061b890b892b690b680b664934293a08392637163a09261326032436132b09380b26081306130213090b860b890b680b681b39263603232b0b260b230b130))).map Grid.toRows)
private def box11663_7_gram140_run0 : Option (Grid 12) := box11663_7_gram140_run0Rows.map Grid.ofRows
private theorem box11663_7_gram140_run0_eq : (box11663_7_gram138_right.bind (run row11663Orientation.signs 32 0x63426432436132b0b260b230642061b86098b37642a5649376b1436140314021a490a29093808130213061b890b892b690b680b664934293a08392637163a09261326032436132b09380b26081306130213090b860b890b680b681b39263603232b0b260b230b130)) = box11663_7_gram140_run0 := by decide +kernel

private def box11663_7_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram140_run0.bind (run row11663Orientation.signs 20 0x63426432436132b0b260b230642061b86098b37642a5649376b1436140314021a490a29093808130))).map Grid.toRows)
private def box11663_7_gram140_run32 : Option (Grid 12) := box11663_7_gram140_run32Rows.map Grid.ofRows
private theorem box11663_7_gram140_run32_eq : (box11663_7_gram140_run0.bind (run row11663Orientation.signs 20 0x63426432436132b0b260b230642061b86098b37642a5649376b1436140314021a490a29093808130)) = box11663_7_gram140_run32 := by decide +kernel

private theorem box11663_7_gram140_run : box11663_7_gram138_right.bind (run row11663Orientation.signs 52 0x63426432436132b0b260b230642061b86098b37642a5649376b1436140314021a490a29093808130213061b890b892b690b680b664934293a08392637163a09261326032436132b09380b26081306130213090b860b890b680b681b39263603232b0b260b230b130) = box11663_7_gram140_run32 :=
  run_from_eq row11663Orientation.signs 32 20 0x63426432436132b0b260b230642061b86098b37642a5649376b1436140314021a490a29093808130213061b890b892b690b680b664934293a08392637163a09261326032436132b09380b26081306130213090b860b890b680b681b39263603232b0b260b230b130 box11663_7_gram140_run0_eq (box11663_7_gram140_run32_eq)

def box11663_7_gram140 : Tree 12 := .close 52 0x63426432436132b0b260b230642061b86098b37642a5649376b1436140314021a490a29093808130213061b890b892b690b680b664934293a08392637163a09261326032436132b09380b26081306130213090b860b890b680b681b39263603232b0b260b230b130
private theorem box11663_7_gram140_checked : box11663_7_gram140.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram138_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram140_run (by decide +kernel)

def box11663_7_gram138 : Tree 12 := .split 6 0xa073403176b370b3ba734361 0 11 (151430514310197) box11663_7_gram139 box11663_7_gram140
private theorem box11663_7_gram138_checked : box11663_7_gram138.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram137_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram138_run box11663_7_gram138_left_eq box11663_7_gram138_right_eq box11663_7_gram139_checked box11663_7_gram140_checked

private def box11663_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram137_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_7_gram141_run0 : Option (Grid 12) := box11663_7_gram141_run0Rows.map Grid.ofRows
private theorem box11663_7_gram141_run0_eq : (box11663_7_gram137_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_7_gram141_run0 := by decide +kernel

private theorem box11663_7_gram141_run : box11663_7_gram137_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_7_gram141_run0 :=
  box11663_7_gram141_run0_eq

def box11663_7_gram141 : Tree 12 := .close 1 0xb083
private theorem box11663_7_gram141_checked : box11663_7_gram141.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram137_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram141_run (by decide +kernel)

def box11663_7_gram137 : Tree 12 := .split 67 0x6130a3b893b890b860b880b6b89664937063a092603243613260613096b893b890b860b880b6b89664939263603243613260613096b893b860b892b680b6b8966493603243613260613064b996b893b860b880b6b89693866493a293603243913260913096b893b8a0b860b892b690b680b6b8966032326064b996b860b8609890b6b8966032 3 11 (142908064752498) box11663_7_gram138 box11663_7_gram141
private theorem box11663_7_gram137_checked : box11663_7_gram137.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram136_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram137_run box11663_7_gram137_left_eq box11663_7_gram137_right_eq box11663_7_gram138_checked box11663_7_gram141_checked

private def box11663_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram136_right.bind (run row11663Orientation.signs 5 0xb89664b996b893b8b896))).map Grid.toRows)
private def box11663_7_gram142_run0 : Option (Grid 12) := box11663_7_gram142_run0Rows.map Grid.ofRows
private theorem box11663_7_gram142_run0_eq : (box11663_7_gram136_right.bind (run row11663Orientation.signs 5 0xb89664b996b893b8b896)) = box11663_7_gram142_run0 := by decide +kernel

private theorem box11663_7_gram142_run : box11663_7_gram136_right.bind (run row11663Orientation.signs 5 0xb89664b996b893b8b896) = box11663_7_gram142_run0 :=
  box11663_7_gram142_run0_eq

private def box11663_7_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram142_run0 0 0 3 11 (142908064752498) false).map Grid.toRows)
private def box11663_7_gram142_left : Option (Grid 12) := box11663_7_gram142_leftRows.map Grid.ofRows
private theorem box11663_7_gram142_left_eq : splitChild? row11663Orientation.signs box11663_7_gram142_run0 0 0 3 11 (142908064752498) false = box11663_7_gram142_left := by decide +kernel

private def box11663_7_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram142_run0 0 0 3 11 (142908064752498) true).map Grid.toRows)
private def box11663_7_gram142_right : Option (Grid 12) := box11663_7_gram142_rightRows.map Grid.ofRows
private theorem box11663_7_gram142_right_eq : splitChild? row11663Orientation.signs box11663_7_gram142_run0 0 0 3 11 (142908064752498) true = box11663_7_gram142_right := by decide +kernel

private def box11663_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram142_left.bind (run row11663Orientation.signs 13 0x913292b632b0b280213082b672b676b381b3b26332b0b230b130))).map Grid.toRows)
private def box11663_7_gram143_run0 : Option (Grid 12) := box11663_7_gram143_run0Rows.map Grid.ofRows
private theorem box11663_7_gram143_run0_eq : (box11663_7_gram142_left.bind (run row11663Orientation.signs 13 0x913292b632b0b280213082b672b676b381b3b26332b0b230b130)) = box11663_7_gram143_run0 := by decide +kernel

private theorem box11663_7_gram143_run : box11663_7_gram142_left.bind (run row11663Orientation.signs 13 0x913292b632b0b280213082b672b676b381b3b26332b0b230b130) = box11663_7_gram143_run0 :=
  box11663_7_gram143_run0_eq

private def box11663_7_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram143_run0 0 0 0 11 (188305751699383) false).map Grid.toRows)
private def box11663_7_gram143_left : Option (Grid 12) := box11663_7_gram143_leftRows.map Grid.ofRows
private theorem box11663_7_gram143_left_eq : splitChild? row11663Orientation.signs box11663_7_gram143_run0 0 0 0 11 (188305751699383) false = box11663_7_gram143_left := by decide +kernel

private def box11663_7_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram143_run0 0 0 0 11 (188305751699383) true).map Grid.toRows)
private def box11663_7_gram143_right : Option (Grid 12) := box11663_7_gram143_rightRows.map Grid.ofRows
private theorem box11663_7_gram143_right_eq : splitChild? row11663Orientation.signs box11663_7_gram143_run0 0 0 0 11 (188305751699383) true = box11663_7_gram143_right := by decide +kernel

private def box11663_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram143_left.bind (run row11663Orientation.signs 32 0x54323241432121802130321053a780b642a5a4934293a2832183a392938281324361823175219321713061302130321061b860b8619892b680b670b6519472b370b36493218360b2913281326032439182b072b032b0b280b1302130))).map Grid.toRows)
private def box11663_7_gram144_run0 : Option (Grid 12) := box11663_7_gram144_run0Rows.map Grid.ofRows
private theorem box11663_7_gram144_run0_eq : (box11663_7_gram143_left.bind (run row11663Orientation.signs 32 0x54323241432121802130321053a780b642a5a4934293a2832183a392938281324361823175219321713061302130321061b860b8619892b680b670b6519472b370b36493218360b2913281326032439182b072b032b0b280b1302130)) = box11663_7_gram144_run0 := by decide +kernel

private def box11663_7_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram144_run0.bind (run row11663Orientation.signs 14 0x54323241432121802130321053a780b642a5a4934293a2832183a392))).map Grid.toRows)
private def box11663_7_gram144_run32 : Option (Grid 12) := box11663_7_gram144_run32Rows.map Grid.ofRows
private theorem box11663_7_gram144_run32_eq : (box11663_7_gram144_run0.bind (run row11663Orientation.signs 14 0x54323241432121802130321053a780b642a5a4934293a2832183a392)) = box11663_7_gram144_run32 := by decide +kernel

private theorem box11663_7_gram144_run : box11663_7_gram143_left.bind (run row11663Orientation.signs 46 0x54323241432121802130321053a780b642a5a4934293a2832183a392938281324361823175219321713061302130321061b860b8619892b680b670b6519472b370b36493218360b2913281326032439182b072b032b0b280b1302130) = box11663_7_gram144_run32 :=
  run_from_eq row11663Orientation.signs 32 14 0x54323241432121802130321053a780b642a5a4934293a2832183a392938281324361823175219321713061302130321061b860b8619892b680b670b6519472b370b36493218360b2913281326032439182b072b032b0b280b1302130 box11663_7_gram144_run0_eq (box11663_7_gram144_run32_eq)

def box11663_7_gram144 : Tree 12 := .close 46 0x54323241432121802130321053a780b642a5a4934293a2832183a392938281324361823175219321713061302130321061b860b8619892b680b670b6519472b370b36493218360b2913281326032439182b072b032b0b280b1302130
private theorem box11663_7_gram144_checked : box11663_7_gram144.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram143_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram144_run (by decide +kernel)

private def box11663_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram143_right.bind (run row11663Orientation.signs 8 0x312021b832b782b672b6b26332b0b230))).map Grid.toRows)
private def box11663_7_gram145_run0 : Option (Grid 12) := box11663_7_gram145_run0Rows.map Grid.ofRows
private theorem box11663_7_gram145_run0_eq : (box11663_7_gram143_right.bind (run row11663Orientation.signs 8 0x312021b832b782b672b6b26332b0b230)) = box11663_7_gram145_run0 := by decide +kernel

private theorem box11663_7_gram145_run : box11663_7_gram143_right.bind (run row11663Orientation.signs 8 0x312021b832b782b672b6b26332b0b230) = box11663_7_gram145_run0 :=
  box11663_7_gram145_run0_eq

def box11663_7_gram145 : Tree 12 := .close 8 0x312021b832b782b672b6b26332b0b230
private theorem box11663_7_gram145_checked : box11663_7_gram145.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram143_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram145_run (by decide +kernel)

def box11663_7_gram143 : Tree 12 := .split 13 0x913292b632b0b280213082b672b676b381b3b26332b0b230b130 0 11 (188305751699383) box11663_7_gram144 box11663_7_gram145
private theorem box11663_7_gram143_checked : box11663_7_gram143.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram142_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram143_run box11663_7_gram143_left_eq box11663_7_gram143_right_eq box11663_7_gram144_checked box11663_7_gram145_checked

private def box11663_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram142_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_7_gram146_run0 : Option (Grid 12) := box11663_7_gram146_run0Rows.map Grid.ofRows
private theorem box11663_7_gram146_run0_eq : (box11663_7_gram142_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_7_gram146_run0 := by decide +kernel

private theorem box11663_7_gram146_run : box11663_7_gram142_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_7_gram146_run0 :=
  box11663_7_gram146_run0_eq

def box11663_7_gram146 : Tree 12 := .close 1 0x63b7
private theorem box11663_7_gram146_checked : box11663_7_gram146.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram142_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram146_run (by decide +kernel)

def box11663_7_gram142 : Tree 12 := .split 5 0xb89664b996b893b8b896 3 11 (142908064752498) box11663_7_gram143 box11663_7_gram146
private theorem box11663_7_gram142_checked : box11663_7_gram142.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram136_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram142_run box11663_7_gram142_left_eq box11663_7_gram142_right_eq box11663_7_gram143_checked box11663_7_gram146_checked

def box11663_7_gram136 : Tree 12 := .split 10 0x96b8b89696b890b8b89696b8b89696b8b89696b8 0 11 (169868133004790) box11663_7_gram137 box11663_7_gram142
private theorem box11663_7_gram136_checked : box11663_7_gram136.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram124_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram136_run box11663_7_gram136_left_eq box11663_7_gram136_right_eq box11663_7_gram137_checked box11663_7_gram142_checked

def box11663_7_gram124 : Tree 12 := .split 0 0x0 8 11 (-69182799113855) box11663_7_gram125 box11663_7_gram136
theorem box11663_7_gram124_checked : box11663_7_gram124.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram118_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram124_run box11663_7_gram124_left_eq box11663_7_gram124_right_eq box11663_7_gram125_checked box11663_7_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
