module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram88_right.bind (run row30328Orientation.signs 5 0x6152b052a05140512150))).map Grid.toRows)
private def box30328_6_gram100_run0 : Option (Grid 12) := box30328_6_gram100_run0Rows.map Grid.ofRows
private theorem box30328_6_gram100_run0_eq : (box30328_6_gram88_right.bind (run row30328Orientation.signs 5 0x6152b052a05140512150)) = box30328_6_gram100_run0 := by decide +kernel

private theorem box30328_6_gram100_run : box30328_6_gram88_right.bind (run row30328Orientation.signs 5 0x6152b052a05140512150) = box30328_6_gram100_run0 :=
  box30328_6_gram100_run0_eq

private def box30328_6_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram100_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram100_left : Option (Grid 12) := box30328_6_gram100_leftRows.map Grid.ofRows
private theorem box30328_6_gram100_left_eq : splitChild? row30328Orientation.signs box30328_6_gram100_run0 0 0 0 7 (87423006527693) false = box30328_6_gram100_left := by decide +kernel

private def box30328_6_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram100_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram100_right : Option (Grid 12) := box30328_6_gram100_rightRows.map Grid.ofRows
private theorem box30328_6_gram100_right_eq : splitChild? row30328Orientation.signs box30328_6_gram100_run0 0 0 0 7 (87423006527693) true = box30328_6_gram100_right := by decide +kernel

private theorem box30328_6_gram101_run : box30328_6_gram100_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram100_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram100_left

private def box30328_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram100_left 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram101_left : Option (Grid 12) := box30328_6_gram101_leftRows.map Grid.ofRows
private theorem box30328_6_gram101_left_eq : splitChild? row30328Orientation.signs box30328_6_gram100_left 0 0 5 7 (-182428832058430) false = box30328_6_gram101_left := by decide +kernel

private def box30328_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram100_left 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram101_right : Option (Grid 12) := box30328_6_gram101_rightRows.map Grid.ofRows
private theorem box30328_6_gram101_right_eq : splitChild? row30328Orientation.signs box30328_6_gram100_left 0 0 5 7 (-182428832058430) true = box30328_6_gram101_right := by decide +kernel

private def box30328_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram101_left.bind (run row30328Orientation.signs 32 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6a853a672a37291726172b071a051a6b0a1b071b097a072a032a0ba70b3703170ba5053b731b792a6a8b590a2a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba7092a672b571a5a672a372a072b052b271b071a051a1b071b072a032a0a670a37071a5b0a5a0726072b052a05172a072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram102_run0 : Option (Grid 12) := box30328_6_gram102_run0Rows.map Grid.ofRows
private theorem box30328_6_gram102_run0_eq : (box30328_6_gram101_left.bind (run row30328Orientation.signs 32 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6a853a672a37291726172b071a051a6b0a1b071b097a072a032a0ba70b3703170ba5053b731b792a6a8b590a2a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba7092a672b571a5a672a372a072b052b271b071a051a1b071b072a032a0a670a37071a5b0a5a0726072b052a05172a072b5a1b5a0b5b2a5ba75)) = box30328_6_gram102_run0 := by decide +kernel

private def box30328_6_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram102_run0.bind (run row30328Orientation.signs 32 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6a853a672a37291726172b071a051a6b0a1b071b097a072a032a0ba70b3703170ba5053b731b792a6a8b590a2a372a0726072b052b271b071a051a6b0a1b071b0))).map Grid.toRows)
private def box30328_6_gram102_run32 : Option (Grid 12) := box30328_6_gram102_run32Rows.map Grid.ofRows
private theorem box30328_6_gram102_run32_eq : (box30328_6_gram102_run0.bind (run row30328Orientation.signs 32 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6a853a672a37291726172b071a051a6b0a1b071b097a072a032a0ba70b3703170ba5053b731b792a6a8b590a2a372a0726072b052b271b071a051a6b0a1b071b0)) = box30328_6_gram102_run32 := by decide +kernel

private def box30328_6_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram102_run32.bind (run row30328Orientation.signs 32 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6))).map Grid.toRows)
private def box30328_6_gram102_run64 : Option (Grid 12) := box30328_6_gram102_run64Rows.map Grid.ofRows
private theorem box30328_6_gram102_run64_eq : (box30328_6_gram102_run32.bind (run row30328Orientation.signs 32 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6)) = box30328_6_gram102_run64 := by decide +kernel

private def box30328_6_gram102_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram102_run64.bind (run row30328Orientation.signs 12 0x92839263825398a293a29872a83287329841934187b032a0))).map Grid.toRows)
private def box30328_6_gram102_run96 : Option (Grid 12) := box30328_6_gram102_run96Rows.map Grid.ofRows
private theorem box30328_6_gram102_run96_eq : (box30328_6_gram102_run64.bind (run row30328Orientation.signs 12 0x92839263825398a293a29872a83287329841934187b032a0)) = box30328_6_gram102_run96 := by decide +kernel

private theorem box30328_6_gram102_run : box30328_6_gram101_left.bind (run row30328Orientation.signs 108 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6a853a672a37291726172b071a051a6b0a1b071b097a072a032a0ba70b3703170ba5053b731b792a6a8b590a2a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba7092a672b571a5a672a372a072b052b271b071a051a1b071b072a032a0a670a37071a5b0a5a0726072b052a05172a072b5a1b5a0b5b2a5ba75) = box30328_6_gram102_run96 :=
  run_from_eq row30328Orientation.signs 32 76 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6a853a672a37291726172b071a051a6b0a1b071b097a072a032a0ba70b3703170ba5053b731b792a6a8b590a2a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba7092a672b571a5a672a372a072b052b271b071a051a1b071b072a032a0a670a37071a5b0a5a0726072b052a05172a072b5a1b5a0b5b2a5ba75 box30328_6_gram102_run0_eq (run_from_eq row30328Orientation.signs 32 44 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6a853a672a37291726172b071a051a6b0a1b071b097a072a032a0ba70b3703170ba5053b731b792a6a8b590a2a372a0726072b052b271b071a051a6b0a1b071b0 box30328_6_gram102_run32_eq (run_from_eq row30328Orientation.signs 32 12 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6 box30328_6_gram102_run64_eq (box30328_6_gram102_run96_eq)))

def box30328_6_gram102 : Tree 12 := .close 108 0x92839263825398a293a29872a83287329841934187b032a0813063b882b680b6927691768653a25365b297a2a3726372b2a072a032a086ba61a963b89276a853a25397a2a37293a072a032a0531086ba43b853b731b792a6a853a672a37291726172b071a051a6b0a1b071b097a072a032a0ba70b3703170ba5053b731b792a6a8b590a2a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba7092a672b571a5a672a372a072b052b271b071a051a1b071b072a032a0a670a37071a5b0a5a0726072b052a05172a072b5a1b5a0b5b2a5ba75
private theorem box30328_6_gram102_checked : box30328_6_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram101_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram102_run (by decide +kernel)

private def box30328_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram101_right.bind (run row30328Orientation.signs 32 0x61a9917697a291726172a6b076b0a1b071b097a072a0ba70a270b170217092a672b590a2a672a0726072b052b271b071a051a1b071b072a0a67092a672b571a5b0a5a172a0726072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_6_gram103_run0 : Option (Grid 12) := box30328_6_gram103_run0Rows.map Grid.ofRows
private theorem box30328_6_gram103_run0_eq : (box30328_6_gram101_right.bind (run row30328Orientation.signs 32 0x61a9917697a291726172a6b076b0a1b071b097a072a0ba70a270b170217092a672b590a2a672a0726072b052b271b071a051a1b071b072a0a67092a672b571a5b0a5a172a0726072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_6_gram103_run0 := by decide +kernel

private def box30328_6_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram103_run0.bind (run row30328Orientation.signs 15 0x61a9917697a291726172a6b076b0a1b071b097a072a0ba70a270b1702170))).map Grid.toRows)
private def box30328_6_gram103_run32 : Option (Grid 12) := box30328_6_gram103_run32Rows.map Grid.ofRows
private theorem box30328_6_gram103_run32_eq : (box30328_6_gram103_run0.bind (run row30328Orientation.signs 15 0x61a9917697a291726172a6b076b0a1b071b097a072a0ba70a270b1702170)) = box30328_6_gram103_run32 := by decide +kernel

private theorem box30328_6_gram103_run : box30328_6_gram101_right.bind (run row30328Orientation.signs 47 0x61a9917697a291726172a6b076b0a1b071b097a072a0ba70a270b170217092a672b590a2a672a0726072b052b271b071a051a1b071b072a0a67092a672b571a5b0a5a172a0726072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_6_gram103_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x61a9917697a291726172a6b076b0a1b071b097a072a0ba70a270b170217092a672b590a2a672a0726072b052b271b071a051a1b071b072a0a67092a672b571a5b0a5a172a0726072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_6_gram103_run0_eq (box30328_6_gram103_run32_eq)

def box30328_6_gram103 : Tree 12 := .close 47 0x61a9917697a291726172a6b076b0a1b071b097a072a0ba70a270b170217092a672b590a2a672a0726072b052b271b071a051a1b071b072a0a67092a672b571a5b0a5a172a0726072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_6_gram103_checked : box30328_6_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram101_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram103_run (by decide +kernel)

def box30328_6_gram101 : Tree 12 := .split 0 0x0 5 7 (-182428832058430) box30328_6_gram102 box30328_6_gram103
private theorem box30328_6_gram101_checked : box30328_6_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram100_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram101_run box30328_6_gram101_left_eq box30328_6_gram101_right_eq box30328_6_gram102_checked box30328_6_gram103_checked

private theorem box30328_6_gram104_run : box30328_6_gram100_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram100_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram100_right

private def box30328_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram100_right 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram104_left : Option (Grid 12) := box30328_6_gram104_leftRows.map Grid.ofRows
private theorem box30328_6_gram104_left_eq : splitChild? row30328Orientation.signs box30328_6_gram100_right 0 0 5 7 (-182428832058430) false = box30328_6_gram104_left := by decide +kernel

private def box30328_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram100_right 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram104_right : Option (Grid 12) := box30328_6_gram104_rightRows.map Grid.ofRows
private theorem box30328_6_gram104_right_eq : splitChild? row30328Orientation.signs box30328_6_gram100_right 0 0 5 7 (-182428832058430) true = box30328_6_gram104_right := by decide +kernel

private def box30328_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram104_left.bind (run row30328Orientation.signs 32 0xa37232a053b772b5a0b5a3726072b052a051a1b0b2a032a0b370a0b5b073a372b05274b1a051a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a8b5a1b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_6_gram105_run0 : Option (Grid 12) := box30328_6_gram105_run0Rows.map Grid.ofRows
private theorem box30328_6_gram105_run0_eq : (box30328_6_gram104_left.bind (run row30328Orientation.signs 32 0xa37232a053b772b5a0b5a3726072b052a051a1b0b2a032a0b370a0b5b073a372b05274b1a051a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a8b5a1b5a0b5b2a5b0a5ba75)) = box30328_6_gram105_run0 := by decide +kernel

private def box30328_6_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram105_run0.bind (run row30328Orientation.signs 9 0xa37232a053b772b5a0b5a3726072b052a051))).map Grid.toRows)
private def box30328_6_gram105_run32 : Option (Grid 12) := box30328_6_gram105_run32Rows.map Grid.ofRows
private theorem box30328_6_gram105_run32_eq : (box30328_6_gram105_run0.bind (run row30328Orientation.signs 9 0xa37232a053b772b5a0b5a3726072b052a051)) = box30328_6_gram105_run32 := by decide +kernel

private theorem box30328_6_gram105_run : box30328_6_gram104_left.bind (run row30328Orientation.signs 41 0xa37232a053b772b5a0b5a3726072b052a051a1b0b2a032a0b370a0b5b073a372b05274b1a051a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a8b5a1b5a0b5b2a5b0a5ba75) = box30328_6_gram105_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xa37232a053b772b5a0b5a3726072b052a051a1b0b2a032a0b370a0b5b073a372b05274b1a051a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a8b5a1b5a0b5b2a5b0a5ba75 box30328_6_gram105_run0_eq (box30328_6_gram105_run32_eq)

private def box30328_6_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram105_run32 0 0 0 5 (146251957670235) false).map Grid.toRows)
private def box30328_6_gram105_left : Option (Grid 12) := box30328_6_gram105_leftRows.map Grid.ofRows
private theorem box30328_6_gram105_left_eq : splitChild? row30328Orientation.signs box30328_6_gram105_run32 0 0 0 5 (146251957670235) false = box30328_6_gram105_left := by decide +kernel

private def box30328_6_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram105_run32 0 0 0 5 (146251957670235) true).map Grid.toRows)
private def box30328_6_gram105_right : Option (Grid 12) := box30328_6_gram105_rightRows.map Grid.ofRows
private theorem box30328_6_gram105_right_eq : splitChild? row30328Orientation.signs box30328_6_gram105_run32 0 0 0 5 (146251957670235) true = box30328_6_gram105_right := by decide +kernel

private def box30328_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram105_left.bind (run row30328Orientation.signs 32 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296a253a372a432a6b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a053b792a64296a253a3726052a6b065b0b3a032a043b853b792a6a672a3726052a6b065b071b072a032a0b37031204210a0b5b0a5a372b052a05132a02150))).map Grid.toRows)
private def box30328_6_gram106_run0 : Option (Grid 12) := box30328_6_gram106_run0Rows.map Grid.ofRows
private theorem box30328_6_gram106_run0_eq : (box30328_6_gram105_left.bind (run row30328Orientation.signs 32 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296a253a372a432a6b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a053b792a64296a253a3726052a6b065b0b3a032a043b853b792a6a672a3726052a6b065b071b072a032a0b37031204210a0b5b0a5a372b052a05132a02150)) = box30328_6_gram106_run0 := by decide +kernel

private def box30328_6_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram106_run0.bind (run row30328Orientation.signs 32 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296a253a372a432a6b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a0))).map Grid.toRows)
private def box30328_6_gram106_run32 : Option (Grid 12) := box30328_6_gram106_run32Rows.map Grid.ofRows
private theorem box30328_6_gram106_run32_eq : (box30328_6_gram106_run0.bind (run row30328Orientation.signs 32 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296a253a372a432a6b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a0)) = box30328_6_gram106_run32 := by decide +kernel

private def box30328_6_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram106_run32.bind (run row30328Orientation.signs 32 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296))).map Grid.toRows)
private def box30328_6_gram106_run64 : Option (Grid 12) := box30328_6_gram106_run64Rows.map Grid.ofRows
private theorem box30328_6_gram106_run64_eq : (box30328_6_gram106_run32.bind (run row30328Orientation.signs 32 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296)) = box30328_6_gram106_run64 := by decide +kernel

private def box30328_6_gram106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram106_run64.bind (run row30328Orientation.signs 30 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296))).map Grid.toRows)
private def box30328_6_gram106_run96 : Option (Grid 12) := box30328_6_gram106_run96Rows.map Grid.ofRows
private theorem box30328_6_gram106_run96_eq : (box30328_6_gram106_run64.bind (run row30328Orientation.signs 30 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296)) = box30328_6_gram106_run96 := by decide +kernel

private theorem box30328_6_gram106_run : box30328_6_gram105_left.bind (run row30328Orientation.signs 126 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296a253a372a432a6b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a053b792a64296a253a3726052a6b065b0b3a032a043b853b792a6a672a3726052a6b065b071b072a032a0b37031204210a0b5b0a5a372b052a05132a02150) = box30328_6_gram106_run96 :=
  run_from_eq row30328Orientation.signs 32 94 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296a253a372a432a6b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a053b792a64296a253a3726052a6b065b0b3a032a043b853b792a6a672a3726052a6b065b071b072a032a0b37031204210a0b5b0a5a372b052a05132a02150 box30328_6_gram106_run0_eq (run_from_eq row30328Orientation.signs 32 62 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296a253a372a432a6b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a0 box30328_6_gram106_run32_eq (run_from_eq row30328Orientation.signs 32 30 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296 box30328_6_gram106_run64_eq (box30328_6_gram106_run96_eq)))

private def box30328_6_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram106_run96 0 0 0 7 (99188796756201) false).map Grid.toRows)
private def box30328_6_gram106_left : Option (Grid 12) := box30328_6_gram106_leftRows.map Grid.ofRows
private theorem box30328_6_gram106_left_eq : splitChild? row30328Orientation.signs box30328_6_gram106_run96 0 0 0 7 (99188796756201) false = box30328_6_gram106_left := by decide +kernel

private def box30328_6_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram106_run96 0 0 0 7 (99188796756201) true).map Grid.toRows)
private def box30328_6_gram106_right : Option (Grid 12) := box30328_6_gram106_rightRows.map Grid.ofRows
private theorem box30328_6_gram106_right_eq : splitChild? row30328Orientation.signs box30328_6_gram106_run96 0 0 0 7 (99188796756201) true = box30328_6_gram106_right := by decide +kernel

private def box30328_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram106_left.bind (run row30328Orientation.signs 21 0x43213170431040b64276b0a5b48374a243a26472a3726072a432423171b072a032a0ba70b37031707430))).map Grid.toRows)
private def box30328_6_gram107_run0 : Option (Grid 12) := box30328_6_gram107_run0Rows.map Grid.ofRows
private theorem box30328_6_gram107_run0_eq : (box30328_6_gram106_left.bind (run row30328Orientation.signs 21 0x43213170431040b64276b0a5b48374a243a26472a3726072a432423171b072a032a0ba70b37031707430)) = box30328_6_gram107_run0 := by decide +kernel

private theorem box30328_6_gram107_run : box30328_6_gram106_left.bind (run row30328Orientation.signs 21 0x43213170431040b64276b0a5b48374a243a26472a3726072a432423171b072a032a0ba70b37031707430) = box30328_6_gram107_run0 :=
  box30328_6_gram107_run0_eq

def box30328_6_gram107 : Tree 12 := .close 21 0x43213170431040b64276b0a5b48374a243a26472a3726072a432423171b072a032a0ba70b37031707430
private theorem box30328_6_gram107_checked : box30328_6_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram106_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram107_run (by decide +kernel)

private def box30328_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram106_right.bind (run row30328Orientation.signs 11 0x42a74276647274627432423131707250715074307230))).map Grid.toRows)
private def box30328_6_gram108_run0 : Option (Grid 12) := box30328_6_gram108_run0Rows.map Grid.ofRows
private theorem box30328_6_gram108_run0_eq : (box30328_6_gram106_right.bind (run row30328Orientation.signs 11 0x42a74276647274627432423131707250715074307230)) = box30328_6_gram108_run0 := by decide +kernel

private theorem box30328_6_gram108_run : box30328_6_gram106_right.bind (run row30328Orientation.signs 11 0x42a74276647274627432423131707250715074307230) = box30328_6_gram108_run0 :=
  box30328_6_gram108_run0_eq

def box30328_6_gram108 : Tree 12 := .close 11 0x42a74276647274627432423131707250715074307230
private theorem box30328_6_gram108_checked : box30328_6_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram106_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram108_run (by decide +kernel)

def box30328_6_gram106 : Tree 12 := .split 126 0x64a943b842b6b483a25343a2a372a432b3a072a032a064a94296a253a372a43272a032a064a953b792a64296a253a372a432b3a072a032a064a94296a253a672a372a43232a064a953b792a64296a253a372a432a6b0b3a072a032a064a953b792a64296a253a672a3726052a43265b0b3a072a032a064a953b74296a253a372a432a6b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a064a953b792a64296a253a3726052a432a6b065b0b3a072a032a053b792a64296a253a3726052a6b065b0b3a032a043b853b792a6a672a3726052a6b065b071b072a032a0b37031204210a0b5b0a5a372b052a05132a02150 0 7 (99188796756201) box30328_6_gram107 box30328_6_gram108
private theorem box30328_6_gram106_checked : box30328_6_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram105_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram106_run box30328_6_gram106_left_eq box30328_6_gram106_right_eq box30328_6_gram107_checked box30328_6_gram108_checked

private def box30328_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram105_right.bind (run row30328Orientation.signs 32 0x80738762805282b68653825365b2637286a0b2a032a063b853b7a0b5b0a5a853a253a372b0526052a05165b0a1b086a0b2a032a0b3708230a0b5b0a58073a853875365b2a672a372b0526052b271a05165b032a05370725071502150))).map Grid.toRows)
private def box30328_6_gram109_run0 : Option (Grid 12) := box30328_6_gram109_run0Rows.map Grid.ofRows
private theorem box30328_6_gram109_run0_eq : (box30328_6_gram105_right.bind (run row30328Orientation.signs 32 0x80738762805282b68653825365b2637286a0b2a032a063b853b7a0b5b0a5a853a253a372b0526052a05165b0a1b086a0b2a032a0b3708230a0b5b0a58073a853875365b2a672a372b0526052b271a05165b032a05370725071502150)) = box30328_6_gram109_run0 := by decide +kernel

private def box30328_6_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram109_run0.bind (run row30328Orientation.signs 14 0x80738762805282b68653825365b2637286a0b2a032a063b853b7a0b5))).map Grid.toRows)
private def box30328_6_gram109_run32 : Option (Grid 12) := box30328_6_gram109_run32Rows.map Grid.ofRows
private theorem box30328_6_gram109_run32_eq : (box30328_6_gram109_run0.bind (run row30328Orientation.signs 14 0x80738762805282b68653825365b2637286a0b2a032a063b853b7a0b5)) = box30328_6_gram109_run32 := by decide +kernel

private theorem box30328_6_gram109_run : box30328_6_gram105_right.bind (run row30328Orientation.signs 46 0x80738762805282b68653825365b2637286a0b2a032a063b853b7a0b5b0a5a853a253a372b0526052a05165b0a1b086a0b2a032a0b3708230a0b5b0a58073a853875365b2a672a372b0526052b271a05165b032a05370725071502150) = box30328_6_gram109_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x80738762805282b68653825365b2637286a0b2a032a063b853b7a0b5b0a5a853a253a372b0526052a05165b0a1b086a0b2a032a0b3708230a0b5b0a58073a853875365b2a672a372b0526052b271a05165b032a05370725071502150 box30328_6_gram109_run0_eq (box30328_6_gram109_run32_eq)

def box30328_6_gram109 : Tree 12 := .close 46 0x80738762805282b68653825365b2637286a0b2a032a063b853b7a0b5b0a5a853a253a372b0526052a05165b0a1b086a0b2a032a0b3708230a0b5b0a58073a853875365b2a672a372b0526052b271a05165b032a05370725071502150
private theorem box30328_6_gram109_checked : box30328_6_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram105_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram109_run (by decide +kernel)

def box30328_6_gram105 : Tree 12 := .split 41 0xa37232a053b772b5a0b5a3726072b052a051a1b0b2a032a0b370a0b5b073a372b05274b1a051a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a8b5a1b5a0b5b2a5b0a5ba75 0 5 (146251957670235) box30328_6_gram106 box30328_6_gram109
private theorem box30328_6_gram105_checked : box30328_6_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram104_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram105_run box30328_6_gram105_left_eq box30328_6_gram105_right_eq box30328_6_gram106_checked box30328_6_gram109_checked

private def box30328_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram104_right.bind (run row30328Orientation.signs 32 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372a072b052a051a1b0b2a072a032a053b7a253a372a072a051a1b072a032a0b37053b7a372a072b052a051a1b0b2a072a032a0b370317031b7b073a372a072b052b271a051a1b071b0b3a072a032a072b571a5a372a072b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram110_run0 : Option (Grid 12) := box30328_6_gram110_run0Rows.map Grid.ofRows
private theorem box30328_6_gram110_run0_eq : (box30328_6_gram104_right.bind (run row30328Orientation.signs 32 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372a072b052a051a1b0b2a072a032a053b7a253a372a072a051a1b072a032a0b37053b7a372a072b052a051a1b0b2a072a032a0b370317031b7b073a372a072b052b271a051a1b071b0b3a072a032a072b571a5a372a072b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_6_gram110_run0 := by decide +kernel

private def box30328_6_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram110_run0.bind (run row30328Orientation.signs 32 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372a072b052a051a1b0b2a072a032a053b7a253a372a072a051a1b072a032a0b37053b7a372a072b052a051a1b0b2a072a032a0b370317031b7b073a372a072b052))).map Grid.toRows)
private def box30328_6_gram110_run32 : Option (Grid 12) := box30328_6_gram110_run32Rows.map Grid.ofRows
private theorem box30328_6_gram110_run32_eq : (box30328_6_gram110_run0.bind (run row30328Orientation.signs 32 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372a072b052a051a1b0b2a072a032a053b7a253a372a072a051a1b072a032a0b37053b7a372a072b052a051a1b0b2a072a032a0b370317031b7b073a372a072b052)) = box30328_6_gram110_run32 := by decide +kernel

private def box30328_6_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram110_run32.bind (run row30328Orientation.signs 32 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372))).map Grid.toRows)
private def box30328_6_gram110_run64 : Option (Grid 12) := box30328_6_gram110_run64Rows.map Grid.ofRows
private theorem box30328_6_gram110_run64_eq : (box30328_6_gram110_run32.bind (run row30328Orientation.signs 32 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372)) = box30328_6_gram110_run64 := by decide +kernel

private def box30328_6_gram110_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram110_run64.bind (run row30328Orientation.signs 8 0x53b7a253a372a0726072b052a051a1b0))).map Grid.toRows)
private def box30328_6_gram110_run96 : Option (Grid 12) := box30328_6_gram110_run96Rows.map Grid.ofRows
private theorem box30328_6_gram110_run96_eq : (box30328_6_gram110_run64.bind (run row30328Orientation.signs 8 0x53b7a253a372a0726072b052a051a1b0)) = box30328_6_gram110_run96 := by decide +kernel

private theorem box30328_6_gram110_run : box30328_6_gram104_right.bind (run row30328Orientation.signs 104 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372a072b052a051a1b0b2a072a032a053b7a253a372a072a051a1b072a032a0b37053b7a372a072b052a051a1b0b2a072a032a0b370317031b7b073a372a072b052b271a051a1b071b0b3a072a032a072b571a5a372a072b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_6_gram110_run96 :=
  run_from_eq row30328Orientation.signs 32 72 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372a072b052a051a1b0b2a072a032a053b7a253a372a072a051a1b072a032a0b37053b7a372a072b052a051a1b0b2a072a032a0b370317031b7b073a372a072b052b271a051a1b071b0b3a072a032a072b571a5a372a072b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_6_gram110_run0_eq (run_from_eq row30328Orientation.signs 32 40 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372a072b052a051a1b0b2a072a032a053b7a253a372a072a051a1b072a032a0b37053b7a372a072b052a051a1b0b2a072a032a0b370317031b7b073a372a072b052 box30328_6_gram110_run32_eq (run_from_eq row30328Orientation.signs 32 8 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372 box30328_6_gram110_run64_eq (box30328_6_gram110_run96_eq)))

private def box30328_6_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram110_run96 0 0 0 5 (146251957670235) false).map Grid.toRows)
private def box30328_6_gram110_left : Option (Grid 12) := box30328_6_gram110_leftRows.map Grid.ofRows
private theorem box30328_6_gram110_left_eq : splitChild? row30328Orientation.signs box30328_6_gram110_run96 0 0 0 5 (146251957670235) false = box30328_6_gram110_left := by decide +kernel

private def box30328_6_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram110_run96 0 0 0 5 (146251957670235) true).map Grid.toRows)
private def box30328_6_gram110_right : Option (Grid 12) := box30328_6_gram110_rightRows.map Grid.ofRows
private theorem box30328_6_gram110_right_eq : splitChild? row30328Orientation.signs box30328_6_gram110_run96 0 0 0 5 (146251957670235) true = box30328_6_gram110_right := by decide +kernel

private def box30328_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram110_left.bind (run row30328Orientation.signs 32 0x87637682867263728762873272a032a063b882b6a2538253a37272a032a0865082a380a382738073a853a2536572a37265b065a072a032a0a8b78753a253a372a0726072b052a051a6b072a032a05320))).map Grid.toRows)
private def box30328_6_gram111_run0 : Option (Grid 12) := box30328_6_gram111_run0Rows.map Grid.ofRows
private theorem box30328_6_gram111_run0_eq : (box30328_6_gram110_left.bind (run row30328Orientation.signs 32 0x87637682867263728762873272a032a063b882b6a2538253a37272a032a0865082a380a382738073a853a2536572a37265b065a072a032a0a8b78753a253a372a0726072b052a051a6b072a032a05320)) = box30328_6_gram111_run0 := by decide +kernel

private def box30328_6_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram111_run0.bind (run row30328Orientation.signs 8 0x87637682867263728762873272a032a0))).map Grid.toRows)
private def box30328_6_gram111_run32 : Option (Grid 12) := box30328_6_gram111_run32Rows.map Grid.ofRows
private theorem box30328_6_gram111_run32_eq : (box30328_6_gram111_run0.bind (run row30328Orientation.signs 8 0x87637682867263728762873272a032a0)) = box30328_6_gram111_run32 := by decide +kernel

private theorem box30328_6_gram111_run : box30328_6_gram110_left.bind (run row30328Orientation.signs 40 0x87637682867263728762873272a032a063b882b6a2538253a37272a032a0865082a380a382738073a853a2536572a37265b065a072a032a0a8b78753a253a372a0726072b052a051a6b072a032a05320) = box30328_6_gram111_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x87637682867263728762873272a032a063b882b6a2538253a37272a032a0865082a380a382738073a853a2536572a37265b065a072a032a0a8b78753a253a372a0726072b052a051a6b072a032a05320 box30328_6_gram111_run0_eq (box30328_6_gram111_run32_eq)

def box30328_6_gram111 : Tree 12 := .close 40 0x87637682867263728762873272a032a063b882b6a2538253a37272a032a0865082a380a382738073a853a2536572a37265b065a072a032a0a8b78753a253a372a0726072b052a051a6b072a032a05320
private theorem box30328_6_gram111_checked : box30328_6_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram110_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram111_run (by decide +kernel)

private def box30328_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram110_right.bind (run row30328Orientation.signs 32 0x82b6867382736372876286a072a032a063b882b6a0b580a386738073a8538753a2538253a672a37263726072b052b271a05171b072a032a063b8a8b753b7a0b5867382738753a25363a2a3726372a172b052b271a051a6b071b0b3a072a032a021505310))).map Grid.toRows)
private def box30328_6_gram112_run0 : Option (Grid 12) := box30328_6_gram112_run0Rows.map Grid.ofRows
private theorem box30328_6_gram112_run0_eq : (box30328_6_gram110_right.bind (run row30328Orientation.signs 32 0x82b6867382736372876286a072a032a063b882b6a0b580a386738073a8538753a2538253a672a37263726072b052b271a05171b072a032a063b8a8b753b7a0b5867382738753a25363a2a3726372a172b052b271a051a6b071b0b3a072a032a021505310)) = box30328_6_gram112_run0 := by decide +kernel

private def box30328_6_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram112_run0.bind (run row30328Orientation.signs 18 0x82b6867382736372876286a072a032a063b882b6a0b580a386738073a8538753a2538253))).map Grid.toRows)
private def box30328_6_gram112_run32 : Option (Grid 12) := box30328_6_gram112_run32Rows.map Grid.ofRows
private theorem box30328_6_gram112_run32_eq : (box30328_6_gram112_run0.bind (run row30328Orientation.signs 18 0x82b6867382736372876286a072a032a063b882b6a0b580a386738073a8538753a2538253)) = box30328_6_gram112_run32 := by decide +kernel

private theorem box30328_6_gram112_run : box30328_6_gram110_right.bind (run row30328Orientation.signs 50 0x82b6867382736372876286a072a032a063b882b6a0b580a386738073a8538753a2538253a672a37263726072b052b271a05171b072a032a063b8a8b753b7a0b5867382738753a25363a2a3726372a172b052b271a051a6b071b0b3a072a032a021505310) = box30328_6_gram112_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x82b6867382736372876286a072a032a063b882b6a0b580a386738073a8538753a2538253a672a37263726072b052b271a05171b072a032a063b8a8b753b7a0b5867382738753a25363a2a3726372a172b052b271a051a6b071b0b3a072a032a021505310 box30328_6_gram112_run0_eq (box30328_6_gram112_run32_eq)

def box30328_6_gram112 : Tree 12 := .close 50 0x82b6867382736372876286a072a032a063b882b6a0b580a386738073a8538753a2538253a672a37263726072b052b271a05171b072a032a063b8a8b753b7a0b5867382738753a25363a2a3726372a172b052b271a051a6b071b0b3a072a032a021505310
private theorem box30328_6_gram112_checked : box30328_6_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram110_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram112_run (by decide +kernel)

def box30328_6_gram110 : Tree 12 := .split 104 0x53b7a253a372a0726072b052a051a1b0b3a0b2a072a032a053b7a253a372a072b052a051a1b0b3a0b2a072a032a053b7a25332a0b37053b7a253a372a072b052a051a1b0b2a072a032a0b370a253a372a072b052a051a1b0b2a072a032a053b7a253a372a072a051a1b072a032a0b37053b7a372a072b052a051a1b0b2a072a032a0b370317031b7b073a372a072b052b271a051a1b071b0b3a072a032a072b571a5a372a072b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (146251957670235) box30328_6_gram111 box30328_6_gram112
private theorem box30328_6_gram110_checked : box30328_6_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram104_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram110_run box30328_6_gram110_left_eq box30328_6_gram110_right_eq box30328_6_gram111_checked box30328_6_gram112_checked

def box30328_6_gram104 : Tree 12 := .split 0 0x0 5 7 (-182428832058430) box30328_6_gram105 box30328_6_gram110
private theorem box30328_6_gram104_checked : box30328_6_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram100_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram104_run box30328_6_gram104_left_eq box30328_6_gram104_right_eq box30328_6_gram105_checked box30328_6_gram110_checked

def box30328_6_gram100 : Tree 12 := .split 5 0x6152b052a05140512150 0 7 (87423006527693) box30328_6_gram101 box30328_6_gram104
theorem box30328_6_gram100_checked : box30328_6_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram100_run box30328_6_gram100_left_eq box30328_6_gram100_right_eq box30328_6_gram101_checked box30328_6_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
