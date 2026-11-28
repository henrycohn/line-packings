module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27662_8_start : Option (Grid 12) := box27662_8_startRows.map Grid.ofRows
private theorem box27662_8_start_eq : (some (angleStart row27662Pattern row27662Cuts (206743370393976, 207112806300908))) = box27662_8_start := by decide +kernel

private def box27662_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_start.bind (run row27662Orientation.signs 7 0xb27676b297b4a152a05243909240))).map Grid.toRows)
private def box27662_8_gram0_run0 : Option (Grid 12) := box27662_8_gram0_run0Rows.map Grid.ofRows
private theorem box27662_8_gram0_run0_eq : (box27662_8_start.bind (run row27662Orientation.signs 7 0xb27676b297b4a152a05243909240)) = box27662_8_gram0_run0 := by decide +kernel

private theorem box27662_8_gram0_run : box27662_8_start.bind (run row27662Orientation.signs 7 0xb27676b297b4a152a05243909240) = box27662_8_gram0_run0 :=
  box27662_8_gram0_run0_eq

private def box27662_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram0_run0 0 0 1 7 (-114671920349500) false).map Grid.toRows)
private def box27662_8_gram0_left : Option (Grid 12) := box27662_8_gram0_leftRows.map Grid.ofRows
private theorem box27662_8_gram0_left_eq : splitChild? row27662Orientation.signs box27662_8_gram0_run0 0 0 1 7 (-114671920349500) false = box27662_8_gram0_left := by decide +kernel

private def box27662_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram0_run0 0 0 1 7 (-114671920349500) true).map Grid.toRows)
private def box27662_8_gram0_right : Option (Grid 12) := box27662_8_gram0_rightRows.map Grid.ofRows
private theorem box27662_8_gram0_right_eq : splitChild? row27662Orientation.signs box27662_8_gram0_run0 0 0 1 7 (-114671920349500) true = box27662_8_gram0_right := by decide +kernel

private def box27662_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram0_left.bind (run row27662Orientation.signs 29 0xb2a1ba81a281b271a23121303210a1b8b1a8a175b193917332a1b38173212130321032a8b1a821b7a287b18771a5a1759174ba82b172a7818271))).map Grid.toRows)
private def box27662_8_gram1_run0 : Option (Grid 12) := box27662_8_gram1_run0Rows.map Grid.ofRows
private theorem box27662_8_gram1_run0_eq : (box27662_8_gram0_left.bind (run row27662Orientation.signs 29 0xb2a1ba81a281b271a23121303210a1b8b1a8a175b193917332a1b38173212130321032a8b1a821b7a287b18771a5a1759174ba82b172a7818271)) = box27662_8_gram1_run0 := by decide +kernel

private theorem box27662_8_gram1_run : box27662_8_gram0_left.bind (run row27662Orientation.signs 29 0xb2a1ba81a281b271a23121303210a1b8b1a8a175b193917332a1b38173212130321032a8b1a821b7a287b18771a5a1759174ba82b172a7818271) = box27662_8_gram1_run0 :=
  box27662_8_gram1_run0_eq

def box27662_8_gram1 : Tree 12 := .close 29 0xb2a1ba81a281b271a23121303210a1b8b1a8a175b193917332a1b38173212130321032a8b1a821b7a287b18771a5a1759174ba82b172a7818271
private theorem box27662_8_gram1_checked : box27662_8_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box27662_8_gram1_run (by decide +kernel)

private def box27662_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram0_right.bind (run row27662Orientation.signs 1 0x9574))).map Grid.toRows)
private def box27662_8_gram2_run0 : Option (Grid 12) := box27662_8_gram2_run0Rows.map Grid.ofRows
private theorem box27662_8_gram2_run0_eq : (box27662_8_gram0_right.bind (run row27662Orientation.signs 1 0x9574)) = box27662_8_gram2_run0 := by decide +kernel

private theorem box27662_8_gram2_run : box27662_8_gram0_right.bind (run row27662Orientation.signs 1 0x9574) = box27662_8_gram2_run0 :=
  box27662_8_gram2_run0_eq

private def box27662_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram2_run0 0 0 3 7 (116833522949415) false).map Grid.toRows)
private def box27662_8_gram2_left : Option (Grid 12) := box27662_8_gram2_leftRows.map Grid.ofRows
private theorem box27662_8_gram2_left_eq : splitChild? row27662Orientation.signs box27662_8_gram2_run0 0 0 3 7 (116833522949415) false = box27662_8_gram2_left := by decide +kernel

private def box27662_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram2_run0 0 0 3 7 (116833522949415) true).map Grid.toRows)
private def box27662_8_gram2_right : Option (Grid 12) := box27662_8_gram2_rightRows.map Grid.ofRows
private theorem box27662_8_gram2_right_eq : splitChild? row27662Orientation.signs box27662_8_gram2_run0 0 0 3 7 (116833522949415) true = box27662_8_gram2_right := by decide +kernel

private def box27662_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram2_left.bind (run row27662Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27662_8_gram3_run0 : Option (Grid 12) := box27662_8_gram3_run0Rows.map Grid.ofRows
private theorem box27662_8_gram3_run0_eq : (box27662_8_gram2_left.bind (run row27662Orientation.signs 1 0xb387)) = box27662_8_gram3_run0 := by decide +kernel

private theorem box27662_8_gram3_run : box27662_8_gram2_left.bind (run row27662Orientation.signs 1 0xb387) = box27662_8_gram3_run0 :=
  box27662_8_gram3_run0_eq

private def box27662_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram3_run0 0 0 1 7 (-68451477373796) false).map Grid.toRows)
private def box27662_8_gram3_left : Option (Grid 12) := box27662_8_gram3_leftRows.map Grid.ofRows
private theorem box27662_8_gram3_left_eq : splitChild? row27662Orientation.signs box27662_8_gram3_run0 0 0 1 7 (-68451477373796) false = box27662_8_gram3_left := by decide +kernel

private def box27662_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram3_run0 0 0 1 7 (-68451477373796) true).map Grid.toRows)
private def box27662_8_gram3_right : Option (Grid 12) := box27662_8_gram3_rightRows.map Grid.ofRows
private theorem box27662_8_gram3_right_eq : splitChild? row27662Orientation.signs box27662_8_gram3_run0 0 0 1 7 (-68451477373796) true = box27662_8_gram3_right := by decide +kernel

private def box27662_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram3_left.bind (run row27662Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box27662_8_gram4_run0 : Option (Grid 12) := box27662_8_gram4_run0Rows.map Grid.ofRows
private theorem box27662_8_gram4_run0_eq : (box27662_8_gram3_left.bind (run row27662Orientation.signs 2 0x54718271)) = box27662_8_gram4_run0 := by decide +kernel

private theorem box27662_8_gram4_run : box27662_8_gram3_left.bind (run row27662Orientation.signs 2 0x54718271) = box27662_8_gram4_run0 :=
  box27662_8_gram4_run0_eq

private def box27662_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram4_run0 0 0 3 7 (71693881273668) false).map Grid.toRows)
private def box27662_8_gram4_left : Option (Grid 12) := box27662_8_gram4_leftRows.map Grid.ofRows
private theorem box27662_8_gram4_left_eq : splitChild? row27662Orientation.signs box27662_8_gram4_run0 0 0 3 7 (71693881273668) false = box27662_8_gram4_left := by decide +kernel

private def box27662_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram4_run0 0 0 3 7 (71693881273668) true).map Grid.toRows)
private def box27662_8_gram4_right : Option (Grid 12) := box27662_8_gram4_rightRows.map Grid.ofRows
private theorem box27662_8_gram4_right_eq : splitChild? row27662Orientation.signs box27662_8_gram4_run0 0 0 3 7 (71693881273668) true = box27662_8_gram4_right := by decide +kernel

private def box27662_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram4_left.bind (run row27662Orientation.signs 28 0xb054b493b083547380738043704380a1a0317031502143b9b5a8b4a8b3a873a885a7b3a7a38773a521a5a475a175a783ba73a073a7537031))).map Grid.toRows)
private def box27662_8_gram5_run0 : Option (Grid 12) := box27662_8_gram5_run0Rows.map Grid.ofRows
private theorem box27662_8_gram5_run0_eq : (box27662_8_gram4_left.bind (run row27662Orientation.signs 28 0xb054b493b083547380738043704380a1a0317031502143b9b5a8b4a8b3a873a885a7b3a7a38773a521a5a475a175a783ba73a073a7537031)) = box27662_8_gram5_run0 := by decide +kernel

private theorem box27662_8_gram5_run : box27662_8_gram4_left.bind (run row27662Orientation.signs 28 0xb054b493b083547380738043704380a1a0317031502143b9b5a8b4a8b3a873a885a7b3a7a38773a521a5a475a175a783ba73a073a7537031) = box27662_8_gram5_run0 :=
  box27662_8_gram5_run0_eq

def box27662_8_gram5 : Tree 12 := .close 28 0xb054b493b083547380738043704380a1a0317031502143b9b5a8b4a8b3a873a885a7b3a7a38773a521a5a475a175a783ba73a073a7537031
private theorem box27662_8_gram5_checked : box27662_8_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27662_8_gram5_run (by decide +kernel)

private def box27662_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram4_right.bind (run row27662Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27662_8_gram6_run0 : Option (Grid 12) := box27662_8_gram6_run0Rows.map Grid.ofRows
private theorem box27662_8_gram6_run0_eq : (box27662_8_gram4_right.bind (run row27662Orientation.signs 1 0x3210)) = box27662_8_gram6_run0 := by decide +kernel

private theorem box27662_8_gram6_run : box27662_8_gram4_right.bind (run row27662Orientation.signs 1 0x3210) = box27662_8_gram6_run0 :=
  box27662_8_gram6_run0_eq

private def box27662_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram6_run0 0 0 1 7 (-91561698861648) false).map Grid.toRows)
private def box27662_8_gram6_left : Option (Grid 12) := box27662_8_gram6_leftRows.map Grid.ofRows
private theorem box27662_8_gram6_left_eq : splitChild? row27662Orientation.signs box27662_8_gram6_run0 0 0 1 7 (-91561698861648) false = box27662_8_gram6_left := by decide +kernel

private def box27662_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram6_run0 0 0 1 7 (-91561698861648) true).map Grid.toRows)
private def box27662_8_gram6_right : Option (Grid 12) := box27662_8_gram6_rightRows.map Grid.ofRows
private theorem box27662_8_gram6_right_eq : splitChild? row27662Orientation.signs box27662_8_gram6_run0 0 0 1 7 (-91561698861648) true = box27662_8_gram6_right := by decide +kernel

private def box27662_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram6_left.bind (run row27662Orientation.signs 25 0x984040318521532150214350954021303210a283b08382735021213032102130321021738073504354714371827132717031))).map Grid.toRows)
private def box27662_8_gram7_run0 : Option (Grid 12) := box27662_8_gram7_run0Rows.map Grid.ofRows
private theorem box27662_8_gram7_run0_eq : (box27662_8_gram6_left.bind (run row27662Orientation.signs 25 0x984040318521532150214350954021303210a283b08382735021213032102130321021738073504354714371827132717031)) = box27662_8_gram7_run0 := by decide +kernel

private theorem box27662_8_gram7_run : box27662_8_gram6_left.bind (run row27662Orientation.signs 25 0x984040318521532150214350954021303210a283b08382735021213032102130321021738073504354714371827132717031) = box27662_8_gram7_run0 :=
  box27662_8_gram7_run0_eq

private def box27662_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram7_run0 0 0 3 7 (94263702111541) false).map Grid.toRows)
private def box27662_8_gram7_left : Option (Grid 12) := box27662_8_gram7_leftRows.map Grid.ofRows
private theorem box27662_8_gram7_left_eq : splitChild? row27662Orientation.signs box27662_8_gram7_run0 0 0 3 7 (94263702111541) false = box27662_8_gram7_left := by decide +kernel

private def box27662_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram7_run0 0 0 3 7 (94263702111541) true).map Grid.toRows)
private def box27662_8_gram7_right : Option (Grid 12) := box27662_8_gram7_rightRows.map Grid.ofRows
private theorem box27662_8_gram7_right_eq : splitChild? row27662Orientation.signs box27662_8_gram7_run0 0 0 3 7 (94263702111541) true = box27662_8_gram7_right := by decide +kernel

private def box27662_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram7_left.bind (run row27662Orientation.signs 32 0xb320b2a6b395b095ba75b09495a3b593b073a9535043a971a2319540a93043b9a9b8b5a8b4a8b3a7a475a175a783ba739873957385739173a0735073a7539753a781a4817031))).map Grid.toRows)
private def box27662_8_gram8_run0 : Option (Grid 12) := box27662_8_gram8_run0Rows.map Grid.ofRows
private theorem box27662_8_gram8_run0_eq : (box27662_8_gram7_left.bind (run row27662Orientation.signs 32 0xb320b2a6b395b095ba75b09495a3b593b073a9535043a971a2319540a93043b9a9b8b5a8b4a8b3a7a475a175a783ba739873957385739173a0735073a7539753a781a4817031)) = box27662_8_gram8_run0 := by decide +kernel

private def box27662_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram8_run0.bind (run row27662Orientation.signs 3 0xb320b2a6b395))).map Grid.toRows)
private def box27662_8_gram8_run32 : Option (Grid 12) := box27662_8_gram8_run32Rows.map Grid.ofRows
private theorem box27662_8_gram8_run32_eq : (box27662_8_gram8_run0.bind (run row27662Orientation.signs 3 0xb320b2a6b395)) = box27662_8_gram8_run32 := by decide +kernel

private theorem box27662_8_gram8_run : box27662_8_gram7_left.bind (run row27662Orientation.signs 35 0xb320b2a6b395b095ba75b09495a3b593b073a9535043a971a2319540a93043b9a9b8b5a8b4a8b3a7a475a175a783ba739873957385739173a0735073a7539753a781a4817031) = box27662_8_gram8_run32 :=
  run_from_eq row27662Orientation.signs 32 3 0xb320b2a6b395b095ba75b09495a3b593b073a9535043a971a2319540a93043b9a9b8b5a8b4a8b3a7a475a175a783ba739873957385739173a0735073a7539753a781a4817031 box27662_8_gram8_run0_eq (box27662_8_gram8_run32_eq)

def box27662_8_gram8 : Tree 12 := .close 35 0xb320b2a6b395b095ba75b09495a3b593b073a9535043a971a2319540a93043b9a9b8b5a8b4a8b3a7a475a175a783ba739873957385739173a0735073a7539753a781a4817031
private theorem box27662_8_gram8_checked : box27662_8_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27662_8_gram8_run (by decide +kernel)

private def box27662_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram7_right.bind (run row27662Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27662_8_gram9_run0 : Option (Grid 12) := box27662_8_gram9_run0Rows.map Grid.ofRows
private theorem box27662_8_gram9_run0_eq : (box27662_8_gram7_right.bind (run row27662Orientation.signs 2 0x31203271)) = box27662_8_gram9_run0 := by decide +kernel

private theorem box27662_8_gram9_run : box27662_8_gram7_right.bind (run row27662Orientation.signs 2 0x31203271) = box27662_8_gram9_run0 :=
  box27662_8_gram9_run0_eq

def box27662_8_gram9 : Tree 12 := .close 2 0x31203271
private theorem box27662_8_gram9_checked : box27662_8_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27662_8_gram9_run (by decide +kernel)

def box27662_8_gram7 : Tree 12 := .split 25 0x984040318521532150214350954021303210a283b08382735021213032102130321021738073504354714371827132717031 3 7 (94263702111541) box27662_8_gram8 box27662_8_gram9
private theorem box27662_8_gram7_checked : box27662_8_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27662_8_gram7_run box27662_8_gram7_left_eq box27662_8_gram7_right_eq box27662_8_gram8_checked box27662_8_gram9_checked

private def box27662_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram6_right.bind (run row27662Orientation.signs 2 0xb1875471))).map Grid.toRows)
private def box27662_8_gram10_run0 : Option (Grid 12) := box27662_8_gram10_run0Rows.map Grid.ofRows
private theorem box27662_8_gram10_run0_eq : (box27662_8_gram6_right.bind (run row27662Orientation.signs 2 0xb1875471)) = box27662_8_gram10_run0 := by decide +kernel

private theorem box27662_8_gram10_run : box27662_8_gram6_right.bind (run row27662Orientation.signs 2 0xb1875471) = box27662_8_gram10_run0 :=
  box27662_8_gram10_run0_eq

private def box27662_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram10_run0 0 0 3 7 (94263702111541) false).map Grid.toRows)
private def box27662_8_gram10_left : Option (Grid 12) := box27662_8_gram10_leftRows.map Grid.ofRows
private theorem box27662_8_gram10_left_eq : splitChild? row27662Orientation.signs box27662_8_gram10_run0 0 0 3 7 (94263702111541) false = box27662_8_gram10_left := by decide +kernel

private def box27662_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram10_run0 0 0 3 7 (94263702111541) true).map Grid.toRows)
private def box27662_8_gram10_right : Option (Grid 12) := box27662_8_gram10_rightRows.map Grid.ofRows
private theorem box27662_8_gram10_right_eq : splitChild? row27662Orientation.signs box27662_8_gram10_run0 0 0 3 7 (94263702111541) true = box27662_8_gram10_right := by decide +kernel

private def box27662_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram10_left.bind (run row27662Orientation.signs 32 0x80738043704340514350543043b9b4a8a47554735043ba81a4815021218043b9a1b8b4a8b193ba73827391438043321043b9b4a8b3a7b1a7a475a175a783ba73817321738073a75353717031))).map Grid.toRows)
private def box27662_8_gram11_run0 : Option (Grid 12) := box27662_8_gram11_run0Rows.map Grid.ofRows
private theorem box27662_8_gram11_run0_eq : (box27662_8_gram10_left.bind (run row27662Orientation.signs 32 0x80738043704340514350543043b9b4a8a47554735043ba81a4815021218043b9a1b8b4a8b193ba73827391438043321043b9b4a8b3a7b1a7a475a175a783ba73817321738073a75353717031)) = box27662_8_gram11_run0 := by decide +kernel

private def box27662_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram11_run0.bind (run row27662Orientation.signs 6 0x807380437043405143505430))).map Grid.toRows)
private def box27662_8_gram11_run32 : Option (Grid 12) := box27662_8_gram11_run32Rows.map Grid.ofRows
private theorem box27662_8_gram11_run32_eq : (box27662_8_gram11_run0.bind (run row27662Orientation.signs 6 0x807380437043405143505430)) = box27662_8_gram11_run32 := by decide +kernel

private theorem box27662_8_gram11_run : box27662_8_gram10_left.bind (run row27662Orientation.signs 38 0x80738043704340514350543043b9b4a8a47554735043ba81a4815021218043b9a1b8b4a8b193ba73827391438043321043b9b4a8b3a7b1a7a475a175a783ba73817321738073a75353717031) = box27662_8_gram11_run32 :=
  run_from_eq row27662Orientation.signs 32 6 0x80738043704340514350543043b9b4a8a47554735043ba81a4815021218043b9a1b8b4a8b193ba73827391438043321043b9b4a8b3a7b1a7a475a175a783ba73817321738073a75353717031 box27662_8_gram11_run0_eq (box27662_8_gram11_run32_eq)

def box27662_8_gram11 : Tree 12 := .close 38 0x80738043704340514350543043b9b4a8a47554735043ba81a4815021218043b9a1b8b4a8b193ba73827391438043321043b9b4a8b3a7b1a7a475a175a783ba73817321738073a75353717031
private theorem box27662_8_gram11_checked : box27662_8_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27662_8_gram11_run (by decide +kernel)

private def box27662_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram10_right.bind (run row27662Orientation.signs 18 0x21303210ba73a75385215321502121303210827321303210213032109573917321733271))).map Grid.toRows)
private def box27662_8_gram12_run0 : Option (Grid 12) := box27662_8_gram12_run0Rows.map Grid.ofRows
private theorem box27662_8_gram12_run0_eq : (box27662_8_gram10_right.bind (run row27662Orientation.signs 18 0x21303210ba73a75385215321502121303210827321303210213032109573917321733271)) = box27662_8_gram12_run0 := by decide +kernel

private theorem box27662_8_gram12_run : box27662_8_gram10_right.bind (run row27662Orientation.signs 18 0x21303210ba73a75385215321502121303210827321303210213032109573917321733271) = box27662_8_gram12_run0 :=
  box27662_8_gram12_run0_eq

private def box27662_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram12_run0 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27662_8_gram12_left : Option (Grid 12) := box27662_8_gram12_leftRows.map Grid.ofRows
private theorem box27662_8_gram12_left_eq : splitChild? row27662Orientation.signs box27662_8_gram12_run0 0 0 1 7 (-80006588117722) false = box27662_8_gram12_left := by decide +kernel

private def box27662_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram12_run0 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27662_8_gram12_right : Option (Grid 12) := box27662_8_gram12_rightRows.map Grid.ofRows
private theorem box27662_8_gram12_right_eq : splitChild? row27662Orientation.signs box27662_8_gram12_run0 0 0 1 7 (-80006588117722) true = box27662_8_gram12_right := by decide +kernel

private def box27662_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram12_left.bind (run row27662Orientation.signs 23 0x52b9b5a895b7b2a6ba75b593a2539253b572b35252719741532195402130b5a89173504385715471437152713271))).map Grid.toRows)
private def box27662_8_gram13_run0 : Option (Grid 12) := box27662_8_gram13_run0Rows.map Grid.ofRows
private theorem box27662_8_gram13_run0_eq : (box27662_8_gram12_left.bind (run row27662Orientation.signs 23 0x52b9b5a895b7b2a6ba75b593a2539253b572b35252719741532195402130b5a89173504385715471437152713271)) = box27662_8_gram13_run0 := by decide +kernel

private theorem box27662_8_gram13_run : box27662_8_gram12_left.bind (run row27662Orientation.signs 23 0x52b9b5a895b7b2a6ba75b593a2539253b572b35252719741532195402130b5a89173504385715471437152713271) = box27662_8_gram13_run0 :=
  box27662_8_gram13_run0_eq

def box27662_8_gram13 : Tree 12 := .close 23 0x52b9b5a895b7b2a6ba75b593a2539253b572b35252719741532195402130b5a89173504385715471437152713271
private theorem box27662_8_gram13_checked : box27662_8_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_8_gram13_run (by decide +kernel)

private def box27662_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram12_right.bind (run row27662Orientation.signs 20 0xb35298409540b5a8b193ba73a753b352857140515321b5a881738073504385715471437152717031))).map Grid.toRows)
private def box27662_8_gram14_run0 : Option (Grid 12) := box27662_8_gram14_run0Rows.map Grid.ofRows
private theorem box27662_8_gram14_run0_eq : (box27662_8_gram12_right.bind (run row27662Orientation.signs 20 0xb35298409540b5a8b193ba73a753b352857140515321b5a881738073504385715471437152717031)) = box27662_8_gram14_run0 := by decide +kernel

private theorem box27662_8_gram14_run : box27662_8_gram12_right.bind (run row27662Orientation.signs 20 0xb35298409540b5a8b193ba73a753b352857140515321b5a881738073504385715471437152717031) = box27662_8_gram14_run0 :=
  box27662_8_gram14_run0_eq

private def box27662_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram14_run0 0 0 3 7 (105548612530478) false).map Grid.toRows)
private def box27662_8_gram14_left : Option (Grid 12) := box27662_8_gram14_leftRows.map Grid.ofRows
private theorem box27662_8_gram14_left_eq : splitChild? row27662Orientation.signs box27662_8_gram14_run0 0 0 3 7 (105548612530478) false = box27662_8_gram14_left := by decide +kernel

private def box27662_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram14_run0 0 0 3 7 (105548612530478) true).map Grid.toRows)
private def box27662_8_gram14_right : Option (Grid 12) := box27662_8_gram14_rightRows.map Grid.ofRows
private theorem box27662_8_gram14_right_eq : splitChild? row27662Orientation.signs box27662_8_gram14_run0 0 0 3 7 (105548612530478) true = box27662_8_gram14_right := by decide +kernel

private def box27662_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram14_left.bind (run row27662Orientation.signs 8 0x43b9b4a8b3a7a475ba73a75353714371))).map Grid.toRows)
private def box27662_8_gram15_run0 : Option (Grid 12) := box27662_8_gram15_run0Rows.map Grid.ofRows
private theorem box27662_8_gram15_run0_eq : (box27662_8_gram14_left.bind (run row27662Orientation.signs 8 0x43b9b4a8b3a7a475ba73a75353714371)) = box27662_8_gram15_run0 := by decide +kernel

private theorem box27662_8_gram15_run : box27662_8_gram14_left.bind (run row27662Orientation.signs 8 0x43b9b4a8b3a7a475ba73a75353714371) = box27662_8_gram15_run0 :=
  box27662_8_gram15_run0_eq

def box27662_8_gram15 : Tree 12 := .close 8 0x43b9b4a8b3a7a475ba73a75353714371
private theorem box27662_8_gram15_checked : box27662_8_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27662_8_gram15_run (by decide +kernel)

private def box27662_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram14_right.bind (run row27662Orientation.signs 32 0xb2a6b29595a3ba93b5939283a953a253925395b2b352b281a281a97153715271a751974195419231532198402130a9b8a1b8b5a8b197b175a175b593ba73987395738273917381738073a753975332717031))).map Grid.toRows)
private def box27662_8_gram16_run0 : Option (Grid 12) := box27662_8_gram16_run0Rows.map Grid.ofRows
private theorem box27662_8_gram16_run0_eq : (box27662_8_gram14_right.bind (run row27662Orientation.signs 32 0xb2a6b29595a3ba93b5939283a953a253925395b2b352b281a281a97153715271a751974195419231532198402130a9b8a1b8b5a8b197b175a175b593ba73987395738273917381738073a753975332717031)) = box27662_8_gram16_run0 := by decide +kernel

private def box27662_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram16_run0.bind (run row27662Orientation.signs 9 0xb2a6b29595a3ba93b5939283a953a2539253))).map Grid.toRows)
private def box27662_8_gram16_run32 : Option (Grid 12) := box27662_8_gram16_run32Rows.map Grid.ofRows
private theorem box27662_8_gram16_run32_eq : (box27662_8_gram16_run0.bind (run row27662Orientation.signs 9 0xb2a6b29595a3ba93b5939283a953a2539253)) = box27662_8_gram16_run32 := by decide +kernel

private theorem box27662_8_gram16_run : box27662_8_gram14_right.bind (run row27662Orientation.signs 41 0xb2a6b29595a3ba93b5939283a953a253925395b2b352b281a281a97153715271a751974195419231532198402130a9b8a1b8b5a8b197b175a175b593ba73987395738273917381738073a753975332717031) = box27662_8_gram16_run32 :=
  run_from_eq row27662Orientation.signs 32 9 0xb2a6b29595a3ba93b5939283a953a253925395b2b352b281a281a97153715271a751974195419231532198402130a9b8a1b8b5a8b197b175a175b593ba73987395738273917381738073a753975332717031 box27662_8_gram16_run0_eq (box27662_8_gram16_run32_eq)

def box27662_8_gram16 : Tree 12 := .close 41 0xb2a6b29595a3ba93b5939283a953a253925395b2b352b281a281a97153715271a751974195419231532198402130a9b8a1b8b5a8b197b175a175b593ba73987395738273917381738073a753975332717031
private theorem box27662_8_gram16_checked : box27662_8_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27662_8_gram16_run (by decide +kernel)

def box27662_8_gram14 : Tree 12 := .split 20 0xb35298409540b5a8b193ba73a753b352857140515321b5a881738073504385715471437152717031 3 7 (105548612530478) box27662_8_gram15 box27662_8_gram16
private theorem box27662_8_gram14_checked : box27662_8_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27662_8_gram14_run box27662_8_gram14_left_eq box27662_8_gram14_right_eq box27662_8_gram15_checked box27662_8_gram16_checked

def box27662_8_gram12 : Tree 12 := .split 18 0x21303210ba73a75385215321502121303210827321303210213032109573917321733271 1 7 (-80006588117722) box27662_8_gram13 box27662_8_gram14
private theorem box27662_8_gram12_checked : box27662_8_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box27662_8_gram12_run box27662_8_gram12_left_eq box27662_8_gram12_right_eq box27662_8_gram13_checked box27662_8_gram14_checked

def box27662_8_gram10 : Tree 12 := .split 2 0xb1875471 3 7 (94263702111541) box27662_8_gram11 box27662_8_gram12
private theorem box27662_8_gram10_checked : box27662_8_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_8_gram10_run box27662_8_gram10_left_eq box27662_8_gram10_right_eq box27662_8_gram11_checked box27662_8_gram12_checked

def box27662_8_gram6 : Tree 12 := .split 1 0x3210 1 7 (-91561698861648) box27662_8_gram7 box27662_8_gram10
private theorem box27662_8_gram6_checked : box27662_8_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_8_gram6_run box27662_8_gram6_left_eq box27662_8_gram6_right_eq box27662_8_gram7_checked box27662_8_gram10_checked

def box27662_8_gram4 : Tree 12 := .split 2 0x54718271 3 7 (71693881273668) box27662_8_gram5 box27662_8_gram6
private theorem box27662_8_gram4_checked : box27662_8_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27662_8_gram4_run box27662_8_gram4_left_eq box27662_8_gram4_right_eq box27662_8_gram5_checked box27662_8_gram6_checked

private def box27662_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram3_right.bind (run row27662Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471))).map Grid.toRows)
private def box27662_8_gram17_run0 : Option (Grid 12) := box27662_8_gram17_run0Rows.map Grid.ofRows
private theorem box27662_8_gram17_run0_eq : (box27662_8_gram3_right.bind (run row27662Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471)) = box27662_8_gram17_run0 := by decide +kernel

private theorem box27662_8_gram17_run : box27662_8_gram3_right.bind (run row27662Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471) = box27662_8_gram17_run0 :=
  box27662_8_gram17_run0_eq

private def box27662_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram17_run0 0 0 3 7 (71693881273668) false).map Grid.toRows)
private def box27662_8_gram17_left : Option (Grid 12) := box27662_8_gram17_leftRows.map Grid.ofRows
private theorem box27662_8_gram17_left_eq : splitChild? row27662Orientation.signs box27662_8_gram17_run0 0 0 3 7 (71693881273668) false = box27662_8_gram17_left := by decide +kernel

private def box27662_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram17_run0 0 0 3 7 (71693881273668) true).map Grid.toRows)
private def box27662_8_gram17_right : Option (Grid 12) := box27662_8_gram17_rightRows.map Grid.ofRows
private theorem box27662_8_gram17_right_eq : splitChild? row27662Orientation.signs box27662_8_gram17_run0 0 0 3 7 (71693881273668) true = box27662_8_gram17_right := by decide +kernel

private def box27662_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram17_left.bind (run row27662Orientation.signs 6 0x31a773a5a175a783a7535371))).map Grid.toRows)
private def box27662_8_gram18_run0 : Option (Grid 12) := box27662_8_gram18_run0Rows.map Grid.ofRows
private theorem box27662_8_gram18_run0_eq : (box27662_8_gram17_left.bind (run row27662Orientation.signs 6 0x31a773a5a175a783a7535371)) = box27662_8_gram18_run0 := by decide +kernel

private theorem box27662_8_gram18_run : box27662_8_gram17_left.bind (run row27662Orientation.signs 6 0x31a773a5a175a783a7535371) = box27662_8_gram18_run0 :=
  box27662_8_gram18_run0_eq

def box27662_8_gram18 : Tree 12 := .close 6 0x31a773a5a175a783a7535371
private theorem box27662_8_gram18_checked : box27662_8_gram18.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27662_8_gram18_run (by decide +kernel)

private def box27662_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram17_right.bind (run row27662Orientation.signs 32 0xb1939143b37143717341b31043b9b4a8b375b175b194b094b084b593ba71b47140519541b580b5a8b4a8a475a175b194b094b174b083ba73a753914380435043a78185718471537143b9b4a8b3a7a475a1757154a783ba738073a75384715471537150717031))).map Grid.toRows)
private def box27662_8_gram19_run0 : Option (Grid 12) := box27662_8_gram19_run0Rows.map Grid.ofRows
private theorem box27662_8_gram19_run0_eq : (box27662_8_gram17_right.bind (run row27662Orientation.signs 32 0xb1939143b37143717341b31043b9b4a8b375b175b194b094b084b593ba71b47140519541b580b5a8b4a8a475a175b194b094b174b083ba73a753914380435043a78185718471537143b9b4a8b3a7a475a1757154a783ba738073a75384715471537150717031)) = box27662_8_gram19_run0 := by decide +kernel

private def box27662_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram19_run0.bind (run row27662Orientation.signs 19 0xb1939143b37143717341b31043b9b4a8b375b175b194b094b084b593ba71b47140519541b580))).map Grid.toRows)
private def box27662_8_gram19_run32 : Option (Grid 12) := box27662_8_gram19_run32Rows.map Grid.ofRows
private theorem box27662_8_gram19_run32_eq : (box27662_8_gram19_run0.bind (run row27662Orientation.signs 19 0xb1939143b37143717341b31043b9b4a8b375b175b194b094b084b593ba71b47140519541b580)) = box27662_8_gram19_run32 := by decide +kernel

private theorem box27662_8_gram19_run : box27662_8_gram17_right.bind (run row27662Orientation.signs 51 0xb1939143b37143717341b31043b9b4a8b375b175b194b094b084b593ba71b47140519541b580b5a8b4a8a475a175b194b094b174b083ba73a753914380435043a78185718471537143b9b4a8b3a7a475a1757154a783ba738073a75384715471537150717031) = box27662_8_gram19_run32 :=
  run_from_eq row27662Orientation.signs 32 19 0xb1939143b37143717341b31043b9b4a8b375b175b194b094b084b593ba71b47140519541b580b5a8b4a8a475a175b194b094b174b083ba73a753914380435043a78185718471537143b9b4a8b3a7a475a1757154a783ba738073a75384715471537150717031 box27662_8_gram19_run0_eq (box27662_8_gram19_run32_eq)

def box27662_8_gram19 : Tree 12 := .close 51 0xb1939143b37143717341b31043b9b4a8b375b175b194b094b084b593ba71b47140519541b580b5a8b4a8a475a175b194b094b174b083ba73a753914380435043a78185718471537143b9b4a8b3a7a475a1757154a783ba738073a75384715471537150717031
private theorem box27662_8_gram19_checked : box27662_8_gram19.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27662_8_gram19_run (by decide +kernel)

def box27662_8_gram17 : Tree 12 := .split 13 0x7154547171545471715454717154547171545471854171545471 3 7 (71693881273668) box27662_8_gram18 box27662_8_gram19
private theorem box27662_8_gram17_checked : box27662_8_gram17.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27662_8_gram17_run box27662_8_gram17_left_eq box27662_8_gram17_right_eq box27662_8_gram18_checked box27662_8_gram19_checked

def box27662_8_gram3 : Tree 12 := .split 1 0xb387 1 7 (-68451477373796) box27662_8_gram4 box27662_8_gram17
private theorem box27662_8_gram3_checked : box27662_8_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27662_8_gram3_run box27662_8_gram3_left_eq box27662_8_gram3_right_eq box27662_8_gram4_checked box27662_8_gram17_checked

private def box27662_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram2_right.bind (run row27662Orientation.signs 5 0x32102130b3973275a753))).map Grid.toRows)
private def box27662_8_gram20_run0 : Option (Grid 12) := box27662_8_gram20_run0Rows.map Grid.ofRows
private theorem box27662_8_gram20_run0_eq : (box27662_8_gram2_right.bind (run row27662Orientation.signs 5 0x32102130b3973275a753)) = box27662_8_gram20_run0 := by decide +kernel

private theorem box27662_8_gram20_run : box27662_8_gram2_right.bind (run row27662Orientation.signs 5 0x32102130b3973275a753) = box27662_8_gram20_run0 :=
  box27662_8_gram20_run0_eq

private def box27662_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram20_run0 0 0 1 7 (-68451477373796) false).map Grid.toRows)
private def box27662_8_gram20_left : Option (Grid 12) := box27662_8_gram20_leftRows.map Grid.ofRows
private theorem box27662_8_gram20_left_eq : splitChild? row27662Orientation.signs box27662_8_gram20_run0 0 0 1 7 (-68451477373796) false = box27662_8_gram20_left := by decide +kernel

private def box27662_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_8_gram20_run0 0 0 1 7 (-68451477373796) true).map Grid.toRows)
private def box27662_8_gram20_right : Option (Grid 12) := box27662_8_gram20_rightRows.map Grid.ofRows
private theorem box27662_8_gram20_right_eq : splitChild? row27662Orientation.signs box27662_8_gram20_run0 0 0 1 7 (-68451477373796) true = box27662_8_gram20_right := by decide +kernel

private def box27662_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram20_left.bind (run row27662Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27662_8_gram21_run0 : Option (Grid 12) := box27662_8_gram21_run0Rows.map Grid.ofRows
private theorem box27662_8_gram21_run0_eq : (box27662_8_gram20_left.bind (run row27662Orientation.signs 2 0x31203271)) = box27662_8_gram21_run0 := by decide +kernel

private theorem box27662_8_gram21_run : box27662_8_gram20_left.bind (run row27662Orientation.signs 2 0x31203271) = box27662_8_gram21_run0 :=
  box27662_8_gram21_run0_eq

def box27662_8_gram21 : Tree 12 := .close 2 0x31203271
private theorem box27662_8_gram21_checked : box27662_8_gram21.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27662_8_gram21_run (by decide +kernel)

private def box27662_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram20_right.bind (run row27662Orientation.signs 32 0xb975b593975395b2b352b27192715271923173215321954021303210b5a8b197857154715271327140519731ba2150212130b197a1757154b1939173a25350435471437132718541973171545471))).map Grid.toRows)
private def box27662_8_gram22_run0 : Option (Grid 12) := box27662_8_gram22_run0Rows.map Grid.ofRows
private theorem box27662_8_gram22_run0_eq : (box27662_8_gram20_right.bind (run row27662Orientation.signs 32 0xb975b593975395b2b352b27192715271923173215321954021303210b5a8b197857154715271327140519731ba2150212130b197a1757154b1939173a25350435471437132718541973171545471)) = box27662_8_gram22_run0 := by decide +kernel

private def box27662_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_8_gram22_run0.bind (run row27662Orientation.signs 7 0xb975b593975395b2b352b2719271))).map Grid.toRows)
private def box27662_8_gram22_run32 : Option (Grid 12) := box27662_8_gram22_run32Rows.map Grid.ofRows
private theorem box27662_8_gram22_run32_eq : (box27662_8_gram22_run0.bind (run row27662Orientation.signs 7 0xb975b593975395b2b352b2719271)) = box27662_8_gram22_run32 := by decide +kernel

private theorem box27662_8_gram22_run : box27662_8_gram20_right.bind (run row27662Orientation.signs 39 0xb975b593975395b2b352b27192715271923173215321954021303210b5a8b197857154715271327140519731ba2150212130b197a1757154b1939173a25350435471437132718541973171545471) = box27662_8_gram22_run32 :=
  run_from_eq row27662Orientation.signs 32 7 0xb975b593975395b2b352b27192715271923173215321954021303210b5a8b197857154715271327140519731ba2150212130b197a1757154b1939173a25350435471437132718541973171545471 box27662_8_gram22_run0_eq (box27662_8_gram22_run32_eq)

def box27662_8_gram22 : Tree 12 := .close 39 0xb975b593975395b2b352b27192715271923173215321954021303210b5a8b197857154715271327140519731ba2150212130b197a1757154b1939173a25350435471437132718541973171545471
private theorem box27662_8_gram22_checked : box27662_8_gram22.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box27662_8_gram22_run (by decide +kernel)

def box27662_8_gram20 : Tree 12 := .split 5 0x32102130b3973275a753 1 7 (-68451477373796) box27662_8_gram21 box27662_8_gram22
private theorem box27662_8_gram20_checked : box27662_8_gram20.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27662_8_gram20_run box27662_8_gram20_left_eq box27662_8_gram20_right_eq box27662_8_gram21_checked box27662_8_gram22_checked

def box27662_8_gram2 : Tree 12 := .split 1 0x9574 3 7 (116833522949415) box27662_8_gram3 box27662_8_gram20
private theorem box27662_8_gram2_checked : box27662_8_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_8_gram2_run box27662_8_gram2_left_eq box27662_8_gram2_right_eq box27662_8_gram3_checked box27662_8_gram20_checked

def box27662_8_gram0 : Tree 12 := .split 7 0xb27676b297b4a152a05243909240 1 7 (-114671920349500) box27662_8_gram1 box27662_8_gram2
private theorem box27662_8_gram0_checked : box27662_8_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_8_start = true :=
  Tree.checkToFrom_split_eq box27662_8_gram0_run box27662_8_gram0_left_eq box27662_8_gram0_right_eq box27662_8_gram1_checked box27662_8_gram2_checked

def box27662_8 : CoherenceTree 12 := .box box27662_8_gram0

theorem box27662_8_checked : box27662_8.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27662_8_gram0)
    box27662_8_start_eq box27662_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
