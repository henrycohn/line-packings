module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_10_gram144_run : box5674_10_gram70_right.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram70_right :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram70_right

private def box5674_10_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram70_right 0 0 7 9 (-70267208676881) false).map Grid.toRows)
private def box5674_10_gram144_left : Option (Grid 12) := box5674_10_gram144_leftRows.map Grid.ofRows
private theorem box5674_10_gram144_left_eq : splitChild? row5674Orientation.signs box5674_10_gram70_right 0 0 7 9 (-70267208676881) false = box5674_10_gram144_left := by decide +kernel

private def box5674_10_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram70_right 0 0 7 9 (-70267208676881) true).map Grid.toRows)
private def box5674_10_gram144_right : Option (Grid 12) := box5674_10_gram144_rightRows.map Grid.ofRows
private theorem box5674_10_gram144_right_eq : splitChild? row5674Orientation.signs box5674_10_gram70_right 0 0 7 9 (-70267208676881) true = box5674_10_gram144_right := by decide +kernel

private def box5674_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram144_left.bind (run row5674Orientation.signs 8 0xa3973296b293932121303210329693629162932121303210329693212130321053963296916293212130321032969162932121303210329693212130321032969162932121303210329693212130329693219162))).map Grid.toRows)
private def box5674_10_gram145_run0 : Option (Grid 12) := box5674_10_gram145_run0Rows.map Grid.ofRows
private theorem box5674_10_gram145_run0_eq : (box5674_10_gram144_left.bind (run row5674Orientation.signs 8 0xa3973296b293932121303210329693629162932121303210329693212130321053963296916293212130321032969162932121303210329693212130321032969162932121303210329693212130329693219162)) = box5674_10_gram145_run0 := by decide +kernel

private def box5674_10_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram145_run0.bind (run row5674Orientation.signs 8 0xa3973296b2939321213032103296936291629321213032103296932121303210539632969162932121303210329691629321213032103296932121303210329691629321))).map Grid.toRows)
private def box5674_10_gram145_run8 : Option (Grid 12) := box5674_10_gram145_run8Rows.map Grid.ofRows
private theorem box5674_10_gram145_run8_eq : (box5674_10_gram145_run0.bind (run row5674Orientation.signs 8 0xa3973296b2939321213032103296936291629321213032103296932121303210539632969162932121303210329691629321213032103296932121303210329691629321)) = box5674_10_gram145_run8 := by decide +kernel

private def box5674_10_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram145_run8.bind (run row5674Orientation.signs 8 0xa3973296b29393212130321032969362916293212130321032969321213032105396329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_10_gram145_run16 : Option (Grid 12) := box5674_10_gram145_run16Rows.map Grid.ofRows
private theorem box5674_10_gram145_run16_eq : (box5674_10_gram145_run8.bind (run row5674Orientation.signs 8 0xa3973296b29393212130321032969362916293212130321032969321213032105396329691629321213032103296916293212130)) = box5674_10_gram145_run16 := by decide +kernel

private def box5674_10_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram145_run16.bind (run row5674Orientation.signs 8 0xa3973296b293932121303210329693629162932121303210329693212130321053963296))).map Grid.toRows)
private def box5674_10_gram145_run24 : Option (Grid 12) := box5674_10_gram145_run24Rows.map Grid.ofRows
private theorem box5674_10_gram145_run24_eq : (box5674_10_gram145_run16.bind (run row5674Orientation.signs 8 0xa3973296b293932121303210329693629162932121303210329693212130321053963296)) = box5674_10_gram145_run24 := by decide +kernel

private def box5674_10_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram145_run24.bind (run row5674Orientation.signs 8 0xa3973296b2939321213032103296936291629321))).map Grid.toRows)
private def box5674_10_gram145_run32 : Option (Grid 12) := box5674_10_gram145_run32Rows.map Grid.ofRows
private theorem box5674_10_gram145_run32_eq : (box5674_10_gram145_run24.bind (run row5674Orientation.signs 8 0xa3973296b2939321213032103296936291629321)) = box5674_10_gram145_run32 := by decide +kernel

private def box5674_10_gram145_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram145_run32.bind (run row5674Orientation.signs 2 0xa3973296))).map Grid.toRows)
private def box5674_10_gram145_run40 : Option (Grid 12) := box5674_10_gram145_run40Rows.map Grid.ofRows
private theorem box5674_10_gram145_run40_eq : (box5674_10_gram145_run32.bind (run row5674Orientation.signs 2 0xa3973296)) = box5674_10_gram145_run40 := by decide +kernel

private theorem box5674_10_gram145_run : box5674_10_gram144_left.bind (run row5674Orientation.signs 42 0xa3973296b293932121303210329693629162932121303210329693212130321053963296916293212130321032969162932121303210329693212130321032969162932121303210329693212130329693219162) = box5674_10_gram145_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0xa3973296b293932121303210329693629162932121303210329693212130321053963296916293212130321032969162932121303210329693212130321032969162932121303210329693212130329693219162 box5674_10_gram145_run0_eq (run_from_eq row5674Orientation.signs 8 26 0xa3973296b2939321213032103296936291629321213032103296932121303210539632969162932121303210329691629321213032103296932121303210329691629321 box5674_10_gram145_run8_eq (run_from_eq row5674Orientation.signs 8 18 0xa3973296b29393212130321032969362916293212130321032969321213032105396329691629321213032103296916293212130 box5674_10_gram145_run16_eq (run_from_eq row5674Orientation.signs 8 10 0xa3973296b293932121303210329693629162932121303210329693212130321053963296 box5674_10_gram145_run24_eq (run_from_eq row5674Orientation.signs 8 2 0xa3973296b2939321213032103296936291629321 box5674_10_gram145_run32_eq (box5674_10_gram145_run40_eq)))))

private def box5674_10_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram145_run40 0 0 3 9 (-96877717937097) false).map Grid.toRows)
private def box5674_10_gram145_left : Option (Grid 12) := box5674_10_gram145_leftRows.map Grid.ofRows
private theorem box5674_10_gram145_left_eq : splitChild? row5674Orientation.signs box5674_10_gram145_run40 0 0 3 9 (-96877717937097) false = box5674_10_gram145_left := by decide +kernel

private def box5674_10_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram145_run40 0 0 3 9 (-96877717937097) true).map Grid.toRows)
private def box5674_10_gram145_right : Option (Grid 12) := box5674_10_gram145_rightRows.map Grid.ofRows
private theorem box5674_10_gram145_right_eq : splitChild? row5674Orientation.signs box5674_10_gram145_run40 0 0 3 9 (-96877717937097) true = box5674_10_gram145_right := by decide +kernel

private def box5674_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram145_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram146_run0 : Option (Grid 12) := box5674_10_gram146_run0Rows.map Grid.ofRows
private theorem box5674_10_gram146_run0_eq : (box5674_10_gram145_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram146_run0 := by decide +kernel

private theorem box5674_10_gram146_run : box5674_10_gram145_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram146_run0 :=
  box5674_10_gram146_run0_eq

def box5674_10_gram146 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram146_checked : box5674_10_gram146.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram145_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram146_run (by decide +kernel)

private def box5674_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram145_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b29372939263a3b253b29362b9325320321095baa39753963296a29595b3a2b3ba93b293926393625062b932213053203210))).map Grid.toRows)
private def box5674_10_gram147_run0 : Option (Grid 12) := box5674_10_gram147_run0Rows.map Grid.ofRows
private theorem box5674_10_gram147_run0_eq : (box5674_10_gram145_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b29372939263a3b253b29362b9325320321095baa39753963296a29595b3a2b3ba93b293926393625062b932213053203210)) = box5674_10_gram147_run0 := by decide +kernel

private def box5674_10_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram147_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b29372939263a3b253b29362b9325320321095baa39753963296a29595b3a2b3ba93))).map Grid.toRows)
private def box5674_10_gram147_run8 : Option (Grid 12) := box5674_10_gram147_run8Rows.map Grid.ofRows
private theorem box5674_10_gram147_run8_eq : (box5674_10_gram147_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b29372939263a3b253b29362b9325320321095baa39753963296a29595b3a2b3ba93)) = box5674_10_gram147_run8 := by decide +kernel

private def box5674_10_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram147_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b29372939263a3b253b29362b93253203210))).map Grid.toRows)
private def box5674_10_gram147_run16 : Option (Grid 12) := box5674_10_gram147_run16Rows.map Grid.ofRows
private theorem box5674_10_gram147_run16_eq : (box5674_10_gram147_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b29372939263a3b253b29362b93253203210)) = box5674_10_gram147_run16 := by decide +kernel

private def box5674_10_gram147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram147_run16.bind (run row5674Orientation.signs 6 0x72a5a29595b3a2b37593b293))).map Grid.toRows)
private def box5674_10_gram147_run24 : Option (Grid 12) := box5674_10_gram147_run24Rows.map Grid.ofRows
private theorem box5674_10_gram147_run24_eq : (box5674_10_gram147_run16.bind (run row5674Orientation.signs 6 0x72a5a29595b3a2b37593b293)) = box5674_10_gram147_run24 := by decide +kernel

private theorem box5674_10_gram147_run : box5674_10_gram145_right.bind (run row5674Orientation.signs 30 0x72a5a29595b3a2b37593b29372939263a3b253b29362b9325320321095baa39753963296a29595b3a2b3ba93b293926393625062b932213053203210) = box5674_10_gram147_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x72a5a29595b3a2b37593b29372939263a3b253b29362b9325320321095baa39753963296a29595b3a2b3ba93b293926393625062b932213053203210 box5674_10_gram147_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x72a5a29595b3a2b37593b29372939263a3b253b29362b9325320321095baa39753963296a29595b3a2b3ba93 box5674_10_gram147_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x72a5a29595b3a2b37593b29372939263a3b253b29362b93253203210 box5674_10_gram147_run16_eq (box5674_10_gram147_run24_eq)))

def box5674_10_gram147 : Tree 12 := .close 30 0x72a5a29595b3a2b37593b29372939263a3b253b29362b9325320321095baa39753963296a29595b3a2b3ba93b293926393625062b932213053203210
private theorem box5674_10_gram147_checked : box5674_10_gram147.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram145_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram147_run (by decide +kernel)

def box5674_10_gram145 : Tree 12 := .split 42 0xa3973296b293932121303210329693629162932121303210329693212130321053963296916293212130321032969162932121303210329693212130321032969162932121303210329693212130329693219162 3 9 (-96877717937097) box5674_10_gram146 box5674_10_gram147
private theorem box5674_10_gram145_checked : box5674_10_gram145.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram144_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram145_run box5674_10_gram145_left_eq box5674_10_gram145_right_eq box5674_10_gram146_checked box5674_10_gram147_checked

private def box5674_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram144_right.bind (run row5674Orientation.signs 8 0x3296b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296932121303296916293212130))).map Grid.toRows)
private def box5674_10_gram148_run0 : Option (Grid 12) := box5674_10_gram148_run0Rows.map Grid.ofRows
private theorem box5674_10_gram148_run0_eq : (box5674_10_gram144_right.bind (run row5674Orientation.signs 8 0x3296b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296932121303296916293212130)) = box5674_10_gram148_run0 := by decide +kernel

private def box5674_10_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram148_run0.bind (run row5674Orientation.signs 8 0x3296b2939321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130))).map Grid.toRows)
private def box5674_10_gram148_run8 : Option (Grid 12) := box5674_10_gram148_run8Rows.map Grid.ofRows
private theorem box5674_10_gram148_run8_eq : (box5674_10_gram148_run0.bind (run row5674Orientation.signs 8 0x3296b2939321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130)) = box5674_10_gram148_run8 := by decide +kernel

private def box5674_10_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram148_run8.bind (run row5674Orientation.signs 8 0x3296b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_10_gram148_run16 : Option (Grid 12) := box5674_10_gram148_run16Rows.map Grid.ofRows
private theorem box5674_10_gram148_run16_eq : (box5674_10_gram148_run8.bind (run row5674Orientation.signs 8 0x3296b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_10_gram148_run16 := by decide +kernel

private def box5674_10_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram148_run16.bind (run row5674Orientation.signs 8 0x3296b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_10_gram148_run24 : Option (Grid 12) := box5674_10_gram148_run24Rows.map Grid.ofRows
private theorem box5674_10_gram148_run24_eq : (box5674_10_gram148_run16.bind (run row5674Orientation.signs 8 0x3296b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162)) = box5674_10_gram148_run24 := by decide +kernel

private def box5674_10_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram148_run24.bind (run row5674Orientation.signs 8 0x3296b2939321213032103296936291629321213032103296916293212130))).map Grid.toRows)
private def box5674_10_gram148_run32 : Option (Grid 12) := box5674_10_gram148_run32Rows.map Grid.ofRows
private theorem box5674_10_gram148_run32_eq : (box5674_10_gram148_run24.bind (run row5674Orientation.signs 8 0x3296b2939321213032103296936291629321213032103296916293212130)) = box5674_10_gram148_run32 := by decide +kernel

private def box5674_10_gram148_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram148_run32.bind (run row5674Orientation.signs 7 0x3296b29393212130321032969362))).map Grid.toRows)
private def box5674_10_gram148_run40 : Option (Grid 12) := box5674_10_gram148_run40Rows.map Grid.ofRows
private theorem box5674_10_gram148_run40_eq : (box5674_10_gram148_run32.bind (run row5674Orientation.signs 7 0x3296b29393212130321032969362)) = box5674_10_gram148_run40 := by decide +kernel

private theorem box5674_10_gram148_run : box5674_10_gram144_right.bind (run row5674Orientation.signs 47 0x3296b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296932121303296916293212130) = box5674_10_gram148_run40 :=
  run_from_eq row5674Orientation.signs 8 39 0x3296b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296932121303296916293212130 box5674_10_gram148_run0_eq (run_from_eq row5674Orientation.signs 8 31 0x3296b2939321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130 box5674_10_gram148_run8_eq (run_from_eq row5674Orientation.signs 8 23 0x3296b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_10_gram148_run16_eq (run_from_eq row5674Orientation.signs 8 15 0x3296b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162 box5674_10_gram148_run24_eq (run_from_eq row5674Orientation.signs 8 7 0x3296b2939321213032103296936291629321213032103296916293212130 box5674_10_gram148_run32_eq (box5674_10_gram148_run40_eq)))))

private def box5674_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram148_run40 0 0 3 9 (-96877717937097) false).map Grid.toRows)
private def box5674_10_gram148_left : Option (Grid 12) := box5674_10_gram148_leftRows.map Grid.ofRows
private theorem box5674_10_gram148_left_eq : splitChild? row5674Orientation.signs box5674_10_gram148_run40 0 0 3 9 (-96877717937097) false = box5674_10_gram148_left := by decide +kernel

private def box5674_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram148_run40 0 0 3 9 (-96877717937097) true).map Grid.toRows)
private def box5674_10_gram148_right : Option (Grid 12) := box5674_10_gram148_rightRows.map Grid.ofRows
private theorem box5674_10_gram148_right_eq : splitChild? row5674Orientation.signs box5674_10_gram148_run40 0 0 3 9 (-96877717937097) true = box5674_10_gram148_right := by decide +kernel

private def box5674_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram148_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram149_run0 : Option (Grid 12) := box5674_10_gram149_run0Rows.map Grid.ofRows
private theorem box5674_10_gram149_run0_eq : (box5674_10_gram148_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram149_run0 := by decide +kernel

private theorem box5674_10_gram149_run : box5674_10_gram148_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram149_run0 :=
  box5674_10_gram149_run0_eq

def box5674_10_gram149 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram149_checked : box5674_10_gram149.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram148_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram149_run (by decide +kernel)

private def box5674_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram148_right.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b9326132603221305320321095b653963296b293926393625062b93221303210))).map Grid.toRows)
private def box5674_10_gram150_run0 : Option (Grid 12) := box5674_10_gram150_run0Rows.map Grid.ofRows
private theorem box5674_10_gram150_run0_eq : (box5674_10_gram148_right.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b9326132603221305320321095b653963296b293926393625062b93221303210)) = box5674_10_gram150_run0 := by decide +kernel

private def box5674_10_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram150_run0.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b9326132603221305320321095b65396))).map Grid.toRows)
private def box5674_10_gram150_run8 : Option (Grid 12) := box5674_10_gram150_run8Rows.map Grid.ofRows
private theorem box5674_10_gram150_run8_eq : (box5674_10_gram150_run0.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b9326132603221305320321095b65396)) = box5674_10_gram150_run8 := by decide +kernel

private def box5674_10_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram150_run8.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062))).map Grid.toRows)
private def box5674_10_gram150_run16 : Option (Grid 12) := box5674_10_gram150_run16Rows.map Grid.ofRows
private theorem box5674_10_gram150_run16_eq : (box5674_10_gram150_run8.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062)) = box5674_10_gram150_run16 := by decide +kernel

private def box5674_10_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram150_run16.bind (run row5674Orientation.signs 8 0x605260325032532165b021305120321053975097))).map Grid.toRows)
private def box5674_10_gram150_run24 : Option (Grid 12) := box5674_10_gram150_run24Rows.map Grid.ofRows
private theorem box5674_10_gram150_run24_eq : (box5674_10_gram150_run16.bind (run row5674Orientation.signs 8 0x605260325032532165b021305120321053975097)) = box5674_10_gram150_run24 := by decide +kernel

private def box5674_10_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram150_run24.bind (run row5674Orientation.signs 2 0x60526032))).map Grid.toRows)
private def box5674_10_gram150_run32 : Option (Grid 12) := box5674_10_gram150_run32Rows.map Grid.ofRows
private theorem box5674_10_gram150_run32_eq : (box5674_10_gram150_run24.bind (run row5674Orientation.signs 2 0x60526032)) = box5674_10_gram150_run32 := by decide +kernel

private theorem box5674_10_gram150_run : box5674_10_gram148_right.bind (run row5674Orientation.signs 34 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b9326132603221305320321095b653963296b293926393625062b93221303210) = box5674_10_gram150_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b9326132603221305320321095b653963296b293926393625062b93221303210 box5674_10_gram150_run0_eq (run_from_eq row5674Orientation.signs 8 18 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b9326132603221305320321095b65396 box5674_10_gram150_run8_eq (run_from_eq row5674Orientation.signs 8 10 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062 box5674_10_gram150_run16_eq (run_from_eq row5674Orientation.signs 8 2 0x605260325032532165b021305120321053975097 box5674_10_gram150_run24_eq (box5674_10_gram150_run32_eq))))

def box5674_10_gram150 : Tree 12 := .close 34 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b9326132603221305320321095b653963296b293926393625062b93221303210
private theorem box5674_10_gram150_checked : box5674_10_gram150.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram148_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram150_run (by decide +kernel)

def box5674_10_gram148 : Tree 12 := .split 47 0x3296b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296932121303296916293212130 3 9 (-96877717937097) box5674_10_gram149 box5674_10_gram150
private theorem box5674_10_gram148_checked : box5674_10_gram148.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram144_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram148_run box5674_10_gram148_left_eq box5674_10_gram148_right_eq box5674_10_gram149_checked box5674_10_gram150_checked

def box5674_10_gram144 : Tree 12 := .split 0 0x0 7 9 (-70267208676881) box5674_10_gram145 box5674_10_gram148
theorem box5674_10_gram144_checked : box5674_10_gram144.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram70_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram144_run box5674_10_gram144_left_eq box5674_10_gram144_right_eq box5674_10_gram145_checked box5674_10_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
