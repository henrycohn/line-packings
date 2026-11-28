module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11134_3_start : Option (Grid 12) := box11134_3_startRows.map Grid.ofRows
private theorem box11134_3_start_eq : (some (angleStart row11134Pattern row11134Cuts (204896190859312, 205265626766245))) = box11134_3_start := by decide +kernel

private def box11134_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_start.bind (run row11134Orientation.signs 7 0x93b8b39893b8b398321093b82140))).map Grid.toRows)
private def box11134_3_gram0_run0 : Option (Grid 12) := box11134_3_gram0_run0Rows.map Grid.ofRows
private theorem box11134_3_gram0_run0_eq : (box11134_3_start.bind (run row11134Orientation.signs 7 0x93b8b39893b8b398321093b82140)) = box11134_3_gram0_run0 := by decide +kernel

private theorem box11134_3_gram0_run : box11134_3_start.bind (run row11134Orientation.signs 7 0x93b8b39893b8b398321093b82140) = box11134_3_gram0_run0 :=
  box11134_3_gram0_run0_eq

private def box11134_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_3_gram0_run0 0 0 3 6 (111046945961443) false).map Grid.toRows)
private def box11134_3_gram0_left : Option (Grid 12) := box11134_3_gram0_leftRows.map Grid.ofRows
private theorem box11134_3_gram0_left_eq : splitChild? row11134Orientation.signs box11134_3_gram0_run0 0 0 3 6 (111046945961443) false = box11134_3_gram0_left := by decide +kernel

private def box11134_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_3_gram0_run0 0 0 3 6 (111046945961443) true).map Grid.toRows)
private def box11134_3_gram0_right : Option (Grid 12) := box11134_3_gram0_rightRows.map Grid.ofRows
private theorem box11134_3_gram0_right_eq : splitChild? row11134Orientation.signs box11134_3_gram0_run0 0 0 3 6 (111046945961443) true = box11134_3_gram0_right := by decide +kernel

private theorem box11134_3_gram1_run : box11134_3_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_3_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_3_gram0_left

private def box11134_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_3_gram0_left 0 0 3 4 (100172743658291) false).map Grid.toRows)
private def box11134_3_gram1_left : Option (Grid 12) := box11134_3_gram1_leftRows.map Grid.ofRows
private theorem box11134_3_gram1_left_eq : splitChild? row11134Orientation.signs box11134_3_gram0_left 0 0 3 4 (100172743658291) false = box11134_3_gram1_left := by decide +kernel

private def box11134_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_3_gram0_left 0 0 3 4 (100172743658291) true).map Grid.toRows)
private def box11134_3_gram1_right : Option (Grid 12) := box11134_3_gram1_rightRows.map Grid.ofRows
private theorem box11134_3_gram1_right_eq : splitChild? row11134Orientation.signs box11134_3_gram0_left 0 0 3 4 (100172743658291) true = box11134_3_gram1_right := by decide +kernel

private def box11134_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_gram1_left.bind (run row11134Orientation.signs 4 0xb243321021404031))).map Grid.toRows)
private def box11134_3_gram2_run0 : Option (Grid 12) := box11134_3_gram2_run0Rows.map Grid.ofRows
private theorem box11134_3_gram2_run0_eq : (box11134_3_gram1_left.bind (run row11134Orientation.signs 4 0xb243321021404031)) = box11134_3_gram2_run0 := by decide +kernel

private theorem box11134_3_gram2_run : box11134_3_gram1_left.bind (run row11134Orientation.signs 4 0xb243321021404031) = box11134_3_gram2_run0 :=
  box11134_3_gram2_run0_eq

private def box11134_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_3_gram2_run0 0 0 3 6 (63937605559042) false).map Grid.toRows)
private def box11134_3_gram2_left : Option (Grid 12) := box11134_3_gram2_leftRows.map Grid.ofRows
private theorem box11134_3_gram2_left_eq : splitChild? row11134Orientation.signs box11134_3_gram2_run0 0 0 3 6 (63937605559042) false = box11134_3_gram2_left := by decide +kernel

private def box11134_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_3_gram2_run0 0 0 3 6 (63937605559042) true).map Grid.toRows)
private def box11134_3_gram2_right : Option (Grid 12) := box11134_3_gram2_rightRows.map Grid.ofRows
private theorem box11134_3_gram2_right_eq : splitChild? row11134Orientation.signs box11134_3_gram2_run0 0 0 3 6 (63937605559042) true = box11134_3_gram2_right := by decide +kernel

private def box11134_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_gram2_left.bind (run row11134Orientation.signs 9 0x4320439632b44081843193b8b39893648163))).map Grid.toRows)
private def box11134_3_gram3_run0 : Option (Grid 12) := box11134_3_gram3_run0Rows.map Grid.ofRows
private theorem box11134_3_gram3_run0_eq : (box11134_3_gram2_left.bind (run row11134Orientation.signs 9 0x4320439632b44081843193b8b39893648163)) = box11134_3_gram3_run0 := by decide +kernel

private theorem box11134_3_gram3_run : box11134_3_gram2_left.bind (run row11134Orientation.signs 9 0x4320439632b44081843193b8b39893648163) = box11134_3_gram3_run0 :=
  box11134_3_gram3_run0_eq

def box11134_3_gram3 : Tree 12 := .close 9 0x4320439632b44081843193b8b39893648163
private theorem box11134_3_gram3_checked : box11134_3_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box11134_3_gram3_run (by decide +kernel)

private theorem box11134_3_gram4_run : box11134_3_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_3_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_3_gram2_right

private def box11134_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_3_gram2_right 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11134_3_gram4_left : Option (Grid 12) := box11134_3_gram4_leftRows.map Grid.ofRows
private theorem box11134_3_gram4_left_eq : splitChild? row11134Orientation.signs box11134_3_gram2_right 0 0 3 4 (58500504407466) false = box11134_3_gram4_left := by decide +kernel

private def box11134_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_3_gram2_right 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11134_3_gram4_right : Option (Grid 12) := box11134_3_gram4_rightRows.map Grid.ofRows
private theorem box11134_3_gram4_right_eq : splitChild? row11134Orientation.signs box11134_3_gram2_right 0 0 3 4 (58500504407466) true = box11134_3_gram4_right := by decide +kernel

private def box11134_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_gram4_left.bind (run row11134Orientation.signs 9 0xb983b342324093b8b3989364b243b3424031))).map Grid.toRows)
private def box11134_3_gram5_run0 : Option (Grid 12) := box11134_3_gram5_run0Rows.map Grid.ofRows
private theorem box11134_3_gram5_run0_eq : (box11134_3_gram4_left.bind (run row11134Orientation.signs 9 0xb983b342324093b8b3989364b243b3424031)) = box11134_3_gram5_run0 := by decide +kernel

private theorem box11134_3_gram5_run : box11134_3_gram4_left.bind (run row11134Orientation.signs 9 0xb983b342324093b8b3989364b243b3424031) = box11134_3_gram5_run0 :=
  box11134_3_gram5_run0_eq

def box11134_3_gram5 : Tree 12 := .close 9 0xb983b342324093b8b3989364b243b3424031
private theorem box11134_3_gram5_checked : box11134_3_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11134_3_gram5_run (by decide +kernel)

private def box11134_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_gram4_right.bind (run row11134Orientation.signs 15 0x864284324280824082b9926484b3827372634263b2439243b34232404031))).map Grid.toRows)
private def box11134_3_gram6_run0 : Option (Grid 12) := box11134_3_gram6_run0Rows.map Grid.ofRows
private theorem box11134_3_gram6_run0_eq : (box11134_3_gram4_right.bind (run row11134Orientation.signs 15 0x864284324280824082b9926484b3827372634263b2439243b34232404031)) = box11134_3_gram6_run0 := by decide +kernel

private theorem box11134_3_gram6_run : box11134_3_gram4_right.bind (run row11134Orientation.signs 15 0x864284324280824082b9926484b3827372634263b2439243b34232404031) = box11134_3_gram6_run0 :=
  box11134_3_gram6_run0_eq

def box11134_3_gram6 : Tree 12 := .close 15 0x864284324280824082b9926484b3827372634263b2439243b34232404031
private theorem box11134_3_gram6_checked : box11134_3_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11134_3_gram6_run (by decide +kernel)

def box11134_3_gram4 : Tree 12 := .split 0 0x0 3 4 (58500504407466) box11134_3_gram5 box11134_3_gram6
private theorem box11134_3_gram4_checked : box11134_3_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_3_gram4_run box11134_3_gram4_left_eq box11134_3_gram4_right_eq box11134_3_gram5_checked box11134_3_gram6_checked

def box11134_3_gram2 : Tree 12 := .split 4 0xb243321021404031 3 6 (63937605559042) box11134_3_gram3 box11134_3_gram4
private theorem box11134_3_gram2_checked : box11134_3_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_3_gram2_run box11134_3_gram2_left_eq box11134_3_gram2_right_eq box11134_3_gram3_checked box11134_3_gram4_checked

private def box11134_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_3_gram7_run0 : Option (Grid 12) := box11134_3_gram7_run0Rows.map Grid.ofRows
private theorem box11134_3_gram7_run0_eq : (box11134_3_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_3_gram7_run0 := by decide +kernel

private theorem box11134_3_gram7_run : box11134_3_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_3_gram7_run0 :=
  box11134_3_gram7_run0_eq

def box11134_3_gram7 : Tree 12 := .close 1 0x3041
private theorem box11134_3_gram7_checked : box11134_3_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_3_gram7_run (by decide +kernel)

def box11134_3_gram1 : Tree 12 := .split 0 0x0 3 4 (100172743658291) box11134_3_gram2 box11134_3_gram7
private theorem box11134_3_gram1_checked : box11134_3_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_3_gram1_run box11134_3_gram1_left_eq box11134_3_gram1_right_eq box11134_3_gram2_checked box11134_3_gram7_checked

private def box11134_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_gram0_right.bind (run row11134Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11134_3_gram8_run0 : Option (Grid 12) := box11134_3_gram8_run0Rows.map Grid.ofRows
private theorem box11134_3_gram8_run0_eq : (box11134_3_gram0_right.bind (run row11134Orientation.signs 1 0x4362)) = box11134_3_gram8_run0 := by decide +kernel

private theorem box11134_3_gram8_run : box11134_3_gram0_right.bind (run row11134Orientation.signs 1 0x4362) = box11134_3_gram8_run0 :=
  box11134_3_gram8_run0_eq

private def box11134_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_3_gram8_run0 0 0 3 4 (73511987176307) false).map Grid.toRows)
private def box11134_3_gram8_left : Option (Grid 12) := box11134_3_gram8_leftRows.map Grid.ofRows
private theorem box11134_3_gram8_left_eq : splitChild? row11134Orientation.signs box11134_3_gram8_run0 0 0 3 4 (73511987176307) false = box11134_3_gram8_left := by decide +kernel

private def box11134_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_3_gram8_run0 0 0 3 4 (73511987176307) true).map Grid.toRows)
private def box11134_3_gram8_right : Option (Grid 12) := box11134_3_gram8_rightRows.map Grid.ofRows
private theorem box11134_3_gram8_right_eq : splitChild? row11134Orientation.signs box11134_3_gram8_run0 0 0 3 4 (73511987176307) true = box11134_3_gram8_right := by decide +kernel

private def box11134_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_gram8_left.bind (run row11134Orientation.signs 32 0x842121308420321082b932a993b892b8b398a3974296a2b5b2a584b392a3ba9384938193a943b243a2439162b342a342826143212130321082b932a993b8b398a3974296a2b592a3ba9381932130321093b8b398a397a2b532b4ba93b2439162b3422130321093b8b398a39732b48273b2439243b34272612130321093b8b39832b4b243213093b8b39832b4b24393b8b398b342a342876193b8b243b3423240b3989364b2434031))).map Grid.toRows)
private def box11134_3_gram9_run0 : Option (Grid 12) := box11134_3_gram9_run0Rows.map Grid.ofRows
private theorem box11134_3_gram9_run0_eq : (box11134_3_gram8_left.bind (run row11134Orientation.signs 32 0x842121308420321082b932a993b892b8b398a3974296a2b5b2a584b392a3ba9384938193a943b243a2439162b342a342826143212130321082b932a993b8b398a3974296a2b592a3ba9381932130321093b8b398a397a2b532b4ba93b2439162b3422130321093b8b398a39732b48273b2439243b34272612130321093b8b39832b4b243213093b8b39832b4b24393b8b398b342a342876193b8b243b3423240b3989364b2434031)) = box11134_3_gram9_run0 := by decide +kernel

private def box11134_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_gram9_run0.bind (run row11134Orientation.signs 32 0x842121308420321082b932a993b892b8b398a3974296a2b5b2a584b392a3ba9384938193a943b243a2439162b342a342826143212130321082b932a993b8b398a3974296a2b592a3ba9381932130321093b8b398a397a2b532b4ba93b2439162b3422130321093b8))).map Grid.toRows)
private def box11134_3_gram9_run32 : Option (Grid 12) := box11134_3_gram9_run32Rows.map Grid.ofRows
private theorem box11134_3_gram9_run32_eq : (box11134_3_gram9_run0.bind (run row11134Orientation.signs 32 0x842121308420321082b932a993b892b8b398a3974296a2b5b2a584b392a3ba9384938193a943b243a2439162b342a342826143212130321082b932a993b8b398a3974296a2b592a3ba9381932130321093b8b398a397a2b532b4ba93b2439162b3422130321093b8)) = box11134_3_gram9_run32 := by decide +kernel

private def box11134_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_gram9_run32.bind (run row11134Orientation.signs 20 0x842121308420321082b932a993b892b8b398a3974296a2b5b2a584b392a3ba9384938193a943b243))).map Grid.toRows)
private def box11134_3_gram9_run64 : Option (Grid 12) := box11134_3_gram9_run64Rows.map Grid.ofRows
private theorem box11134_3_gram9_run64_eq : (box11134_3_gram9_run32.bind (run row11134Orientation.signs 20 0x842121308420321082b932a993b892b8b398a3974296a2b5b2a584b392a3ba9384938193a943b243)) = box11134_3_gram9_run64 := by decide +kernel

private theorem box11134_3_gram9_run : box11134_3_gram8_left.bind (run row11134Orientation.signs 84 0x842121308420321082b932a993b892b8b398a3974296a2b5b2a584b392a3ba9384938193a943b243a2439162b342a342826143212130321082b932a993b8b398a3974296a2b592a3ba9381932130321093b8b398a397a2b532b4ba93b2439162b3422130321093b8b398a39732b48273b2439243b34272612130321093b8b39832b4b243213093b8b39832b4b24393b8b398b342a342876193b8b243b3423240b3989364b2434031) = box11134_3_gram9_run64 :=
  run_from_eq row11134Orientation.signs 32 52 0x842121308420321082b932a993b892b8b398a3974296a2b5b2a584b392a3ba9384938193a943b243a2439162b342a342826143212130321082b932a993b8b398a3974296a2b592a3ba9381932130321093b8b398a397a2b532b4ba93b2439162b3422130321093b8b398a39732b48273b2439243b34272612130321093b8b39832b4b243213093b8b39832b4b24393b8b398b342a342876193b8b243b3423240b3989364b2434031 box11134_3_gram9_run0_eq (run_from_eq row11134Orientation.signs 32 20 0x842121308420321082b932a993b892b8b398a3974296a2b5b2a584b392a3ba9384938193a943b243a2439162b342a342826143212130321082b932a993b8b398a3974296a2b592a3ba9381932130321093b8b398a397a2b532b4ba93b2439162b3422130321093b8 box11134_3_gram9_run32_eq (box11134_3_gram9_run64_eq))

def box11134_3_gram9 : Tree 12 := .close 84 0x842121308420321082b932a993b892b8b398a3974296a2b5b2a584b392a3ba9384938193a943b243a2439162b342a342826143212130321082b932a993b8b398a3974296a2b592a3ba9381932130321093b8b398a397a2b532b4ba93b2439162b3422130321093b8b398a39732b48273b2439243b34272612130321093b8b39832b4b243213093b8b39832b4b24393b8b398b342a342876193b8b243b3423240b3989364b2434031
private theorem box11134_3_gram9_checked : box11134_3_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box11134_3_gram9_run (by decide +kernel)

private def box11134_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_3_gram8_right.bind (run row11134Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11134_3_gram10_run0 : Option (Grid 12) := box11134_3_gram10_run0Rows.map Grid.ofRows
private theorem box11134_3_gram10_run0_eq : (box11134_3_gram8_right.bind (run row11134Orientation.signs 2 0x31203264)) = box11134_3_gram10_run0 := by decide +kernel

private theorem box11134_3_gram10_run : box11134_3_gram8_right.bind (run row11134Orientation.signs 2 0x31203264) = box11134_3_gram10_run0 :=
  box11134_3_gram10_run0_eq

def box11134_3_gram10 : Tree 12 := .close 2 0x31203264
private theorem box11134_3_gram10_checked : box11134_3_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box11134_3_gram10_run (by decide +kernel)

def box11134_3_gram8 : Tree 12 := .split 1 0x4362 3 4 (73511987176307) box11134_3_gram9 box11134_3_gram10
private theorem box11134_3_gram8_checked : box11134_3_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_3_gram8_run box11134_3_gram8_left_eq box11134_3_gram8_right_eq box11134_3_gram9_checked box11134_3_gram10_checked

def box11134_3_gram0 : Tree 12 := .split 7 0x93b8b39893b8b398321093b82140 3 6 (111046945961443) box11134_3_gram1 box11134_3_gram8
private theorem box11134_3_gram0_checked : box11134_3_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_3_start = true :=
  Tree.checkToFrom_split_eq box11134_3_gram0_run box11134_3_gram0_left_eq box11134_3_gram0_right_eq box11134_3_gram1_checked box11134_3_gram8_checked

def box11134_3 : CoherenceTree 12 := .box box11134_3_gram0

theorem box11134_3_checked : box11134_3.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11134_3_gram0)
    box11134_3_start_eq box11134_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
