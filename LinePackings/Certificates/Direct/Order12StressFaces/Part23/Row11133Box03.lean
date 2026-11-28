module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11133_3_start : Option (Grid 12) := box11133_3_startRows.map Grid.ofRows
private theorem box11133_3_start_eq : (some (angleStart row11133Pattern row11133Cuts (204896190859312, 205265626766245))) = box11133_3_start := by decide +kernel

private def box11133_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_start.bind (run row11133Orientation.signs 9 0xb2a5a2b5b2a5a2b5b2a53210a2b5214095a7))).map Grid.toRows)
private def box11133_3_gram0_run0 : Option (Grid 12) := box11133_3_gram0_run0Rows.map Grid.ofRows
private theorem box11133_3_gram0_run0_eq : (box11133_3_start.bind (run row11133Orientation.signs 9 0xb2a5a2b5b2a5a2b5b2a53210a2b5214095a7)) = box11133_3_gram0_run0 := by decide +kernel

private theorem box11133_3_gram0_run : box11133_3_start.bind (run row11133Orientation.signs 9 0xb2a5a2b5b2a5a2b5b2a53210a2b5214095a7) = box11133_3_gram0_run0 :=
  box11133_3_gram0_run0_eq

private def box11133_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram0_run0 0 0 3 6 (111046945961443) false).map Grid.toRows)
private def box11133_3_gram0_left : Option (Grid 12) := box11133_3_gram0_leftRows.map Grid.ofRows
private theorem box11133_3_gram0_left_eq : splitChild? row11133Orientation.signs box11133_3_gram0_run0 0 0 3 6 (111046945961443) false = box11133_3_gram0_left := by decide +kernel

private def box11133_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram0_run0 0 0 3 6 (111046945961443) true).map Grid.toRows)
private def box11133_3_gram0_right : Option (Grid 12) := box11133_3_gram0_rightRows.map Grid.ofRows
private theorem box11133_3_gram0_right_eq : splitChild? row11133Orientation.signs box11133_3_gram0_run0 0 0 3 6 (111046945961443) true = box11133_3_gram0_right := by decide +kernel

private theorem box11133_3_gram1_run : box11133_3_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_3_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_3_gram0_left

private def box11133_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram0_left 0 0 3 4 (100172743658291) false).map Grid.toRows)
private def box11133_3_gram1_left : Option (Grid 12) := box11133_3_gram1_leftRows.map Grid.ofRows
private theorem box11133_3_gram1_left_eq : splitChild? row11133Orientation.signs box11133_3_gram0_left 0 0 3 4 (100172743658291) false = box11133_3_gram1_left := by decide +kernel

private def box11133_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram0_left 0 0 3 4 (100172743658291) true).map Grid.toRows)
private def box11133_3_gram1_right : Option (Grid 12) := box11133_3_gram1_rightRows.map Grid.ofRows
private theorem box11133_3_gram1_right_eq : splitChild? row11133Orientation.signs box11133_3_gram0_left 0 0 3 4 (100172743658291) true = box11133_3_gram1_right := by decide +kernel

private theorem box11133_3_gram2_run : box11133_3_gram1_left.bind (run row11133Orientation.signs 0 0x0) = box11133_3_gram1_left :=
  run_from_zero row11133Orientation.signs 0 box11133_3_gram1_left

private def box11133_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram1_left 0 0 3 6 (63937605559042) false).map Grid.toRows)
private def box11133_3_gram2_left : Option (Grid 12) := box11133_3_gram2_leftRows.map Grid.ofRows
private theorem box11133_3_gram2_left_eq : splitChild? row11133Orientation.signs box11133_3_gram1_left 0 0 3 6 (63937605559042) false = box11133_3_gram2_left := by decide +kernel

private def box11133_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram1_left 0 0 3 6 (63937605559042) true).map Grid.toRows)
private def box11133_3_gram2_right : Option (Grid 12) := box11133_3_gram2_rightRows.map Grid.ofRows
private theorem box11133_3_gram2_right_eq : splitChild? row11133Orientation.signs box11133_3_gram1_left 0 0 3 6 (63937605559042) true = box11133_3_gram2_right := by decide +kernel

private def box11133_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram2_left.bind (run row11133Orientation.signs 2 0x70636031))).map Grid.toRows)
private def box11133_3_gram3_run0 : Option (Grid 12) := box11133_3_gram3_run0Rows.map Grid.ofRows
private theorem box11133_3_gram3_run0_eq : (box11133_3_gram2_left.bind (run row11133Orientation.signs 2 0x70636031)) = box11133_3_gram3_run0 := by decide +kernel

private theorem box11133_3_gram3_run : box11133_3_gram2_left.bind (run row11133Orientation.signs 2 0x70636031) = box11133_3_gram3_run0 :=
  box11133_3_gram3_run0_eq

private def box11133_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram3_run0 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11133_3_gram3_left : Option (Grid 12) := box11133_3_gram3_leftRows.map Grid.ofRows
private theorem box11133_3_gram3_left_eq : splitChild? row11133Orientation.signs box11133_3_gram3_run0 0 0 3 4 (58500504407466) false = box11133_3_gram3_left := by decide +kernel

private def box11133_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram3_run0 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11133_3_gram3_right : Option (Grid 12) := box11133_3_gram3_rightRows.map Grid.ofRows
private theorem box11133_3_gram3_right_eq : splitChild? row11133Orientation.signs box11133_3_gram3_run0 0 0 3 4 (58500504407466) true = box11133_3_gram3_right := by decide +kernel

private def box11133_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram3_left.bind (run row11133Orientation.signs 10 0xb2a5a2b5b2a5a2b5b24360323240b39893644031))).map Grid.toRows)
private def box11133_3_gram4_run0 : Option (Grid 12) := box11133_3_gram4_run0Rows.map Grid.ofRows
private theorem box11133_3_gram4_run0_eq : (box11133_3_gram3_left.bind (run row11133Orientation.signs 10 0xb2a5a2b5b2a5a2b5b24360323240b39893644031)) = box11133_3_gram4_run0 := by decide +kernel

private theorem box11133_3_gram4_run : box11133_3_gram3_left.bind (run row11133Orientation.signs 10 0xb2a5a2b5b2a5a2b5b24360323240b39893644031) = box11133_3_gram4_run0 :=
  box11133_3_gram4_run0_eq

private def box11133_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram4_run0 0 0 3 6 (40382935357842) false).map Grid.toRows)
private def box11133_3_gram4_left : Option (Grid 12) := box11133_3_gram4_leftRows.map Grid.ofRows
private theorem box11133_3_gram4_left_eq : splitChild? row11133Orientation.signs box11133_3_gram4_run0 0 0 3 6 (40382935357842) false = box11133_3_gram4_left := by decide +kernel

private def box11133_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram4_run0 0 0 3 6 (40382935357842) true).map Grid.toRows)
private def box11133_3_gram4_right : Option (Grid 12) := box11133_3_gram4_rightRows.map Grid.ofRows
private theorem box11133_3_gram4_right_eq : splitChild? row11133Orientation.signs box11133_3_gram4_run0 0 0 3 6 (40382935357842) true = box11133_3_gram4_right := by decide +kernel

private def box11133_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram4_left.bind (run row11133Orientation.signs 7 0x439884b3b3423210b39893642163))).map Grid.toRows)
private def box11133_3_gram5_run0 : Option (Grid 12) := box11133_3_gram5_run0Rows.map Grid.ofRows
private theorem box11133_3_gram5_run0_eq : (box11133_3_gram4_left.bind (run row11133Orientation.signs 7 0x439884b3b3423210b39893642163)) = box11133_3_gram5_run0 := by decide +kernel

private theorem box11133_3_gram5_run : box11133_3_gram4_left.bind (run row11133Orientation.signs 7 0x439884b3b3423210b39893642163) = box11133_3_gram5_run0 :=
  box11133_3_gram5_run0_eq

def box11133_3_gram5 : Tree 12 := .close 7 0x439884b3b3423210b39893642163
private theorem box11133_3_gram5_checked : box11133_3_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11133_3_gram5_run (by decide +kernel)

private def box11133_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram4_right.bind (run row11133Orientation.signs 32 0xb983b943b4a2b34232612130321093b84398a2b5b2a532b484b3b98342632163b243b3422130321093b8a2b5b2a532b442632163b243b34221303210a2b5b2a532b42163b24321303210a2b5b2a532b421632130a2b5b2a532b4b2433260a2b5b2a5b24360323260a2b5b2a5b24360323260a2b5b243603232606031))).map Grid.toRows)
private def box11133_3_gram6_run0 : Option (Grid 12) := box11133_3_gram6_run0Rows.map Grid.ofRows
private theorem box11133_3_gram6_run0_eq : (box11133_3_gram4_right.bind (run row11133Orientation.signs 32 0xb983b943b4a2b34232612130321093b84398a2b5b2a532b484b3b98342632163b243b3422130321093b8a2b5b2a532b442632163b243b34221303210a2b5b2a532b42163b24321303210a2b5b2a532b421632130a2b5b2a532b4b2433260a2b5b2a5b24360323260a2b5b2a5b24360323260a2b5b243603232606031)) = box11133_3_gram6_run0 := by decide +kernel

private def box11133_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram6_run0.bind (run row11133Orientation.signs 30 0xb983b943b4a2b34232612130321093b84398a2b5b2a532b484b3b98342632163b243b3422130321093b8a2b5b2a532b442632163b243b34221303210))).map Grid.toRows)
private def box11133_3_gram6_run32 : Option (Grid 12) := box11133_3_gram6_run32Rows.map Grid.ofRows
private theorem box11133_3_gram6_run32_eq : (box11133_3_gram6_run0.bind (run row11133Orientation.signs 30 0xb983b943b4a2b34232612130321093b84398a2b5b2a532b484b3b98342632163b243b3422130321093b8a2b5b2a532b442632163b243b34221303210)) = box11133_3_gram6_run32 := by decide +kernel

private theorem box11133_3_gram6_run : box11133_3_gram4_right.bind (run row11133Orientation.signs 62 0xb983b943b4a2b34232612130321093b84398a2b5b2a532b484b3b98342632163b243b3422130321093b8a2b5b2a532b442632163b243b34221303210a2b5b2a532b42163b24321303210a2b5b2a532b421632130a2b5b2a532b4b2433260a2b5b2a5b24360323260a2b5b2a5b24360323260a2b5b243603232606031) = box11133_3_gram6_run32 :=
  run_from_eq row11133Orientation.signs 32 30 0xb983b943b4a2b34232612130321093b84398a2b5b2a532b484b3b98342632163b243b3422130321093b8a2b5b2a532b442632163b243b34221303210a2b5b2a532b42163b24321303210a2b5b2a532b421632130a2b5b2a532b4b2433260a2b5b2a5b24360323260a2b5b2a5b24360323260a2b5b243603232606031 box11133_3_gram6_run0_eq (box11133_3_gram6_run32_eq)

def box11133_3_gram6 : Tree 12 := .close 62 0xb983b943b4a2b34232612130321093b84398a2b5b2a532b484b3b98342632163b243b3422130321093b8a2b5b2a532b442632163b243b34221303210a2b5b2a532b42163b24321303210a2b5b2a532b421632130a2b5b2a532b4b2433260a2b5b2a5b24360323260a2b5b2a5b24360323260a2b5b243603232606031
private theorem box11133_3_gram6_checked : box11133_3_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11133_3_gram6_run (by decide +kernel)

def box11133_3_gram4 : Tree 12 := .split 10 0xb2a5a2b5b2a5a2b5b24360323240b39893644031 3 6 (40382935357842) box11133_3_gram5 box11133_3_gram6
private theorem box11133_3_gram4_checked : box11133_3_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_3_gram4_run box11133_3_gram4_left_eq box11133_3_gram4_right_eq box11133_3_gram5_checked box11133_3_gram6_checked

private def box11133_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram3_right.bind (run row11133Orientation.signs 16 0x439884b0b043b042b2a5b073b74272612130a2b5b243b3423240743093644031))).map Grid.toRows)
private def box11133_3_gram7_run0 : Option (Grid 12) := box11133_3_gram7_run0Rows.map Grid.ofRows
private theorem box11133_3_gram7_run0_eq : (box11133_3_gram3_right.bind (run row11133Orientation.signs 16 0x439884b0b043b042b2a5b073b74272612130a2b5b243b3423240743093644031)) = box11133_3_gram7_run0 := by decide +kernel

private theorem box11133_3_gram7_run : box11133_3_gram3_right.bind (run row11133Orientation.signs 16 0x439884b0b043b042b2a5b073b74272612130a2b5b243b3423240743093644031) = box11133_3_gram7_run0 :=
  box11133_3_gram7_run0_eq

def box11133_3_gram7 : Tree 12 := .close 16 0x439884b0b043b042b2a5b073b74272612130a2b5b243b3423240743093644031
private theorem box11133_3_gram7_checked : box11133_3_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11133_3_gram7_run (by decide +kernel)

def box11133_3_gram3 : Tree 12 := .split 2 0x70636031 3 4 (58500504407466) box11133_3_gram4 box11133_3_gram7
private theorem box11133_3_gram3_checked : box11133_3_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_3_gram3_run box11133_3_gram3_left_eq box11133_3_gram3_right_eq box11133_3_gram4_checked box11133_3_gram7_checked

private theorem box11133_3_gram8_run : box11133_3_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_3_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_3_gram2_right

private def box11133_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram2_right 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11133_3_gram8_left : Option (Grid 12) := box11133_3_gram8_leftRows.map Grid.ofRows
private theorem box11133_3_gram8_left_eq : splitChild? row11133Orientation.signs box11133_3_gram2_right 0 0 3 4 (58500504407466) false = box11133_3_gram8_left := by decide +kernel

private def box11133_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram2_right 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11133_3_gram8_right : Option (Grid 12) := box11133_3_gram8_rightRows.map Grid.ofRows
private theorem box11133_3_gram8_right_eq : splitChild? row11133Orientation.signs box11133_3_gram2_right 0 0 3 4 (58500504407466) true = box11133_3_gram8_right := by decide +kernel

private def box11133_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram8_left.bind (run row11133Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11133_3_gram9_run0 : Option (Grid 12) := box11133_3_gram9_run0Rows.map Grid.ofRows
private theorem box11133_3_gram9_run0_eq : (box11133_3_gram8_left.bind (run row11133Orientation.signs 2 0x32404031)) = box11133_3_gram9_run0 := by decide +kernel

private theorem box11133_3_gram9_run : box11133_3_gram8_left.bind (run row11133Orientation.signs 2 0x32404031) = box11133_3_gram9_run0 :=
  box11133_3_gram9_run0_eq

private def box11133_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram9_run0 0 0 3 6 (87492275760242) false).map Grid.toRows)
private def box11133_3_gram9_left : Option (Grid 12) := box11133_3_gram9_leftRows.map Grid.ofRows
private theorem box11133_3_gram9_left_eq : splitChild? row11133Orientation.signs box11133_3_gram9_run0 0 0 3 6 (87492275760242) false = box11133_3_gram9_left := by decide +kernel

private def box11133_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram9_run0 0 0 3 6 (87492275760242) true).map Grid.toRows)
private def box11133_3_gram9_right : Option (Grid 12) := box11133_3_gram9_rightRows.map Grid.ofRows
private theorem box11133_3_gram9_right_eq : splitChild? row11133Orientation.signs box11133_3_gram9_run0 0 0 3 6 (87492275760242) true = box11133_3_gram9_right := by decide +kernel

private theorem box11133_3_gram10_run : box11133_3_gram9_left.bind (run row11133Orientation.signs 0 0x0) = box11133_3_gram9_left :=
  run_from_zero row11133Orientation.signs 0 box11133_3_gram9_left

private def box11133_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram9_left 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11133_3_gram10_left : Option (Grid 12) := box11133_3_gram10_leftRows.map Grid.ofRows
private theorem box11133_3_gram10_left_eq : splitChild? row11133Orientation.signs box11133_3_gram9_left 0 0 3 4 (37664384782054) false = box11133_3_gram10_left := by decide +kernel

private def box11133_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram9_left 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11133_3_gram10_right : Option (Grid 12) := box11133_3_gram10_rightRows.map Grid.ofRows
private theorem box11133_3_gram10_right_eq : splitChild? row11133Orientation.signs box11133_3_gram9_left 0 0 3 4 (37664384782054) true = box11133_3_gram10_right := by decide +kernel

private def box11133_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram10_left.bind (run row11133Orientation.signs 10 0xb3848493b483b34243b88493b342324093644031))).map Grid.toRows)
private def box11133_3_gram11_run0 : Option (Grid 12) := box11133_3_gram11_run0Rows.map Grid.ofRows
private theorem box11133_3_gram11_run0_eq : (box11133_3_gram10_left.bind (run row11133Orientation.signs 10 0xb3848493b483b34243b88493b342324093644031)) = box11133_3_gram11_run0 := by decide +kernel

private theorem box11133_3_gram11_run : box11133_3_gram10_left.bind (run row11133Orientation.signs 10 0xb3848493b483b34243b88493b342324093644031) = box11133_3_gram11_run0 :=
  box11133_3_gram11_run0_eq

def box11133_3_gram11 : Tree 12 := .close 10 0xb3848493b483b34243b88493b342324093644031
private theorem box11133_3_gram11_checked : box11133_3_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box11133_3_gram11_run (by decide +kernel)

private def box11133_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram10_right.bind (run row11133Orientation.signs 11 0xb0848493b043b342b04232409364b043b34240313240))).map Grid.toRows)
private def box11133_3_gram12_run0 : Option (Grid 12) := box11133_3_gram12_run0Rows.map Grid.ofRows
private theorem box11133_3_gram12_run0_eq : (box11133_3_gram10_right.bind (run row11133Orientation.signs 11 0xb0848493b043b342b04232409364b043b34240313240)) = box11133_3_gram12_run0 := by decide +kernel

private theorem box11133_3_gram12_run : box11133_3_gram10_right.bind (run row11133Orientation.signs 11 0xb0848493b043b342b04232409364b043b34240313240) = box11133_3_gram12_run0 :=
  box11133_3_gram12_run0_eq

def box11133_3_gram12 : Tree 12 := .close 11 0xb0848493b043b342b04232409364b043b34240313240
private theorem box11133_3_gram12_checked : box11133_3_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box11133_3_gram12_run (by decide +kernel)

def box11133_3_gram10 : Tree 12 := .split 0 0x0 3 4 (37664384782054) box11133_3_gram11 box11133_3_gram12
private theorem box11133_3_gram10_checked : box11133_3_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box11133_3_gram10_run box11133_3_gram10_left_eq box11133_3_gram10_right_eq box11133_3_gram11_checked box11133_3_gram12_checked

private theorem box11133_3_gram13_run : box11133_3_gram9_right.bind (run row11133Orientation.signs 0 0x0) = box11133_3_gram9_right :=
  run_from_zero row11133Orientation.signs 0 box11133_3_gram9_right

private def box11133_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram9_right 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11133_3_gram13_left : Option (Grid 12) := box11133_3_gram13_leftRows.map Grid.ofRows
private theorem box11133_3_gram13_left_eq : splitChild? row11133Orientation.signs box11133_3_gram9_right 0 0 3 4 (37664384782054) false = box11133_3_gram13_left := by decide +kernel

private def box11133_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram9_right 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11133_3_gram13_right : Option (Grid 12) := box11133_3_gram13_rightRows.map Grid.ofRows
private theorem box11133_3_gram13_right_eq : splitChild? row11133Orientation.signs box11133_3_gram9_right 0 0 3 4 (37664384782054) true = box11133_3_gram13_right := by decide +kernel

private def box11133_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram13_left.bind (run row11133Orientation.signs 13 0xb3848493b34293b8b398b2a5b943b3423240a2b59364b2434031))).map Grid.toRows)
private def box11133_3_gram14_run0 : Option (Grid 12) := box11133_3_gram14_run0Rows.map Grid.ofRows
private theorem box11133_3_gram14_run0_eq : (box11133_3_gram13_left.bind (run row11133Orientation.signs 13 0xb3848493b34293b8b398b2a5b943b3423240a2b59364b2434031)) = box11133_3_gram14_run0 := by decide +kernel

private theorem box11133_3_gram14_run : box11133_3_gram13_left.bind (run row11133Orientation.signs 13 0xb3848493b34293b8b398b2a5b943b3423240a2b59364b2434031) = box11133_3_gram14_run0 :=
  box11133_3_gram14_run0_eq

def box11133_3_gram14 : Tree 12 := .close 13 0xb3848493b34293b8b398b2a5b943b3423240a2b59364b2434031
private theorem box11133_3_gram14_checked : box11133_3_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box11133_3_gram14_run (by decide +kernel)

private def box11133_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram13_right.bind (run row11133Orientation.signs 13 0xb432b398b964b673b643b742b342743232409364726340313240))).map Grid.toRows)
private def box11133_3_gram15_run0 : Option (Grid 12) := box11133_3_gram15_run0Rows.map Grid.ofRows
private theorem box11133_3_gram15_run0_eq : (box11133_3_gram13_right.bind (run row11133Orientation.signs 13 0xb432b398b964b673b643b742b342743232409364726340313240)) = box11133_3_gram15_run0 := by decide +kernel

private theorem box11133_3_gram15_run : box11133_3_gram13_right.bind (run row11133Orientation.signs 13 0xb432b398b964b673b643b742b342743232409364726340313240) = box11133_3_gram15_run0 :=
  box11133_3_gram15_run0_eq

def box11133_3_gram15 : Tree 12 := .close 13 0xb432b398b964b673b643b742b342743232409364726340313240
private theorem box11133_3_gram15_checked : box11133_3_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box11133_3_gram15_run (by decide +kernel)

def box11133_3_gram13 : Tree 12 := .split 0 0x0 3 4 (37664384782054) box11133_3_gram14 box11133_3_gram15
private theorem box11133_3_gram13_checked : box11133_3_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box11133_3_gram13_run box11133_3_gram13_left_eq box11133_3_gram13_right_eq box11133_3_gram14_checked box11133_3_gram15_checked

def box11133_3_gram9 : Tree 12 := .split 2 0x32404031 3 6 (87492275760242) box11133_3_gram10 box11133_3_gram13
private theorem box11133_3_gram9_checked : box11133_3_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box11133_3_gram9_run box11133_3_gram9_left_eq box11133_3_gram9_right_eq box11133_3_gram10_checked box11133_3_gram13_checked

private def box11133_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram8_right.bind (run row11133Orientation.signs 32 0x90439362906260424031439093b8b398b9a74296b9839243904393629062b742b342603293b8b9a7b2a592644263b742b342743232407430a2b572634263b2439243324093644031))).map Grid.toRows)
private def box11133_3_gram16_run0 : Option (Grid 12) := box11133_3_gram16_run0Rows.map Grid.ofRows
private theorem box11133_3_gram16_run0_eq : (box11133_3_gram8_right.bind (run row11133Orientation.signs 32 0x90439362906260424031439093b8b398b9a74296b9839243904393629062b742b342603293b8b9a7b2a592644263b742b342743232407430a2b572634263b2439243324093644031)) = box11133_3_gram16_run0 := by decide +kernel

private def box11133_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram16_run0.bind (run row11133Orientation.signs 4 0x9043936290626042))).map Grid.toRows)
private def box11133_3_gram16_run32 : Option (Grid 12) := box11133_3_gram16_run32Rows.map Grid.ofRows
private theorem box11133_3_gram16_run32_eq : (box11133_3_gram16_run0.bind (run row11133Orientation.signs 4 0x9043936290626042)) = box11133_3_gram16_run32 := by decide +kernel

private theorem box11133_3_gram16_run : box11133_3_gram8_right.bind (run row11133Orientation.signs 36 0x90439362906260424031439093b8b398b9a74296b9839243904393629062b742b342603293b8b9a7b2a592644263b742b342743232407430a2b572634263b2439243324093644031) = box11133_3_gram16_run32 :=
  run_from_eq row11133Orientation.signs 32 4 0x90439362906260424031439093b8b398b9a74296b9839243904393629062b742b342603293b8b9a7b2a592644263b742b342743232407430a2b572634263b2439243324093644031 box11133_3_gram16_run0_eq (box11133_3_gram16_run32_eq)

def box11133_3_gram16 : Tree 12 := .close 36 0x90439362906260424031439093b8b398b9a74296b9839243904393629062b742b342603293b8b9a7b2a592644263b742b342743232407430a2b572634263b2439243324093644031
private theorem box11133_3_gram16_checked : box11133_3_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box11133_3_gram16_run (by decide +kernel)

def box11133_3_gram8 : Tree 12 := .split 0 0x0 3 4 (58500504407466) box11133_3_gram9 box11133_3_gram16
private theorem box11133_3_gram8_checked : box11133_3_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_3_gram8_run box11133_3_gram8_left_eq box11133_3_gram8_right_eq box11133_3_gram9_checked box11133_3_gram16_checked

def box11133_3_gram2 : Tree 12 := .split 0 0x0 3 6 (63937605559042) box11133_3_gram3 box11133_3_gram8
private theorem box11133_3_gram2_checked : box11133_3_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_3_gram2_run box11133_3_gram2_left_eq box11133_3_gram2_right_eq box11133_3_gram3_checked box11133_3_gram8_checked

private def box11133_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_3_gram17_run0 : Option (Grid 12) := box11133_3_gram17_run0Rows.map Grid.ofRows
private theorem box11133_3_gram17_run0_eq : (box11133_3_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_3_gram17_run0 := by decide +kernel

private theorem box11133_3_gram17_run : box11133_3_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_3_gram17_run0 :=
  box11133_3_gram17_run0_eq

def box11133_3_gram17 : Tree 12 := .close 1 0x3041
private theorem box11133_3_gram17_checked : box11133_3_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_3_gram17_run (by decide +kernel)

def box11133_3_gram1 : Tree 12 := .split 0 0x0 3 4 (100172743658291) box11133_3_gram2 box11133_3_gram17
private theorem box11133_3_gram1_checked : box11133_3_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_3_gram1_run box11133_3_gram1_left_eq box11133_3_gram1_right_eq box11133_3_gram2_checked box11133_3_gram17_checked

private def box11133_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram0_right.bind (run row11133Orientation.signs 2 0xa6434362))).map Grid.toRows)
private def box11133_3_gram18_run0 : Option (Grid 12) := box11133_3_gram18_run0Rows.map Grid.ofRows
private theorem box11133_3_gram18_run0_eq : (box11133_3_gram0_right.bind (run row11133Orientation.signs 2 0xa6434362)) = box11133_3_gram18_run0 := by decide +kernel

private theorem box11133_3_gram18_run : box11133_3_gram0_right.bind (run row11133Orientation.signs 2 0xa6434362) = box11133_3_gram18_run0 :=
  box11133_3_gram18_run0_eq

private def box11133_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram18_run0 0 0 3 4 (73511987176307) false).map Grid.toRows)
private def box11133_3_gram18_left : Option (Grid 12) := box11133_3_gram18_leftRows.map Grid.ofRows
private theorem box11133_3_gram18_left_eq : splitChild? row11133Orientation.signs box11133_3_gram18_run0 0 0 3 4 (73511987176307) false = box11133_3_gram18_left := by decide +kernel

private def box11133_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram18_run0 0 0 3 4 (73511987176307) true).map Grid.toRows)
private def box11133_3_gram18_right : Option (Grid 12) := box11133_3_gram18_rightRows.map Grid.ofRows
private theorem box11133_3_gram18_right_eq : splitChild? row11133Orientation.signs box11133_3_gram18_run0 0 0 3 4 (73511987176307) true = box11133_3_gram18_right := by decide +kernel

private def box11133_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram18_left.bind (run row11133Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11133_3_gram19_run0 : Option (Grid 12) := box11133_3_gram19_run0Rows.map Grid.ofRows
private theorem box11133_3_gram19_run0_eq : (box11133_3_gram18_left.bind (run row11133Orientation.signs 2 0x32404031)) = box11133_3_gram19_run0 := by decide +kernel

private theorem box11133_3_gram19_run : box11133_3_gram18_left.bind (run row11133Orientation.signs 2 0x32404031) = box11133_3_gram19_run0 :=
  box11133_3_gram19_run0_eq

private def box11133_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram19_run0 0 0 3 6 (145126204522155) false).map Grid.toRows)
private def box11133_3_gram19_left : Option (Grid 12) := box11133_3_gram19_leftRows.map Grid.ofRows
private theorem box11133_3_gram19_left_eq : splitChild? row11133Orientation.signs box11133_3_gram19_run0 0 0 3 6 (145126204522155) false = box11133_3_gram19_left := by decide +kernel

private def box11133_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram19_run0 0 0 3 6 (145126204522155) true).map Grid.toRows)
private def box11133_3_gram19_right : Option (Grid 12) := box11133_3_gram19_rightRows.map Grid.ofRows
private theorem box11133_3_gram19_right_eq : splitChild? row11133Orientation.signs box11133_3_gram19_run0 0 0 3 6 (145126204522155) true = box11133_3_gram19_right := by decide +kernel

private def box11133_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram19_left.bind (run row11133Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11133_3_gram20_run0 : Option (Grid 12) := box11133_3_gram20_run0Rows.map Grid.ofRows
private theorem box11133_3_gram20_run0_eq : (box11133_3_gram19_left.bind (run row11133Orientation.signs 1 0xa376)) = box11133_3_gram20_run0 := by decide +kernel

private theorem box11133_3_gram20_run : box11133_3_gram19_left.bind (run row11133Orientation.signs 1 0xa376) = box11133_3_gram20_run0 :=
  box11133_3_gram20_run0_eq

private def box11133_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram20_run0 0 0 3 4 (45170126166474) false).map Grid.toRows)
private def box11133_3_gram20_left : Option (Grid 12) := box11133_3_gram20_leftRows.map Grid.ofRows
private theorem box11133_3_gram20_left_eq : splitChild? row11133Orientation.signs box11133_3_gram20_run0 0 0 3 4 (45170126166474) false = box11133_3_gram20_left := by decide +kernel

private def box11133_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram20_run0 0 0 3 4 (45170126166474) true).map Grid.toRows)
private def box11133_3_gram20_right : Option (Grid 12) := box11133_3_gram20_rightRows.map Grid.ofRows
private theorem box11133_3_gram20_right_eq : splitChild? row11133Orientation.signs box11133_3_gram20_run0 0 0 3 4 (45170126166474) true = box11133_3_gram20_right := by decide +kernel

private def box11133_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram20_left.bind (run row11133Orientation.signs 22 0xb2a5b643b342b142a2b5b2a5a2b5b2a5a2b5b2a574322130a2b57263b243b143b3423240a397936432644031))).map Grid.toRows)
private def box11133_3_gram21_run0 : Option (Grid 12) := box11133_3_gram21_run0Rows.map Grid.ofRows
private theorem box11133_3_gram21_run0_eq : (box11133_3_gram20_left.bind (run row11133Orientation.signs 22 0xb2a5b643b342b142a2b5b2a5a2b5b2a5a2b5b2a574322130a2b57263b243b143b3423240a397936432644031)) = box11133_3_gram21_run0 := by decide +kernel

private theorem box11133_3_gram21_run : box11133_3_gram20_left.bind (run row11133Orientation.signs 22 0xb2a5b643b342b142a2b5b2a5a2b5b2a5a2b5b2a574322130a2b57263b243b143b3423240a397936432644031) = box11133_3_gram21_run0 :=
  box11133_3_gram21_run0_eq

private def box11133_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram21_run0 0 0 3 6 (128086575241799) false).map Grid.toRows)
private def box11133_3_gram21_left : Option (Grid 12) := box11133_3_gram21_leftRows.map Grid.ofRows
private theorem box11133_3_gram21_left_eq : splitChild? row11133Orientation.signs box11133_3_gram21_run0 0 0 3 6 (128086575241799) false = box11133_3_gram21_left := by decide +kernel

private def box11133_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_3_gram21_run0 0 0 3 6 (128086575241799) true).map Grid.toRows)
private def box11133_3_gram21_right : Option (Grid 12) := box11133_3_gram21_rightRows.map Grid.ofRows
private theorem box11133_3_gram21_right_eq : splitChild? row11133Orientation.signs box11133_3_gram21_run0 0 0 3 6 (128086575241799) true = box11133_3_gram21_right := by decide +kernel

private def box11133_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram21_left.bind (run row11133Orientation.signs 32 0x32bab398b9a7a397a2b5b2a5a964a673a643b243a243a342b721213093b8b398a397a2b5b2a532b4b183b943b24393b8b398b9a7a2b5b243b342b721b398b2a5b964b671a2b5b183b243b398b9a7b6a7b7429364746372638163a643))).map Grid.toRows)
private def box11133_3_gram22_run0 : Option (Grid 12) := box11133_3_gram22_run0Rows.map Grid.ofRows
private theorem box11133_3_gram22_run0_eq : (box11133_3_gram21_left.bind (run row11133Orientation.signs 32 0x32bab398b9a7a397a2b5b2a5a964a673a643b243a243a342b721213093b8b398a397a2b5b2a532b4b183b943b24393b8b398b9a7a2b5b243b342b721b398b2a5b964b671a2b5b183b243b398b9a7b6a7b7429364746372638163a643)) = box11133_3_gram22_run0 := by decide +kernel

private def box11133_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram22_run0.bind (run row11133Orientation.signs 14 0x32bab398b9a7a397a2b5b2a5a964a673a643b243a243a342b7212130))).map Grid.toRows)
private def box11133_3_gram22_run32 : Option (Grid 12) := box11133_3_gram22_run32Rows.map Grid.ofRows
private theorem box11133_3_gram22_run32_eq : (box11133_3_gram22_run0.bind (run row11133Orientation.signs 14 0x32bab398b9a7a397a2b5b2a5a964a673a643b243a243a342b7212130)) = box11133_3_gram22_run32 := by decide +kernel

private theorem box11133_3_gram22_run : box11133_3_gram21_left.bind (run row11133Orientation.signs 46 0x32bab398b9a7a397a2b5b2a5a964a673a643b243a243a342b721213093b8b398a397a2b5b2a532b4b183b943b24393b8b398b9a7a2b5b243b342b721b398b2a5b964b671a2b5b183b243b398b9a7b6a7b7429364746372638163a643) = box11133_3_gram22_run32 :=
  run_from_eq row11133Orientation.signs 32 14 0x32bab398b9a7a397a2b5b2a5a964a673a643b243a243a342b721213093b8b398a397a2b5b2a532b4b183b943b24393b8b398b9a7a2b5b243b342b721b398b2a5b964b671a2b5b183b243b398b9a7b6a7b7429364746372638163a643 box11133_3_gram22_run0_eq (box11133_3_gram22_run32_eq)

def box11133_3_gram22 : Tree 12 := .close 46 0x32bab398b9a7a397a2b5b2a5a964a673a643b243a243a342b721213093b8b398a397a2b5b2a532b4b183b943b24393b8b398b9a7a2b5b243b342b721b398b2a5b964b671a2b5b183b243b398b9a7b6a7b7429364746372638163a643
private theorem box11133_3_gram22_checked : box11133_3_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box11133_3_gram22_run (by decide +kernel)

private def box11133_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram21_right.bind (run row11133Orientation.signs 14 0x72baa2b5b2a57263a243b2717261b7212130a39793643264b1838163))).map Grid.toRows)
private def box11133_3_gram23_run0 : Option (Grid 12) := box11133_3_gram23_run0Rows.map Grid.ofRows
private theorem box11133_3_gram23_run0_eq : (box11133_3_gram21_right.bind (run row11133Orientation.signs 14 0x72baa2b5b2a57263a243b2717261b7212130a39793643264b1838163)) = box11133_3_gram23_run0 := by decide +kernel

private theorem box11133_3_gram23_run : box11133_3_gram21_right.bind (run row11133Orientation.signs 14 0x72baa2b5b2a57263a243b2717261b7212130a39793643264b1838163) = box11133_3_gram23_run0 :=
  box11133_3_gram23_run0_eq

def box11133_3_gram23 : Tree 12 := .close 14 0x72baa2b5b2a57263a243b2717261b7212130a39793643264b1838163
private theorem box11133_3_gram23_checked : box11133_3_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box11133_3_gram23_run (by decide +kernel)

def box11133_3_gram21 : Tree 12 := .split 22 0xb2a5b643b342b142a2b5b2a5a2b5b2a5a2b5b2a574322130a2b57263b243b143b3423240a397936432644031 3 6 (128086575241799) box11133_3_gram22 box11133_3_gram23
private theorem box11133_3_gram21_checked : box11133_3_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box11133_3_gram21_run box11133_3_gram21_left_eq box11133_3_gram21_right_eq box11133_3_gram22_checked box11133_3_gram23_checked

private def box11133_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram20_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_3_gram24_run0 : Option (Grid 12) := box11133_3_gram24_run0Rows.map Grid.ofRows
private theorem box11133_3_gram24_run0_eq : (box11133_3_gram20_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_3_gram24_run0 := by decide +kernel

private theorem box11133_3_gram24_run : box11133_3_gram20_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_3_gram24_run0 :=
  box11133_3_gram24_run0_eq

def box11133_3_gram24 : Tree 12 := .close 3 0x432032644031
private theorem box11133_3_gram24_checked : box11133_3_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box11133_3_gram24_run (by decide +kernel)

def box11133_3_gram20 : Tree 12 := .split 1 0xa376 3 4 (45170126166474) box11133_3_gram21 box11133_3_gram24
private theorem box11133_3_gram20_checked : box11133_3_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box11133_3_gram20_run box11133_3_gram20_left_eq box11133_3_gram20_right_eq box11133_3_gram21_checked box11133_3_gram24_checked

private def box11133_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram19_right.bind (run row11133Orientation.signs 32 0x7152713251327261324121305320321053a7a39750976194936432647063904343629162906250625142603292413241403143214230213063949364326460839163))).map Grid.toRows)
private def box11133_3_gram25_run0 : Option (Grid 12) := box11133_3_gram25_run0Rows.map Grid.ofRows
private theorem box11133_3_gram25_run0_eq : (box11133_3_gram19_right.bind (run row11133Orientation.signs 32 0x7152713251327261324121305320321053a7a39750976194936432647063904343629162906250625142603292413241403143214230213063949364326460839163)) = box11133_3_gram25_run0 := by decide +kernel

private def box11133_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram25_run0.bind (run row11133Orientation.signs 1 0x7152))).map Grid.toRows)
private def box11133_3_gram25_run32 : Option (Grid 12) := box11133_3_gram25_run32Rows.map Grid.ofRows
private theorem box11133_3_gram25_run32_eq : (box11133_3_gram25_run0.bind (run row11133Orientation.signs 1 0x7152)) = box11133_3_gram25_run32 := by decide +kernel

private theorem box11133_3_gram25_run : box11133_3_gram19_right.bind (run row11133Orientation.signs 33 0x7152713251327261324121305320321053a7a39750976194936432647063904343629162906250625142603292413241403143214230213063949364326460839163) = box11133_3_gram25_run32 :=
  run_from_eq row11133Orientation.signs 32 1 0x7152713251327261324121305320321053a7a39750976194936432647063904343629162906250625142603292413241403143214230213063949364326460839163 box11133_3_gram25_run0_eq (box11133_3_gram25_run32_eq)

def box11133_3_gram25 : Tree 12 := .close 33 0x7152713251327261324121305320321053a7a39750976194936432647063904343629162906250625142603292413241403143214230213063949364326460839163
private theorem box11133_3_gram25_checked : box11133_3_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box11133_3_gram25_run (by decide +kernel)

def box11133_3_gram19 : Tree 12 := .split 2 0x32404031 3 6 (145126204522155) box11133_3_gram20 box11133_3_gram25
private theorem box11133_3_gram19_checked : box11133_3_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box11133_3_gram19_run box11133_3_gram19_left_eq box11133_3_gram19_right_eq box11133_3_gram20_checked box11133_3_gram25_checked

private def box11133_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_3_gram18_right.bind (run row11133Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11133_3_gram26_run0 : Option (Grid 12) := box11133_3_gram26_run0Rows.map Grid.ofRows
private theorem box11133_3_gram26_run0_eq : (box11133_3_gram18_right.bind (run row11133Orientation.signs 2 0x31203264)) = box11133_3_gram26_run0 := by decide +kernel

private theorem box11133_3_gram26_run : box11133_3_gram18_right.bind (run row11133Orientation.signs 2 0x31203264) = box11133_3_gram26_run0 :=
  box11133_3_gram26_run0_eq

def box11133_3_gram26 : Tree 12 := .close 2 0x31203264
private theorem box11133_3_gram26_checked : box11133_3_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box11133_3_gram26_run (by decide +kernel)

def box11133_3_gram18 : Tree 12 := .split 2 0xa6434362 3 4 (73511987176307) box11133_3_gram19 box11133_3_gram26
private theorem box11133_3_gram18_checked : box11133_3_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_3_gram18_run box11133_3_gram18_left_eq box11133_3_gram18_right_eq box11133_3_gram19_checked box11133_3_gram26_checked

def box11133_3_gram0 : Tree 12 := .split 9 0xb2a5a2b5b2a5a2b5b2a53210a2b5214095a7 3 6 (111046945961443) box11133_3_gram1 box11133_3_gram18
private theorem box11133_3_gram0_checked : box11133_3_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_3_start = true :=
  Tree.checkToFrom_split_eq box11133_3_gram0_run box11133_3_gram0_left_eq box11133_3_gram0_right_eq box11133_3_gram1_checked box11133_3_gram18_checked

def box11133_3 : CoherenceTree 12 := .box box11133_3_gram0

theorem box11133_3_checked : box11133_3.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11133_3_gram0)
    box11133_3_start_eq box11133_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
