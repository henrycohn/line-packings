module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23069_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box23069_2_start : Option (Grid 12) := box23069_2_startRows.map Grid.ofRows
private theorem box23069_2_start_eq : (some (angleStart row23069Pattern row23069Cuts (206004498580110, 206373934487043))) = box23069_2_start := by decide +kernel

private def box23069_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_start.bind (run row23069Orientation.signs 28 0xb083a3b8b3a88051502121303210a3b8b3a8718587a32153a96021303210a3b8b3a895b742a6b375a064718398738273a073875321535481))).map Grid.toRows)
private def box23069_2_gram0_run0 : Option (Grid 12) := box23069_2_gram0_run0Rows.map Grid.ofRows
private theorem box23069_2_gram0_run0_eq : (box23069_2_start.bind (run row23069Orientation.signs 28 0xb083a3b8b3a88051502121303210a3b8b3a8718587a32153a96021303210a3b8b3a895b742a6b375a064718398738273a073875321535481)) = box23069_2_gram0_run0 := by decide +kernel

private theorem box23069_2_gram0_run : box23069_2_start.bind (run row23069Orientation.signs 28 0xb083a3b8b3a88051502121303210a3b8b3a8718587a32153a96021303210a3b8b3a895b742a6b375a064718398738273a073875321535481) = box23069_2_gram0_run0 :=
  box23069_2_gram0_run0_eq

private def box23069_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_2_gram0_run0 0 0 8 9 (108320527207009) false).map Grid.toRows)
private def box23069_2_gram0_left : Option (Grid 12) := box23069_2_gram0_leftRows.map Grid.ofRows
private theorem box23069_2_gram0_left_eq : splitChild? row23069Orientation.signs box23069_2_gram0_run0 0 0 8 9 (108320527207009) false = box23069_2_gram0_left := by decide +kernel

private def box23069_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_2_gram0_run0 0 0 8 9 (108320527207009) true).map Grid.toRows)
private def box23069_2_gram0_right : Option (Grid 12) := box23069_2_gram0_rightRows.map Grid.ofRows
private theorem box23069_2_gram0_right_eq : splitChild? row23069Orientation.signs box23069_2_gram0_run0 0 0 8 9 (108320527207009) true = box23069_2_gram0_right := by decide +kernel

private def box23069_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_gram0_left.bind (run row23069Orientation.signs 30 0x42314385a2735462713242312130321042a74385a273215354624231213032102130321042a77485438521536540213032109183a273215321303210))).map Grid.toRows)
private def box23069_2_gram1_run0 : Option (Grid 12) := box23069_2_gram1_run0Rows.map Grid.ofRows
private theorem box23069_2_gram1_run0_eq : (box23069_2_gram0_left.bind (run row23069Orientation.signs 30 0x42314385a2735462713242312130321042a74385a273215354624231213032102130321042a77485438521536540213032109183a273215321303210)) = box23069_2_gram1_run0 := by decide +kernel

private theorem box23069_2_gram1_run : box23069_2_gram0_left.bind (run row23069Orientation.signs 30 0x42314385a2735462713242312130321042a74385a273215354624231213032102130321042a77485438521536540213032109183a273215321303210) = box23069_2_gram1_run0 :=
  box23069_2_gram1_run0_eq

private def box23069_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_2_gram1_run0 0 0 9 10 (97363889069119) false).map Grid.toRows)
private def box23069_2_gram1_left : Option (Grid 12) := box23069_2_gram1_leftRows.map Grid.ofRows
private theorem box23069_2_gram1_left_eq : splitChild? row23069Orientation.signs box23069_2_gram1_run0 0 0 9 10 (97363889069119) false = box23069_2_gram1_left := by decide +kernel

private def box23069_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_2_gram1_run0 0 0 9 10 (97363889069119) true).map Grid.toRows)
private def box23069_2_gram1_right : Option (Grid 12) := box23069_2_gram1_rightRows.map Grid.ofRows
private theorem box23069_2_gram1_right_eq : splitChild? row23069Orientation.signs box23069_2_gram1_run0 0 0 9 10 (97363889069119) true = box23069_2_gram1_right := by decide +kernel

private def box23069_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_gram1_left.bind (run row23069Orientation.signs 1 0x74a9))).map Grid.toRows)
private def box23069_2_gram2_run0 : Option (Grid 12) := box23069_2_gram2_run0Rows.map Grid.ofRows
private theorem box23069_2_gram2_run0_eq : (box23069_2_gram1_left.bind (run row23069Orientation.signs 1 0x74a9)) = box23069_2_gram2_run0 := by decide +kernel

private theorem box23069_2_gram2_run : box23069_2_gram1_left.bind (run row23069Orientation.signs 1 0x74a9) = box23069_2_gram2_run0 :=
  box23069_2_gram2_run0_eq

private def box23069_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_2_gram2_run0 0 0 8 9 (66420677244941) false).map Grid.toRows)
private def box23069_2_gram2_left : Option (Grid 12) := box23069_2_gram2_leftRows.map Grid.ofRows
private theorem box23069_2_gram2_left_eq : splitChild? row23069Orientation.signs box23069_2_gram2_run0 0 0 8 9 (66420677244941) false = box23069_2_gram2_left := by decide +kernel

private def box23069_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_2_gram2_run0 0 0 8 9 (66420677244941) true).map Grid.toRows)
private def box23069_2_gram2_right : Option (Grid 12) := box23069_2_gram2_rightRows.map Grid.ofRows
private theorem box23069_2_gram2_right_eq : splitChild? row23069Orientation.signs box23069_2_gram2_run0 0 0 8 9 (66420677244941) true = box23069_2_gram2_right := by decide +kernel

private def box23069_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_gram2_left.bind (run row23069Orientation.signs 2 0x91849183))).map Grid.toRows)
private def box23069_2_gram3_run0 : Option (Grid 12) := box23069_2_gram3_run0Rows.map Grid.ofRows
private theorem box23069_2_gram3_run0_eq : (box23069_2_gram2_left.bind (run row23069Orientation.signs 2 0x91849183)) = box23069_2_gram3_run0 := by decide +kernel

private theorem box23069_2_gram3_run : box23069_2_gram2_left.bind (run row23069Orientation.signs 2 0x91849183) = box23069_2_gram3_run0 :=
  box23069_2_gram3_run0_eq

def box23069_2_gram3 : Tree 12 := .close 2 0x91849183
private theorem box23069_2_gram3_checked : box23069_2_gram3.checkToFrom row23069Orientation.signs (fun _ => false) box23069_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box23069_2_gram3_run (by decide +kernel)

private def box23069_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_gram2_right.bind (run row23069Orientation.signs 11 0x71949174917371323271732121303210217371949184))).map Grid.toRows)
private def box23069_2_gram4_run0 : Option (Grid 12) := box23069_2_gram4_run0Rows.map Grid.ofRows
private theorem box23069_2_gram4_run0_eq : (box23069_2_gram2_right.bind (run row23069Orientation.signs 11 0x71949174917371323271732121303210217371949184)) = box23069_2_gram4_run0 := by decide +kernel

private theorem box23069_2_gram4_run : box23069_2_gram2_right.bind (run row23069Orientation.signs 11 0x71949174917371323271732121303210217371949184) = box23069_2_gram4_run0 :=
  box23069_2_gram4_run0_eq

def box23069_2_gram4 : Tree 12 := .close 11 0x71949174917371323271732121303210217371949184
private theorem box23069_2_gram4_checked : box23069_2_gram4.checkToFrom row23069Orientation.signs (fun _ => false) box23069_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box23069_2_gram4_run (by decide +kernel)

def box23069_2_gram2 : Tree 12 := .split 1 0x74a9 8 9 (66420677244941) box23069_2_gram3 box23069_2_gram4
private theorem box23069_2_gram2_checked : box23069_2_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box23069_2_gram2_run box23069_2_gram2_left_eq box23069_2_gram2_right_eq box23069_2_gram3_checked box23069_2_gram4_checked

private def box23069_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_gram1_right.bind (run row23069Orientation.signs 10 0x8253538282a132a182a0a230a29792a4a194a094))).map Grid.toRows)
private def box23069_2_gram5_run0 : Option (Grid 12) := box23069_2_gram5_run0Rows.map Grid.ofRows
private theorem box23069_2_gram5_run0_eq : (box23069_2_gram1_right.bind (run row23069Orientation.signs 10 0x8253538282a132a182a0a230a29792a4a194a094)) = box23069_2_gram5_run0 := by decide +kernel

private theorem box23069_2_gram5_run : box23069_2_gram1_right.bind (run row23069Orientation.signs 10 0x8253538282a132a182a0a230a29792a4a194a094) = box23069_2_gram5_run0 :=
  box23069_2_gram5_run0_eq

def box23069_2_gram5 : Tree 12 := .close 10 0x8253538282a132a182a0a230a29792a4a194a094
private theorem box23069_2_gram5_checked : box23069_2_gram5.checkToFrom row23069Orientation.signs (fun _ => false) box23069_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box23069_2_gram5_run (by decide +kernel)

def box23069_2_gram1 : Tree 12 := .split 30 0x42314385a2735462713242312130321042a74385a273215354624231213032102130321042a77485438521536540213032109183a273215321303210 9 10 (97363889069119) box23069_2_gram2 box23069_2_gram5
private theorem box23069_2_gram1_checked : box23069_2_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box23069_2_gram1_run box23069_2_gram1_left_eq box23069_2_gram1_right_eq box23069_2_gram2_checked box23069_2_gram5_checked

private def box23069_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_gram0_right.bind (run row23069Orientation.signs 21 0x6352213032108693215363527032213032102153213032106490654021303210b9839583908321533210))).map Grid.toRows)
private def box23069_2_gram6_run0 : Option (Grid 12) := box23069_2_gram6_run0Rows.map Grid.ofRows
private theorem box23069_2_gram6_run0_eq : (box23069_2_gram0_right.bind (run row23069Orientation.signs 21 0x6352213032108693215363527032213032102153213032106490654021303210b9839583908321533210)) = box23069_2_gram6_run0 := by decide +kernel

private theorem box23069_2_gram6_run : box23069_2_gram0_right.bind (run row23069Orientation.signs 21 0x6352213032108693215363527032213032102153213032106490654021303210b9839583908321533210) = box23069_2_gram6_run0 :=
  box23069_2_gram6_run0_eq

private def box23069_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_2_gram6_run0 0 0 9 10 (70154323418245) false).map Grid.toRows)
private def box23069_2_gram6_left : Option (Grid 12) := box23069_2_gram6_leftRows.map Grid.ofRows
private theorem box23069_2_gram6_left_eq : splitChild? row23069Orientation.signs box23069_2_gram6_run0 0 0 9 10 (70154323418245) false = box23069_2_gram6_left := by decide +kernel

private def box23069_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_2_gram6_run0 0 0 9 10 (70154323418245) true).map Grid.toRows)
private def box23069_2_gram6_right : Option (Grid 12) := box23069_2_gram6_rightRows.map Grid.ofRows
private theorem box23069_2_gram6_right_eq : splitChild? row23069Orientation.signs box23069_2_gram6_run0 0 0 9 10 (70154323418245) true = box23069_2_gram6_right := by decide +kernel

private def box23069_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_gram6_left.bind (run row23069Orientation.signs 32 0x6432645132414321216061302130321063a943a9a3b8b39865975497428795b6829661b58795b975b3754375b17571842184a974826487548693859392836173985382536072756263527132b9602130321076a974a9b09854974297b18795b68296879570947184a9748593985392537690b96076a974a995b676a4879471947094a974b0a36193b96374a963a9))).map Grid.toRows)
private def box23069_2_gram7_run0 : Option (Grid 12) := box23069_2_gram7_run0Rows.map Grid.ofRows
private theorem box23069_2_gram7_run0_eq : (box23069_2_gram6_left.bind (run row23069Orientation.signs 32 0x6432645132414321216061302130321063a943a9a3b8b39865975497428795b6829661b58795b975b3754375b17571842184a974826487548693859392836173985382536072756263527132b9602130321076a974a9b09854974297b18795b68296879570947184a9748593985392537690b96076a974a995b676a4879471947094a974b0a36193b96374a963a9)) = box23069_2_gram7_run0 := by decide +kernel

private def box23069_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_gram7_run0.bind (run row23069Orientation.signs 32 0x6432645132414321216061302130321063a943a9a3b8b39865975497428795b6829661b58795b975b3754375b17571842184a974826487548693859392836173985382536072756263527132b960))).map Grid.toRows)
private def box23069_2_gram7_run32 : Option (Grid 12) := box23069_2_gram7_run32Rows.map Grid.ofRows
private theorem box23069_2_gram7_run32_eq : (box23069_2_gram7_run0.bind (run row23069Orientation.signs 32 0x6432645132414321216061302130321063a943a9a3b8b39865975497428795b6829661b58795b975b3754375b17571842184a974826487548693859392836173985382536072756263527132b960)) = box23069_2_gram7_run32 := by decide +kernel

private def box23069_2_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_gram7_run32.bind (run row23069Orientation.signs 7 0x6432645132414321216061302130))).map Grid.toRows)
private def box23069_2_gram7_run64 : Option (Grid 12) := box23069_2_gram7_run64Rows.map Grid.ofRows
private theorem box23069_2_gram7_run64_eq : (box23069_2_gram7_run32.bind (run row23069Orientation.signs 7 0x6432645132414321216061302130)) = box23069_2_gram7_run64 := by decide +kernel

private theorem box23069_2_gram7_run : box23069_2_gram6_left.bind (run row23069Orientation.signs 71 0x6432645132414321216061302130321063a943a9a3b8b39865975497428795b6829661b58795b975b3754375b17571842184a974826487548693859392836173985382536072756263527132b9602130321076a974a9b09854974297b18795b68296879570947184a9748593985392537690b96076a974a995b676a4879471947094a974b0a36193b96374a963a9) = box23069_2_gram7_run64 :=
  run_from_eq row23069Orientation.signs 32 39 0x6432645132414321216061302130321063a943a9a3b8b39865975497428795b6829661b58795b975b3754375b17571842184a974826487548693859392836173985382536072756263527132b9602130321076a974a9b09854974297b18795b68296879570947184a9748593985392537690b96076a974a995b676a4879471947094a974b0a36193b96374a963a9 box23069_2_gram7_run0_eq (run_from_eq row23069Orientation.signs 32 7 0x6432645132414321216061302130321063a943a9a3b8b39865975497428795b6829661b58795b975b3754375b17571842184a974826487548693859392836173985382536072756263527132b960 box23069_2_gram7_run32_eq (box23069_2_gram7_run64_eq))

def box23069_2_gram7 : Tree 12 := .close 71 0x6432645132414321216061302130321063a943a9a3b8b39865975497428795b6829661b58795b975b3754375b17571842184a974826487548693859392836173985382536072756263527132b9602130321076a974a9b09854974297b18795b68296879570947184a9748593985392537690b96076a974a995b676a4879471947094a974b0a36193b96374a963a9
private theorem box23069_2_gram7_checked : box23069_2_gram7.checkToFrom row23069Orientation.signs (fun _ => false) box23069_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box23069_2_gram7_run (by decide +kernel)

private def box23069_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_2_gram6_right.bind (run row23069Orientation.signs 14 0x85ba85a9a5b8a5978593a59895b6a9859853b960b0a995b6a094b9a3))).map Grid.toRows)
private def box23069_2_gram8_run0 : Option (Grid 12) := box23069_2_gram8_run0Rows.map Grid.ofRows
private theorem box23069_2_gram8_run0_eq : (box23069_2_gram6_right.bind (run row23069Orientation.signs 14 0x85ba85a9a5b8a5978593a59895b6a9859853b960b0a995b6a094b9a3)) = box23069_2_gram8_run0 := by decide +kernel

private theorem box23069_2_gram8_run : box23069_2_gram6_right.bind (run row23069Orientation.signs 14 0x85ba85a9a5b8a5978593a59895b6a9859853b960b0a995b6a094b9a3) = box23069_2_gram8_run0 :=
  box23069_2_gram8_run0_eq

def box23069_2_gram8 : Tree 12 := .close 14 0x85ba85a9a5b8a5978593a59895b6a9859853b960b0a995b6a094b9a3
private theorem box23069_2_gram8_checked : box23069_2_gram8.checkToFrom row23069Orientation.signs (fun _ => false) box23069_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box23069_2_gram8_run (by decide +kernel)

def box23069_2_gram6 : Tree 12 := .split 21 0x6352213032108693215363527032213032102153213032106490654021303210b9839583908321533210 9 10 (70154323418245) box23069_2_gram7 box23069_2_gram8
private theorem box23069_2_gram6_checked : box23069_2_gram6.checkToFrom row23069Orientation.signs (fun _ => false) box23069_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23069_2_gram6_run box23069_2_gram6_left_eq box23069_2_gram6_right_eq box23069_2_gram7_checked box23069_2_gram8_checked

def box23069_2_gram0 : Tree 12 := .split 28 0xb083a3b8b3a88051502121303210a3b8b3a8718587a32153a96021303210a3b8b3a895b742a6b375a064718398738273a073875321535481 8 9 (108320527207009) box23069_2_gram1 box23069_2_gram6
private theorem box23069_2_gram0_checked : box23069_2_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_2_start = true :=
  Tree.checkToFrom_split_eq box23069_2_gram0_run box23069_2_gram0_left_eq box23069_2_gram0_right_eq box23069_2_gram1_checked box23069_2_gram6_checked

def box23069_2 : CoherenceTree 12 := .box box23069_2_gram0

theorem box23069_2_checked : box23069_2.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23069_2_gram0)
    box23069_2_start_eq box23069_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
