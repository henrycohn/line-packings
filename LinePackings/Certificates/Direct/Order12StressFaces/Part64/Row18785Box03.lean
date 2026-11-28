module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18785 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18785_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18785Pattern row18785Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box18785_3_start : Option (Grid 12) := box18785_3_startRows.map Grid.ofRows
private theorem box18785_3_start_eq : (some (angleStart row18785Pattern row18785Cuts (205635062673177, 206004498580110))) = box18785_3_start := by decide +kernel

private def box18785_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_3_start.bind (run row18785Orientation.signs 29 0x76b9b865215396322130321021536152653221303210b085b865215365322130321021532130321075ba85938293b063b8539853215321303210))).map Grid.toRows)
private def box18785_3_gram0_run0 : Option (Grid 12) := box18785_3_gram0_run0Rows.map Grid.ofRows
private theorem box18785_3_gram0_run0_eq : (box18785_3_start.bind (run row18785Orientation.signs 29 0x76b9b865215396322130321021536152653221303210b085b865215365322130321021532130321075ba85938293b063b8539853215321303210)) = box18785_3_gram0_run0 := by decide +kernel

private theorem box18785_3_gram0_run : box18785_3_start.bind (run row18785Orientation.signs 29 0x76b9b865215396322130321021536152653221303210b085b865215365322130321021532130321075ba85938293b063b8539853215321303210) = box18785_3_gram0_run0 :=
  box18785_3_gram0_run0_eq

private def box18785_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_3_gram0_run0 0 0 7 8 (118981191340852) false).map Grid.toRows)
private def box18785_3_gram0_left : Option (Grid 12) := box18785_3_gram0_leftRows.map Grid.ofRows
private theorem box18785_3_gram0_left_eq : splitChild? row18785Orientation.signs box18785_3_gram0_run0 0 0 7 8 (118981191340852) false = box18785_3_gram0_left := by decide +kernel

private def box18785_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_3_gram0_run0 0 0 7 8 (118981191340852) true).map Grid.toRows)
private def box18785_3_gram0_right : Option (Grid 12) := box18785_3_gram0_rightRows.map Grid.ofRows
private theorem box18785_3_gram0_right_eq : splitChild? row18785Orientation.signs box18785_3_gram0_run0 0 0 7 8 (118981191340852) true = box18785_3_gram0_right := by decide +kernel

private def box18785_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_3_gram0_left.bind (run row18785Orientation.signs 32 0x6321216021303210618481747163216381436132603243a164716031632143212130321076b996b7a387428661842163825381439632613243a1647143212130321085ba87b976b996b7a387428676b5b8656174216382534392963265326132647142312130321085ba87b975b876b5b865617421636532613243a16471213032102163617464712130321085ba76b561848174215364b881a7a387b8657583817365326132b480213042103210))).map Grid.toRows)
private def box18785_3_gram1_run0 : Option (Grid 12) := box18785_3_gram1_run0Rows.map Grid.ofRows
private theorem box18785_3_gram1_run0_eq : (box18785_3_gram0_left.bind (run row18785Orientation.signs 32 0x6321216021303210618481747163216381436132603243a164716031632143212130321076b996b7a387428661842163825381439632613243a1647143212130321085ba87b976b996b7a387428676b5b8656174216382534392963265326132647142312130321085ba87b975b876b5b865617421636532613243a16471213032102163617464712130321085ba76b561848174215364b881a7a387b8657583817365326132b480213042103210)) = box18785_3_gram1_run0 := by decide +kernel

private def box18785_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_3_gram1_run0.bind (run row18785Orientation.signs 32 0x6321216021303210618481747163216381436132603243a164716031632143212130321076b996b7a387428661842163825381439632613243a1647143212130321085ba87b976b996b7a387428676b5b8656174216382534392963265326132647142312130321085ba87b975b8))).map Grid.toRows)
private def box18785_3_gram1_run32 : Option (Grid 12) := box18785_3_gram1_run32Rows.map Grid.ofRows
private theorem box18785_3_gram1_run32_eq : (box18785_3_gram1_run0.bind (run row18785Orientation.signs 32 0x6321216021303210618481747163216381436132603243a164716031632143212130321076b996b7a387428661842163825381439632613243a1647143212130321085ba87b976b996b7a387428676b5b8656174216382534392963265326132647142312130321085ba87b975b8)) = box18785_3_gram1_run32 := by decide +kernel

private def box18785_3_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_3_gram1_run32.bind (run row18785Orientation.signs 23 0x6321216021303210618481747163216381436132603243a164716031632143212130321076b996b7a38742866184))).map Grid.toRows)
private def box18785_3_gram1_run64 : Option (Grid 12) := box18785_3_gram1_run64Rows.map Grid.ofRows
private theorem box18785_3_gram1_run64_eq : (box18785_3_gram1_run32.bind (run row18785Orientation.signs 23 0x6321216021303210618481747163216381436132603243a164716031632143212130321076b996b7a38742866184)) = box18785_3_gram1_run64 := by decide +kernel

private theorem box18785_3_gram1_run : box18785_3_gram0_left.bind (run row18785Orientation.signs 87 0x6321216021303210618481747163216381436132603243a164716031632143212130321076b996b7a387428661842163825381439632613243a1647143212130321085ba87b976b996b7a387428676b5b8656174216382534392963265326132647142312130321085ba87b975b876b5b865617421636532613243a16471213032102163617464712130321085ba76b561848174215364b881a7a387b8657583817365326132b480213042103210) = box18785_3_gram1_run64 :=
  run_from_eq row18785Orientation.signs 32 55 0x6321216021303210618481747163216381436132603243a164716031632143212130321076b996b7a387428661842163825381439632613243a1647143212130321085ba87b976b996b7a387428676b5b8656174216382534392963265326132647142312130321085ba87b975b876b5b865617421636532613243a16471213032102163617464712130321085ba76b561848174215364b881a7a387b8657583817365326132b480213042103210 box18785_3_gram1_run0_eq (run_from_eq row18785Orientation.signs 32 23 0x6321216021303210618481747163216381436132603243a164716031632143212130321076b996b7a387428661842163825381439632613243a1647143212130321085ba87b976b996b7a387428676b5b8656174216382534392963265326132647142312130321085ba87b975b8 box18785_3_gram1_run32_eq (box18785_3_gram1_run64_eq))

def box18785_3_gram1 : Tree 12 := .close 87 0x6321216021303210618481747163216381436132603243a164716031632143212130321076b996b7a387428661842163825381439632613243a1647143212130321085ba87b976b996b7a387428676b5b8656174216382534392963265326132647142312130321085ba87b975b876b5b865617421636532613243a16471213032102163617464712130321085ba76b561848174215364b881a7a387b8657583817365326132b480213042103210
private theorem box18785_3_gram1_checked : box18785_3_gram1.checkToFrom row18785Orientation.signs (fun _ => false) box18785_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box18785_3_gram1_run (by decide +kernel)

private def box18785_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_3_gram0_right.bind (run row18785Orientation.signs 32 0x96b785ba76a8a6b5b86561746532613264712130321085bab8656174215365322130321085ba76a8a6b5b8652153653261322130321085bab865618421532130321085ba6487b86581742153653221303210))).map Grid.toRows)
private def box18785_3_gram2_run0 : Option (Grid 12) := box18785_3_gram2_run0Rows.map Grid.ofRows
private theorem box18785_3_gram2_run0_eq : (box18785_3_gram0_right.bind (run row18785Orientation.signs 32 0x96b785ba76a8a6b5b86561746532613264712130321085bab8656174215365322130321085ba76a8a6b5b8652153653261322130321085bab865618421532130321085ba6487b86581742153653221303210)) = box18785_3_gram2_run0 := by decide +kernel

private def box18785_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_3_gram2_run0.bind (run row18785Orientation.signs 9 0x96b785ba76a8a6b5b8656174653261326471))).map Grid.toRows)
private def box18785_3_gram2_run32 : Option (Grid 12) := box18785_3_gram2_run32Rows.map Grid.ofRows
private theorem box18785_3_gram2_run32_eq : (box18785_3_gram2_run0.bind (run row18785Orientation.signs 9 0x96b785ba76a8a6b5b8656174653261326471)) = box18785_3_gram2_run32 := by decide +kernel

private theorem box18785_3_gram2_run : box18785_3_gram0_right.bind (run row18785Orientation.signs 41 0x96b785ba76a8a6b5b86561746532613264712130321085bab8656174215365322130321085ba76a8a6b5b8652153653261322130321085bab865618421532130321085ba6487b86581742153653221303210) = box18785_3_gram2_run32 :=
  run_from_eq row18785Orientation.signs 32 9 0x96b785ba76a8a6b5b86561746532613264712130321085bab8656174215365322130321085ba76a8a6b5b8652153653261322130321085bab865618421532130321085ba6487b86581742153653221303210 box18785_3_gram2_run0_eq (box18785_3_gram2_run32_eq)

private def box18785_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_3_gram2_run32 0 0 8 9 (56948189814858) false).map Grid.toRows)
private def box18785_3_gram2_left : Option (Grid 12) := box18785_3_gram2_leftRows.map Grid.ofRows
private theorem box18785_3_gram2_left_eq : splitChild? row18785Orientation.signs box18785_3_gram2_run32 0 0 8 9 (56948189814858) false = box18785_3_gram2_left := by decide +kernel

private def box18785_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_3_gram2_run32 0 0 8 9 (56948189814858) true).map Grid.toRows)
private def box18785_3_gram2_right : Option (Grid 12) := box18785_3_gram2_rightRows.map Grid.ofRows
private theorem box18785_3_gram2_right_eq : splitChild? row18785Orientation.signs box18785_3_gram2_run32 0 0 8 9 (56948189814858) true = box18785_3_gram2_right := by decide +kernel

private def box18785_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_3_gram2_left.bind (run row18785Orientation.signs 32 0x9653964343926532536143613261632143212130321093b74286b376b365617482938273716321636532613272a16471a271726163212130321076b996b793b772b6b376b2a59685a2656174726321636532613264712130321085ba76b9b39896b7a6b59685b865617421636532613264712130321076b996b761742163647176b996b76174647187b976b99685))).map Grid.toRows)
private def box18785_3_gram3_run0 : Option (Grid 12) := box18785_3_gram3_run0Rows.map Grid.ofRows
private theorem box18785_3_gram3_run0_eq : (box18785_3_gram2_left.bind (run row18785Orientation.signs 32 0x9653964343926532536143613261632143212130321093b74286b376b365617482938273716321636532613272a16471a271726163212130321076b996b793b772b6b376b2a59685a2656174726321636532613264712130321085ba76b9b39896b7a6b59685b865617421636532613264712130321076b996b761742163647176b996b76174647187b976b99685)) = box18785_3_gram3_run0 := by decide +kernel

private def box18785_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_3_gram3_run0.bind (run row18785Orientation.signs 32 0x9653964343926532536143613261632143212130321093b74286b376b365617482938273716321636532613272a16471a271726163212130321076b996b793b772b6b376b2a59685a26561747263))).map Grid.toRows)
private def box18785_3_gram3_run32 : Option (Grid 12) := box18785_3_gram3_run32Rows.map Grid.ofRows
private theorem box18785_3_gram3_run32_eq : (box18785_3_gram3_run0.bind (run row18785Orientation.signs 32 0x9653964343926532536143613261632143212130321093b74286b376b365617482938273716321636532613272a16471a271726163212130321076b996b793b772b6b376b2a59685a26561747263)) = box18785_3_gram3_run32 := by decide +kernel

private def box18785_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_3_gram3_run32.bind (run row18785Orientation.signs 7 0x9653964343926532536143613261))).map Grid.toRows)
private def box18785_3_gram3_run64 : Option (Grid 12) := box18785_3_gram3_run64Rows.map Grid.ofRows
private theorem box18785_3_gram3_run64_eq : (box18785_3_gram3_run32.bind (run row18785Orientation.signs 7 0x9653964343926532536143613261)) = box18785_3_gram3_run64 := by decide +kernel

private theorem box18785_3_gram3_run : box18785_3_gram2_left.bind (run row18785Orientation.signs 71 0x9653964343926532536143613261632143212130321093b74286b376b365617482938273716321636532613272a16471a271726163212130321076b996b793b772b6b376b2a59685a2656174726321636532613264712130321085ba76b9b39896b7a6b59685b865617421636532613264712130321076b996b761742163647176b996b76174647187b976b99685) = box18785_3_gram3_run64 :=
  run_from_eq row18785Orientation.signs 32 39 0x9653964343926532536143613261632143212130321093b74286b376b365617482938273716321636532613272a16471a271726163212130321076b996b793b772b6b376b2a59685a2656174726321636532613264712130321085ba76b9b39896b7a6b59685b865617421636532613264712130321076b996b761742163647176b996b76174647187b976b99685 box18785_3_gram3_run0_eq (run_from_eq row18785Orientation.signs 32 7 0x9653964343926532536143613261632143212130321093b74286b376b365617482938273716321636532613272a16471a271726163212130321076b996b793b772b6b376b2a59685a26561747263 box18785_3_gram3_run32_eq (box18785_3_gram3_run64_eq))

def box18785_3_gram3 : Tree 12 := .close 71 0x9653964343926532536143613261632143212130321093b74286b376b365617482938273716321636532613272a16471a271726163212130321076b996b793b772b6b376b2a59685a2656174726321636532613264712130321085ba76b9b39896b7a6b59685b865617421636532613264712130321076b996b761742163647176b996b76174647187b976b99685
private theorem box18785_3_gram3_checked : box18785_3_gram3.checkToFrom row18785Orientation.signs (fun _ => false) box18785_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box18785_3_gram3_run (by decide +kernel)

private def box18785_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_3_gram2_right.bind (run row18785Orientation.signs 4 0x5210509890849083))).map Grid.toRows)
private def box18785_3_gram4_run0 : Option (Grid 12) := box18785_3_gram4_run0Rows.map Grid.ofRows
private theorem box18785_3_gram4_run0_eq : (box18785_3_gram2_right.bind (run row18785Orientation.signs 4 0x5210509890849083)) = box18785_3_gram4_run0 := by decide +kernel

private theorem box18785_3_gram4_run : box18785_3_gram2_right.bind (run row18785Orientation.signs 4 0x5210509890849083) = box18785_3_gram4_run0 :=
  box18785_3_gram4_run0_eq

def box18785_3_gram4 : Tree 12 := .close 4 0x5210509890849083
private theorem box18785_3_gram4_checked : box18785_3_gram4.checkToFrom row18785Orientation.signs (fun _ => false) box18785_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box18785_3_gram4_run (by decide +kernel)

def box18785_3_gram2 : Tree 12 := .split 41 0x96b785ba76a8a6b5b86561746532613264712130321085bab8656174215365322130321085ba76a8a6b5b8652153653261322130321085bab865618421532130321085ba6487b86581742153653221303210 8 9 (56948189814858) box18785_3_gram3 box18785_3_gram4
private theorem box18785_3_gram2_checked : box18785_3_gram2.checkToFrom row18785Orientation.signs (fun _ => false) box18785_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box18785_3_gram2_run box18785_3_gram2_left_eq box18785_3_gram2_right_eq box18785_3_gram3_checked box18785_3_gram4_checked

def box18785_3_gram0 : Tree 12 := .split 29 0x76b9b865215396322130321021536152653221303210b085b865215365322130321021532130321075ba85938293b063b8539853215321303210 7 8 (118981191340852) box18785_3_gram1 box18785_3_gram2
private theorem box18785_3_gram0_checked : box18785_3_gram0.checkToFrom row18785Orientation.signs (fun _ => false) box18785_3_start = true :=
  Tree.checkToFrom_split_eq box18785_3_gram0_run box18785_3_gram0_left_eq box18785_3_gram0_right_eq box18785_3_gram1_checked box18785_3_gram2_checked

def box18785_3 : CoherenceTree 12 := .box box18785_3_gram0

theorem box18785_3_checked : box18785_3.withAngles row18785Pattern row18785Orientation.signs row18785Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18785Pattern) (s := row18785Orientation.signs) (cuts := row18785Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box18785_3_gram0)
    box18785_3_start_eq box18785_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
