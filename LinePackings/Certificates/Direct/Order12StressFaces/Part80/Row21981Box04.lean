module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21981 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21981_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21981Pattern row21981Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box21981_4_start : Option (Grid 12) := box21981_4_startRows.map Grid.ofRows
private theorem box21981_4_start_eq : (some (angleStart row21981Pattern row21981Cuts (207112806300908, 207482242207841))) = box21981_4_start := by decide +kernel

private def box21981_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_start.bind (run row21981Orientation.signs 18 0x706470323210215321303210215321303210215321303210749673852153946021303210))).map Grid.toRows)
private def box21981_4_gram0_run0 : Option (Grid 12) := box21981_4_gram0_run0Rows.map Grid.ofRows
private theorem box21981_4_gram0_run0_eq : (box21981_4_start.bind (run row21981Orientation.signs 18 0x706470323210215321303210215321303210215321303210749673852153946021303210)) = box21981_4_gram0_run0 := by decide +kernel

private theorem box21981_4_gram0_run : box21981_4_start.bind (run row21981Orientation.signs 18 0x706470323210215321303210215321303210215321303210749673852153946021303210) = box21981_4_gram0_run0 :=
  box21981_4_gram0_run0_eq

private def box21981_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_4_gram0_run0 0 0 0 7 (134048052187943) false).map Grid.toRows)
private def box21981_4_gram0_left : Option (Grid 12) := box21981_4_gram0_leftRows.map Grid.ofRows
private theorem box21981_4_gram0_left_eq : splitChild? row21981Orientation.signs box21981_4_gram0_run0 0 0 0 7 (134048052187943) false = box21981_4_gram0_left := by decide +kernel

private def box21981_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_4_gram0_run0 0 0 0 7 (134048052187943) true).map Grid.toRows)
private def box21981_4_gram0_right : Option (Grid 12) := box21981_4_gram0_rightRows.map Grid.ofRows
private theorem box21981_4_gram0_right_eq : splitChild? row21981Orientation.signs box21981_4_gram0_run0 0 0 0 7 (134048052187943) true = box21981_4_gram0_right := by decide +kernel

private def box21981_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram0_left.bind (run row21981Orientation.signs 10 0x54a354314310407643a260724276706474607420))).map Grid.toRows)
private def box21981_4_gram1_run0 : Option (Grid 12) := box21981_4_gram1_run0Rows.map Grid.ofRows
private theorem box21981_4_gram1_run0_eq : (box21981_4_gram0_left.bind (run row21981Orientation.signs 10 0x54a354314310407643a260724276706474607420)) = box21981_4_gram1_run0 := by decide +kernel

private theorem box21981_4_gram1_run : box21981_4_gram0_left.bind (run row21981Orientation.signs 10 0x54a354314310407643a260724276706474607420) = box21981_4_gram1_run0 :=
  box21981_4_gram1_run0_eq

def box21981_4_gram1 : Tree 12 := .close 10 0x54a354314310407643a260724276706474607420
private theorem box21981_4_gram1_checked : box21981_4_gram1.checkToFrom row21981Orientation.signs (fun _ => false) box21981_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box21981_4_gram1_run (by decide +kernel)

private def box21981_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram0_right.bind (run row21981Orientation.signs 1 0x82a3))).map Grid.toRows)
private def box21981_4_gram2_run0 : Option (Grid 12) := box21981_4_gram2_run0Rows.map Grid.ofRows
private theorem box21981_4_gram2_run0_eq : (box21981_4_gram0_right.bind (run row21981Orientation.signs 1 0x82a3)) = box21981_4_gram2_run0 := by decide +kernel

private theorem box21981_4_gram2_run : box21981_4_gram0_right.bind (run row21981Orientation.signs 1 0x82a3) = box21981_4_gram2_run0 :=
  box21981_4_gram2_run0_eq

private def box21981_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_4_gram2_run0 0 0 0 7 (170765147197892) false).map Grid.toRows)
private def box21981_4_gram2_left : Option (Grid 12) := box21981_4_gram2_leftRows.map Grid.ofRows
private theorem box21981_4_gram2_left_eq : splitChild? row21981Orientation.signs box21981_4_gram2_run0 0 0 0 7 (170765147197892) false = box21981_4_gram2_left := by decide +kernel

private def box21981_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_4_gram2_run0 0 0 0 7 (170765147197892) true).map Grid.toRows)
private def box21981_4_gram2_right : Option (Grid 12) := box21981_4_gram2_rightRows.map Grid.ofRows
private theorem box21981_4_gram2_right_eq : splitChild? row21981Orientation.signs box21981_4_gram2_run0 0 0 0 7 (170765147197892) true = box21981_4_gram2_right := by decide +kernel

private def box21981_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram2_left.bind (run row21981Orientation.signs 5 0x42769460746060727420))).map Grid.toRows)
private def box21981_4_gram3_run0 : Option (Grid 12) := box21981_4_gram3_run0Rows.map Grid.ofRows
private theorem box21981_4_gram3_run0_eq : (box21981_4_gram2_left.bind (run row21981Orientation.signs 5 0x42769460746060727420)) = box21981_4_gram3_run0 := by decide +kernel

private theorem box21981_4_gram3_run : box21981_4_gram2_left.bind (run row21981Orientation.signs 5 0x42769460746060727420) = box21981_4_gram3_run0 :=
  box21981_4_gram3_run0_eq

private def box21981_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_4_gram3_run0 0 0 1 2 (83508573179076) false).map Grid.toRows)
private def box21981_4_gram3_left : Option (Grid 12) := box21981_4_gram3_leftRows.map Grid.ofRows
private theorem box21981_4_gram3_left_eq : splitChild? row21981Orientation.signs box21981_4_gram3_run0 0 0 1 2 (83508573179076) false = box21981_4_gram3_left := by decide +kernel

private def box21981_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_4_gram3_run0 0 0 1 2 (83508573179076) true).map Grid.toRows)
private def box21981_4_gram3_right : Option (Grid 12) := box21981_4_gram3_rightRows.map Grid.ofRows
private theorem box21981_4_gram3_right_eq : splitChild? row21981Orientation.signs box21981_4_gram3_run0 0 0 1 2 (83508573179076) true = box21981_4_gram3_right := by decide +kernel

private def box21981_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram3_left.bind (run row21981Orientation.signs 19 0xb094b064b690b4909460b4a5ba85b07554a3904343a2b0525432b25132518521532143215021))).map Grid.toRows)
private def box21981_4_gram4_run0 : Option (Grid 12) := box21981_4_gram4_run0Rows.map Grid.ofRows
private theorem box21981_4_gram4_run0_eq : (box21981_4_gram3_left.bind (run row21981Orientation.signs 19 0xb094b064b690b4909460b4a5ba85b07554a3904343a2b0525432b25132518521532143215021)) = box21981_4_gram4_run0 := by decide +kernel

private theorem box21981_4_gram4_run : box21981_4_gram3_left.bind (run row21981Orientation.signs 19 0xb094b064b690b4909460b4a5ba85b07554a3904343a2b0525432b25132518521532143215021) = box21981_4_gram4_run0 :=
  box21981_4_gram4_run0_eq

def box21981_4_gram4 : Tree 12 := .close 19 0xb094b064b690b4909460b4a5ba85b07554a3904343a2b0525432b25132518521532143215021
private theorem box21981_4_gram4_checked : box21981_4_gram4.checkToFrom row21981Orientation.signs (fun _ => false) box21981_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box21981_4_gram4_run (by decide +kernel)

private def box21981_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram3_right.bind (run row21981Orientation.signs 32 0xb1a4b49343a2a142a132b321432194b0946021303210a3b8b397b097a2b5b4a5b1a5b075b283b352b052a1427532a1328271b25140515421b32173215021213071203210b1a5ba85b283a142a13285718271b25154314321213071203210))).map Grid.toRows)
private def box21981_4_gram5_run0 : Option (Grid 12) := box21981_4_gram5_run0Rows.map Grid.ofRows
private theorem box21981_4_gram5_run0_eq : (box21981_4_gram3_right.bind (run row21981Orientation.signs 32 0xb1a4b49343a2a142a132b321432194b0946021303210a3b8b397b097a2b5b4a5b1a5b075b283b352b052a1427532a1328271b25140515421b32173215021213071203210b1a5ba85b283a142a13285718271b25154314321213071203210)) = box21981_4_gram5_run0 := by decide +kernel

private def box21981_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram5_run0.bind (run row21981Orientation.signs 15 0xb1a4b49343a2a142a132b321432194b0946021303210a3b8b397b097a2b5))).map Grid.toRows)
private def box21981_4_gram5_run32 : Option (Grid 12) := box21981_4_gram5_run32Rows.map Grid.ofRows
private theorem box21981_4_gram5_run32_eq : (box21981_4_gram5_run0.bind (run row21981Orientation.signs 15 0xb1a4b49343a2a142a132b321432194b0946021303210a3b8b397b097a2b5)) = box21981_4_gram5_run32 := by decide +kernel

private theorem box21981_4_gram5_run : box21981_4_gram3_right.bind (run row21981Orientation.signs 47 0xb1a4b49343a2a142a132b321432194b0946021303210a3b8b397b097a2b5b4a5b1a5b075b283b352b052a1427532a1328271b25140515421b32173215021213071203210b1a5ba85b283a142a13285718271b25154314321213071203210) = box21981_4_gram5_run32 :=
  run_from_eq row21981Orientation.signs 32 15 0xb1a4b49343a2a142a132b321432194b0946021303210a3b8b397b097a2b5b4a5b1a5b075b283b352b052a1427532a1328271b25140515421b32173215021213071203210b1a5ba85b283a142a13285718271b25154314321213071203210 box21981_4_gram5_run0_eq (box21981_4_gram5_run32_eq)

def box21981_4_gram5 : Tree 12 := .close 47 0xb1a4b49343a2a142a132b321432194b0946021303210a3b8b397b097a2b5b4a5b1a5b075b283b352b052a1427532a1328271b25140515421b32173215021213071203210b1a5ba85b283a142a13285718271b25154314321213071203210
private theorem box21981_4_gram5_checked : box21981_4_gram5.checkToFrom row21981Orientation.signs (fun _ => false) box21981_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box21981_4_gram5_run (by decide +kernel)

def box21981_4_gram3 : Tree 12 := .split 5 0x42769460746060727420 1 2 (83508573179076) box21981_4_gram4 box21981_4_gram5
private theorem box21981_4_gram3_checked : box21981_4_gram3.checkToFrom row21981Orientation.signs (fun _ => false) box21981_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box21981_4_gram3_run box21981_4_gram3_left_eq box21981_4_gram3_right_eq box21981_4_gram4_checked box21981_4_gram5_checked

private def box21981_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram2_right.bind (run row21981Orientation.signs 1 0x6072))).map Grid.toRows)
private def box21981_4_gram6_run0 : Option (Grid 12) := box21981_4_gram6_run0Rows.map Grid.ofRows
private theorem box21981_4_gram6_run0_eq : (box21981_4_gram2_right.bind (run row21981Orientation.signs 1 0x6072)) = box21981_4_gram6_run0 := by decide +kernel

private theorem box21981_4_gram6_run : box21981_4_gram2_right.bind (run row21981Orientation.signs 1 0x6072) = box21981_4_gram6_run0 :=
  box21981_4_gram6_run0_eq

private def box21981_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_4_gram6_run0 0 0 1 2 (83508573179076) false).map Grid.toRows)
private def box21981_4_gram6_left : Option (Grid 12) := box21981_4_gram6_leftRows.map Grid.ofRows
private theorem box21981_4_gram6_left_eq : splitChild? row21981Orientation.signs box21981_4_gram6_run0 0 0 1 2 (83508573179076) false = box21981_4_gram6_left := by decide +kernel

private def box21981_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_4_gram6_run0 0 0 1 2 (83508573179076) true).map Grid.toRows)
private def box21981_4_gram6_right : Option (Grid 12) := box21981_4_gram6_rightRows.map Grid.ofRows
private theorem box21981_4_gram6_right_eq : splitChild? row21981Orientation.signs box21981_4_gram6_run0 0 0 1 2 (83508573179076) true = box21981_4_gram6_right := by decide +kernel

private def box21981_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram6_left.bind (run row21981Orientation.signs 32 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a13286b184b182b143514051ba41b2415321432194b0b4909460b640a64061203210a3b8a2b5b4a5b1a554a3b2832153a04390436172b352b0525432b2714351a0514051b241ba21b421532143215021b490946071203210b4a5b1a521a5ba8554a3b052a1425432a132b481b2513251405154318521842154215321432150213210))).map Grid.toRows)
private def box21981_4_gram7_run0 : Option (Grid 12) := box21981_4_gram7_run0Rows.map Grid.ofRows
private theorem box21981_4_gram7_run0_eq : (box21981_4_gram6_left.bind (run row21981Orientation.signs 32 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a13286b184b182b143514051ba41b2415321432194b0b4909460b640a64061203210a3b8a2b5b4a5b1a554a3b2832153a04390436172b352b0525432b2714351a0514051b241ba21b421532143215021b490946071203210b4a5b1a521a5ba8554a3b052a1425432a132b481b2513251405154318521842154215321432150213210)) = box21981_4_gram7_run0 := by decide +kernel

private def box21981_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram7_run0.bind (run row21981Orientation.signs 32 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a13286b184b182b143514051ba41b2415321432194b0b4909460b640a64061203210a3b8a2b5b4a5b1a554a3b2832153a04390436172b352b0525432b2714351a051))).map Grid.toRows)
private def box21981_4_gram7_run32 : Option (Grid 12) := box21981_4_gram7_run32Rows.map Grid.ofRows
private theorem box21981_4_gram7_run32_eq : (box21981_4_gram7_run0.bind (run row21981Orientation.signs 32 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a13286b184b182b143514051ba41b2415321432194b0b4909460b640a64061203210a3b8a2b5b4a5b1a554a3b2832153a04390436172b352b0525432b2714351a051)) = box21981_4_gram7_run32 := by decide +kernel

private def box21981_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram7_run32.bind (run row21981Orientation.signs 32 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a132))).map Grid.toRows)
private def box21981_4_gram7_run64 : Option (Grid 12) := box21981_4_gram7_run64Rows.map Grid.ofRows
private theorem box21981_4_gram7_run64_eq : (box21981_4_gram7_run32.bind (run row21981Orientation.signs 32 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a132)) = box21981_4_gram7_run64 := by decide +kernel

private def box21981_4_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram7_run64.bind (run row21981Orientation.signs 4 0xa083804384a243a2))).map Grid.toRows)
private def box21981_4_gram7_run96 : Option (Grid 12) := box21981_4_gram7_run96Rows.map Grid.ofRows
private theorem box21981_4_gram7_run96_eq : (box21981_4_gram7_run64.bind (run row21981Orientation.signs 4 0xa083804384a243a2)) = box21981_4_gram7_run96 := by decide +kernel

private theorem box21981_4_gram7_run : box21981_4_gram6_left.bind (run row21981Orientation.signs 100 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a13286b184b182b143514051ba41b2415321432194b0b4909460b640a64061203210a3b8a2b5b4a5b1a554a3b2832153a04390436172b352b0525432b2714351a0514051b241ba21b421532143215021b490946071203210b4a5b1a521a5ba8554a3b052a1425432a132b481b2513251405154318521842154215321432150213210) = box21981_4_gram7_run96 :=
  run_from_eq row21981Orientation.signs 32 68 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a13286b184b182b143514051ba41b2415321432194b0b4909460b640a64061203210a3b8a2b5b4a5b1a554a3b2832153a04390436172b352b0525432b2714351a0514051b241ba21b421532143215021b490946071203210b4a5b1a521a5ba8554a3b052a1425432a132b481b2513251405154318521842154215321432150213210 box21981_4_gram7_run0_eq (run_from_eq row21981Orientation.signs 32 36 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a13286b184b182b143514051ba41b2415321432194b0b4909460b640a64061203210a3b8a2b5b4a5b1a554a3b2832153a04390436172b352b0525432b2714351a051 box21981_4_gram7_run32_eq (run_from_eq row21981Orientation.signs 32 4 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a132 box21981_4_gram7_run64_eq (box21981_4_gram7_run96_eq)))

def box21981_4_gram7 : Tree 12 := .close 100 0xa083804384a243a2a342a04282b142b1b27140515431b24081307120321043b940b9a3b880a6a2b5b4a5b1a521a580b4b09454a3b283904343a2b352b052a142a04284325432a13286b184b182b143514051ba41b2415321432194b0b4909460b640a64061203210a3b8a2b5b4a5b1a554a3b2832153a04390436172b352b0525432b2714351a0514051b241ba21b421532143215021b490946071203210b4a5b1a521a5ba8554a3b052a1425432a132b481b2513251405154318521842154215321432150213210
private theorem box21981_4_gram7_checked : box21981_4_gram7.checkToFrom row21981Orientation.signs (fun _ => false) box21981_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box21981_4_gram7_run (by decide +kernel)

private def box21981_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram6_right.bind (run row21981Orientation.signs 32 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514031ba215421b32153214321b021946021303210a3b8a2b5b1a5b28343a2b352b052a142a132b25140515421b321532121303210a3b8a2b5b1a5ba85b283b352a1428532a132b251b3215321502121303210b1a5ba85b283a1428532a132b251b321532121303210b1a5ba85b283a14285325432a132b321432121303210))).map Grid.toRows)
private def box21981_4_gram8_run0 : Option (Grid 12) := box21981_4_gram8_run0Rows.map Grid.ofRows
private theorem box21981_4_gram8_run0_eq : (box21981_4_gram6_right.bind (run row21981Orientation.signs 32 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514031ba215421b32153214321b021946021303210a3b8a2b5b1a5b28343a2b352b052a142a132b25140515421b321532121303210a3b8a2b5b1a5ba85b283b352a1428532a132b251b3215321502121303210b1a5ba85b283a1428532a132b251b321532121303210b1a5ba85b283a14285325432a132b321432121303210)) = box21981_4_gram8_run0 := by decide +kernel

private def box21981_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram8_run0.bind (run row21981Orientation.signs 32 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514031ba215421b32153214321b021946021303210a3b8a2b5b1a5b28343a2b352b052a142a132b25140515421b321532121303210a3b8a2b5b1a5ba85b283))).map Grid.toRows)
private def box21981_4_gram8_run32 : Option (Grid 12) := box21981_4_gram8_run32Rows.map Grid.ofRows
private theorem box21981_4_gram8_run32_eq : (box21981_4_gram8_run0.bind (run row21981Orientation.signs 32 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514031ba215421b32153214321b021946021303210a3b8a2b5b1a5b28343a2b352b052a142a132b25140515421b321532121303210a3b8a2b5b1a5ba85b283)) = box21981_4_gram8_run32 := by decide +kernel

private def box21981_4_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram8_run32.bind (run row21981Orientation.signs 32 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132))).map Grid.toRows)
private def box21981_4_gram8_run64 : Option (Grid 12) := box21981_4_gram8_run64Rows.map Grid.ofRows
private theorem box21981_4_gram8_run64_eq : (box21981_4_gram8_run32.bind (run row21981Orientation.signs 32 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132)) = box21981_4_gram8_run64 := by decide +kernel

private def box21981_4_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_4_gram8_run64.bind (run row21981Orientation.signs 30 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3))).map Grid.toRows)
private def box21981_4_gram8_run96 : Option (Grid 12) := box21981_4_gram8_run96Rows.map Grid.ofRows
private theorem box21981_4_gram8_run96_eq : (box21981_4_gram8_run64.bind (run row21981Orientation.signs 30 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3)) = box21981_4_gram8_run96 := by decide +kernel

private theorem box21981_4_gram8_run : box21981_4_gram6_right.bind (run row21981Orientation.signs 126 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514031ba215421b32153214321b021946021303210a3b8a2b5b1a5b28343a2b352b052a142a132b25140515421b321532121303210a3b8a2b5b1a5ba85b283b352a1428532a132b251b3215321502121303210b1a5ba85b283a1428532a132b251b321532121303210b1a5ba85b283a14285325432a132b321432121303210) = box21981_4_gram8_run96 :=
  run_from_eq row21981Orientation.signs 32 94 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514031ba215421b32153214321b021946021303210a3b8a2b5b1a5b28343a2b352b052a142a132b25140515421b321532121303210a3b8a2b5b1a5ba85b283b352a1428532a132b251b3215321502121303210b1a5ba85b283a1428532a132b251b321532121303210b1a5ba85b283a14285325432a132b321432121303210 box21981_4_gram8_run0_eq (run_from_eq row21981Orientation.signs 32 62 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514031ba215421b32153214321b021946021303210a3b8a2b5b1a5b28343a2b352b052a142a132b25140515421b321532121303210a3b8a2b5b1a5ba85b283 box21981_4_gram8_run32_eq (run_from_eq row21981Orientation.signs 32 30 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132 box21981_4_gram8_run64_eq (box21981_4_gram8_run96_eq)))

def box21981_4_gram8 : Tree 12 := .close 126 0xb1a4a132b4909460a3b8b096a2b5b1a5b283904343a2b352a142a132b251b34140314321b02194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140315421b32153214321b021502194b0b490946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514031ba215421b32153214321b021946021303210a3b8a2b5b1a5b28343a2b352b052a142a132b25140515421b321532121303210a3b8a2b5b1a5ba85b283b352a1428532a132b251b3215321502121303210b1a5ba85b283a1428532a132b251b321532121303210b1a5ba85b283a14285325432a132b321432121303210
private theorem box21981_4_gram8_checked : box21981_4_gram8.checkToFrom row21981Orientation.signs (fun _ => false) box21981_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box21981_4_gram8_run (by decide +kernel)

def box21981_4_gram6 : Tree 12 := .split 1 0x6072 1 2 (83508573179076) box21981_4_gram7 box21981_4_gram8
private theorem box21981_4_gram6_checked : box21981_4_gram6.checkToFrom row21981Orientation.signs (fun _ => false) box21981_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box21981_4_gram6_run box21981_4_gram6_left_eq box21981_4_gram6_right_eq box21981_4_gram7_checked box21981_4_gram8_checked

def box21981_4_gram2 : Tree 12 := .split 1 0x82a3 0 7 (170765147197892) box21981_4_gram3 box21981_4_gram6
private theorem box21981_4_gram2_checked : box21981_4_gram2.checkToFrom row21981Orientation.signs (fun _ => false) box21981_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21981_4_gram2_run box21981_4_gram2_left_eq box21981_4_gram2_right_eq box21981_4_gram3_checked box21981_4_gram6_checked

def box21981_4_gram0 : Tree 12 := .split 18 0x706470323210215321303210215321303210215321303210749673852153946021303210 0 7 (134048052187943) box21981_4_gram1 box21981_4_gram2
private theorem box21981_4_gram0_checked : box21981_4_gram0.checkToFrom row21981Orientation.signs (fun _ => false) box21981_4_start = true :=
  Tree.checkToFrom_split_eq box21981_4_gram0_run box21981_4_gram0_left_eq box21981_4_gram0_right_eq box21981_4_gram1_checked box21981_4_gram2_checked

def box21981_4 : CoherenceTree 12 := .box box21981_4_gram0

theorem box21981_4_checked : box21981_4.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21981Pattern) (s := row21981Orientation.signs) (cuts := row21981Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21981_4_gram0)
    box21981_4_start_eq box21981_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
