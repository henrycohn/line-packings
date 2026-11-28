module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21981 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21981_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21981Pattern row21981Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box21981_6_start : Option (Grid 12) := box21981_6_startRows.map Grid.ofRows
private theorem box21981_6_start_eq : (some (angleStart row21981Pattern row21981Cuts (207851678114774, 208221114021707))) = box21981_6_start := by decide +kernel

private theorem box21981_6_gram0_run : box21981_6_start.bind (run row21981Orientation.signs 0 0x0) = box21981_6_start :=
  run_from_zero row21981Orientation.signs 0 box21981_6_start

private def box21981_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_start 0 0 0 7 (133723222275833) false).map Grid.toRows)
private def box21981_6_gram0_left : Option (Grid 12) := box21981_6_gram0_leftRows.map Grid.ofRows
private theorem box21981_6_gram0_left_eq : splitChild? row21981Orientation.signs box21981_6_start 0 0 0 7 (133723222275833) false = box21981_6_gram0_left := by decide +kernel

private def box21981_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_start 0 0 0 7 (133723222275833) true).map Grid.toRows)
private def box21981_6_gram0_right : Option (Grid 12) := box21981_6_gram0_rightRows.map Grid.ofRows
private theorem box21981_6_gram0_right_eq : splitChild? row21981Orientation.signs box21981_6_start 0 0 0 7 (133723222275833) true = box21981_6_gram0_right := by decide +kernel

private def box21981_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram0_left.bind (run row21981Orientation.signs 18 0x50415431542043104276407643a260727460706460725021213032107064749021303210))).map Grid.toRows)
private def box21981_6_gram1_run0 : Option (Grid 12) := box21981_6_gram1_run0Rows.map Grid.ofRows
private theorem box21981_6_gram1_run0_eq : (box21981_6_gram0_left.bind (run row21981Orientation.signs 18 0x50415431542043104276407643a260727460706460725021213032107064749021303210)) = box21981_6_gram1_run0 := by decide +kernel

private theorem box21981_6_gram1_run : box21981_6_gram0_left.bind (run row21981Orientation.signs 18 0x50415431542043104276407643a260727460706460725021213032107064749021303210) = box21981_6_gram1_run0 :=
  box21981_6_gram1_run0_eq

def box21981_6_gram1 : Tree 12 := .close 18 0x50415431542043104276407643a260727460706460725021213032107064749021303210
private theorem box21981_6_gram1_checked : box21981_6_gram1.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box21981_6_gram1_run (by decide +kernel)

private def box21981_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram0_right.bind (run row21981Orientation.signs 11 0x21533210215321303210215321303210215321303210))).map Grid.toRows)
private def box21981_6_gram2_run0 : Option (Grid 12) := box21981_6_gram2_run0Rows.map Grid.ofRows
private theorem box21981_6_gram2_run0_eq : (box21981_6_gram0_right.bind (run row21981Orientation.signs 11 0x21533210215321303210215321303210215321303210)) = box21981_6_gram2_run0 := by decide +kernel

private theorem box21981_6_gram2_run : box21981_6_gram0_right.bind (run row21981Orientation.signs 11 0x21533210215321303210215321303210215321303210) = box21981_6_gram2_run0 :=
  box21981_6_gram2_run0_eq

private def box21981_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_gram2_run0 0 0 0 7 (170972168148770) false).map Grid.toRows)
private def box21981_6_gram2_left : Option (Grid 12) := box21981_6_gram2_leftRows.map Grid.ofRows
private theorem box21981_6_gram2_left_eq : splitChild? row21981Orientation.signs box21981_6_gram2_run0 0 0 0 7 (170972168148770) false = box21981_6_gram2_left := by decide +kernel

private def box21981_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_gram2_run0 0 0 0 7 (170972168148770) true).map Grid.toRows)
private def box21981_6_gram2_right : Option (Grid 12) := box21981_6_gram2_rightRows.map Grid.ofRows
private theorem box21981_6_gram2_right_eq : splitChild? row21981Orientation.signs box21981_6_gram2_run0 0 0 0 7 (170972168148770) true = box21981_6_gram2_right := by decide +kernel

private def box21981_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram2_left.bind (run row21981Orientation.signs 5 0x42769460746060727420))).map Grid.toRows)
private def box21981_6_gram3_run0 : Option (Grid 12) := box21981_6_gram3_run0Rows.map Grid.ofRows
private theorem box21981_6_gram3_run0_eq : (box21981_6_gram2_left.bind (run row21981Orientation.signs 5 0x42769460746060727420)) = box21981_6_gram3_run0 := by decide +kernel

private theorem box21981_6_gram3_run : box21981_6_gram2_left.bind (run row21981Orientation.signs 5 0x42769460746060727420) = box21981_6_gram3_run0 :=
  box21981_6_gram3_run0_eq

private def box21981_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_gram3_run0 0 0 1 2 (85062988364745) false).map Grid.toRows)
private def box21981_6_gram3_left : Option (Grid 12) := box21981_6_gram3_leftRows.map Grid.ofRows
private theorem box21981_6_gram3_left_eq : splitChild? row21981Orientation.signs box21981_6_gram3_run0 0 0 1 2 (85062988364745) false = box21981_6_gram3_left := by decide +kernel

private def box21981_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_gram3_run0 0 0 1 2 (85062988364745) true).map Grid.toRows)
private def box21981_6_gram3_right : Option (Grid 12) := box21981_6_gram3_rightRows.map Grid.ofRows
private theorem box21981_6_gram3_right_eq : splitChild? row21981Orientation.signs box21981_6_gram3_run0 0 0 1 2 (85062988364745) true = box21981_6_gram3_right := by decide +kernel

private def box21981_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram3_left.bind (run row21981Orientation.signs 32 0x431043b940b9b4a554a3904343a2b352b0525432b251432194b0b49094603210a3b8a2b5b4a5b1a5ba85b09454a3b28321539043b352b052a132b27182714351b251405154318521b4215321432194607120321071b5b4a5b1a5ba85b47554a32153904343a2a142a132b7818271b2513251405154318521542153214321502171203210))).map Grid.toRows)
private def box21981_6_gram4_run0 : Option (Grid 12) := box21981_6_gram4_run0Rows.map Grid.ofRows
private theorem box21981_6_gram4_run0_eq : (box21981_6_gram3_left.bind (run row21981Orientation.signs 32 0x431043b940b9b4a554a3904343a2b352b0525432b251432194b0b49094603210a3b8a2b5b4a5b1a5ba85b09454a3b28321539043b352b052a132b27182714351b251405154318521b4215321432194607120321071b5b4a5b1a5ba85b47554a32153904343a2a142a132b7818271b2513251405154318521542153214321502171203210)) = box21981_6_gram4_run0 := by decide +kernel

private def box21981_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram4_run0.bind (run row21981Orientation.signs 32 0x431043b940b9b4a554a3904343a2b352b0525432b251432194b0b49094603210a3b8a2b5b4a5b1a5ba85b09454a3b28321539043b352b052a132b27182714351b2514051))).map Grid.toRows)
private def box21981_6_gram4_run32 : Option (Grid 12) := box21981_6_gram4_run32Rows.map Grid.ofRows
private theorem box21981_6_gram4_run32_eq : (box21981_6_gram4_run0.bind (run row21981Orientation.signs 32 0x431043b940b9b4a554a3904343a2b352b0525432b251432194b0b49094603210a3b8a2b5b4a5b1a5ba85b09454a3b28321539043b352b052a132b27182714351b2514051)) = box21981_6_gram4_run32 := by decide +kernel

private def box21981_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram4_run32.bind (run row21981Orientation.signs 2 0x431043b9))).map Grid.toRows)
private def box21981_6_gram4_run64 : Option (Grid 12) := box21981_6_gram4_run64Rows.map Grid.ofRows
private theorem box21981_6_gram4_run64_eq : (box21981_6_gram4_run32.bind (run row21981Orientation.signs 2 0x431043b9)) = box21981_6_gram4_run64 := by decide +kernel

private theorem box21981_6_gram4_run : box21981_6_gram3_left.bind (run row21981Orientation.signs 66 0x431043b940b9b4a554a3904343a2b352b0525432b251432194b0b49094603210a3b8a2b5b4a5b1a5ba85b09454a3b28321539043b352b052a132b27182714351b251405154318521b4215321432194607120321071b5b4a5b1a5ba85b47554a32153904343a2a142a132b7818271b2513251405154318521542153214321502171203210) = box21981_6_gram4_run64 :=
  run_from_eq row21981Orientation.signs 32 34 0x431043b940b9b4a554a3904343a2b352b0525432b251432194b0b49094603210a3b8a2b5b4a5b1a5ba85b09454a3b28321539043b352b052a132b27182714351b251405154318521b4215321432194607120321071b5b4a5b1a5ba85b47554a32153904343a2a142a132b7818271b2513251405154318521542153214321502171203210 box21981_6_gram4_run0_eq (run_from_eq row21981Orientation.signs 32 2 0x431043b940b9b4a554a3904343a2b352b0525432b251432194b0b49094603210a3b8a2b5b4a5b1a5ba85b09454a3b28321539043b352b052a132b27182714351b2514051 box21981_6_gram4_run32_eq (box21981_6_gram4_run64_eq))

def box21981_6_gram4 : Tree 12 := .close 66 0x431043b940b9b4a554a3904343a2b352b0525432b251432194b0b49094603210a3b8a2b5b4a5b1a5ba85b09454a3b28321539043b352b052a132b27182714351b251405154318521b4215321432194607120321071b5b4a5b1a5ba85b47554a32153904343a2a142a132b7818271b2513251405154318521542153214321502171203210
private theorem box21981_6_gram4_checked : box21981_6_gram4.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box21981_6_gram4_run (by decide +kernel)

private def box21981_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram3_right.bind (run row21981Orientation.signs 32 0xb1a4a142b4909460b096a2b5a1b5b4a5ba85b175b2837532a132b78185718271b25140515421b3217321b02150214260b640213071203210b4a5b1a5ba85b475b175b075b283b352b052a1427532a1327132b7818271b25140515421b321732153215021213071203210b097b283543285718271b3214321b021213071203210))).map Grid.toRows)
private def box21981_6_gram5_run0 : Option (Grid 12) := box21981_6_gram5_run0Rows.map Grid.ofRows
private theorem box21981_6_gram5_run0_eq : (box21981_6_gram3_right.bind (run row21981Orientation.signs 32 0xb1a4a142b4909460b096a2b5a1b5b4a5ba85b175b2837532a132b78185718271b25140515421b3217321b02150214260b640213071203210b4a5b1a5ba85b475b175b075b283b352b052a1427532a1327132b7818271b25140515421b321732153215021213071203210b097b283543285718271b3214321b021213071203210)) = box21981_6_gram5_run0 := by decide +kernel

private def box21981_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram5_run0.bind (run row21981Orientation.signs 32 0xb1a4a142b4909460b096a2b5a1b5b4a5ba85b175b2837532a132b78185718271b25140515421b3217321b02150214260b640213071203210b4a5b1a5ba85b475))).map Grid.toRows)
private def box21981_6_gram5_run32 : Option (Grid 12) := box21981_6_gram5_run32Rows.map Grid.ofRows
private theorem box21981_6_gram5_run32_eq : (box21981_6_gram5_run0.bind (run row21981Orientation.signs 32 0xb1a4a142b4909460b096a2b5a1b5b4a5ba85b175b2837532a132b78185718271b25140515421b3217321b02150214260b640213071203210b4a5b1a5ba85b475)) = box21981_6_gram5_run32 := by decide +kernel

private theorem box21981_6_gram5_run : box21981_6_gram3_right.bind (run row21981Orientation.signs 64 0xb1a4a142b4909460b096a2b5a1b5b4a5ba85b175b2837532a132b78185718271b25140515421b3217321b02150214260b640213071203210b4a5b1a5ba85b475b175b075b283b352b052a1427532a1327132b7818271b25140515421b321732153215021213071203210b097b283543285718271b3214321b021213071203210) = box21981_6_gram5_run32 :=
  run_from_eq row21981Orientation.signs 32 32 0xb1a4a142b4909460b096a2b5a1b5b4a5ba85b175b2837532a132b78185718271b25140515421b3217321b02150214260b640213071203210b4a5b1a5ba85b475b175b075b283b352b052a1427532a1327132b7818271b25140515421b321732153215021213071203210b097b283543285718271b3214321b021213071203210 box21981_6_gram5_run0_eq (box21981_6_gram5_run32_eq)

def box21981_6_gram5 : Tree 12 := .close 64 0xb1a4a142b4909460b096a2b5a1b5b4a5ba85b175b2837532a132b78185718271b25140515421b3217321b02150214260b640213071203210b4a5b1a5ba85b475b175b075b283b352b052a1427532a1327132b7818271b25140515421b321732153215021213071203210b097b283543285718271b3214321b021213071203210
private theorem box21981_6_gram5_checked : box21981_6_gram5.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box21981_6_gram5_run (by decide +kernel)

def box21981_6_gram3 : Tree 12 := .split 5 0x42769460746060727420 1 2 (85062988364745) box21981_6_gram4 box21981_6_gram5
private theorem box21981_6_gram3_checked : box21981_6_gram3.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box21981_6_gram3_run box21981_6_gram3_left_eq box21981_6_gram3_right_eq box21981_6_gram4_checked box21981_6_gram5_checked

private theorem box21981_6_gram6_run : box21981_6_gram2_right.bind (run row21981Orientation.signs 0 0x0) = box21981_6_gram2_right :=
  run_from_zero row21981Orientation.signs 0 box21981_6_gram2_right

private def box21981_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_gram2_right 0 0 1 2 (85062988364745) false).map Grid.toRows)
private def box21981_6_gram6_left : Option (Grid 12) := box21981_6_gram6_leftRows.map Grid.ofRows
private theorem box21981_6_gram6_left_eq : splitChild? row21981Orientation.signs box21981_6_gram2_right 0 0 1 2 (85062988364745) false = box21981_6_gram6_left := by decide +kernel

private def box21981_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_gram2_right 0 0 1 2 (85062988364745) true).map Grid.toRows)
private def box21981_6_gram6_right : Option (Grid 12) := box21981_6_gram6_rightRows.map Grid.ofRows
private theorem box21981_6_gram6_right_eq : splitChild? row21981Orientation.signs box21981_6_gram2_right 0 0 1 2 (85062988364745) true = box21981_6_gram6_right := by decide +kernel

private def box21981_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram6_left.bind (run row21981Orientation.signs 32 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8a2b5b4a5b1a521a5ba8554a3b283904343a2b352b052a1425432a132b271b2514051852153214321946071203210a3b8a2b5b1a521a5ba8554a3b28343a2b352a152a142b251405185213210a3b8a2b5b1a5ba8554a3b2832153b3525432a132b271b251852153214321502171203210b1a5ba852153a142a132325185215321))).map Grid.toRows)
private def box21981_6_gram7_run0 : Option (Grid 12) := box21981_6_gram7_run0Rows.map Grid.ofRows
private theorem box21981_6_gram7_run0_eq : (box21981_6_gram6_left.bind (run row21981Orientation.signs 32 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8a2b5b4a5b1a521a5ba8554a3b283904343a2b352b052a1425432a132b271b2514051852153214321946071203210a3b8a2b5b1a521a5ba8554a3b28343a2b352a152a142b251405185213210a3b8a2b5b1a5ba8554a3b2832153b3525432a132b271b251852153214321502171203210b1a5ba852153a142a132325185215321)) = box21981_6_gram7_run0 := by decide +kernel

private def box21981_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram7_run0.bind (run row21981Orientation.signs 32 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8a2b5b4a5b1a521a5ba8554a3b283904343a2b352b052a1425432a132b271b2514051852153214321946071203210a3b8a2b5b1a521a5ba8554a3b28343a2b352))).map Grid.toRows)
private def box21981_6_gram7_run32 : Option (Grid 12) := box21981_6_gram7_run32Rows.map Grid.ofRows
private theorem box21981_6_gram7_run32_eq : (box21981_6_gram7_run0.bind (run row21981Orientation.signs 32 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8a2b5b4a5b1a521a5ba8554a3b283904343a2b352b052a1425432a132b271b2514051852153214321946071203210a3b8a2b5b1a521a5ba8554a3b28343a2b352)) = box21981_6_gram7_run32 := by decide +kernel

private def box21981_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram7_run32.bind (run row21981Orientation.signs 32 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8))).map Grid.toRows)
private def box21981_6_gram7_run64 : Option (Grid 12) := box21981_6_gram7_run64Rows.map Grid.ofRows
private theorem box21981_6_gram7_run64_eq : (box21981_6_gram7_run32.bind (run row21981Orientation.signs 32 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8)) = box21981_6_gram7_run64 := by decide +kernel

private def box21981_6_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram7_run64.bind (run row21981Orientation.signs 26 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271))).map Grid.toRows)
private def box21981_6_gram7_run96 : Option (Grid 12) := box21981_6_gram7_run96Rows.map Grid.ofRows
private theorem box21981_6_gram7_run96_eq : (box21981_6_gram7_run64.bind (run row21981Orientation.signs 26 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271)) = box21981_6_gram7_run96 := by decide +kernel

private theorem box21981_6_gram7_run : box21981_6_gram6_left.bind (run row21981Orientation.signs 122 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8a2b5b4a5b1a521a5ba8554a3b283904343a2b352b052a1425432a132b271b2514051852153214321946071203210a3b8a2b5b1a521a5ba8554a3b28343a2b352a152a142b251405185213210a3b8a2b5b1a5ba8554a3b2832153b3525432a132b271b251852153214321502171203210b1a5ba852153a142a132325185215321) = box21981_6_gram7_run96 :=
  run_from_eq row21981Orientation.signs 32 90 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8a2b5b4a5b1a521a5ba8554a3b283904343a2b352b052a1425432a132b271b2514051852153214321946071203210a3b8a2b5b1a521a5ba8554a3b28343a2b352a152a142b251405185213210a3b8a2b5b1a5ba8554a3b2832153b3525432a132b271b251852153214321502171203210b1a5ba852153a142a132325185215321 box21981_6_gram7_run0_eq (run_from_eq row21981Orientation.signs 32 58 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8a2b5b4a5b1a521a5ba8554a3b283904343a2b352b052a1425432a132b271b2514051852153214321946071203210a3b8a2b5b1a521a5ba8554a3b28343a2b352 box21981_6_gram7_run32_eq (run_from_eq row21981Orientation.signs 32 26 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8 box21981_6_gram7_run64_eq (box21981_6_gram7_run96_eq)))

def box21981_6_gram7 : Tree 12 := .close 122 0xb094b064904343a24051543194b0b690b4909460321043b9a3b8a2b5b4a521a5b09454a3b283904343a2b352b052a1425432b271b25140515321432194b0b490946071203210a3b8a2b5b4a5b1a521a554a342a3b283904343a2b352a1425432a132b2514051ba215321432194b094603210a3b8a2b5b4a5b1a521a5ba8554a3b283904343a2b352b052a1425432a132b271b2514051852153214321946071203210a3b8a2b5b1a521a5ba8554a3b28343a2b352a152a142b251405185213210a3b8a2b5b1a5ba8554a3b2832153b3525432a132b271b251852153214321502171203210b1a5ba852153a142a132325185215321
private theorem box21981_6_gram7_checked : box21981_6_gram7.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box21981_6_gram7_run (by decide +kernel)

private def box21981_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram6_right.bind (run row21981Orientation.signs 32 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283b352a142a132b251b32121303210a3b8a2b5b1a5b283b352a142a132b251b321532121303210a3b8a2b5b1a5a132b251b321946021303210a3b8a2b5b1a5ba85b283b352a142a132b251b321532121303210b1a5b283a1428532a132b25140515421b32121303210b1a5ba85b28385325432a132b251b3214321502121303210))).map Grid.toRows)
private def box21981_6_gram8_run0 : Option (Grid 12) := box21981_6_gram8_run0Rows.map Grid.ofRows
private theorem box21981_6_gram8_run0_eq : (box21981_6_gram6_right.bind (run row21981Orientation.signs 32 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283b352a142a132b251b32121303210a3b8a2b5b1a5b283b352a142a132b251b321532121303210a3b8a2b5b1a5a132b251b321946021303210a3b8a2b5b1a5ba85b283b352a142a132b251b321532121303210b1a5b283a1428532a132b25140515421b32121303210b1a5ba85b28385325432a132b251b3214321502121303210)) = box21981_6_gram8_run0 := by decide +kernel

private def box21981_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram8_run0.bind (run row21981Orientation.signs 32 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283b352a142a132b251b32121303210a3b8a2b5b1a5b283b352a142a132b251b321532121303210a3b8a2b5b1a5a132b251b321946021303210a3b8a2b5b1a5ba85))).map Grid.toRows)
private def box21981_6_gram8_run32 : Option (Grid 12) := box21981_6_gram8_run32Rows.map Grid.ofRows
private theorem box21981_6_gram8_run32_eq : (box21981_6_gram8_run0.bind (run row21981Orientation.signs 32 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283b352a142a132b251b32121303210a3b8a2b5b1a5b283b352a142a132b251b321532121303210a3b8a2b5b1a5a132b251b321946021303210a3b8a2b5b1a5ba85)) = box21981_6_gram8_run32 := by decide +kernel

private def box21981_6_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram8_run32.bind (run row21981Orientation.signs 32 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283))).map Grid.toRows)
private def box21981_6_gram8_run64 : Option (Grid 12) := box21981_6_gram8_run64Rows.map Grid.ofRows
private theorem box21981_6_gram8_run64_eq : (box21981_6_gram8_run32.bind (run row21981Orientation.signs 32 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283)) = box21981_6_gram8_run64 := by decide +kernel

private def box21981_6_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram8_run64.bind (run row21981Orientation.signs 18 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132))).map Grid.toRows)
private def box21981_6_gram8_run96 : Option (Grid 12) := box21981_6_gram8_run96Rows.map Grid.ofRows
private theorem box21981_6_gram8_run96_eq : (box21981_6_gram8_run64.bind (run row21981Orientation.signs 18 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132)) = box21981_6_gram8_run96 := by decide +kernel

private theorem box21981_6_gram8_run : box21981_6_gram6_right.bind (run row21981Orientation.signs 114 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283b352a142a132b251b32121303210a3b8a2b5b1a5b283b352a142a132b251b321532121303210a3b8a2b5b1a5a132b251b321946021303210a3b8a2b5b1a5ba85b283b352a142a132b251b321532121303210b1a5b283a1428532a132b25140515421b32121303210b1a5ba85b28385325432a132b251b3214321502121303210) = box21981_6_gram8_run96 :=
  run_from_eq row21981Orientation.signs 32 82 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283b352a142a132b251b32121303210a3b8a2b5b1a5b283b352a142a132b251b321532121303210a3b8a2b5b1a5a132b251b321946021303210a3b8a2b5b1a5ba85b283b352a142a132b251b321532121303210b1a5b283a1428532a132b25140515421b32121303210b1a5ba85b28385325432a132b251b3214321502121303210 box21981_6_gram8_run0_eq (run_from_eq row21981Orientation.signs 32 50 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283b352a142a132b251b32121303210a3b8a2b5b1a5b283b352a142a132b251b321532121303210a3b8a2b5b1a5a132b251b321946021303210a3b8a2b5b1a5ba85 box21981_6_gram8_run32_eq (run_from_eq row21981Orientation.signs 32 18 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283 box21981_6_gram8_run64_eq (box21981_6_gram8_run96_eq)))

private def box21981_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_gram8_run96 0 0 0 7 (189596641085238) false).map Grid.toRows)
private def box21981_6_gram8_left : Option (Grid 12) := box21981_6_gram8_leftRows.map Grid.ofRows
private theorem box21981_6_gram8_left_eq : splitChild? row21981Orientation.signs box21981_6_gram8_run96 0 0 0 7 (189596641085238) false = box21981_6_gram8_left := by decide +kernel

private def box21981_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_gram8_run96 0 0 0 7 (189596641085238) true).map Grid.toRows)
private def box21981_6_gram8_right : Option (Grid 12) := box21981_6_gram8_rightRows.map Grid.ofRows
private theorem box21981_6_gram8_right_eq : splitChild? row21981Orientation.signs box21981_6_gram8_run96 0 0 0 7 (189596641085238) true = box21981_6_gram8_right := by decide +kernel

private def box21981_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram8_left.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031b321b021a9b094b0b4909460a3b8a2b5b4a5b1a5b283904343a2b352b052a142a132b25140315421b321b0219460a3b84276a2b5b1a5b28343a2b352a142a13274b1b781b25140515421b321b4909460a3b8b7a84276a2b5b1a5ba85b2836072b352b052a142a732a13274b18571b2718271b251b3217321b021b49073207120))).map Grid.toRows)
private def box21981_6_gram9_run0 : Option (Grid 12) := box21981_6_gram9_run0Rows.map Grid.ofRows
private theorem box21981_6_gram9_run0_eq : (box21981_6_gram8_left.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031b321b021a9b094b0b4909460a3b8a2b5b4a5b1a5b283904343a2b352b052a142a132b25140315421b321b0219460a3b84276a2b5b1a5b28343a2b352a142a13274b1b781b25140515421b321b4909460a3b8b7a84276a2b5b1a5ba85b2836072b352b052a142a732a13274b18571b2718271b251b3217321b021b49073207120)) = box21981_6_gram9_run0 := by decide +kernel

private def box21981_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram9_run0.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031b321b021a9b094b0b4909460a3b8a2b5b4a5b1a5b283904343a2b352b052a142a132b25140315421b321b0219460a3b84276a2b5b1a5b28343a2b352a142a132))).map Grid.toRows)
private def box21981_6_gram9_run32 : Option (Grid 12) := box21981_6_gram9_run32Rows.map Grid.ofRows
private theorem box21981_6_gram9_run32_eq : (box21981_6_gram9_run0.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031b321b021a9b094b0b4909460a3b8a2b5b4a5b1a5b283904343a2b352b052a142a132b25140315421b321b0219460a3b84276a2b5b1a5b28343a2b352a142a132)) = box21981_6_gram9_run32 := by decide +kernel

private def box21981_6_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram9_run32.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031))).map Grid.toRows)
private def box21981_6_gram9_run64 : Option (Grid 12) := box21981_6_gram9_run64Rows.map Grid.ofRows
private theorem box21981_6_gram9_run64_eq : (box21981_6_gram9_run32.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031)) = box21981_6_gram9_run64 := by decide +kernel

private def box21981_6_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram9_run64.bind (run row21981Orientation.signs 13 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a5))).map Grid.toRows)
private def box21981_6_gram9_run96 : Option (Grid 12) := box21981_6_gram9_run96Rows.map Grid.ofRows
private theorem box21981_6_gram9_run96_eq : (box21981_6_gram9_run64.bind (run row21981Orientation.signs 13 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a5)) = box21981_6_gram9_run96 := by decide +kernel

private theorem box21981_6_gram9_run : box21981_6_gram8_left.bind (run row21981Orientation.signs 109 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031b321b021a9b094b0b4909460a3b8a2b5b4a5b1a5b283904343a2b352b052a142a132b25140315421b321b0219460a3b84276a2b5b1a5b28343a2b352a142a13274b1b781b25140515421b321b4909460a3b8b7a84276a2b5b1a5ba85b2836072b352b052a142a732a13274b18571b2718271b251b3217321b021b49073207120) = box21981_6_gram9_run96 :=
  run_from_eq row21981Orientation.signs 32 77 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031b321b021a9b094b0b4909460a3b8a2b5b4a5b1a5b283904343a2b352b052a142a132b25140315421b321b0219460a3b84276a2b5b1a5b28343a2b352a142a13274b1b781b25140515421b321b4909460a3b8b7a84276a2b5b1a5ba85b2836072b352b052a142a732a13274b18571b2718271b251b3217321b021b49073207120 box21981_6_gram9_run0_eq (run_from_eq row21981Orientation.signs 32 45 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031b321b021a9b094b0b4909460a3b8a2b5b4a5b1a5b283904343a2b352b052a142a132b25140315421b321b0219460a3b84276a2b5b1a5b28343a2b352a142a132 box21981_6_gram9_run32_eq (run_from_eq row21981Orientation.signs 32 13 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031 box21981_6_gram9_run64_eq (box21981_6_gram9_run96_eq)))

def box21981_6_gram9 : Tree 12 := .close 109 0xb1a5a1b4b1a4a142a132ba41b4a0b4909460a3b8b096a2b5b1a590a3b283b352a142a042a132b251a0514031b321b021a9b094b0b6a0b4a0a940a640a3b8a2b5b1a5b283904343a2b352b052a142a042a132b251a051ba414031b321b021a9b094b0b4909460a3b8a2b5b4a5b1a5b283904343a2b352b052a142a132b25140315421b321b0219460a3b84276a2b5b1a5b28343a2b352a142a13274b1b781b25140515421b321b4909460a3b8b7a84276a2b5b1a5ba85b2836072b352b052a142a732a13274b18571b2718271b251b3217321b021b49073207120
private theorem box21981_6_gram9_checked : box21981_6_gram9.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box21981_6_gram9_run (by decide +kernel)

private def box21981_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram8_right.bind (run row21981Orientation.signs 17 0xa3b8a2b5b1a5a142a132b251b321a3b8a2b5b1a5b283a132b251b321b1a5a1427320))).map Grid.toRows)
private def box21981_6_gram10_run0 : Option (Grid 12) := box21981_6_gram10_run0Rows.map Grid.ofRows
private theorem box21981_6_gram10_run0_eq : (box21981_6_gram8_right.bind (run row21981Orientation.signs 17 0xa3b8a2b5b1a5a142a132b251b321a3b8a2b5b1a5b283a132b251b321b1a5a1427320)) = box21981_6_gram10_run0 := by decide +kernel

private theorem box21981_6_gram10_run : box21981_6_gram8_right.bind (run row21981Orientation.signs 17 0xa3b8a2b5b1a5a142a132b251b321a3b8a2b5b1a5b283a132b251b321b1a5a1427320) = box21981_6_gram10_run0 :=
  box21981_6_gram10_run0_eq

private def box21981_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_gram10_run0 0 0 1 2 (95131475307973) false).map Grid.toRows)
private def box21981_6_gram10_left : Option (Grid 12) := box21981_6_gram10_leftRows.map Grid.ofRows
private theorem box21981_6_gram10_left_eq : splitChild? row21981Orientation.signs box21981_6_gram10_run0 0 0 1 2 (95131475307973) false = box21981_6_gram10_left := by decide +kernel

private def box21981_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_6_gram10_run0 0 0 1 2 (95131475307973) true).map Grid.toRows)
private def box21981_6_gram10_right : Option (Grid 12) := box21981_6_gram10_rightRows.map Grid.ofRows
private theorem box21981_6_gram10_right_eq : splitChild? row21981Orientation.signs box21981_6_gram10_run0 0 0 1 2 (95131475307973) true = box21981_6_gram10_right := by decide +kernel

private def box21981_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram10_left.bind (run row21981Orientation.signs 28 0x40b9b4a554a3904343a2b02194b09460a3b8a2b5b4a5b1a5ba8554a3b283904343a2b352b052a1428532b251405154215321432150213210))).map Grid.toRows)
private def box21981_6_gram11_run0 : Option (Grid 12) := box21981_6_gram11_run0Rows.map Grid.ofRows
private theorem box21981_6_gram11_run0_eq : (box21981_6_gram10_left.bind (run row21981Orientation.signs 28 0x40b9b4a554a3904343a2b02194b09460a3b8a2b5b4a5b1a5ba8554a3b283904343a2b352b052a1428532b251405154215321432150213210)) = box21981_6_gram11_run0 := by decide +kernel

private theorem box21981_6_gram11_run : box21981_6_gram10_left.bind (run row21981Orientation.signs 28 0x40b9b4a554a3904343a2b02194b09460a3b8a2b5b4a5b1a5ba8554a3b283904343a2b352b052a1428532b251405154215321432150213210) = box21981_6_gram11_run0 :=
  box21981_6_gram11_run0_eq

def box21981_6_gram11 : Tree 12 := .close 28 0x40b9b4a554a3904343a2b02194b09460a3b8a2b5b4a5b1a5ba8554a3b283904343a2b352b052a1428532b251405154215321432150213210
private theorem box21981_6_gram11_checked : box21981_6_gram11.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box21981_6_gram11_run (by decide +kernel)

private def box21981_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram10_right.bind (run row21981Orientation.signs 32 0x43b9b396b4a554a3b69343a26372b352b251542173215321432194b0b4a09460b640213071203210a3b8b4a5b1a5ba85b283b352b052a1428532a132b2718271b251a0514051542153215021213071203210))).map Grid.toRows)
private def box21981_6_gram12_run0 : Option (Grid 12) := box21981_6_gram12_run0Rows.map Grid.ofRows
private theorem box21981_6_gram12_run0_eq : (box21981_6_gram10_right.bind (run row21981Orientation.signs 32 0x43b9b396b4a554a3b69343a26372b352b251542173215321432194b0b4a09460b640213071203210a3b8b4a5b1a5ba85b283b352b052a1428532a132b2718271b251a0514051542153215021213071203210)) = box21981_6_gram12_run0 := by decide +kernel

private def box21981_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_6_gram12_run0.bind (run row21981Orientation.signs 9 0x43b9b396b4a554a3b69343a26372b352b251))).map Grid.toRows)
private def box21981_6_gram12_run32 : Option (Grid 12) := box21981_6_gram12_run32Rows.map Grid.ofRows
private theorem box21981_6_gram12_run32_eq : (box21981_6_gram12_run0.bind (run row21981Orientation.signs 9 0x43b9b396b4a554a3b69343a26372b352b251)) = box21981_6_gram12_run32 := by decide +kernel

private theorem box21981_6_gram12_run : box21981_6_gram10_right.bind (run row21981Orientation.signs 41 0x43b9b396b4a554a3b69343a26372b352b251542173215321432194b0b4a09460b640213071203210a3b8b4a5b1a5ba85b283b352b052a1428532a132b2718271b251a0514051542153215021213071203210) = box21981_6_gram12_run32 :=
  run_from_eq row21981Orientation.signs 32 9 0x43b9b396b4a554a3b69343a26372b352b251542173215321432194b0b4a09460b640213071203210a3b8b4a5b1a5ba85b283b352b052a1428532a132b2718271b251a0514051542153215021213071203210 box21981_6_gram12_run0_eq (box21981_6_gram12_run32_eq)

def box21981_6_gram12 : Tree 12 := .close 41 0x43b9b396b4a554a3b69343a26372b352b251542173215321432194b0b4a09460b640213071203210a3b8b4a5b1a5ba85b283b352b052a1428532a132b2718271b251a0514051542153215021213071203210
private theorem box21981_6_gram12_checked : box21981_6_gram12.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box21981_6_gram12_run (by decide +kernel)

def box21981_6_gram10 : Tree 12 := .split 17 0xa3b8a2b5b1a5a142a132b251b321a3b8a2b5b1a5b283a132b251b321b1a5a1427320 1 2 (95131475307973) box21981_6_gram11 box21981_6_gram12
private theorem box21981_6_gram10_checked : box21981_6_gram10.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box21981_6_gram10_run box21981_6_gram10_left_eq box21981_6_gram10_right_eq box21981_6_gram11_checked box21981_6_gram12_checked

def box21981_6_gram8 : Tree 12 := .split 114 0xa3b8a2b5b1a5b283b352a142a132b251b321b021a3b8a2b5b1a5b283b352b052a142a132b251b321a3b8a2b5b4a5b1a5b283b352a142a132b25140515421b3215321432121303210a3b8a2b5b1a5b283b352a142a132b251b3215021a3b8a2b5b1a5b283b352a142a132b251b32121303210a3b8a2b5b1a5b283b352a142a132b251b321532121303210a3b8a2b5b1a5a132b251b321946021303210a3b8a2b5b1a5ba85b283b352a142a132b251b321532121303210b1a5b283a1428532a132b25140515421b32121303210b1a5ba85b28385325432a132b251b3214321502121303210 0 7 (189596641085238) box21981_6_gram9 box21981_6_gram10
private theorem box21981_6_gram8_checked : box21981_6_gram8.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box21981_6_gram8_run box21981_6_gram8_left_eq box21981_6_gram8_right_eq box21981_6_gram9_checked box21981_6_gram10_checked

def box21981_6_gram6 : Tree 12 := .split 0 0x0 1 2 (85062988364745) box21981_6_gram7 box21981_6_gram8
private theorem box21981_6_gram6_checked : box21981_6_gram6.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box21981_6_gram6_run box21981_6_gram6_left_eq box21981_6_gram6_right_eq box21981_6_gram7_checked box21981_6_gram8_checked

def box21981_6_gram2 : Tree 12 := .split 11 0x21533210215321303210215321303210215321303210 0 7 (170972168148770) box21981_6_gram3 box21981_6_gram6
private theorem box21981_6_gram2_checked : box21981_6_gram2.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21981_6_gram2_run box21981_6_gram2_left_eq box21981_6_gram2_right_eq box21981_6_gram3_checked box21981_6_gram6_checked

def box21981_6_gram0 : Tree 12 := .split 0 0x0 0 7 (133723222275833) box21981_6_gram1 box21981_6_gram2
private theorem box21981_6_gram0_checked : box21981_6_gram0.checkToFrom row21981Orientation.signs (fun _ => false) box21981_6_start = true :=
  Tree.checkToFrom_split_eq box21981_6_gram0_run box21981_6_gram0_left_eq box21981_6_gram0_right_eq box21981_6_gram1_checked box21981_6_gram2_checked

def box21981_6 : CoherenceTree 12 := .box box21981_6_gram0

theorem box21981_6_checked : box21981_6.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21981Pattern) (s := row21981Orientation.signs) (cuts := row21981Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21981_6_gram0)
    box21981_6_start_eq box21981_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
