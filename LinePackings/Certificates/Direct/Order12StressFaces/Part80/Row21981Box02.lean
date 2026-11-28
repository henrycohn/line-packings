module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21981 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21981_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21981Pattern row21981Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box21981_2_start : Option (Grid 12) := box21981_2_startRows.map Grid.ofRows
private theorem box21981_2_start_eq : (some (angleStart row21981Pattern row21981Cuts (206004498580110, 206743370393976))) = box21981_2_start := by decide +kernel

private def box21981_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_start.bind (run row21981Orientation.signs 10 0x21303210a9532153749032107094946021303210))).map Grid.toRows)
private def box21981_2_gram0_run0 : Option (Grid 12) := box21981_2_gram0_run0Rows.map Grid.ofRows
private theorem box21981_2_gram0_run0_eq : (box21981_2_start.bind (run row21981Orientation.signs 10 0x21303210a9532153749032107094946021303210)) = box21981_2_gram0_run0 := by decide +kernel

private theorem box21981_2_gram0_run : box21981_2_start.bind (run row21981Orientation.signs 10 0x21303210a9532153749032107094946021303210) = box21981_2_gram0_run0 :=
  box21981_2_gram0_run0_eq

private def box21981_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_2_gram0_run0 0 0 0 7 (144955429403383) false).map Grid.toRows)
private def box21981_2_gram0_left : Option (Grid 12) := box21981_2_gram0_leftRows.map Grid.ofRows
private theorem box21981_2_gram0_left_eq : splitChild? row21981Orientation.signs box21981_2_gram0_run0 0 0 0 7 (144955429403383) false = box21981_2_gram0_left := by decide +kernel

private def box21981_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_2_gram0_run0 0 0 0 7 (144955429403383) true).map Grid.toRows)
private def box21981_2_gram0_right : Option (Grid 12) := box21981_2_gram0_rightRows.map Grid.ofRows
private theorem box21981_2_gram0_right_eq : splitChild? row21981Orientation.signs box21981_2_gram0_run0 0 0 0 7 (144955429403383) true = box21981_2_gram0_right := by decide +kernel

private def box21981_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram0_left.bind (run row21981Orientation.signs 32 0x95b742764076a9b543a260729570976094607460321095b7706421536072213032104076ba8570642153607270646072a0428571a05174602130712032107064715321536072a13250212130742073203210))).map Grid.toRows)
private def box21981_2_gram1_run0 : Option (Grid 12) := box21981_2_gram1_run0Rows.map Grid.ofRows
private theorem box21981_2_gram1_run0_eq : (box21981_2_gram0_left.bind (run row21981Orientation.signs 32 0x95b742764076a9b543a260729570976094607460321095b7706421536072213032104076ba8570642153607270646072a0428571a05174602130712032107064715321536072a13250212130742073203210)) = box21981_2_gram1_run0 := by decide +kernel

private def box21981_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram1_run0.bind (run row21981Orientation.signs 9 0x95b742764076a9b543a26072957097609460))).map Grid.toRows)
private def box21981_2_gram1_run32 : Option (Grid 12) := box21981_2_gram1_run32Rows.map Grid.ofRows
private theorem box21981_2_gram1_run32_eq : (box21981_2_gram1_run0.bind (run row21981Orientation.signs 9 0x95b742764076a9b543a26072957097609460)) = box21981_2_gram1_run32 := by decide +kernel

private theorem box21981_2_gram1_run : box21981_2_gram0_left.bind (run row21981Orientation.signs 41 0x95b742764076a9b543a260729570976094607460321095b7706421536072213032104076ba8570642153607270646072a0428571a05174602130712032107064715321536072a13250212130742073203210) = box21981_2_gram1_run32 :=
  run_from_eq row21981Orientation.signs 32 9 0x95b742764076a9b543a260729570976094607460321095b7706421536072213032104076ba8570642153607270646072a0428571a05174602130712032107064715321536072a13250212130742073203210 box21981_2_gram1_run0_eq (box21981_2_gram1_run32_eq)

private def box21981_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_2_gram1_run32 0 0 1 2 (81986506852890) false).map Grid.toRows)
private def box21981_2_gram1_left : Option (Grid 12) := box21981_2_gram1_leftRows.map Grid.ofRows
private theorem box21981_2_gram1_left_eq : splitChild? row21981Orientation.signs box21981_2_gram1_run32 0 0 1 2 (81986506852890) false = box21981_2_gram1_left := by decide +kernel

private def box21981_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_2_gram1_run32 0 0 1 2 (81986506852890) true).map Grid.toRows)
private def box21981_2_gram1_right : Option (Grid 12) := box21981_2_gram1_rightRows.map Grid.ofRows
private theorem box21981_2_gram1_right_eq : splitChild? row21981Orientation.signs box21981_2_gram1_run32 0 0 1 2 (81986506852890) true = box21981_2_gram1_right := by decide +kernel

private def box21981_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram1_left.bind (run row21981Orientation.signs 27 0x40a94076a9b5ba93a9439543a043904343a26072b352a342a04270425432b25132514051543154215321432150219460a94021403210))).map Grid.toRows)
private def box21981_2_gram2_run0 : Option (Grid 12) := box21981_2_gram2_run0Rows.map Grid.ofRows
private theorem box21981_2_gram2_run0_eq : (box21981_2_gram1_left.bind (run row21981Orientation.signs 27 0x40a94076a9b5ba93a9439543a043904343a26072b352a342a04270425432b25132514051543154215321432150219460a94021403210)) = box21981_2_gram2_run0 := by decide +kernel

private theorem box21981_2_gram2_run : box21981_2_gram1_left.bind (run row21981Orientation.signs 27 0x40a94076a9b5ba93a9439543a043904343a26072b352a342a04270425432b25132514051543154215321432150219460a94021403210) = box21981_2_gram2_run0 :=
  box21981_2_gram2_run0_eq

def box21981_2_gram2 : Tree 12 := .close 27 0x40a94076a9b5ba93a9439543a043904343a26072b352a342a04270425432b25132514051543154215321432150219460a94021403210
private theorem box21981_2_gram2_checked : box21981_2_gram2.checkToFrom row21981Orientation.signs (fun _ => false) box21981_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box21981_2_gram2_run (by decide +kernel)

private def box21981_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram1_right.bind (run row21981Orientation.signs 5 0x20414021214021303210))).map Grid.toRows)
private def box21981_2_gram3_run0 : Option (Grid 12) := box21981_2_gram3_run0Rows.map Grid.ofRows
private theorem box21981_2_gram3_run0_eq : (box21981_2_gram1_right.bind (run row21981Orientation.signs 5 0x20414021214021303210)) = box21981_2_gram3_run0 := by decide +kernel

private theorem box21981_2_gram3_run : box21981_2_gram1_right.bind (run row21981Orientation.signs 5 0x20414021214021303210) = box21981_2_gram3_run0 :=
  box21981_2_gram3_run0_eq

def box21981_2_gram3 : Tree 12 := .close 5 0x20414021214021303210
private theorem box21981_2_gram3_checked : box21981_2_gram3.checkToFrom row21981Orientation.signs (fun _ => false) box21981_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box21981_2_gram3_run (by decide +kernel)

def box21981_2_gram1 : Tree 12 := .split 41 0x95b742764076a9b543a260729570976094607460321095b7706421536072213032104076ba8570642153607270646072a0428571a05174602130712032107064715321536072a13250212130742073203210 1 2 (81986506852890) box21981_2_gram2 box21981_2_gram3
private theorem box21981_2_gram1_checked : box21981_2_gram1.checkToFrom row21981Orientation.signs (fun _ => false) box21981_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box21981_2_gram1_run box21981_2_gram1_left_eq box21981_2_gram1_right_eq box21981_2_gram2_checked box21981_2_gram3_checked

private def box21981_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram0_right.bind (run row21981Orientation.signs 14 0x2130321021533210b2512130321082a3215321303210215360723210))).map Grid.toRows)
private def box21981_2_gram4_run0 : Option (Grid 12) := box21981_2_gram4_run0Rows.map Grid.ofRows
private theorem box21981_2_gram4_run0_eq : (box21981_2_gram0_right.bind (run row21981Orientation.signs 14 0x2130321021533210b2512130321082a3215321303210215360723210)) = box21981_2_gram4_run0 := by decide +kernel

private theorem box21981_2_gram4_run : box21981_2_gram0_right.bind (run row21981Orientation.signs 14 0x2130321021533210b2512130321082a3215321303210215360723210) = box21981_2_gram4_run0 :=
  box21981_2_gram4_run0_eq

private def box21981_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_2_gram4_run0 0 0 1 2 (81986506852890) false).map Grid.toRows)
private def box21981_2_gram4_left : Option (Grid 12) := box21981_2_gram4_leftRows.map Grid.ofRows
private theorem box21981_2_gram4_left_eq : splitChild? row21981Orientation.signs box21981_2_gram4_run0 0 0 1 2 (81986506852890) false = box21981_2_gram4_left := by decide +kernel

private def box21981_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_2_gram4_run0 0 0 1 2 (81986506852890) true).map Grid.toRows)
private def box21981_2_gram4_right : Option (Grid 12) := box21981_2_gram4_rightRows.map Grid.ofRows
private theorem box21981_2_gram4_right_eq : splitChild? row21981Orientation.signs box21981_2_gram4_run0 0 0 1 2 (81986506852890) true = box21981_2_gram4_right := by decide +kernel

private def box21981_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram4_left.bind (run row21981Orientation.signs 32 0xb490946094b7b4a5b09454a3904343a2b05254324051b241b4214321b49094603210b4a5b1a521a5ba8554a3904343a2b052a1425432a132b481b251852184215321432150213210))).map Grid.toRows)
private def box21981_2_gram5_run0 : Option (Grid 12) := box21981_2_gram5_run0Rows.map Grid.ofRows
private theorem box21981_2_gram5_run0_eq : (box21981_2_gram4_left.bind (run row21981Orientation.signs 32 0xb490946094b7b4a5b09454a3904343a2b05254324051b241b4214321b49094603210b4a5b1a521a5ba8554a3904343a2b052a1425432a132b481b251852184215321432150213210)) = box21981_2_gram5_run0 := by decide +kernel

private def box21981_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram5_run0.bind (run row21981Orientation.signs 4 0xb490946094b7b4a5))).map Grid.toRows)
private def box21981_2_gram5_run32 : Option (Grid 12) := box21981_2_gram5_run32Rows.map Grid.ofRows
private theorem box21981_2_gram5_run32_eq : (box21981_2_gram5_run0.bind (run row21981Orientation.signs 4 0xb490946094b7b4a5)) = box21981_2_gram5_run32 := by decide +kernel

private theorem box21981_2_gram5_run : box21981_2_gram4_left.bind (run row21981Orientation.signs 36 0xb490946094b7b4a5b09454a3904343a2b05254324051b241b4214321b49094603210b4a5b1a521a5ba8554a3904343a2b052a1425432a132b481b251852184215321432150213210) = box21981_2_gram5_run32 :=
  run_from_eq row21981Orientation.signs 32 4 0xb490946094b7b4a5b09454a3904343a2b05254324051b241b4214321b49094603210b4a5b1a521a5ba8554a3904343a2b052a1425432a132b481b251852184215321432150213210 box21981_2_gram5_run0_eq (box21981_2_gram5_run32_eq)

def box21981_2_gram5 : Tree 12 := .close 36 0xb490946094b7b4a5b09454a3904343a2b05254324051b241b4214321b49094603210b4a5b1a521a5ba8554a3904343a2b052a1425432a132b481b251852184215321432150213210
private theorem box21981_2_gram5_checked : box21981_2_gram5.checkToFrom row21981Orientation.signs (fun _ => false) box21981_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box21981_2_gram5_run (by decide +kernel)

private def box21981_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram4_right.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051ba415421b3214321b021502194b0b490946021303210b4a5b1a554a3b283b0526542a132b681b2514051ba215421b3214321b021502121303210b1a554a3b283b052a142a132b251ba215421b3214321502121303210b1a5b283a142a132b251ba21b32121303210b1a5ba85b283a14285325432a132b251b321432121303210))).map Grid.toRows)
private def box21981_2_gram6_run0 : Option (Grid 12) := box21981_2_gram6_run0Rows.map Grid.ofRows
private theorem box21981_2_gram6_run0_eq : (box21981_2_gram4_right.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051ba415421b3214321b021502194b0b490946021303210b4a5b1a554a3b283b0526542a132b681b2514051ba215421b3214321b021502121303210b1a554a3b283b052a142a132b251ba215421b3214321502121303210b1a5b283a142a132b251ba21b32121303210b1a5ba85b283a14285325432a132b251b321432121303210)) = box21981_2_gram6_run0 := by decide +kernel

private def box21981_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram6_run0.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051ba415421b3214321b021502194b0b490946021303210b4a5b1a554a3b283b0526542a132b681b2514051ba215421b3214321b021502121303210b1a554a3b283))).map Grid.toRows)
private def box21981_2_gram6_run32 : Option (Grid 12) := box21981_2_gram6_run32Rows.map Grid.ofRows
private theorem box21981_2_gram6_run32_eq : (box21981_2_gram6_run0.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051ba415421b3214321b021502194b0b490946021303210b4a5b1a554a3b283b0526542a132b681b2514051ba215421b3214321b021502121303210b1a554a3b283)) = box21981_2_gram6_run32 := by decide +kernel

private def box21981_2_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram6_run32.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051))).map Grid.toRows)
private def box21981_2_gram6_run64 : Option (Grid 12) := box21981_2_gram6_run64Rows.map Grid.ofRows
private theorem box21981_2_gram6_run64_eq : (box21981_2_gram6_run32.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051)) = box21981_2_gram6_run64 := by decide +kernel

private def box21981_2_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram6_run64.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5))).map Grid.toRows)
private def box21981_2_gram6_run96 : Option (Grid 12) := box21981_2_gram6_run96Rows.map Grid.ofRows
private theorem box21981_2_gram6_run96_eq : (box21981_2_gram6_run64.bind (run row21981Orientation.signs 32 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5)) = box21981_2_gram6_run96 := by decide +kernel

private def box21981_2_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_2_gram6_run96.bind (run row21981Orientation.signs 26 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690))).map Grid.toRows)
private def box21981_2_gram6_run128 : Option (Grid 12) := box21981_2_gram6_run128Rows.map Grid.ofRows
private theorem box21981_2_gram6_run128_eq : (box21981_2_gram6_run96.bind (run row21981Orientation.signs 26 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690)) = box21981_2_gram6_run128 := by decide +kernel

private theorem box21981_2_gram6_run : box21981_2_gram4_right.bind (run row21981Orientation.signs 154 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051ba415421b3214321b021502194b0b490946021303210b4a5b1a554a3b283b0526542a132b681b2514051ba215421b3214321b021502121303210b1a554a3b283b052a142a132b251ba215421b3214321502121303210b1a5b283a142a132b251ba21b32121303210b1a5ba85b283a14285325432a132b251b321432121303210) = box21981_2_gram6_run128 :=
  run_from_eq row21981Orientation.signs 32 122 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051ba415421b3214321b021502194b0b490946021303210b4a5b1a554a3b283b0526542a132b681b2514051ba215421b3214321b021502121303210b1a554a3b283b052a142a132b251ba215421b3214321502121303210b1a5b283a142a132b251ba21b32121303210b1a5ba85b283a14285325432a132b251b321432121303210 box21981_2_gram6_run0_eq (run_from_eq row21981Orientation.signs 32 90 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051ba415421b3214321b021502194b0b490946021303210b4a5b1a554a3b283b0526542a132b681b2514051ba215421b3214321b021502121303210b1a554a3b283 box21981_2_gram6_run32_eq (run_from_eq row21981Orientation.signs 32 58 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051 box21981_2_gram6_run64_eq (run_from_eq row21981Orientation.signs 32 26 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5 box21981_2_gram6_run96_eq (box21981_2_gram6_run128_eq))))

def box21981_2_gram6 : Tree 12 := .close 154 0xb1a5a1b4b1a4a132ba41b4909460a3b8b096a2b5b4a5b1a5b06554a3b283904343a2b352a1426532a132b251b341403194b0b690b4909460b64063b9a3b8b096a2b5b4a5b1a554a3b283904343a2b352a142a132b25140515421b3214321b021502194b0b4909460b64021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b25140515421b3214321b021502194b0946021303210a2b5b4a5b1a554a3b283904343a2b052a142a132b2514051ba415421b3214321b021502194b0b490946021303210b4a5b1a554a3b283b0526542a132b681b2514051ba215421b3214321b021502121303210b1a554a3b283b052a142a132b251ba215421b3214321502121303210b1a5b283a142a132b251ba21b32121303210b1a5ba85b283a14285325432a132b251b321432121303210
private theorem box21981_2_gram6_checked : box21981_2_gram6.checkToFrom row21981Orientation.signs (fun _ => false) box21981_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box21981_2_gram6_run (by decide +kernel)

def box21981_2_gram4 : Tree 12 := .split 14 0x2130321021533210b2512130321082a3215321303210215360723210 1 2 (81986506852890) box21981_2_gram5 box21981_2_gram6
private theorem box21981_2_gram4_checked : box21981_2_gram4.checkToFrom row21981Orientation.signs (fun _ => false) box21981_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21981_2_gram4_run box21981_2_gram4_left_eq box21981_2_gram4_right_eq box21981_2_gram5_checked box21981_2_gram6_checked

def box21981_2_gram0 : Tree 12 := .split 10 0x21303210a9532153749032107094946021303210 0 7 (144955429403383) box21981_2_gram1 box21981_2_gram4
private theorem box21981_2_gram0_checked : box21981_2_gram0.checkToFrom row21981Orientation.signs (fun _ => false) box21981_2_start = true :=
  Tree.checkToFrom_split_eq box21981_2_gram0_run box21981_2_gram0_left_eq box21981_2_gram0_right_eq box21981_2_gram1_checked box21981_2_gram4_checked

def box21981_2 : CoherenceTree 12 := .box box21981_2_gram0

theorem box21981_2_checked : box21981_2.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21981Pattern) (s := row21981Orientation.signs) (cuts := row21981Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box21981_2_gram0)
    box21981_2_start_eq box21981_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
