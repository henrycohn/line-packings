module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23926_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box23926_4_start : Option (Grid 12) := box23926_4_startRows.map Grid.ofRows
private theorem box23926_4_start_eq : (some (angleStart row23926Pattern row23926Cuts (206004498580110, 206373934487043))) = box23926_4_start := by decide +kernel

private def box23926_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_start.bind (run row23926Orientation.signs 12 0x502121303210213032102130321042b6b765b06240612160))).map Grid.toRows)
private def box23926_4_gram0_run0 : Option (Grid 12) := box23926_4_gram0_run0Rows.map Grid.ofRows
private theorem box23926_4_gram0_run0_eq : (box23926_4_start.bind (run row23926Orientation.signs 12 0x502121303210213032102130321042b6b765b06240612160)) = box23926_4_gram0_run0 := by decide +kernel

private theorem box23926_4_gram0_run : box23926_4_start.bind (run row23926Orientation.signs 12 0x502121303210213032102130321042b6b765b06240612160) = box23926_4_gram0_run0 :=
  box23926_4_gram0_run0_eq

private def box23926_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_4_gram0_run0 0 0 0 5 (166217004667459) false).map Grid.toRows)
private def box23926_4_gram0_left : Option (Grid 12) := box23926_4_gram0_leftRows.map Grid.ofRows
private theorem box23926_4_gram0_left_eq : splitChild? row23926Orientation.signs box23926_4_gram0_run0 0 0 0 5 (166217004667459) false = box23926_4_gram0_left := by decide +kernel

private def box23926_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_4_gram0_run0 0 0 0 5 (166217004667459) true).map Grid.toRows)
private def box23926_4_gram0_right : Option (Grid 12) := box23926_4_gram0_rightRows.map Grid.ofRows
private theorem box23926_4_gram0_right_eq : splitChild? row23926Orientation.signs box23926_4_gram0_run0 0 0 0 5 (166217004667459) true = box23926_4_gram0_right := by decide +kernel

private def box23926_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_gram0_left.bind (run row23926Orientation.signs 32 0x94a7978597a498636352753286b186319460742053206310321074a9738597a497537053b1526152605275327432426140614321502164b042b09460216021306120531032107385b05260524051502154602150213053103210))).map Grid.toRows)
private def box23926_4_gram1_run0 : Option (Grid 12) := box23926_4_gram1_run0Rows.map Grid.ofRows
private theorem box23926_4_gram1_run0_eq : (box23926_4_gram0_left.bind (run row23926Orientation.signs 32 0x94a7978597a498636352753286b186319460742053206310321074a9738597a497537053b1526152605275327432426140614321502164b042b09460216021306120531032107385b05260524051502154602150213053103210)) = box23926_4_gram1_run0 := by decide +kernel

private def box23926_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_gram1_run0.bind (run row23926Orientation.signs 13 0x94a7978597a498636352753286b1863194607420532063103210))).map Grid.toRows)
private def box23926_4_gram1_run32 : Option (Grid 12) := box23926_4_gram1_run32Rows.map Grid.ofRows
private theorem box23926_4_gram1_run32_eq : (box23926_4_gram1_run0.bind (run row23926Orientation.signs 13 0x94a7978597a498636352753286b1863194607420532063103210)) = box23926_4_gram1_run32 := by decide +kernel

private theorem box23926_4_gram1_run : box23926_4_gram0_left.bind (run row23926Orientation.signs 45 0x94a7978597a498636352753286b186319460742053206310321074a9738597a497537053b1526152605275327432426140614321502164b042b09460216021306120531032107385b05260524051502154602150213053103210) = box23926_4_gram1_run32 :=
  run_from_eq row23926Orientation.signs 32 13 0x94a7978597a498636352753286b186319460742053206310321074a9738597a497537053b1526152605275327432426140614321502164b042b09460216021306120531032107385b05260524051502154602150213053103210 box23926_4_gram1_run0_eq (box23926_4_gram1_run32_eq)

def box23926_4_gram1 : Tree 12 := .close 45 0x94a7978597a498636352753286b186319460742053206310321074a9738597a497537053b1526152605275327432426140614321502164b042b09460216021306120531032107385b05260524051502154602150213053103210
private theorem box23926_4_gram1_checked : box23926_4_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_4_gram1_run (by decide +kernel)

private def box23926_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_gram0_right.bind (run row23926Orientation.signs 5 0x70322130321021606052))).map Grid.toRows)
private def box23926_4_gram2_run0 : Option (Grid 12) := box23926_4_gram2_run0Rows.map Grid.ofRows
private theorem box23926_4_gram2_run0_eq : (box23926_4_gram0_right.bind (run row23926Orientation.signs 5 0x70322130321021606052)) = box23926_4_gram2_run0 := by decide +kernel

private theorem box23926_4_gram2_run : box23926_4_gram0_right.bind (run row23926Orientation.signs 5 0x70322130321021606052) = box23926_4_gram2_run0 :=
  box23926_4_gram2_run0_eq

private def box23926_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_4_gram2_run0 0 0 0 5 (186295469577251) false).map Grid.toRows)
private def box23926_4_gram2_left : Option (Grid 12) := box23926_4_gram2_leftRows.map Grid.ofRows
private theorem box23926_4_gram2_left_eq : splitChild? row23926Orientation.signs box23926_4_gram2_run0 0 0 0 5 (186295469577251) false = box23926_4_gram2_left := by decide +kernel

private def box23926_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_4_gram2_run0 0 0 0 5 (186295469577251) true).map Grid.toRows)
private def box23926_4_gram2_right : Option (Grid 12) := box23926_4_gram2_rightRows.map Grid.ofRows
private theorem box23926_4_gram2_right_eq : splitChild? row23926Orientation.signs box23926_4_gram2_run0 0 0 0 5 (186295469577251) true = box23926_4_gram2_right := by decide +kernel

private def box23926_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_gram2_left.bind (run row23926Orientation.signs 32 0xb732b740742074a973b894a773957095b76597a49753b7327532406164b042b09460742074a973b861b597a49753b352b7327532406194b064b042b09460b1607420321061b573857053b352b1527532406164b042b0b96021606150213032107385b052605221505310))).map Grid.toRows)
private def box23926_4_gram3_run0 : Option (Grid 12) := box23926_4_gram3_run0Rows.map Grid.ofRows
private theorem box23926_4_gram3_run0_eq : (box23926_4_gram2_left.bind (run row23926Orientation.signs 32 0xb732b740742074a973b894a773957095b76597a49753b7327532406164b042b09460742074a973b861b597a49753b352b7327532406194b064b042b09460b1607420321061b573857053b352b1527532406164b042b0b96021606150213032107385b052605221505310)) = box23926_4_gram3_run0 := by decide +kernel

private def box23926_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_gram3_run0.bind (run row23926Orientation.signs 21 0xb732b740742074a973b894a773957095b76597a49753b7327532406164b042b09460742074a973b861b5))).map Grid.toRows)
private def box23926_4_gram3_run32 : Option (Grid 12) := box23926_4_gram3_run32Rows.map Grid.ofRows
private theorem box23926_4_gram3_run32_eq : (box23926_4_gram3_run0.bind (run row23926Orientation.signs 21 0xb732b740742074a973b894a773957095b76597a49753b7327532406164b042b09460742074a973b861b5)) = box23926_4_gram3_run32 := by decide +kernel

private theorem box23926_4_gram3_run : box23926_4_gram2_left.bind (run row23926Orientation.signs 53 0xb732b740742074a973b894a773957095b76597a49753b7327532406164b042b09460742074a973b861b597a49753b352b7327532406194b064b042b09460b1607420321061b573857053b352b1527532406164b042b0b96021606150213032107385b052605221505310) = box23926_4_gram3_run32 :=
  run_from_eq row23926Orientation.signs 32 21 0xb732b740742074a973b894a773957095b76597a49753b7327532406164b042b09460742074a973b861b597a49753b352b7327532406194b064b042b09460b1607420321061b573857053b352b1527532406164b042b0b96021606150213032107385b052605221505310 box23926_4_gram3_run0_eq (box23926_4_gram3_run32_eq)

def box23926_4_gram3 : Tree 12 := .close 53 0xb732b740742074a973b894a773957095b76597a49753b7327532406164b042b09460742074a973b861b597a49753b352b7327532406194b064b042b09460b1607420321061b573857053b352b1527532406164b042b0b96021606150213032107385b052605221505310
private theorem box23926_4_gram3_checked : box23926_4_gram3.checkToFrom row23926Orientation.signs (fun _ => false) box23926_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box23926_4_gram3_run (by decide +kernel)

private def box23926_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_gram2_right.bind (run row23926Orientation.signs 32 0x54b2406194b064b042b09460742070b4b732406164b0742061b5b352b152406164b042b0321061b521b5b1527032406164b05460b1609160216061b57385b152b052605221505310))).map Grid.toRows)
private def box23926_4_gram4_run0 : Option (Grid 12) := box23926_4_gram4_run0Rows.map Grid.ofRows
private theorem box23926_4_gram4_run0_eq : (box23926_4_gram2_right.bind (run row23926Orientation.signs 32 0x54b2406194b064b042b09460742070b4b732406164b0742061b5b352b152406164b042b0321061b521b5b1527032406164b05460b1609160216061b57385b152b052605221505310)) = box23926_4_gram4_run0 := by decide +kernel

private def box23926_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_gram4_run0.bind (run row23926Orientation.signs 4 0x54b2406194b064b0))).map Grid.toRows)
private def box23926_4_gram4_run32 : Option (Grid 12) := box23926_4_gram4_run32Rows.map Grid.ofRows
private theorem box23926_4_gram4_run32_eq : (box23926_4_gram4_run0.bind (run row23926Orientation.signs 4 0x54b2406194b064b0)) = box23926_4_gram4_run32 := by decide +kernel

private theorem box23926_4_gram4_run : box23926_4_gram2_right.bind (run row23926Orientation.signs 36 0x54b2406194b064b042b09460742070b4b732406164b0742061b5b352b152406164b042b0321061b521b5b1527032406164b05460b1609160216061b57385b152b052605221505310) = box23926_4_gram4_run32 :=
  run_from_eq row23926Orientation.signs 32 4 0x54b2406194b064b042b09460742070b4b732406164b0742061b5b352b152406164b042b0321061b521b5b1527032406164b05460b1609160216061b57385b152b052605221505310 box23926_4_gram4_run0_eq (box23926_4_gram4_run32_eq)

private def box23926_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_4_gram4_run32 0 0 0 5 (196334702032147) false).map Grid.toRows)
private def box23926_4_gram4_left : Option (Grid 12) := box23926_4_gram4_leftRows.map Grid.ofRows
private theorem box23926_4_gram4_left_eq : splitChild? row23926Orientation.signs box23926_4_gram4_run32 0 0 0 5 (196334702032147) false = box23926_4_gram4_left := by decide +kernel

private def box23926_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_4_gram4_run32 0 0 0 5 (196334702032147) true).map Grid.toRows)
private def box23926_4_gram4_right : Option (Grid 12) := box23926_4_gram4_rightRows.map Grid.ofRows
private theorem box23926_4_gram4_right_eq : splitChild? row23926Orientation.signs box23926_4_gram4_run32 0 0 0 5 (196334702032147) true = box23926_4_gram4_right := by decide +kernel

private def box23926_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_gram4_left.bind (run row23926Orientation.signs 26 0x94a797a49753753294b0742074a973b897a497537053b352b7324061b32194b064b042b0b960b16021603210b052605221505310))).map Grid.toRows)
private def box23926_4_gram5_run0 : Option (Grid 12) := box23926_4_gram5_run0Rows.map Grid.ofRows
private theorem box23926_4_gram5_run0_eq : (box23926_4_gram4_left.bind (run row23926Orientation.signs 26 0x94a797a49753753294b0742074a973b897a497537053b352b7324061b32194b064b042b0b960b16021603210b052605221505310)) = box23926_4_gram5_run0 := by decide +kernel

private theorem box23926_4_gram5_run : box23926_4_gram4_left.bind (run row23926Orientation.signs 26 0x94a797a49753753294b0742074a973b897a497537053b352b7324061b32194b064b042b0b960b16021603210b052605221505310) = box23926_4_gram5_run0 :=
  box23926_4_gram5_run0_eq

def box23926_4_gram5 : Tree 12 := .close 26 0x94a797a49753753294b0742074a973b897a497537053b352b7324061b32194b064b042b0b960b16021603210b052605221505310
private theorem box23926_4_gram5_checked : box23926_4_gram5.checkToFrom row23926Orientation.signs (fun _ => false) box23926_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box23926_4_gram5_run (by decide +kernel)

private def box23926_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_gram4_right.bind (run row23926Orientation.signs 32 0xa064a693a072a342704240614351a641a24164b042b074206310321074a943a961b521b5a39597a4a394a194a1939753a543a24354b2b152a3424361406194b064b042b0b960b16021606310321061b5a5b4a394ba749153b152b0526052435121505310))).map Grid.toRows)
private def box23926_4_gram6_run0 : Option (Grid 12) := box23926_4_gram6_run0Rows.map Grid.ofRows
private theorem box23926_4_gram6_run0_eq : (box23926_4_gram4_right.bind (run row23926Orientation.signs 32 0xa064a693a072a342704240614351a641a24164b042b074206310321074a943a961b521b5a39597a4a394a194a1939753a543a24354b2b152a3424361406194b064b042b0b960b16021606310321061b5a5b4a394ba749153b152b0526052435121505310)) = box23926_4_gram6_run0 := by decide +kernel

private def box23926_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_4_gram6_run0.bind (run row23926Orientation.signs 18 0xa064a693a072a342704240614351a641a24164b042b074206310321074a943a961b521b5))).map Grid.toRows)
private def box23926_4_gram6_run32 : Option (Grid 12) := box23926_4_gram6_run32Rows.map Grid.ofRows
private theorem box23926_4_gram6_run32_eq : (box23926_4_gram6_run0.bind (run row23926Orientation.signs 18 0xa064a693a072a342704240614351a641a24164b042b074206310321074a943a961b521b5)) = box23926_4_gram6_run32 := by decide +kernel

private theorem box23926_4_gram6_run : box23926_4_gram4_right.bind (run row23926Orientation.signs 50 0xa064a693a072a342704240614351a641a24164b042b074206310321074a943a961b521b5a39597a4a394a194a1939753a543a24354b2b152a3424361406194b064b042b0b960b16021606310321061b5a5b4a394ba749153b152b0526052435121505310) = box23926_4_gram6_run32 :=
  run_from_eq row23926Orientation.signs 32 18 0xa064a693a072a342704240614351a641a24164b042b074206310321074a943a961b521b5a39597a4a394a194a1939753a543a24354b2b152a3424361406194b064b042b0b960b16021606310321061b5a5b4a394ba749153b152b0526052435121505310 box23926_4_gram6_run0_eq (box23926_4_gram6_run32_eq)

def box23926_4_gram6 : Tree 12 := .close 50 0xa064a693a072a342704240614351a641a24164b042b074206310321074a943a961b521b5a39597a4a394a194a1939753a543a24354b2b152a3424361406194b064b042b0b960b16021606310321061b5a5b4a394ba749153b152b0526052435121505310
private theorem box23926_4_gram6_checked : box23926_4_gram6.checkToFrom row23926Orientation.signs (fun _ => false) box23926_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box23926_4_gram6_run (by decide +kernel)

def box23926_4_gram4 : Tree 12 := .split 36 0x54b2406194b064b042b09460742070b4b732406164b0742061b5b352b152406164b042b0321061b521b5b1527032406164b05460b1609160216061b57385b152b052605221505310 0 5 (196334702032147) box23926_4_gram5 box23926_4_gram6
private theorem box23926_4_gram4_checked : box23926_4_gram4.checkToFrom row23926Orientation.signs (fun _ => false) box23926_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box23926_4_gram4_run box23926_4_gram4_left_eq box23926_4_gram4_right_eq box23926_4_gram5_checked box23926_4_gram6_checked

def box23926_4_gram2 : Tree 12 := .split 5 0x70322130321021606052 0 5 (186295469577251) box23926_4_gram3 box23926_4_gram4
private theorem box23926_4_gram2_checked : box23926_4_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_4_gram2_run box23926_4_gram2_left_eq box23926_4_gram2_right_eq box23926_4_gram3_checked box23926_4_gram4_checked

def box23926_4_gram0 : Tree 12 := .split 12 0x502121303210213032102130321042b6b765b06240612160 0 5 (166217004667459) box23926_4_gram1 box23926_4_gram2
private theorem box23926_4_gram0_checked : box23926_4_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_4_start = true :=
  Tree.checkToFrom_split_eq box23926_4_gram0_run box23926_4_gram0_left_eq box23926_4_gram0_right_eq box23926_4_gram1_checked box23926_4_gram2_checked

def box23926_4 : CoherenceTree 12 := .box box23926_4_gram0

theorem box23926_4_checked : box23926_4.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23926_4_gram0)
    box23926_4_start_eq box23926_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
