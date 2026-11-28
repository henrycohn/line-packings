module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box00.Bounds

/-! # Gram checks for row 22706 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram0_right.bind (run row22706Orientation.signs 12 0x502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22706_0_gram16_run0 : Option (Grid 12) := box22706_0_gram16_run0Rows.map Grid.ofRows
private theorem box22706_0_gram16_run0_eq : (box22706_0_gram0_right.bind (run row22706Orientation.signs 12 0x502121303210215321303210215321303210215321303210)) = box22706_0_gram16_run0 := by decide +kernel

private theorem box22706_0_gram16_run : box22706_0_gram0_right.bind (run row22706Orientation.signs 12 0x502121303210215321303210215321303210215321303210) = box22706_0_gram16_run0 :=
  box22706_0_gram16_run0_eq

private def box22706_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram16_run0 0 0 4 5 (157739010438956) false).map Grid.toRows)
private def box22706_0_gram16_left : Option (Grid 12) := box22706_0_gram16_leftRows.map Grid.ofRows
private theorem box22706_0_gram16_left_eq : splitChild? row22706Orientation.signs box22706_0_gram16_run0 0 0 4 5 (157739010438956) false = box22706_0_gram16_left := by decide +kernel

private def box22706_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram16_run0 0 0 4 5 (157739010438956) true).map Grid.toRows)
private def box22706_0_gram16_right : Option (Grid 12) := box22706_0_gram16_rightRows.map Grid.ofRows
private theorem box22706_0_gram16_right_eq : splitChild? row22706Orientation.signs box22706_0_gram16_run0 0 0 4 5 (157739010438956) true = box22706_0_gram16_right := by decide +kernel

private def box22706_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram16_left.bind (run row22706Orientation.signs 4 0x6490a15440519541))).map Grid.toRows)
private def box22706_0_gram17_run0 : Option (Grid 12) := box22706_0_gram17_run0Rows.map Grid.ofRows
private theorem box22706_0_gram17_run0_eq : (box22706_0_gram16_left.bind (run row22706Orientation.signs 4 0x6490a15440519541)) = box22706_0_gram17_run0 := by decide +kernel

private theorem box22706_0_gram17_run : box22706_0_gram16_left.bind (run row22706Orientation.signs 4 0x6490a15440519541) = box22706_0_gram17_run0 :=
  box22706_0_gram17_run0_eq

private def box22706_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram17_run0 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box22706_0_gram17_left : Option (Grid 12) := box22706_0_gram17_leftRows.map Grid.ofRows
private theorem box22706_0_gram17_left_eq : splitChild? row22706Orientation.signs box22706_0_gram17_run0 0 0 0 5 (160921300411226) false = box22706_0_gram17_left := by decide +kernel

private def box22706_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram17_run0 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box22706_0_gram17_right : Option (Grid 12) := box22706_0_gram17_rightRows.map Grid.ofRows
private theorem box22706_0_gram17_right_eq : splitChild? row22706Orientation.signs box22706_0_gram17_run0 0 0 0 5 (160921300411226) true = box22706_0_gram17_right := by decide +kernel

private def box22706_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram17_left.bind (run row22706Orientation.signs 32 0xa68585a48531a890869098608460a940a64084305320321086baa098a8b6a89598538532827143518531869095602150a940a64053205310321086baa895a095a05498538053405185315021649095602150a940a64095406540213053103210a09560524051502164909560215021303210a0546052a051805140515021215095406540))).map Grid.toRows)
private def box22706_0_gram18_run0 : Option (Grid 12) := box22706_0_gram18_run0Rows.map Grid.ofRows
private theorem box22706_0_gram18_run0_eq : (box22706_0_gram17_left.bind (run row22706Orientation.signs 32 0xa68585a48531a890869098608460a940a64084305320321086baa098a8b6a89598538532827143518531869095602150a940a64053205310321086baa895a095a05498538053405185315021649095602150a940a64095406540213053103210a09560524051502164909560215021303210a0546052a051805140515021215095406540)) = box22706_0_gram18_run0 := by decide +kernel

private def box22706_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram18_run0.bind (run row22706Orientation.signs 32 0xa68585a48531a890869098608460a940a64084305320321086baa098a8b6a89598538532827143518531869095602150a940a64053205310321086baa895a095a0549853))).map Grid.toRows)
private def box22706_0_gram18_run32 : Option (Grid 12) := box22706_0_gram18_run32Rows.map Grid.ofRows
private theorem box22706_0_gram18_run32_eq : (box22706_0_gram18_run0.bind (run row22706Orientation.signs 32 0xa68585a48531a890869098608460a940a64084305320321086baa098a8b6a89598538532827143518531869095602150a940a64053205310321086baa895a095a0549853)) = box22706_0_gram18_run32 := by decide +kernel

private def box22706_0_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram18_run32.bind (run row22706Orientation.signs 2 0xa68585a4))).map Grid.toRows)
private def box22706_0_gram18_run64 : Option (Grid 12) := box22706_0_gram18_run64Rows.map Grid.ofRows
private theorem box22706_0_gram18_run64_eq : (box22706_0_gram18_run32.bind (run row22706Orientation.signs 2 0xa68585a4)) = box22706_0_gram18_run64 := by decide +kernel

private theorem box22706_0_gram18_run : box22706_0_gram17_left.bind (run row22706Orientation.signs 66 0xa68585a48531a890869098608460a940a64084305320321086baa098a8b6a89598538532827143518531869095602150a940a64053205310321086baa895a095a05498538053405185315021649095602150a940a64095406540213053103210a09560524051502164909560215021303210a0546052a051805140515021215095406540) = box22706_0_gram18_run64 :=
  run_from_eq row22706Orientation.signs 32 34 0xa68585a48531a890869098608460a940a64084305320321086baa098a8b6a89598538532827143518531869095602150a940a64053205310321086baa895a095a05498538053405185315021649095602150a940a64095406540213053103210a09560524051502164909560215021303210a0546052a051805140515021215095406540 box22706_0_gram18_run0_eq (run_from_eq row22706Orientation.signs 32 2 0xa68585a48531a890869098608460a940a64084305320321086baa098a8b6a89598538532827143518531869095602150a940a64053205310321086baa895a095a0549853 box22706_0_gram18_run32_eq (box22706_0_gram18_run64_eq))

def box22706_0_gram18 : Tree 12 := .close 66 0xa68585a48531a890869098608460a940a64084305320321086baa098a8b6a89598538532827143518531869095602150a940a64053205310321086baa895a095a05498538053405185315021649095602150a940a64095406540213053103210a09560524051502164909560215021303210a0546052a051805140515021215095406540
private theorem box22706_0_gram18_checked : box22706_0_gram18.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram18_run (by decide +kernel)

private def box22706_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram17_right.bind (run row22706Orientation.signs 2 0xa3414390))).map Grid.toRows)
private def box22706_0_gram19_run0 : Option (Grid 12) := box22706_0_gram19_run0Rows.map Grid.ofRows
private theorem box22706_0_gram19_run0_eq : (box22706_0_gram17_right.bind (run row22706Orientation.signs 2 0xa3414390)) = box22706_0_gram19_run0 := by decide +kernel

private theorem box22706_0_gram19_run : box22706_0_gram17_right.bind (run row22706Orientation.signs 2 0xa3414390) = box22706_0_gram19_run0 :=
  box22706_0_gram19_run0_eq

private def box22706_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram19_run0 0 0 4 5 (134529856135711) false).map Grid.toRows)
private def box22706_0_gram19_left : Option (Grid 12) := box22706_0_gram19_leftRows.map Grid.ofRows
private theorem box22706_0_gram19_left_eq : splitChild? row22706Orientation.signs box22706_0_gram19_run0 0 0 4 5 (134529856135711) false = box22706_0_gram19_left := by decide +kernel

private def box22706_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram19_run0 0 0 4 5 (134529856135711) true).map Grid.toRows)
private def box22706_0_gram19_right : Option (Grid 12) := box22706_0_gram19_rightRows.map Grid.ofRows
private theorem box22706_0_gram19_right_eq : splitChild? row22706Orientation.signs box22706_0_gram19_run0 0 0 4 5 (134529856135711) true = box22706_0_gram19_right := by decide +kernel

private def box22706_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram19_left.bind (run row22706Orientation.signs 5 0xa25195419140a1544051))).map Grid.toRows)
private def box22706_0_gram20_run0 : Option (Grid 12) := box22706_0_gram20_run0Rows.map Grid.ofRows
private theorem box22706_0_gram20_run0_eq : (box22706_0_gram19_left.bind (run row22706Orientation.signs 5 0xa25195419140a1544051)) = box22706_0_gram20_run0 := by decide +kernel

private theorem box22706_0_gram20_run : box22706_0_gram19_left.bind (run row22706Orientation.signs 5 0xa25195419140a1544051) = box22706_0_gram20_run0 :=
  box22706_0_gram20_run0_eq

private def box22706_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram20_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box22706_0_gram20_left : Option (Grid 12) := box22706_0_gram20_leftRows.map Grid.ofRows
private theorem box22706_0_gram20_left_eq : splitChild? row22706Orientation.signs box22706_0_gram20_run0 0 0 0 5 (182539309728336) false = box22706_0_gram20_left := by decide +kernel

private def box22706_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram20_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box22706_0_gram20_right : Option (Grid 12) := box22706_0_gram20_rightRows.map Grid.ofRows
private theorem box22706_0_gram20_right_eq : splitChild? row22706Orientation.signs box22706_0_gram20_run0 0 0 0 5 (182539309728336) true = box22706_0_gram20_right := by decide +kernel

private def box22706_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram20_left.bind (run row22706Orientation.signs 26 0xb0a4b064b4a0b460b083b3a2b062b2a6a253a351a3216490a640a24021303210a3956052a0518051405142502150954065405310))).map Grid.toRows)
private def box22706_0_gram21_run0 : Option (Grid 12) := box22706_0_gram21_run0Rows.map Grid.ofRows
private theorem box22706_0_gram21_run0_eq : (box22706_0_gram20_left.bind (run row22706Orientation.signs 26 0xb0a4b064b4a0b460b083b3a2b062b2a6a253a351a3216490a640a24021303210a3956052a0518051405142502150954065405310)) = box22706_0_gram21_run0 := by decide +kernel

private theorem box22706_0_gram21_run : box22706_0_gram20_left.bind (run row22706Orientation.signs 26 0xb0a4b064b4a0b460b083b3a2b062b2a6a253a351a3216490a640a24021303210a3956052a0518051405142502150954065405310) = box22706_0_gram21_run0 :=
  box22706_0_gram21_run0_eq

def box22706_0_gram21 : Tree 12 := .close 26 0xb0a4b064b4a0b460b083b3a2b062b2a6a253a351a3216490a640a24021303210a3956052a0518051405142502150954065405310
private theorem box22706_0_gram21_checked : box22706_0_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram21_run (by decide +kernel)

private def box22706_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram20_right.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821b9a092a086baa3b8b2a6b083a253b043b3a28032a821b46084303210a3b8b2a6b083a253b3a280328271a821a3b8b2a6a2532153b3a2a8213210a3b8b2a6a2532153b3a2a3b8b2a6a253b3a2a821a940a6403210b2a6a395a095a253215382719541a64095403210a395a09521539143a3514351a0514051a321215095405310))).map Grid.toRows)
private def box22706_0_gram22_run0 : Option (Grid 12) := box22706_0_gram22_run0Rows.map Grid.ofRows
private theorem box22706_0_gram22_run0_eq : (box22706_0_gram20_right.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821b9a092a086baa3b8b2a6b083a253b043b3a28032a821b46084303210a3b8b2a6b083a253b3a280328271a821a3b8b2a6a2532153b3a2a8213210a3b8b2a6a2532153b3a2a3b8b2a6a253b3a2a821a940a6403210b2a6a395a095a253215382719541a64095403210a395a09521539143a3514351a0514051a321215095405310)) = box22706_0_gram22_run0 := by decide +kernel

private def box22706_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram22_run0.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821b9a092a086baa3b8b2a6b083a253b043b3a28032a821b46084303210a3b8b2a6b083a253b3a280328271a821a3b8b2a6a2532153b3a2a8213210a3b8b2a6a253))).map Grid.toRows)
private def box22706_0_gram22_run32 : Option (Grid 12) := box22706_0_gram22_run32Rows.map Grid.ofRows
private theorem box22706_0_gram22_run32_eq : (box22706_0_gram22_run0.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821b9a092a086baa3b8b2a6b083a253b043b3a28032a821b46084303210a3b8b2a6b083a253b3a280328271a821a3b8b2a6a2532153b3a2a8213210a3b8b2a6a253)) = box22706_0_gram22_run32 := by decide +kernel

private def box22706_0_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram22_run32.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821))).map Grid.toRows)
private def box22706_0_gram22_run64 : Option (Grid 12) := box22706_0_gram22_run64Rows.map Grid.ofRows
private theorem box22706_0_gram22_run64_eq : (box22706_0_gram22_run32.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821)) = box22706_0_gram22_run64 := by decide +kernel

private def box22706_0_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram22_run64.bind (run row22706Orientation.signs 11 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583))).map Grid.toRows)
private def box22706_0_gram22_run96 : Option (Grid 12) := box22706_0_gram22_run96Rows.map Grid.ofRows
private theorem box22706_0_gram22_run96_eq : (box22706_0_gram22_run64.bind (run row22706Orientation.signs 11 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583)) = box22706_0_gram22_run96 := by decide +kernel

private theorem box22706_0_gram22_run : box22706_0_gram20_right.bind (run row22706Orientation.signs 107 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821b9a092a086baa3b8b2a6b083a253b043b3a28032a821b46084303210a3b8b2a6b083a253b3a280328271a821a3b8b2a6a2532153b3a2a8213210a3b8b2a6a2532153b3a2a3b8b2a6a253b3a2a821a940a6403210b2a6a395a095a253215382719541a64095403210a395a09521539143a3514351a0514051a321215095405310) = box22706_0_gram22_run96 :=
  run_from_eq row22706Orientation.signs 32 75 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821b9a092a086baa3b8b2a6b083a253b043b3a28032a821b46084303210a3b8b2a6b083a253b3a280328271a821a3b8b2a6a2532153b3a2a8213210a3b8b2a6a2532153b3a2a3b8b2a6a253b3a2a821a940a6403210b2a6a395a095a253215382719541a64095403210a395a09521539143a3514351a0514051a321215095405310 box22706_0_gram22_run0_eq (run_from_eq row22706Orientation.signs 32 43 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821b9a092a086baa3b8b2a6b083a253b043b3a28032a821b46084303210a3b8b2a6b083a253b3a280328271a821a3b8b2a6a2532153b3a2a8213210a3b8b2a6a253 box22706_0_gram22_run32_eq (run_from_eq row22706Orientation.signs 32 11 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821 box22706_0_gram22_run64_eq (box22706_0_gram22_run96_eq)))

def box22706_0_gram22 : Tree 12 := .close 107 0x40b6b4a5b583b083b3a285ba80b4b5a4b264b064b583a253b532b4a0b460b4a9b296b083b043b3a2b9a092a0a3b8b2968064b083a2534253b043b3a2a821b9a092a0b460843086baa3b8b2968064b083a253b3a2a821b9a092a086baa3b8b2a6b083a253b043b3a28032a821b46084303210a3b8b2a6b083a253b3a280328271a821a3b8b2a6a2532153b3a2a8213210a3b8b2a6a2532153b3a2a3b8b2a6a253b3a2a821a940a6403210b2a6a395a095a253215382719541a64095403210a395a09521539143a3514351a0514051a321215095405310
private theorem box22706_0_gram22_checked : box22706_0_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box22706_0_gram22_run (by decide +kernel)

def box22706_0_gram20 : Tree 12 := .split 5 0xa25195419140a1544051 0 5 (182539309728336) box22706_0_gram21 box22706_0_gram22
private theorem box22706_0_gram20_checked : box22706_0_gram20.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box22706_0_gram20_run box22706_0_gram20_left_eq box22706_0_gram20_right_eq box22706_0_gram21_checked box22706_0_gram22_checked

private def box22706_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram19_right.bind (run row22706Orientation.signs 5 0x98759754a15440519540))).map Grid.toRows)
private def box22706_0_gram23_run0 : Option (Grid 12) := box22706_0_gram23_run0Rows.map Grid.ofRows
private theorem box22706_0_gram23_run0_eq : (box22706_0_gram19_right.bind (run row22706Orientation.signs 5 0x98759754a15440519540)) = box22706_0_gram23_run0 := by decide +kernel

private theorem box22706_0_gram23_run : box22706_0_gram19_right.bind (run row22706Orientation.signs 5 0x98759754a15440519540) = box22706_0_gram23_run0 :=
  box22706_0_gram23_run0_eq

private def box22706_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram23_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box22706_0_gram23_left : Option (Grid 12) := box22706_0_gram23_leftRows.map Grid.ofRows
private theorem box22706_0_gram23_left_eq : splitChild? row22706Orientation.signs box22706_0_gram23_run0 0 0 0 5 (182539309728336) false = box22706_0_gram23_left := by decide +kernel

private def box22706_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram23_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box22706_0_gram23_right : Option (Grid 12) := box22706_0_gram23_rightRows.map Grid.ofRows
private theorem box22706_0_gram23_right_eq : splitChild? row22706Orientation.signs box22706_0_gram23_run0 0 0 0 5 (182539309728336) true = box22706_0_gram23_right := by decide +kernel

private def box22706_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram23_left.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285a980a9a8b6b5a6b2a69853a253a6406540321086baa395a0959541a89086906490a940a6409540a095a354a0549853914360524351a251a05180514051853143502150954065405310))).map Grid.toRows)
private def box22706_0_gram24_run0 : Option (Grid 12) := box22706_0_gram24_run0Rows.map Grid.ofRows
private theorem box22706_0_gram24_run0_eq : (box22706_0_gram23_left.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285a980a9a8b6b5a6b2a69853a253a6406540321086baa395a0959541a89086906490a940a6409540a095a354a0549853914360524351a251a05180514051853143502150954065405310)) = box22706_0_gram24_run0 := by decide +kernel

private def box22706_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram24_run0.bind (run row22706Orientation.signs 10 0x40b6b4a5b583b083b3a285a980a9a8b6b5a6b2a6))).map Grid.toRows)
private def box22706_0_gram24_run32 : Option (Grid 12) := box22706_0_gram24_run32Rows.map Grid.ofRows
private theorem box22706_0_gram24_run32_eq : (box22706_0_gram24_run0.bind (run row22706Orientation.signs 10 0x40b6b4a5b583b083b3a285a980a9a8b6b5a6b2a6)) = box22706_0_gram24_run32 := by decide +kernel

private theorem box22706_0_gram24_run : box22706_0_gram23_left.bind (run row22706Orientation.signs 42 0x40b6b4a5b583b083b3a285a980a9a8b6b5a6b2a69853a253a6406540321086baa395a0959541a89086906490a940a6409540a095a354a0549853914360524351a251a05180514051853143502150954065405310) = box22706_0_gram24_run32 :=
  run_from_eq row22706Orientation.signs 32 10 0x40b6b4a5b583b083b3a285a980a9a8b6b5a6b2a69853a253a6406540321086baa395a0959541a89086906490a940a6409540a095a354a0549853914360524351a251a05180514051853143502150954065405310 box22706_0_gram24_run0_eq (box22706_0_gram24_run32_eq)

def box22706_0_gram24 : Tree 12 := .close 42 0x40b6b4a5b583b083b3a285a980a9a8b6b5a6b2a69853a253a6406540321086baa395a0959541a89086906490a940a6409540a095a354a0549853914360524351a251a05180514051853143502150954065405310
private theorem box22706_0_gram24_checked : box22706_0_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram24_run (by decide +kernel)

private def box22706_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram23_right.bind (run row22706Orientation.signs 32 0x54bab583b3a2b46085a9b0839853a253b3a2a940324085a980a9b2a6a895a395a095a3549853a25342539043954164904390a940a640a2403240a395a095a35442539543914390434351a0519541915095405310))).map Grid.toRows)
private def box22706_0_gram25_run0 : Option (Grid 12) := box22706_0_gram25_run0Rows.map Grid.ofRows
private theorem box22706_0_gram25_run0_eq : (box22706_0_gram23_right.bind (run row22706Orientation.signs 32 0x54bab583b3a2b46085a9b0839853a253b3a2a940324085a980a9b2a6a895a395a095a3549853a25342539043954164904390a940a640a2403240a395a095a35442539543914390434351a0519541915095405310)) = box22706_0_gram25_run0 := by decide +kernel

private def box22706_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram25_run0.bind (run row22706Orientation.signs 10 0x54bab583b3a2b46085a9b0839853a253b3a2a940))).map Grid.toRows)
private def box22706_0_gram25_run32 : Option (Grid 12) := box22706_0_gram25_run32Rows.map Grid.ofRows
private theorem box22706_0_gram25_run32_eq : (box22706_0_gram25_run0.bind (run row22706Orientation.signs 10 0x54bab583b3a2b46085a9b0839853a253b3a2a940)) = box22706_0_gram25_run32 := by decide +kernel

private theorem box22706_0_gram25_run : box22706_0_gram23_right.bind (run row22706Orientation.signs 42 0x54bab583b3a2b46085a9b0839853a253b3a2a940324085a980a9b2a6a895a395a095a3549853a25342539043954164904390a940a640a2403240a395a095a35442539543914390434351a0519541915095405310) = box22706_0_gram25_run32 :=
  run_from_eq row22706Orientation.signs 32 10 0x54bab583b3a2b46085a9b0839853a253b3a2a940324085a980a9b2a6a895a395a095a3549853a25342539043954164904390a940a640a2403240a395a095a35442539543914390434351a0519541915095405310 box22706_0_gram25_run0_eq (box22706_0_gram25_run32_eq)

def box22706_0_gram25 : Tree 12 := .close 42 0x54bab583b3a2b46085a9b0839853a253b3a2a940324085a980a9b2a6a895a395a095a3549853a25342539043954164904390a940a640a2403240a395a095a35442539543914390434351a0519541915095405310
private theorem box22706_0_gram25_checked : box22706_0_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box22706_0_gram25_run (by decide +kernel)

def box22706_0_gram23 : Tree 12 := .split 5 0x98759754a15440519540 0 5 (182539309728336) box22706_0_gram24 box22706_0_gram25
private theorem box22706_0_gram23_checked : box22706_0_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box22706_0_gram23_run box22706_0_gram23_left_eq box22706_0_gram23_right_eq box22706_0_gram24_checked box22706_0_gram25_checked

def box22706_0_gram19 : Tree 12 := .split 2 0xa3414390 4 5 (134529856135711) box22706_0_gram20 box22706_0_gram23
private theorem box22706_0_gram19_checked : box22706_0_gram19.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box22706_0_gram19_run box22706_0_gram19_left_eq box22706_0_gram19_right_eq box22706_0_gram20_checked box22706_0_gram23_checked

def box22706_0_gram17 : Tree 12 := .split 4 0x6490a15440519541 0 5 (160921300411226) box22706_0_gram18 box22706_0_gram19
private theorem box22706_0_gram17_checked : box22706_0_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box22706_0_gram17_run box22706_0_gram17_left_eq box22706_0_gram17_right_eq box22706_0_gram18_checked box22706_0_gram19_checked

private def box22706_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram16_right.bind (run row22706Orientation.signs 2 0x84754375))).map Grid.toRows)
private def box22706_0_gram26_run0 : Option (Grid 12) := box22706_0_gram26_run0Rows.map Grid.ofRows
private theorem box22706_0_gram26_run0_eq : (box22706_0_gram16_right.bind (run row22706Orientation.signs 2 0x84754375)) = box22706_0_gram26_run0 := by decide +kernel

private theorem box22706_0_gram26_run : box22706_0_gram16_right.bind (run row22706Orientation.signs 2 0x84754375) = box22706_0_gram26_run0 :=
  box22706_0_gram26_run0_eq

private def box22706_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram26_run0 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box22706_0_gram26_left : Option (Grid 12) := box22706_0_gram26_leftRows.map Grid.ofRows
private theorem box22706_0_gram26_left_eq : splitChild? row22706Orientation.signs box22706_0_gram26_run0 0 0 0 5 (160921300411226) false = box22706_0_gram26_left := by decide +kernel

private def box22706_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram26_run0 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box22706_0_gram26_right : Option (Grid 12) := box22706_0_gram26_rightRows.map Grid.ofRows
private theorem box22706_0_gram26_right_eq : splitChild? row22706Orientation.signs box22706_0_gram26_run0 0 0 0 5 (160921300411226) true = box22706_0_gram26_right := by decide +kernel

private def box22706_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram26_left.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a1549853425391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a24084302130532053103210a0958475a0549853425380536052953240518531923143215021649043902150954065402130542053103210a09592534253914360529532405143215021649043902150984095406540213054205320321060424251a0518051405150212150))).map Grid.toRows)
private def box22706_0_gram27_run0 : Option (Grid 12) := box22706_0_gram27_run0Rows.map Grid.ofRows
private theorem box22706_0_gram27_run0_eq : (box22706_0_gram26_left.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a1549853425391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a24084302130532053103210a0958475a0549853425380536052953240518531923143215021649043902150954065402130542053103210a09592534253914360529532405143215021649043902150984095406540213054205320321060424251a0518051405150212150)) = box22706_0_gram27_run0 := by decide +kernel

private def box22706_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram27_run0.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a1549853425391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a24084302130532053103210a0958475a0549853425380536052953240518531923143215021649043902150))).map Grid.toRows)
private def box22706_0_gram27_run32 : Option (Grid 12) := box22706_0_gram27_run32Rows.map Grid.ofRows
private theorem box22706_0_gram27_run32_eq : (box22706_0_gram27_run0.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a1549853425391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a24084302130532053103210a0958475a0549853425380536052953240518531923143215021649043902150)) = box22706_0_gram27_run32 := by decide +kernel

private def box22706_0_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram27_run32.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a154985342539143764295328532543281328271425185319231))).map Grid.toRows)
private def box22706_0_gram27_run64 : Option (Grid 12) := box22706_0_gram27_run64Rows.map Grid.ofRows
private theorem box22706_0_gram27_run64_eq : (box22706_0_gram27_run32.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a154985342539143764295328532543281328271425185319231)) = box22706_0_gram27_run64 := by decide +kernel

private def box22706_0_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram27_run64.bind (run row22706Orientation.signs 8 0x50a4a083a382a352543282a1a281a251))).map Grid.toRows)
private def box22706_0_gram27_run96 : Option (Grid 12) := box22706_0_gram27_run96Rows.map Grid.ofRows
private theorem box22706_0_gram27_run96_eq : (box22706_0_gram27_run64.bind (run row22706Orientation.signs 8 0x50a4a083a382a352543282a1a281a251)) = box22706_0_gram27_run96 := by decide +kernel

private theorem box22706_0_gram27_run : box22706_0_gram26_left.bind (run row22706Orientation.signs 104 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a1549853425391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a24084302130532053103210a0958475a0549853425380536052953240518531923143215021649043902150954065402130542053103210a09592534253914360529532405143215021649043902150984095406540213054205320321060424251a0518051405150212150) = box22706_0_gram27_run96 :=
  run_from_eq row22706Orientation.signs 32 72 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a1549853425391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a24084302130532053103210a0958475a0549853425380536052953240518531923143215021649043902150954065402130542053103210a09592534253914360529532405143215021649043902150984095406540213054205320321060424251a0518051405150212150 box22706_0_gram27_run0_eq (run_from_eq row22706Orientation.signs 32 40 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a1549853425391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a24084302130532053103210a0958475a0549853425380536052953240518531923143215021649043902150 box22706_0_gram27_run32_eq (run_from_eq row22706Orientation.signs 32 8 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a154985342539143764295328532543281328271425185319231 box22706_0_gram27_run64_eq (box22706_0_gram27_run96_eq)))

def box22706_0_gram27 : Tree 12 := .close 104 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a890a3902150a9402130532053103210a198a098a8b6a8958674a1549853425391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a24084302130532053103210a0958475a0549853425380536052953240518531923143215021649043902150954065402130542053103210a09592534253914360529532405143215021649043902150984095406540213054205320321060424251a0518051405150212150
private theorem box22706_0_gram27_checked : box22706_0_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram27_run (by decide +kernel)

private def box22706_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram26_right.bind (run row22706Orientation.signs 4 0xa341425395305310))).map Grid.toRows)
private def box22706_0_gram28_run0 : Option (Grid 12) := box22706_0_gram28_run0Rows.map Grid.ofRows
private theorem box22706_0_gram28_run0_eq : (box22706_0_gram26_right.bind (run row22706Orientation.signs 4 0xa341425395305310)) = box22706_0_gram28_run0 := by decide +kernel

private theorem box22706_0_gram28_run : box22706_0_gram26_right.bind (run row22706Orientation.signs 4 0xa341425395305310) = box22706_0_gram28_run0 :=
  box22706_0_gram28_run0_eq

private def box22706_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram28_run0 0 0 4 5 (180948164742201) false).map Grid.toRows)
private def box22706_0_gram28_left : Option (Grid 12) := box22706_0_gram28_leftRows.map Grid.ofRows
private theorem box22706_0_gram28_left_eq : splitChild? row22706Orientation.signs box22706_0_gram28_run0 0 0 4 5 (180948164742201) false = box22706_0_gram28_left := by decide +kernel

private def box22706_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram28_run0 0 0 4 5 (180948164742201) true).map Grid.toRows)
private def box22706_0_gram28_right : Option (Grid 12) := box22706_0_gram28_rightRows.map Grid.ofRows
private theorem box22706_0_gram28_right_eq : splitChild? row22706Orientation.signs box22706_0_gram28_run0 0 0 4 5 (180948164742201) true = box22706_0_gram28_right := by decide +kernel

private def box22706_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram28_left.bind (run row22706Orientation.signs 15 0x60426490604264904253954132404390a154425391439842435140514321))).map Grid.toRows)
private def box22706_0_gram29_run0 : Option (Grid 12) := box22706_0_gram29_run0Rows.map Grid.ofRows
private theorem box22706_0_gram29_run0_eq : (box22706_0_gram28_left.bind (run row22706Orientation.signs 15 0x60426490604264904253954132404390a154425391439842435140514321)) = box22706_0_gram29_run0 := by decide +kernel

private theorem box22706_0_gram29_run : box22706_0_gram28_left.bind (run row22706Orientation.signs 15 0x60426490604264904253954132404390a154425391439842435140514321) = box22706_0_gram29_run0 :=
  box22706_0_gram29_run0_eq

private def box22706_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram29_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box22706_0_gram29_left : Option (Grid 12) := box22706_0_gram29_leftRows.map Grid.ofRows
private theorem box22706_0_gram29_left_eq : splitChild? row22706Orientation.signs box22706_0_gram29_run0 0 0 0 5 (182539309728336) false = box22706_0_gram29_left := by decide +kernel

private def box22706_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram29_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box22706_0_gram29_right : Option (Grid 12) := box22706_0_gram29_rightRows.map Grid.ofRows
private theorem box22706_0_gram29_right_eq : splitChild? row22706Orientation.signs box22706_0_gram29_run0 0 0 0 5 (182539309728336) true = box22706_0_gram29_right := by decide +kernel

private def box22706_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram29_left.bind (run row22706Orientation.signs 32 0xa640a6b8a098a8b6a895985380536042954186906490a940a64086ba85a980a9a895a0959853425391436042954164904390a940a6403240a095a05442539543914360524351a0514051853165405310))).map Grid.toRows)
private def box22706_0_gram30_run0 : Option (Grid 12) := box22706_0_gram30_run0Rows.map Grid.ofRows
private theorem box22706_0_gram30_run0_eq : (box22706_0_gram29_left.bind (run row22706Orientation.signs 32 0xa640a6b8a098a8b6a895985380536042954186906490a940a64086ba85a980a9a895a0959853425391436042954164904390a940a6403240a095a05442539543914360524351a0514051853165405310)) = box22706_0_gram30_run0 := by decide +kernel

private def box22706_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram30_run0.bind (run row22706Orientation.signs 8 0xa640a6b8a098a8b6a895985380536042))).map Grid.toRows)
private def box22706_0_gram30_run32 : Option (Grid 12) := box22706_0_gram30_run32Rows.map Grid.ofRows
private theorem box22706_0_gram30_run32_eq : (box22706_0_gram30_run0.bind (run row22706Orientation.signs 8 0xa640a6b8a098a8b6a895985380536042)) = box22706_0_gram30_run32 := by decide +kernel

private theorem box22706_0_gram30_run : box22706_0_gram29_left.bind (run row22706Orientation.signs 40 0xa640a6b8a098a8b6a895985380536042954186906490a940a64086ba85a980a9a895a0959853425391436042954164904390a940a6403240a095a05442539543914360524351a0514051853165405310) = box22706_0_gram30_run32 :=
  run_from_eq row22706Orientation.signs 32 8 0xa640a6b8a098a8b6a895985380536042954186906490a940a64086ba85a980a9a895a0959853425391436042954164904390a940a6403240a095a05442539543914360524351a0514051853165405310 box22706_0_gram30_run0_eq (box22706_0_gram30_run32_eq)

def box22706_0_gram30 : Tree 12 := .close 40 0xa640a6b8a098a8b6a895985380536042954186906490a940a64086ba85a980a9a895a0959853425391436042954164904390a940a6403240a095a05442539543914360524351a0514051853165405310
private theorem box22706_0_gram30_checked : box22706_0_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram30_run (by decide +kernel)

private def box22706_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram29_right.bind (run row22706Orientation.signs 32 0xb064b083b4a2b3a2604240316490a24080a9b4a8b2a6a895a39585939853a253425395436042845143519541534154314031a3904390a940a640a2403240843085a980a9a895a095a3544093985342539543914390434351405195305310))).map Grid.toRows)
private def box22706_0_gram31_run0 : Option (Grid 12) := box22706_0_gram31_run0Rows.map Grid.ofRows
private theorem box22706_0_gram31_run0_eq : (box22706_0_gram29_right.bind (run row22706Orientation.signs 32 0xb064b083b4a2b3a2604240316490a24080a9b4a8b2a6a895a39585939853a253425395436042845143519541534154314031a3904390a940a640a2403240843085a980a9a895a095a3544093985342539543914390434351405195305310)) = box22706_0_gram31_run0 := by decide +kernel

private def box22706_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram31_run0.bind (run row22706Orientation.signs 15 0xb064b083b4a2b3a2604240316490a24080a9b4a8b2a6a895a39585939853))).map Grid.toRows)
private def box22706_0_gram31_run32 : Option (Grid 12) := box22706_0_gram31_run32Rows.map Grid.ofRows
private theorem box22706_0_gram31_run32_eq : (box22706_0_gram31_run0.bind (run row22706Orientation.signs 15 0xb064b083b4a2b3a2604240316490a24080a9b4a8b2a6a895a39585939853)) = box22706_0_gram31_run32 := by decide +kernel

private theorem box22706_0_gram31_run : box22706_0_gram29_right.bind (run row22706Orientation.signs 47 0xb064b083b4a2b3a2604240316490a24080a9b4a8b2a6a895a39585939853a253425395436042845143519541534154314031a3904390a940a640a2403240843085a980a9a895a095a3544093985342539543914390434351405195305310) = box22706_0_gram31_run32 :=
  run_from_eq row22706Orientation.signs 32 15 0xb064b083b4a2b3a2604240316490a24080a9b4a8b2a6a895a39585939853a253425395436042845143519541534154314031a3904390a940a640a2403240843085a980a9a895a095a3544093985342539543914390434351405195305310 box22706_0_gram31_run0_eq (box22706_0_gram31_run32_eq)

def box22706_0_gram31 : Tree 12 := .close 47 0xb064b083b4a2b3a2604240316490a24080a9b4a8b2a6a895a39585939853a253425395436042845143519541534154314031a3904390a940a640a2403240843085a980a9a895a095a3544093985342539543914390434351405195305310
private theorem box22706_0_gram31_checked : box22706_0_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box22706_0_gram31_run (by decide +kernel)

def box22706_0_gram29 : Tree 12 := .split 15 0x60426490604264904253954132404390a154425391439842435140514321 0 5 (182539309728336) box22706_0_gram30 box22706_0_gram31
private theorem box22706_0_gram29_checked : box22706_0_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box22706_0_gram29_run box22706_0_gram29_left_eq box22706_0_gram29_right_eq box22706_0_gram30_checked box22706_0_gram31_checked

private def box22706_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram28_right.bind (run row22706Orientation.signs 20 0x94879785987584759574975495818571754185a981a991a7a895987571a49574a7549754a1547541))).map Grid.toRows)
private def box22706_0_gram32_run0 : Option (Grid 12) := box22706_0_gram32_run0Rows.map Grid.ofRows
private theorem box22706_0_gram32_run0_eq : (box22706_0_gram28_right.bind (run row22706Orientation.signs 20 0x94879785987584759574975495818571754185a981a991a7a895987571a49574a7549754a1547541)) = box22706_0_gram32_run0 := by decide +kernel

private theorem box22706_0_gram32_run : box22706_0_gram28_right.bind (run row22706Orientation.signs 20 0x94879785987584759574975495818571754185a981a991a7a895987571a49574a7549754a1547541) = box22706_0_gram32_run0 :=
  box22706_0_gram32_run0_eq

def box22706_0_gram32 : Tree 12 := .close 20 0x94879785987584759574975495818571754185a981a991a7a895987571a49574a7549754a1547541
private theorem box22706_0_gram32_checked : box22706_0_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box22706_0_gram32_run (by decide +kernel)

def box22706_0_gram28 : Tree 12 := .split 4 0xa341425395305310 4 5 (180948164742201) box22706_0_gram29 box22706_0_gram32
private theorem box22706_0_gram28_checked : box22706_0_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box22706_0_gram28_run box22706_0_gram28_left_eq box22706_0_gram28_right_eq box22706_0_gram29_checked box22706_0_gram32_checked

def box22706_0_gram26 : Tree 12 := .split 2 0x84754375 0 5 (160921300411226) box22706_0_gram27 box22706_0_gram28
private theorem box22706_0_gram26_checked : box22706_0_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box22706_0_gram26_run box22706_0_gram26_left_eq box22706_0_gram26_right_eq box22706_0_gram27_checked box22706_0_gram28_checked

def box22706_0_gram16 : Tree 12 := .split 12 0x502121303210215321303210215321303210215321303210 4 5 (157739010438956) box22706_0_gram17 box22706_0_gram26
theorem box22706_0_gram16_checked : box22706_0_gram16.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_0_gram16_run box22706_0_gram16_left_eq box22706_0_gram16_right_eq box22706_0_gram17_checked box22706_0_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
