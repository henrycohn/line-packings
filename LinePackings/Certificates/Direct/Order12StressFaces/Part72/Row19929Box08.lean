module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19929_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box19929_8_start : Option (Grid 12) := box19929_8_startRows.map Grid.ofRows
private theorem box19929_8_start_eq : (some (angleStart row19929Pattern row19929Cuts (207112806300908, 207482242207841))) = box19929_8_start := by decide +kernel

private def box19929_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_start.bind (run row19929Orientation.signs 26 0xa5326032321086b9a387a2b3a873b253215363b221303210a387b253215390412130321063b8b2659174a8b3b083215321303210))).map Grid.toRows)
private def box19929_8_gram0_run0 : Option (Grid 12) := box19929_8_gram0_run0Rows.map Grid.ofRows
private theorem box19929_8_gram0_run0_eq : (box19929_8_start.bind (run row19929Orientation.signs 26 0xa5326032321086b9a387a2b3a873b253215363b221303210a387b253215390412130321063b8b2659174a8b3b083215321303210)) = box19929_8_gram0_run0 := by decide +kernel

private theorem box19929_8_gram0_run : box19929_8_start.bind (run row19929Orientation.signs 26 0xa5326032321086b9a387a2b3a873b253215363b221303210a387b253215390412130321063b8b2659174a8b3b083215321303210) = box19929_8_gram0_run0 :=
  box19929_8_gram0_run0_eq

private def box19929_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram0_run0 0 0 0 10 (-71009644746374) false).map Grid.toRows)
private def box19929_8_gram0_left : Option (Grid 12) := box19929_8_gram0_leftRows.map Grid.ofRows
private theorem box19929_8_gram0_left_eq : splitChild? row19929Orientation.signs box19929_8_gram0_run0 0 0 0 10 (-71009644746374) false = box19929_8_gram0_left := by decide +kernel

private def box19929_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram0_run0 0 0 0 10 (-71009644746374) true).map Grid.toRows)
private def box19929_8_gram0_right : Option (Grid 12) := box19929_8_gram0_rightRows.map Grid.ofRows
private theorem box19929_8_gram0_right_eq : splitChild? row19929Orientation.signs box19929_8_gram0_run0 0 0 0 10 (-71009644746374) true = box19929_8_gram0_right := by decide +kernel

private def box19929_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram0_left.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a873213042103210a387a8b3a873b2532153502121303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a87321532130))).map Grid.toRows)
private def box19929_8_gram1_run0 : Option (Grid 12) := box19929_8_gram1_run0Rows.map Grid.ofRows
private theorem box19929_8_gram1_run0_eq : (box19929_8_gram0_left.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a873213042103210a387a8b3a873b2532153502121303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a87321532130)) = box19929_8_gram1_run0 := by decide +kernel

private def box19929_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram1_run0.bind (run row19929Orientation.signs 11 0xa387a8b3a873a387a8b3a873a387a8b3a87321304210))).map Grid.toRows)
private def box19929_8_gram1_run32 : Option (Grid 12) := box19929_8_gram1_run32Rows.map Grid.ofRows
private theorem box19929_8_gram1_run32_eq : (box19929_8_gram1_run0.bind (run row19929Orientation.signs 11 0xa387a8b3a873a387a8b3a873a387a8b3a87321304210)) = box19929_8_gram1_run32 := by decide +kernel

private theorem box19929_8_gram1_run : box19929_8_gram0_left.bind (run row19929Orientation.signs 43 0xa387a8b3a873a387a8b3a873a387a8b3a873213042103210a387a8b3a873b2532153502121303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a87321532130) = box19929_8_gram1_run32 :=
  run_from_eq row19929Orientation.signs 32 11 0xa387a8b3a873a387a8b3a873a387a8b3a873213042103210a387a8b3a873b2532153502121303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a87321532130 box19929_8_gram1_run0_eq (box19929_8_gram1_run32_eq)

private def box19929_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram1_run32 0 0 0 7 (135282341347783) false).map Grid.toRows)
private def box19929_8_gram1_left : Option (Grid 12) := box19929_8_gram1_leftRows.map Grid.ofRows
private theorem box19929_8_gram1_left_eq : splitChild? row19929Orientation.signs box19929_8_gram1_run32 0 0 0 7 (135282341347783) false = box19929_8_gram1_left := by decide +kernel

private def box19929_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram1_run32 0 0 0 7 (135282341347783) true).map Grid.toRows)
private def box19929_8_gram1_right : Option (Grid 12) := box19929_8_gram1_rightRows.map Grid.ofRows
private theorem box19929_8_gram1_right_eq : splitChild? row19929Orientation.signs box19929_8_gram1_run32 0 0 0 7 (135282341347783) true = box19929_8_gram1_right := by decide +kernel

private def box19929_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram1_left.bind (run row19929Orientation.signs 14 0xa08770a3a073a8b0a387b087b732a87080a772a6a2b370a3a0737230))).map Grid.toRows)
private def box19929_8_gram2_run0 : Option (Grid 12) := box19929_8_gram2_run0Rows.map Grid.ofRows
private theorem box19929_8_gram2_run0_eq : (box19929_8_gram1_left.bind (run row19929Orientation.signs 14 0xa08770a3a073a8b0a387b087b732a87080a772a6a2b370a3a0737230)) = box19929_8_gram2_run0 := by decide +kernel

private theorem box19929_8_gram2_run : box19929_8_gram1_left.bind (run row19929Orientation.signs 14 0xa08770a3a073a8b0a387b087b732a87080a772a6a2b370a3a0737230) = box19929_8_gram2_run0 :=
  box19929_8_gram2_run0_eq

def box19929_8_gram2 : Tree 12 := .close 14 0xa08770a3a073a8b0a387b087b732a87080a772a6a2b370a3a0737230
private theorem box19929_8_gram2_checked : box19929_8_gram2.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box19929_8_gram2_run (by decide +kernel)

private def box19929_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram1_right.bind (run row19929Orientation.signs 10 0xa5b3a87360b2a387b0a3a8738073a25372306120))).map Grid.toRows)
private def box19929_8_gram3_run0 : Option (Grid 12) := box19929_8_gram3_run0Rows.map Grid.ofRows
private theorem box19929_8_gram3_run0_eq : (box19929_8_gram1_right.bind (run row19929Orientation.signs 10 0xa5b3a87360b2a387b0a3a8738073a25372306120)) = box19929_8_gram3_run0 := by decide +kernel

private theorem box19929_8_gram3_run : box19929_8_gram1_right.bind (run row19929Orientation.signs 10 0xa5b3a87360b2a387b0a3a8738073a25372306120) = box19929_8_gram3_run0 :=
  box19929_8_gram3_run0_eq

private def box19929_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram3_run0 0 0 0 10 (-139245943477108) false).map Grid.toRows)
private def box19929_8_gram3_left : Option (Grid 12) := box19929_8_gram3_leftRows.map Grid.ofRows
private theorem box19929_8_gram3_left_eq : splitChild? row19929Orientation.signs box19929_8_gram3_run0 0 0 0 10 (-139245943477108) false = box19929_8_gram3_left := by decide +kernel

private def box19929_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram3_run0 0 0 0 10 (-139245943477108) true).map Grid.toRows)
private def box19929_8_gram3_right : Option (Grid 12) := box19929_8_gram3_rightRows.map Grid.ofRows
private theorem box19929_8_gram3_right_eq : splitChild? row19929Orientation.signs box19929_8_gram3_run0 0 0 0 10 (-139245943477108) true = box19929_8_gram3_right := by decide +kernel

private def box19929_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram3_left.bind (run row19929Orientation.signs 32 0x742172a02130321032b992a621a6a2964296619492b3918393b2b9806480612092b393b290b260b290627291423184b0b94043ba60ba92a690a6b0a3a971a051b4a0a180a230))).map Grid.toRows)
private def box19929_8_gram4_run0 : Option (Grid 12) := box19929_8_gram4_run0Rows.map Grid.ofRows
private theorem box19929_8_gram4_run0_eq : (box19929_8_gram3_left.bind (run row19929Orientation.signs 32 0x742172a02130321032b992a621a6a2964296619492b3918393b2b9806480612092b393b290b260b290627291423184b0b94043ba60ba92a690a6b0a3a971a051b4a0a180a230)) = box19929_8_gram4_run0 := by decide +kernel

private def box19929_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram4_run0.bind (run row19929Orientation.signs 3 0x742172a02130))).map Grid.toRows)
private def box19929_8_gram4_run32 : Option (Grid 12) := box19929_8_gram4_run32Rows.map Grid.ofRows
private theorem box19929_8_gram4_run32_eq : (box19929_8_gram4_run0.bind (run row19929Orientation.signs 3 0x742172a02130)) = box19929_8_gram4_run32 := by decide +kernel

private theorem box19929_8_gram4_run : box19929_8_gram3_left.bind (run row19929Orientation.signs 35 0x742172a02130321032b992a621a6a2964296619492b3918393b2b9806480612092b393b290b260b290627291423184b0b94043ba60ba92a690a6b0a3a971a051b4a0a180a230) = box19929_8_gram4_run32 :=
  run_from_eq row19929Orientation.signs 32 3 0x742172a02130321032b992a621a6a2964296619492b3918393b2b9806480612092b393b290b260b290627291423184b0b94043ba60ba92a690a6b0a3a971a051b4a0a180a230 box19929_8_gram4_run0_eq (box19929_8_gram4_run32_eq)

def box19929_8_gram4 : Tree 12 := .close 35 0x742172a02130321032b992a621a6a2964296619492b3918393b2b9806480612092b393b290b260b290627291423184b0b94043ba60ba92a690a6b0a3a971a051b4a0a180a230
private theorem box19929_8_gram4_checked : box19929_8_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box19929_8_gram4_run (by decide +kernel)

private theorem box19929_8_gram5_run : box19929_8_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_8_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_8_gram3_right

private def box19929_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram3_right 0 0 0 7 (171382291777812) false).map Grid.toRows)
private def box19929_8_gram5_left : Option (Grid 12) := box19929_8_gram5_leftRows.map Grid.ofRows
private theorem box19929_8_gram5_left_eq : splitChild? row19929Orientation.signs box19929_8_gram3_right 0 0 0 7 (171382291777812) false = box19929_8_gram5_left := by decide +kernel

private def box19929_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram3_right 0 0 0 7 (171382291777812) true).map Grid.toRows)
private def box19929_8_gram5_right : Option (Grid 12) := box19929_8_gram5_rightRows.map Grid.ofRows
private theorem box19929_8_gram5_right_eq : splitChild? row19929Orientation.signs box19929_8_gram3_right 0 0 0 7 (171382291777812) true = box19929_8_gram5_right := by decide +kernel

private def box19929_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram5_left.bind (run row19929Orientation.signs 32 0x8196617481637691647176a08690618074608610631086b960a76174816360b2906276916471637186a076a0b9806180b940631086b960a790a66174b0a360b27691647176a06180b460b940a38790a661a4b0a3a98360b26480a180a870b4606120a387a187a087b0a360b292719071a8b0b4a0a8708170a38790879174b0838073a87072307130))).map Grid.toRows)
private def box19929_8_gram6_run0 : Option (Grid 12) := box19929_8_gram6_run0Rows.map Grid.ofRows
private theorem box19929_8_gram6_run0_eq : (box19929_8_gram5_left.bind (run row19929Orientation.signs 32 0x8196617481637691647176a08690618074608610631086b960a76174816360b2906276916471637186a076a0b9806180b940631086b960a790a66174b0a360b27691647176a06180b460b940a38790a661a4b0a3a98360b26480a180a870b4606120a387a187a087b0a360b292719071a8b0b4a0a8708170a38790879174b0838073a87072307130)) = box19929_8_gram6_run0 := by decide +kernel

private def box19929_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram6_run0.bind (run row19929Orientation.signs 32 0x8196617481637691647176a08690618074608610631086b960a76174816360b2906276916471637186a076a0b9806180b940631086b960a790a66174b0a360b27691647176a06180))).map Grid.toRows)
private def box19929_8_gram6_run32 : Option (Grid 12) := box19929_8_gram6_run32Rows.map Grid.ofRows
private theorem box19929_8_gram6_run32_eq : (box19929_8_gram6_run0.bind (run row19929Orientation.signs 32 0x8196617481637691647176a08690618074608610631086b960a76174816360b2906276916471637186a076a0b9806180b940631086b960a790a66174b0a360b27691647176a06180)) = box19929_8_gram6_run32 := by decide +kernel

private def box19929_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram6_run32.bind (run row19929Orientation.signs 4 0x8196617481637691))).map Grid.toRows)
private def box19929_8_gram6_run64 : Option (Grid 12) := box19929_8_gram6_run64Rows.map Grid.ofRows
private theorem box19929_8_gram6_run64_eq : (box19929_8_gram6_run32.bind (run row19929Orientation.signs 4 0x8196617481637691)) = box19929_8_gram6_run64 := by decide +kernel

private theorem box19929_8_gram6_run : box19929_8_gram5_left.bind (run row19929Orientation.signs 68 0x8196617481637691647176a08690618074608610631086b960a76174816360b2906276916471637186a076a0b9806180b940631086b960a790a66174b0a360b27691647176a06180b460b940a38790a661a4b0a3a98360b26480a180a870b4606120a387a187a087b0a360b292719071a8b0b4a0a8708170a38790879174b0838073a87072307130) = box19929_8_gram6_run64 :=
  run_from_eq row19929Orientation.signs 32 36 0x8196617481637691647176a08690618074608610631086b960a76174816360b2906276916471637186a076a0b9806180b940631086b960a790a66174b0a360b27691647176a06180b460b940a38790a661a4b0a3a98360b26480a180a870b4606120a387a187a087b0a360b292719071a8b0b4a0a8708170a38790879174b0838073a87072307130 box19929_8_gram6_run0_eq (run_from_eq row19929Orientation.signs 32 4 0x8196617481637691647176a08690618074608610631086b960a76174816360b2906276916471637186a076a0b9806180b940631086b960a790a66174b0a360b27691647176a06180 box19929_8_gram6_run32_eq (box19929_8_gram6_run64_eq))

def box19929_8_gram6 : Tree 12 := .close 68 0x8196617481637691647176a08690618074608610631086b960a76174816360b2906276916471637186a076a0b9806180b940631086b960a790a66174b0a360b27691647176a06180b460b940a38790a661a4b0a3a98360b26480a180a870b4606120a387a187a087b0a360b292719071a8b0b4a0a8708170a38790879174b0838073a87072307130
private theorem box19929_8_gram6_checked : box19929_8_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box19929_8_gram6_run (by decide +kernel)

private def box19929_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram5_right.bind (run row19929Orientation.signs 10 0x6194847164808130908791748073847181707130))).map Grid.toRows)
private def box19929_8_gram7_run0 : Option (Grid 12) := box19929_8_gram7_run0Rows.map Grid.ofRows
private theorem box19929_8_gram7_run0_eq : (box19929_8_gram5_right.bind (run row19929Orientation.signs 10 0x6194847164808130908791748073847181707130)) = box19929_8_gram7_run0 := by decide +kernel

private theorem box19929_8_gram7_run : box19929_8_gram5_right.bind (run row19929Orientation.signs 10 0x6194847164808130908791748073847181707130) = box19929_8_gram7_run0 :=
  box19929_8_gram7_run0_eq

private def box19929_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram7_run0 0 0 0 10 (-105127794111741) false).map Grid.toRows)
private def box19929_8_gram7_left : Option (Grid 12) := box19929_8_gram7_leftRows.map Grid.ofRows
private theorem box19929_8_gram7_left_eq : splitChild? row19929Orientation.signs box19929_8_gram7_run0 0 0 0 10 (-105127794111741) false = box19929_8_gram7_left := by decide +kernel

private def box19929_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram7_run0 0 0 0 10 (-105127794111741) true).map Grid.toRows)
private def box19929_8_gram7_right : Option (Grid 12) := box19929_8_gram7_rightRows.map Grid.ofRows
private theorem box19929_8_gram7_right_eq : splitChild? row19929Orientation.signs box19929_8_gram7_run0 0 0 0 10 (-105127794111741) true = box19929_8_gram7_right := by decide +kernel

private def box19929_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram7_left.bind (run row19929Orientation.signs 9 0x8691618060b286916180a130b0a386916180))).map Grid.toRows)
private def box19929_8_gram8_run0 : Option (Grid 12) := box19929_8_gram8_run0Rows.map Grid.ofRows
private theorem box19929_8_gram8_run0_eq : (box19929_8_gram7_left.bind (run row19929Orientation.signs 9 0x8691618060b286916180a130b0a386916180)) = box19929_8_gram8_run0 := by decide +kernel

private theorem box19929_8_gram8_run : box19929_8_gram7_left.bind (run row19929Orientation.signs 9 0x8691618060b286916180a130b0a386916180) = box19929_8_gram8_run0 :=
  box19929_8_gram8_run0_eq

private def box19929_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram8_run0 0 0 0 7 (189432266992826) false).map Grid.toRows)
private def box19929_8_gram8_left : Option (Grid 12) := box19929_8_gram8_leftRows.map Grid.ofRows
private theorem box19929_8_gram8_left_eq : splitChild? row19929Orientation.signs box19929_8_gram8_run0 0 0 0 7 (189432266992826) false = box19929_8_gram8_left := by decide +kernel

private def box19929_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram8_run0 0 0 0 7 (189432266992826) true).map Grid.toRows)
private def box19929_8_gram8_right : Option (Grid 12) := box19929_8_gram8_rightRows.map Grid.ofRows
private theorem box19929_8_gram8_right_eq : splitChild? row19929Orientation.signs box19929_8_gram8_run0 0 0 0 7 (189432266992826) true = box19929_8_gram8_right := by decide +kernel

private def box19929_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram8_left.bind (run row19929Orientation.signs 19 0x764176a06480618060a7617460b28691769176a064806180813061949174b083807364807130))).map Grid.toRows)
private def box19929_8_gram9_run0 : Option (Grid 12) := box19929_8_gram9_run0Rows.map Grid.ofRows
private theorem box19929_8_gram9_run0_eq : (box19929_8_gram8_left.bind (run row19929Orientation.signs 19 0x764176a06480618060a7617460b28691769176a064806180813061949174b083807364807130)) = box19929_8_gram9_run0 := by decide +kernel

private theorem box19929_8_gram9_run : box19929_8_gram8_left.bind (run row19929Orientation.signs 19 0x764176a06480618060a7617460b28691769176a064806180813061949174b083807364807130) = box19929_8_gram9_run0 :=
  box19929_8_gram9_run0_eq

def box19929_8_gram9 : Tree 12 := .close 19 0x764176a06480618060a7617460b28691769176a064806180813061949174b083807364807130
private theorem box19929_8_gram9_checked : box19929_8_gram9.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box19929_8_gram9_run (by decide +kernel)

private def box19929_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram8_right.bind (run row19929Orientation.signs 32 0x432121602130321042a621a6609461849064a2b39083b253906286916481408193b086908490a18091806180a26021303210a38721a6a29660946184a8b39062869164816081a871403192b086a0b980a1806180a38792a690a66184a964a8b3b062869164816081a871437186a0a1806180a940a3876184869164814381908160814081a8718471a1806180813061949174a8b380738691a87164806180a370a27072307130))).map Grid.toRows)
private def box19929_8_gram10_run0 : Option (Grid 12) := box19929_8_gram10_run0Rows.map Grid.ofRows
private theorem box19929_8_gram10_run0_eq : (box19929_8_gram8_right.bind (run row19929Orientation.signs 32 0x432121602130321042a621a6609461849064a2b39083b253906286916481408193b086908490a18091806180a26021303210a38721a6a29660946184a8b39062869164816081a871403192b086a0b980a1806180a38792a690a66184a964a8b3b062869164816081a871437186a0a1806180a940a3876184869164814381908160814081a8718471a1806180813061949174a8b380738691a87164806180a370a27072307130)) = box19929_8_gram10_run0 := by decide +kernel

private def box19929_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram10_run0.bind (run row19929Orientation.signs 32 0x432121602130321042a621a6609461849064a2b39083b253906286916481408193b086908490a18091806180a26021303210a38721a6a29660946184a8b39062869164816081a871403192b086a0b980a1806180a38792a690a66184a964a8b3b06286916481))).map Grid.toRows)
private def box19929_8_gram10_run32 : Option (Grid 12) := box19929_8_gram10_run32Rows.map Grid.ofRows
private theorem box19929_8_gram10_run32_eq : (box19929_8_gram10_run0.bind (run row19929Orientation.signs 32 0x432121602130321042a621a6609461849064a2b39083b253906286916481408193b086908490a18091806180a26021303210a38721a6a29660946184a8b39062869164816081a871403192b086a0b980a1806180a38792a690a66184a964a8b3b06286916481)) = box19929_8_gram10_run32 := by decide +kernel

private def box19929_8_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram10_run32.bind (run row19929Orientation.signs 19 0x432121602130321042a621a6609461849064a2b39083b253906286916481408193b086908490))).map Grid.toRows)
private def box19929_8_gram10_run64 : Option (Grid 12) := box19929_8_gram10_run64Rows.map Grid.ofRows
private theorem box19929_8_gram10_run64_eq : (box19929_8_gram10_run32.bind (run row19929Orientation.signs 19 0x432121602130321042a621a6609461849064a2b39083b253906286916481408193b086908490)) = box19929_8_gram10_run64 := by decide +kernel

private theorem box19929_8_gram10_run : box19929_8_gram8_right.bind (run row19929Orientation.signs 83 0x432121602130321042a621a6609461849064a2b39083b253906286916481408193b086908490a18091806180a26021303210a38721a6a29660946184a8b39062869164816081a871403192b086a0b980a1806180a38792a690a66184a964a8b3b062869164816081a871437186a0a1806180a940a3876184869164814381908160814081a8718471a1806180813061949174a8b380738691a87164806180a370a27072307130) = box19929_8_gram10_run64 :=
  run_from_eq row19929Orientation.signs 32 51 0x432121602130321042a621a6609461849064a2b39083b253906286916481408193b086908490a18091806180a26021303210a38721a6a29660946184a8b39062869164816081a871403192b086a0b980a1806180a38792a690a66184a964a8b3b062869164816081a871437186a0a1806180a940a3876184869164814381908160814081a8718471a1806180813061949174a8b380738691a87164806180a370a27072307130 box19929_8_gram10_run0_eq (run_from_eq row19929Orientation.signs 32 19 0x432121602130321042a621a6609461849064a2b39083b253906286916481408193b086908490a18091806180a26021303210a38721a6a29660946184a8b39062869164816081a871403192b086a0b980a1806180a38792a690a66184a964a8b3b06286916481 box19929_8_gram10_run32_eq (box19929_8_gram10_run64_eq))

def box19929_8_gram10 : Tree 12 := .close 83 0x432121602130321042a621a6609461849064a2b39083b253906286916481408193b086908490a18091806180a26021303210a38721a6a29660946184a8b39062869164816081a871403192b086a0b980a1806180a38792a690a66184a964a8b3b062869164816081a871437186a0a1806180a940a3876184869164814381908160814081a8718471a1806180813061949174a8b380738691a87164806180a370a27072307130
private theorem box19929_8_gram10_checked : box19929_8_gram10.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box19929_8_gram10_run (by decide +kernel)

def box19929_8_gram8 : Tree 12 := .split 9 0x8691618060b286916180a130b0a386916180 0 7 (189432266992826) box19929_8_gram9 box19929_8_gram10
private theorem box19929_8_gram8_checked : box19929_8_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box19929_8_gram8_run box19929_8_gram8_left_eq box19929_8_gram8_right_eq box19929_8_gram9_checked box19929_8_gram10_checked

private def box19929_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram7_right.bind (run row19929Orientation.signs 30 0x30414031432143b0b4a02130321042a621a640a6a2b3b062608132b064a0b48064806180a260861060b2b0628691608161a4b0a3869164806180a130))).map Grid.toRows)
private def box19929_8_gram11_run0 : Option (Grid 12) := box19929_8_gram11_run0Rows.map Grid.ofRows
private theorem box19929_8_gram11_run0_eq : (box19929_8_gram7_right.bind (run row19929Orientation.signs 30 0x30414031432143b0b4a02130321042a621a640a6a2b3b062608132b064a0b48064806180a260861060b2b0628691608161a4b0a3869164806180a130)) = box19929_8_gram11_run0 := by decide +kernel

private theorem box19929_8_gram11_run : box19929_8_gram7_right.bind (run row19929Orientation.signs 30 0x30414031432143b0b4a02130321042a621a640a6a2b3b062608132b064a0b48064806180a260861060b2b0628691608161a4b0a3869164806180a130) = box19929_8_gram11_run0 :=
  box19929_8_gram11_run0_eq

def box19929_8_gram11 : Tree 12 := .close 30 0x30414031432143b0b4a02130321042a621a640a6a2b3b062608132b064a0b48064806180a260861060b2b0628691608161a4b0a3869164806180a130
private theorem box19929_8_gram11_checked : box19929_8_gram11.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box19929_8_gram11_run (by decide +kernel)

def box19929_8_gram7 : Tree 12 := .split 10 0x6194847164808130908791748073847181707130 0 10 (-105127794111741) box19929_8_gram8 box19929_8_gram11
private theorem box19929_8_gram7_checked : box19929_8_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box19929_8_gram7_run box19929_8_gram7_left_eq box19929_8_gram7_right_eq box19929_8_gram8_checked box19929_8_gram11_checked

def box19929_8_gram5 : Tree 12 := .split 0 0x0 0 7 (171382291777812) box19929_8_gram6 box19929_8_gram7
private theorem box19929_8_gram5_checked : box19929_8_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_8_gram5_run box19929_8_gram5_left_eq box19929_8_gram5_right_eq box19929_8_gram6_checked box19929_8_gram7_checked

def box19929_8_gram3 : Tree 12 := .split 10 0xa5b3a87360b2a387b0a3a8738073a25372306120 0 10 (-139245943477108) box19929_8_gram4 box19929_8_gram5
private theorem box19929_8_gram3_checked : box19929_8_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_8_gram3_run box19929_8_gram3_left_eq box19929_8_gram3_right_eq box19929_8_gram4_checked box19929_8_gram5_checked

def box19929_8_gram1 : Tree 12 := .split 43 0xa387a8b3a873a387a8b3a873a387a8b3a873213042103210a387a8b3a873b2532153502121303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a87321532130 0 7 (135282341347783) box19929_8_gram2 box19929_8_gram3
private theorem box19929_8_gram1_checked : box19929_8_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_8_gram1_run box19929_8_gram1_left_eq box19929_8_gram1_right_eq box19929_8_gram2_checked box19929_8_gram3_checked

private def box19929_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram0_right.bind (run row19929Orientation.signs 32 0xa38772a6a8b3a5b3a2b3a873a387a8b370a3a873a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b13250213210a387a8b3a873b25321303210a387a8b3a873215321303210a387a8b321532130))).map Grid.toRows)
private def box19929_8_gram12_run0 : Option (Grid 12) := box19929_8_gram12_run0Rows.map Grid.ofRows
private theorem box19929_8_gram12_run0_eq : (box19929_8_gram0_right.bind (run row19929Orientation.signs 32 0xa38772a6a8b3a5b3a2b3a873a387a8b370a3a873a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b13250213210a387a8b3a873b25321303210a387a8b3a873215321303210a387a8b321532130)) = box19929_8_gram12_run0 := by decide +kernel

private def box19929_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram12_run0.bind (run row19929Orientation.signs 10 0xa38772a6a8b3a5b3a2b3a873a387a8b370a3a873))).map Grid.toRows)
private def box19929_8_gram12_run32 : Option (Grid 12) := box19929_8_gram12_run32Rows.map Grid.ofRows
private theorem box19929_8_gram12_run32_eq : (box19929_8_gram12_run0.bind (run row19929Orientation.signs 10 0xa38772a6a8b3a5b3a2b3a873a387a8b370a3a873)) = box19929_8_gram12_run32 := by decide +kernel

private theorem box19929_8_gram12_run : box19929_8_gram0_right.bind (run row19929Orientation.signs 42 0xa38772a6a8b3a5b3a2b3a873a387a8b370a3a873a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b13250213210a387a8b3a873b25321303210a387a8b3a873215321303210a387a8b321532130) = box19929_8_gram12_run32 :=
  run_from_eq row19929Orientation.signs 32 10 0xa38772a6a8b3a5b3a2b3a873a387a8b370a3a873a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b13250213210a387a8b3a873b25321303210a387a8b3a873215321303210a387a8b321532130 box19929_8_gram12_run0_eq (box19929_8_gram12_run32_eq)

private def box19929_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram12_run32 0 0 0 7 (110384743335396) false).map Grid.toRows)
private def box19929_8_gram12_left : Option (Grid 12) := box19929_8_gram12_leftRows.map Grid.ofRows
private theorem box19929_8_gram12_left_eq : splitChild? row19929Orientation.signs box19929_8_gram12_run32 0 0 0 7 (110384743335396) false = box19929_8_gram12_left := by decide +kernel

private def box19929_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_8_gram12_run32 0 0 0 7 (110384743335396) true).map Grid.toRows)
private def box19929_8_gram12_right : Option (Grid 12) := box19929_8_gram12_rightRows.map Grid.ofRows
private theorem box19929_8_gram12_right_eq : splitChild? row19929Orientation.signs box19929_8_gram12_run32 0 0 0 7 (110384743335396) true = box19929_8_gram12_right := by decide +kernel

private def box19929_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram12_left.bind (run row19929Orientation.signs 25 0xb06460b2b04264b042b0b4a0b460b420b087a0874296a05164b0b480847070b860b29271b051b187b087a153b73281707230))).map Grid.toRows)
private def box19929_8_gram13_run0 : Option (Grid 12) := box19929_8_gram13_run0Rows.map Grid.ofRows
private theorem box19929_8_gram13_run0_eq : (box19929_8_gram12_left.bind (run row19929Orientation.signs 25 0xb06460b2b04264b042b0b4a0b460b420b087a0874296a05164b0b480847070b860b29271b051b187b087a153b73281707230)) = box19929_8_gram13_run0 := by decide +kernel

private theorem box19929_8_gram13_run : box19929_8_gram12_left.bind (run row19929Orientation.signs 25 0xb06460b2b04264b042b0b4a0b460b420b087a0874296a05164b0b480847070b860b29271b051b187b087a153b73281707230) = box19929_8_gram13_run0 :=
  box19929_8_gram13_run0_eq

def box19929_8_gram13 : Tree 12 := .close 25 0xb06460b2b04264b042b0b4a0b460b420b087a0874296a05164b0b480847070b860b29271b051b187b087a153b73281707230
private theorem box19929_8_gram13_checked : box19929_8_gram13.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box19929_8_gram13_run (by decide +kernel)

private def box19929_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_8_gram12_right.bind (run row19929Orientation.signs 26 0x40a660a460b2b062a062648060a4b0a360b2b062a062648060a4b0a360b2b062a06260a4648060b284a0a2b3b0a3b083a0738073))).map Grid.toRows)
private def box19929_8_gram14_run0 : Option (Grid 12) := box19929_8_gram14_run0Rows.map Grid.ofRows
private theorem box19929_8_gram14_run0_eq : (box19929_8_gram12_right.bind (run row19929Orientation.signs 26 0x40a660a460b2b062a062648060a4b0a360b2b062a062648060a4b0a360b2b062a06260a4648060b284a0a2b3b0a3b083a0738073)) = box19929_8_gram14_run0 := by decide +kernel

private theorem box19929_8_gram14_run : box19929_8_gram12_right.bind (run row19929Orientation.signs 26 0x40a660a460b2b062a062648060a4b0a360b2b062a062648060a4b0a360b2b062a06260a4648060b284a0a2b3b0a3b083a0738073) = box19929_8_gram14_run0 :=
  box19929_8_gram14_run0_eq

def box19929_8_gram14 : Tree 12 := .close 26 0x40a660a460b2b062a062648060a4b0a360b2b062a062648060a4b0a360b2b062a06260a4648060b284a0a2b3b0a3b083a0738073
private theorem box19929_8_gram14_checked : box19929_8_gram14.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box19929_8_gram14_run (by decide +kernel)

def box19929_8_gram12 : Tree 12 := .split 42 0xa38772a6a8b3a5b3a2b3a873a387a8b370a3a873a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b13250213210a387a8b3a873b25321303210a387a8b3a873215321303210a387a8b321532130 0 7 (110384743335396) box19929_8_gram13 box19929_8_gram14
private theorem box19929_8_gram12_checked : box19929_8_gram12.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box19929_8_gram12_run box19929_8_gram12_left_eq box19929_8_gram12_right_eq box19929_8_gram13_checked box19929_8_gram14_checked

def box19929_8_gram0 : Tree 12 := .split 26 0xa5326032321086b9a387a2b3a873b253215363b221303210a387b253215390412130321063b8b2659174a8b3b083215321303210 0 10 (-71009644746374) box19929_8_gram1 box19929_8_gram12
private theorem box19929_8_gram0_checked : box19929_8_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_8_start = true :=
  Tree.checkToFrom_split_eq box19929_8_gram0_run box19929_8_gram0_left_eq box19929_8_gram0_right_eq box19929_8_gram1_checked box19929_8_gram12_checked

def box19929_8 : CoherenceTree 12 := .box box19929_8_gram0

theorem box19929_8_checked : box19929_8.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box19929_8_gram0)
    box19929_8_start_eq box19929_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
