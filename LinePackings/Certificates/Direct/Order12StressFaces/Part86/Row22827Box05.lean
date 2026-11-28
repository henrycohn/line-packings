module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box22827_5_start : Option (Grid 12) := box22827_5_startRows.map Grid.ofRows
private theorem box22827_5_start_eq : (some (angleStart row22827Pattern row22827Cuts (206373934487043, 206743370393976))) = box22827_5_start := by decide +kernel

private def box22827_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_5_start.bind (run row22827Orientation.signs 17 0x215321303210b375215321303210b3a9b175a6742153a38273827351853164903280))).map Grid.toRows)
private def box22827_5_gram0_run0 : Option (Grid 12) := box22827_5_gram0_run0Rows.map Grid.ofRows
private theorem box22827_5_gram0_run0_eq : (box22827_5_start.bind (run row22827Orientation.signs 17 0x215321303210b375215321303210b3a9b175a6742153a38273827351853164903280)) = box22827_5_gram0_run0 := by decide +kernel

private theorem box22827_5_gram0_run : box22827_5_start.bind (run row22827Orientation.signs 17 0x215321303210b375215321303210b3a9b175a6742153a38273827351853164903280) = box22827_5_gram0_run0 :=
  box22827_5_gram0_run0_eq

private def box22827_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_5_gram0_run0 0 0 6 10 (96302070443953) false).map Grid.toRows)
private def box22827_5_gram0_left : Option (Grid 12) := box22827_5_gram0_leftRows.map Grid.ofRows
private theorem box22827_5_gram0_left_eq : splitChild? row22827Orientation.signs box22827_5_gram0_run0 0 0 6 10 (96302070443953) false = box22827_5_gram0_left := by decide +kernel

private def box22827_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_5_gram0_run0 0 0 6 10 (96302070443953) true).map Grid.toRows)
private def box22827_5_gram0_right : Option (Grid 12) := box22827_5_gram0_rightRows.map Grid.ofRows
private theorem box22827_5_gram0_right_eq : splitChild? row22827Orientation.signs box22827_5_gram0_run0 0 0 6 10 (96302070443953) true = box22827_5_gram0_right := by decide +kernel

private def box22827_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_5_gram0_left.bind (run row22827Orientation.signs 15 0x502132102153803221303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22827_5_gram1_run0 : Option (Grid 12) := box22827_5_gram1_run0Rows.map Grid.ofRows
private theorem box22827_5_gram1_run0_eq : (box22827_5_gram0_left.bind (run row22827Orientation.signs 15 0x502132102153803221303210215321303210215321303210215321303210)) = box22827_5_gram1_run0 := by decide +kernel

private theorem box22827_5_gram1_run : box22827_5_gram0_left.bind (run row22827Orientation.signs 15 0x502132102153803221303210215321303210215321303210215321303210) = box22827_5_gram1_run0 :=
  box22827_5_gram1_run0_eq

private def box22827_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_5_gram1_run0 0 0 6 10 (58724335958366) false).map Grid.toRows)
private def box22827_5_gram1_left : Option (Grid 12) := box22827_5_gram1_leftRows.map Grid.ofRows
private theorem box22827_5_gram1_left_eq : splitChild? row22827Orientation.signs box22827_5_gram1_run0 0 0 6 10 (58724335958366) false = box22827_5_gram1_left := by decide +kernel

private def box22827_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_5_gram1_run0 0 0 6 10 (58724335958366) true).map Grid.toRows)
private def box22827_5_gram1_right : Option (Grid 12) := box22827_5_gram1_rightRows.map Grid.ofRows
private theorem box22827_5_gram1_right_eq : splitChild? row22827Orientation.signs box22827_5_gram1_run0 0 0 6 10 (58724335958366) true = box22827_5_gram1_right := by decide +kernel

private def box22827_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_5_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_5_gram2_run0 : Option (Grid 12) := box22827_5_gram2_run0Rows.map Grid.ofRows
private theorem box22827_5_gram2_run0_eq : (box22827_5_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_5_gram2_run0 := by decide +kernel

private theorem box22827_5_gram2_run : box22827_5_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_5_gram2_run0 :=
  box22827_5_gram2_run0_eq

def box22827_5_gram2 : Tree 12 := .close 1 0xb8a6
private theorem box22827_5_gram2_checked : box22827_5_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box22827_5_gram2_run (by decide +kernel)

private def box22827_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_5_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6))).map Grid.toRows)
private def box22827_5_gram3_run0 : Option (Grid 12) := box22827_5_gram3_run0Rows.map Grid.ofRows
private theorem box22827_5_gram3_run0_eq : (box22827_5_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6)) = box22827_5_gram3_run0 := by decide +kernel

private theorem box22827_5_gram3_run : box22827_5_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6) = box22827_5_gram3_run0 :=
  box22827_5_gram3_run0_eq

private def box22827_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_5_gram3_run0 0 0 4 6 (-48880251922435) false).map Grid.toRows)
private def box22827_5_gram3_left : Option (Grid 12) := box22827_5_gram3_leftRows.map Grid.ofRows
private theorem box22827_5_gram3_left_eq : splitChild? row22827Orientation.signs box22827_5_gram3_run0 0 0 4 6 (-48880251922435) false = box22827_5_gram3_left := by decide +kernel

private def box22827_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_5_gram3_run0 0 0 4 6 (-48880251922435) true).map Grid.toRows)
private def box22827_5_gram3_right : Option (Grid 12) := box22827_5_gram3_rightRows.map Grid.ofRows
private theorem box22827_5_gram3_right_eq : splitChild? row22827Orientation.signs box22827_5_gram3_run0 0 0 4 6 (-48880251922435) true = box22827_5_gram3_right := by decide +kernel

private def box22827_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_5_gram3_left.bind (run row22827Orientation.signs 17 0x85b663109764657176a46194649091b797649064649076a490646490409661849064))).map Grid.toRows)
private def box22827_5_gram4_run0 : Option (Grid 12) := box22827_5_gram4_run0Rows.map Grid.ofRows
private theorem box22827_5_gram4_run0_eq : (box22827_5_gram3_left.bind (run row22827Orientation.signs 17 0x85b663109764657176a46194649091b797649064649076a490646490409661849064)) = box22827_5_gram4_run0 := by decide +kernel

private theorem box22827_5_gram4_run : box22827_5_gram3_left.bind (run row22827Orientation.signs 17 0x85b663109764657176a46194649091b797649064649076a490646490409661849064) = box22827_5_gram4_run0 :=
  box22827_5_gram4_run0_eq

private def box22827_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_5_gram4_run0 0 0 6 10 (77513203201159) false).map Grid.toRows)
private def box22827_5_gram4_left : Option (Grid 12) := box22827_5_gram4_leftRows.map Grid.ofRows
private theorem box22827_5_gram4_left_eq : splitChild? row22827Orientation.signs box22827_5_gram4_run0 0 0 6 10 (77513203201159) false = box22827_5_gram4_left := by decide +kernel

private def box22827_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_5_gram4_run0 0 0 6 10 (77513203201159) true).map Grid.toRows)
private def box22827_5_gram4_right : Option (Grid 12) := box22827_5_gram4_rightRows.map Grid.ofRows
private theorem box22827_5_gram4_right_eq : splitChild? row22827Orientation.signs box22827_5_gram4_run0 0 0 6 10 (77513203201159) true = box22827_5_gram4_right := by decide +kernel

private def box22827_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_5_gram4_left.bind (run row22827Orientation.signs 12 0x835285b732858253538285328571876185b7b8a687a676a4))).map Grid.toRows)
private def box22827_5_gram5_run0 : Option (Grid 12) := box22827_5_gram5_run0Rows.map Grid.ofRows
private theorem box22827_5_gram5_run0_eq : (box22827_5_gram4_left.bind (run row22827Orientation.signs 12 0x835285b732858253538285328571876185b7b8a687a676a4)) = box22827_5_gram5_run0 := by decide +kernel

private theorem box22827_5_gram5_run : box22827_5_gram4_left.bind (run row22827Orientation.signs 12 0x835285b732858253538285328571876185b7b8a687a676a4) = box22827_5_gram5_run0 :=
  box22827_5_gram5_run0_eq

def box22827_5_gram5 : Tree 12 := .close 12 0x835285b732858253538285328571876185b7b8a687a676a4
private theorem box22827_5_gram5_checked : box22827_5_gram5.checkToFrom row22827Orientation.signs (fun _ => false) box22827_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box22827_5_gram5_run (by decide +kernel)

private def box22827_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_5_gram4_right.bind (run row22827Orientation.signs 29 0xb283b273b25373b9b3a9a3b853b7b386a38673b5b375753273b963b9b986b386b375976473b963b9b3a863a8b9a6b8a698a6b2a6a38676a4a964))).map Grid.toRows)
private def box22827_5_gram6_run0 : Option (Grid 12) := box22827_5_gram6_run0Rows.map Grid.ofRows
private theorem box22827_5_gram6_run0_eq : (box22827_5_gram4_right.bind (run row22827Orientation.signs 29 0xb283b273b25373b9b3a9a3b853b7b386a38673b5b375753273b963b9b986b386b375976473b963b9b3a863a8b9a6b8a698a6b2a6a38676a4a964)) = box22827_5_gram6_run0 := by decide +kernel

private theorem box22827_5_gram6_run : box22827_5_gram4_right.bind (run row22827Orientation.signs 29 0xb283b273b25373b9b3a9a3b853b7b386a38673b5b375753273b963b9b986b386b375976473b963b9b3a863a8b9a6b8a698a6b2a6a38676a4a964) = box22827_5_gram6_run0 :=
  box22827_5_gram6_run0_eq

def box22827_5_gram6 : Tree 12 := .close 29 0xb283b273b25373b9b3a9a3b853b7b386a38673b5b375753273b963b9b986b386b375976473b963b9b3a863a8b9a6b8a698a6b2a6a38676a4a964
private theorem box22827_5_gram6_checked : box22827_5_gram6.checkToFrom row22827Orientation.signs (fun _ => false) box22827_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box22827_5_gram6_run (by decide +kernel)

def box22827_5_gram4 : Tree 12 := .split 17 0x85b663109764657176a46194649091b797649064649076a490646490409661849064 6 10 (77513203201159) box22827_5_gram5 box22827_5_gram6
private theorem box22827_5_gram4_checked : box22827_5_gram4.checkToFrom row22827Orientation.signs (fun _ => false) box22827_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box22827_5_gram4_run box22827_5_gram4_left_eq box22827_5_gram4_right_eq box22827_5_gram5_checked box22827_5_gram6_checked

private def box22827_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_5_gram3_right.bind (run row22827Orientation.signs 21 0xb285b875b2838532753273212130b2a8b38632858253538263b985b785b6876465828532851076a48064))).map Grid.toRows)
private def box22827_5_gram7_run0 : Option (Grid 12) := box22827_5_gram7_run0Rows.map Grid.ofRows
private theorem box22827_5_gram7_run0_eq : (box22827_5_gram3_right.bind (run row22827Orientation.signs 21 0xb285b875b2838532753273212130b2a8b38632858253538263b985b785b6876465828532851076a48064)) = box22827_5_gram7_run0 := by decide +kernel

private theorem box22827_5_gram7_run : box22827_5_gram3_right.bind (run row22827Orientation.signs 21 0xb285b875b2838532753273212130b2a8b38632858253538263b985b785b6876465828532851076a48064) = box22827_5_gram7_run0 :=
  box22827_5_gram7_run0_eq

def box22827_5_gram7 : Tree 12 := .close 21 0xb285b875b2838532753273212130b2a8b38632858253538263b985b785b6876465828532851076a48064
private theorem box22827_5_gram7_checked : box22827_5_gram7.checkToFrom row22827Orientation.signs (fun _ => false) box22827_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box22827_5_gram7_run (by decide +kernel)

def box22827_5_gram3 : Tree 12 := .split 2 0x98bab8a6 4 6 (-48880251922435) box22827_5_gram4 box22827_5_gram7
private theorem box22827_5_gram3_checked : box22827_5_gram3.checkToFrom row22827Orientation.signs (fun _ => false) box22827_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box22827_5_gram3_run box22827_5_gram3_left_eq box22827_5_gram3_right_eq box22827_5_gram4_checked box22827_5_gram7_checked

def box22827_5_gram1 : Tree 12 := .split 15 0x502132102153803221303210215321303210215321303210215321303210 6 10 (58724335958366) box22827_5_gram2 box22827_5_gram3
private theorem box22827_5_gram1_checked : box22827_5_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box22827_5_gram1_run box22827_5_gram1_left_eq box22827_5_gram1_right_eq box22827_5_gram2_checked box22827_5_gram3_checked

private def box22827_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_5_gram0_right.bind (run row22827Orientation.signs 32 0x53b6b38663b56573b3a863a8a3b6b386a386b3756352b87173b9b37565828532857173b997b38732321073b5215321303210b386b8932153984021303210b38621538032b8712130321063a963a876a4215321303210))).map Grid.toRows)
private def box22827_5_gram8_run0 : Option (Grid 12) := box22827_5_gram8_run0Rows.map Grid.ofRows
private theorem box22827_5_gram8_run0_eq : (box22827_5_gram0_right.bind (run row22827Orientation.signs 32 0x53b6b38663b56573b3a863a8a3b6b386a386b3756352b87173b9b37565828532857173b997b38732321073b5215321303210b386b8932153984021303210b38621538032b8712130321063a963a876a4215321303210)) = box22827_5_gram8_run0 := by decide +kernel

private def box22827_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_5_gram8_run0.bind (run row22827Orientation.signs 11 0x53b6b38663b56573b3a863a8a3b6b386a386b3756352))).map Grid.toRows)
private def box22827_5_gram8_run32 : Option (Grid 12) := box22827_5_gram8_run32Rows.map Grid.ofRows
private theorem box22827_5_gram8_run32_eq : (box22827_5_gram8_run0.bind (run row22827Orientation.signs 11 0x53b6b38663b56573b3a863a8a3b6b386a386b3756352)) = box22827_5_gram8_run32 := by decide +kernel

private theorem box22827_5_gram8_run : box22827_5_gram0_right.bind (run row22827Orientation.signs 43 0x53b6b38663b56573b3a863a8a3b6b386a386b3756352b87173b9b37565828532857173b997b38732321073b5215321303210b386b8932153984021303210b38621538032b8712130321063a963a876a4215321303210) = box22827_5_gram8_run32 :=
  run_from_eq row22827Orientation.signs 32 11 0x53b6b38663b56573b3a863a8a3b6b386a386b3756352b87173b9b37565828532857173b997b38732321073b5215321303210b386b8932153984021303210b38621538032b8712130321063a963a876a4215321303210 box22827_5_gram8_run0_eq (box22827_5_gram8_run32_eq)

def box22827_5_gram8 : Tree 12 := .close 43 0x53b6b38663b56573b3a863a8a3b6b386a386b3756352b87173b9b37565828532857173b997b38732321073b5215321303210b386b8932153984021303210b38621538032b8712130321063a963a876a4215321303210
private theorem box22827_5_gram8_checked : box22827_5_gram8.checkToFrom row22827Orientation.signs (fun _ => false) box22827_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box22827_5_gram8_run (by decide +kernel)

def box22827_5_gram0 : Tree 12 := .split 17 0x215321303210b375215321303210b3a9b175a6742153a38273827351853164903280 6 10 (96302070443953) box22827_5_gram1 box22827_5_gram8
private theorem box22827_5_gram0_checked : box22827_5_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_5_start = true :=
  Tree.checkToFrom_split_eq box22827_5_gram0_run box22827_5_gram0_left_eq box22827_5_gram0_right_eq box22827_5_gram1_checked box22827_5_gram8_checked

def box22827_5 : CoherenceTree 12 := .box box22827_5_gram0

theorem box22827_5_checked : box22827_5.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22827_5_gram0)
    box22827_5_start_eq box22827_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
