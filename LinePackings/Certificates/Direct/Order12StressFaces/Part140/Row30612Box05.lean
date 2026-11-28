module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30612 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30612_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30612Pattern row30612Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30612_5_start : Option (Grid 12) := box30612_5_startRows.map Grid.ofRows
private theorem box30612_5_start_eq : (some (angleStart row30612Pattern row30612Cuts (208221114021707, 208590549928640))) = box30612_5_start := by decide +kernel

private def box30612_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_start.bind (run row30612Orientation.signs 8 0x76a2a2b7a29774a3914395b240613160))).map Grid.toRows)
private def box30612_5_gram0_run0 : Option (Grid 12) := box30612_5_gram0_run0Rows.map Grid.ofRows
private theorem box30612_5_gram0_run0_eq : (box30612_5_start.bind (run row30612Orientation.signs 8 0x76a2a2b7a29774a3914395b240613160)) = box30612_5_gram0_run0 := by decide +kernel

private theorem box30612_5_gram0_run : box30612_5_start.bind (run row30612Orientation.signs 8 0x76a2a2b7a29774a3914395b240613160) = box30612_5_gram0_run0 :=
  box30612_5_gram0_run0_eq

private def box30612_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram0_run0 0 0 8 10 (-115134239152676) false).map Grid.toRows)
private def box30612_5_gram0_left : Option (Grid 12) := box30612_5_gram0_leftRows.map Grid.ofRows
private theorem box30612_5_gram0_left_eq : splitChild? row30612Orientation.signs box30612_5_gram0_run0 0 0 8 10 (-115134239152676) false = box30612_5_gram0_left := by decide +kernel

private def box30612_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram0_run0 0 0 8 10 (-115134239152676) true).map Grid.toRows)
private def box30612_5_gram0_right : Option (Grid 12) := box30612_5_gram0_rightRows.map Grid.ofRows
private theorem box30612_5_gram0_right_eq : splitChild? row30612Orientation.signs box30612_5_gram0_run0 0 0 8 10 (-115134239152676) true = box30612_5_gram0_right := by decide +kernel

private def box30612_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram0_left.bind (run row30612Orientation.signs 6 0x42a7423032b9b3a898a782a7))).map Grid.toRows)
private def box30612_5_gram1_run0 : Option (Grid 12) := box30612_5_gram1_run0Rows.map Grid.ofRows
private theorem box30612_5_gram1_run0_eq : (box30612_5_gram0_left.bind (run row30612Orientation.signs 6 0x42a7423032b9b3a898a782a7)) = box30612_5_gram1_run0 := by decide +kernel

private theorem box30612_5_gram1_run : box30612_5_gram0_left.bind (run row30612Orientation.signs 6 0x42a7423032b9b3a898a782a7) = box30612_5_gram1_run0 :=
  box30612_5_gram1_run0_eq

private def box30612_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram1_run0 0 0 8 9 (81668126819949) false).map Grid.toRows)
private def box30612_5_gram1_left : Option (Grid 12) := box30612_5_gram1_leftRows.map Grid.ofRows
private theorem box30612_5_gram1_left_eq : splitChild? row30612Orientation.signs box30612_5_gram1_run0 0 0 8 9 (81668126819949) false = box30612_5_gram1_left := by decide +kernel

private def box30612_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram1_run0 0 0 8 9 (81668126819949) true).map Grid.toRows)
private def box30612_5_gram1_right : Option (Grid 12) := box30612_5_gram1_rightRows.map Grid.ofRows
private theorem box30612_5_gram1_right_eq : splitChild? row30612Orientation.signs box30612_5_gram1_run0 0 0 8 9 (81668126819949) true = box30612_5_gram1_right := by decide +kernel

private def box30612_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram1_left.bind (run row30612Orientation.signs 2 0x82978693))).map Grid.toRows)
private def box30612_5_gram2_run0 : Option (Grid 12) := box30612_5_gram2_run0Rows.map Grid.ofRows
private theorem box30612_5_gram2_run0_eq : (box30612_5_gram1_left.bind (run row30612Orientation.signs 2 0x82978693)) = box30612_5_gram2_run0 := by decide +kernel

private theorem box30612_5_gram2_run : box30612_5_gram1_left.bind (run row30612Orientation.signs 2 0x82978693) = box30612_5_gram2_run0 :=
  box30612_5_gram2_run0_eq

private def box30612_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram2_run0 0 0 8 10 (-155329228571746) false).map Grid.toRows)
private def box30612_5_gram2_left : Option (Grid 12) := box30612_5_gram2_leftRows.map Grid.ofRows
private theorem box30612_5_gram2_left_eq : splitChild? row30612Orientation.signs box30612_5_gram2_run0 0 0 8 10 (-155329228571746) false = box30612_5_gram2_left := by decide +kernel

private def box30612_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram2_run0 0 0 8 10 (-155329228571746) true).map Grid.toRows)
private def box30612_5_gram2_right : Option (Grid 12) := box30612_5_gram2_rightRows.map Grid.ofRows
private theorem box30612_5_gram2_right_eq : splitChild? row30612Orientation.signs box30612_5_gram2_run0 0 0 8 10 (-155329228571746) true = box30612_5_gram2_right := by decide +kernel

private def box30612_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8))).map Grid.toRows)
private def box30612_5_gram3_run0 : Option (Grid 12) := box30612_5_gram3_run0Rows.map Grid.ofRows
private theorem box30612_5_gram3_run0_eq : (box30612_5_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8)) = box30612_5_gram3_run0 := by decide +kernel

private theorem box30612_5_gram3_run : box30612_5_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8) = box30612_5_gram3_run0 :=
  box30612_5_gram3_run0_eq

def box30612_5_gram3 : Tree 12 := .close 1 0xb3a8
private theorem box30612_5_gram3_checked : box30612_5_gram3.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram3_run (by decide +kernel)

private def box30612_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram2_right.bind (run row30612Orientation.signs 1 0x86a7))).map Grid.toRows)
private def box30612_5_gram4_run0 : Option (Grid 12) := box30612_5_gram4_run0Rows.map Grid.ofRows
private theorem box30612_5_gram4_run0_eq : (box30612_5_gram2_right.bind (run row30612Orientation.signs 1 0x86a7)) = box30612_5_gram4_run0 := by decide +kernel

private theorem box30612_5_gram4_run : box30612_5_gram2_right.bind (run row30612Orientation.signs 1 0x86a7) = box30612_5_gram4_run0 :=
  box30612_5_gram4_run0_eq

private def box30612_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram4_run0 0 0 8 9 (59906772265690) false).map Grid.toRows)
private def box30612_5_gram4_left : Option (Grid 12) := box30612_5_gram4_leftRows.map Grid.ofRows
private theorem box30612_5_gram4_left_eq : splitChild? row30612Orientation.signs box30612_5_gram4_run0 0 0 8 9 (59906772265690) false = box30612_5_gram4_left := by decide +kernel

private def box30612_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram4_run0 0 0 8 9 (59906772265690) true).map Grid.toRows)
private def box30612_5_gram4_right : Option (Grid 12) := box30612_5_gram4_rightRows.map Grid.ofRows
private theorem box30612_5_gram4_right_eq : splitChild? row30612Orientation.signs box30612_5_gram4_run0 0 0 8 9 (59906772265690) true = box30612_5_gram4_right := by decide +kernel

private def box30612_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram4_left.bind (run row30612Orientation.signs 1 0xb983))).map Grid.toRows)
private def box30612_5_gram5_run0 : Option (Grid 12) := box30612_5_gram5_run0Rows.map Grid.ofRows
private theorem box30612_5_gram5_run0_eq : (box30612_5_gram4_left.bind (run row30612Orientation.signs 1 0xb983)) = box30612_5_gram5_run0 := by decide +kernel

private theorem box30612_5_gram5_run : box30612_5_gram4_left.bind (run row30612Orientation.signs 1 0xb983) = box30612_5_gram5_run0 :=
  box30612_5_gram5_run0_eq

def box30612_5_gram5 : Tree 12 := .close 1 0xb983
private theorem box30612_5_gram5_checked : box30612_5_gram5.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram5_run (by decide +kernel)

private def box30612_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram4_right.bind (run row30612Orientation.signs 2 0xb398a398))).map Grid.toRows)
private def box30612_5_gram6_run0 : Option (Grid 12) := box30612_5_gram6_run0Rows.map Grid.ofRows
private theorem box30612_5_gram6_run0_eq : (box30612_5_gram4_right.bind (run row30612Orientation.signs 2 0xb398a398)) = box30612_5_gram6_run0 := by decide +kernel

private theorem box30612_5_gram6_run : box30612_5_gram4_right.bind (run row30612Orientation.signs 2 0xb398a398) = box30612_5_gram6_run0 :=
  box30612_5_gram6_run0_eq

private def box30612_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram6_run0 0 0 8 10 (-135231733862211) false).map Grid.toRows)
private def box30612_5_gram6_left : Option (Grid 12) := box30612_5_gram6_leftRows.map Grid.ofRows
private theorem box30612_5_gram6_left_eq : splitChild? row30612Orientation.signs box30612_5_gram6_run0 0 0 8 10 (-135231733862211) false = box30612_5_gram6_left := by decide +kernel

private def box30612_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram6_run0 0 0 8 10 (-135231733862211) true).map Grid.toRows)
private def box30612_5_gram6_right : Option (Grid 12) := box30612_5_gram6_rightRows.map Grid.ofRows
private theorem box30612_5_gram6_right_eq : splitChild? row30612Orientation.signs box30612_5_gram6_run0 0 0 8 10 (-135231733862211) true = box30612_5_gram6_right := by decide +kernel

private def box30612_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram6_left.bind (run row30612Orientation.signs 20 0x31b881b5b18581a485a3b183a163312053ba32b9a398b29885a782a792a6218681a4a28486a3a163))).map Grid.toRows)
private def box30612_5_gram7_run0 : Option (Grid 12) := box30612_5_gram7_run0Rows.map Grid.ofRows
private theorem box30612_5_gram7_run0_eq : (box30612_5_gram6_left.bind (run row30612Orientation.signs 20 0x31b881b5b18581a485a3b183a163312053ba32b9a398b29885a782a792a6218681a4a28486a3a163)) = box30612_5_gram7_run0 := by decide +kernel

private theorem box30612_5_gram7_run : box30612_5_gram6_left.bind (run row30612Orientation.signs 20 0x31b881b5b18581a485a3b183a163312053ba32b9a398b29885a782a792a6218681a4a28486a3a163) = box30612_5_gram7_run0 :=
  box30612_5_gram7_run0_eq

def box30612_5_gram7 : Tree 12 := .close 20 0x31b881b5b18581a485a3b183a163312053ba32b9a398b29885a782a792a6218681a4a28486a3a163
private theorem box30612_5_gram7_checked : box30612_5_gram7.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram7_run (by decide +kernel)

private def box30612_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram6_right.bind (run row30612Orientation.signs 30 0x823032b982a792a6a284806142b086a7a28781a4a163b48242b0823076983186b08380638061863186a781a4a1637643b482b4a874a873a842a8a398))).map Grid.toRows)
private def box30612_5_gram8_run0 : Option (Grid 12) := box30612_5_gram8_run0Rows.map Grid.ofRows
private theorem box30612_5_gram8_run0_eq : (box30612_5_gram6_right.bind (run row30612Orientation.signs 30 0x823032b982a792a6a284806142b086a7a28781a4a163b48242b0823076983186b08380638061863186a781a4a1637643b482b4a874a873a842a8a398)) = box30612_5_gram8_run0 := by decide +kernel

private theorem box30612_5_gram8_run : box30612_5_gram6_right.bind (run row30612Orientation.signs 30 0x823032b982a792a6a284806142b086a7a28781a4a163b48242b0823076983186b08380638061863186a781a4a1637643b482b4a874a873a842a8a398) = box30612_5_gram8_run0 :=
  box30612_5_gram8_run0_eq

def box30612_5_gram8 : Tree 12 := .close 30 0x823032b982a792a6a284806142b086a7a28781a4a163b48242b0823076983186b08380638061863186a781a4a1637643b482b4a874a873a842a8a398
private theorem box30612_5_gram8_checked : box30612_5_gram8.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box30612_5_gram8_run (by decide +kernel)

def box30612_5_gram6 : Tree 12 := .split 2 0xb398a398 8 10 (-135231733862211) box30612_5_gram7 box30612_5_gram8
private theorem box30612_5_gram6_checked : box30612_5_gram6.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box30612_5_gram6_run box30612_5_gram6_left_eq box30612_5_gram6_right_eq box30612_5_gram7_checked box30612_5_gram8_checked

def box30612_5_gram4 : Tree 12 := .split 1 0x86a7 8 9 (59906772265690) box30612_5_gram5 box30612_5_gram6
private theorem box30612_5_gram4_checked : box30612_5_gram4.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30612_5_gram4_run box30612_5_gram4_left_eq box30612_5_gram4_right_eq box30612_5_gram5_checked box30612_5_gram6_checked

def box30612_5_gram2 : Tree 12 := .split 2 0x82978693 8 10 (-155329228571746) box30612_5_gram3 box30612_5_gram4
private theorem box30612_5_gram2_checked : box30612_5_gram2.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30612_5_gram2_run box30612_5_gram2_left_eq box30612_5_gram2_right_eq box30612_5_gram3_checked box30612_5_gram4_checked

private def box30612_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram1_right.bind (run row30612Orientation.signs 23 0x82b9a28798b282b992a698b2a28792a682b9a28792a682b9a28792a682b9a28798b282b998b282b985a782a7a897))).map Grid.toRows)
private def box30612_5_gram9_run0 : Option (Grid 12) := box30612_5_gram9_run0Rows.map Grid.ofRows
private theorem box30612_5_gram9_run0_eq : (box30612_5_gram1_right.bind (run row30612Orientation.signs 23 0x82b9a28798b282b992a698b2a28792a682b9a28792a682b9a28792a682b9a28798b282b998b282b985a782a7a897)) = box30612_5_gram9_run0 := by decide +kernel

private theorem box30612_5_gram9_run : box30612_5_gram1_right.bind (run row30612Orientation.signs 23 0x82b9a28798b282b992a698b2a28792a682b9a28792a682b9a28792a682b9a28798b282b998b282b985a782a7a897) = box30612_5_gram9_run0 :=
  box30612_5_gram9_run0_eq

private def box30612_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram9_run0 0 0 8 9 (106168117527562) false).map Grid.toRows)
private def box30612_5_gram9_left : Option (Grid 12) := box30612_5_gram9_leftRows.map Grid.ofRows
private theorem box30612_5_gram9_left_eq : splitChild? row30612Orientation.signs box30612_5_gram9_run0 0 0 8 9 (106168117527562) false = box30612_5_gram9_left := by decide +kernel

private def box30612_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram9_run0 0 0 8 9 (106168117527562) true).map Grid.toRows)
private def box30612_5_gram9_right : Option (Grid 12) := box30612_5_gram9_rightRows.map Grid.ofRows
private theorem box30612_5_gram9_right_eq : splitChild? row30612Orientation.signs box30612_5_gram9_run0 0 0 8 9 (106168117527562) true = box30612_5_gram9_right := by decide +kernel

private def box30612_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram9_left.bind (run row30612Orientation.signs 32 0x80929082806186a782a792a6a29581a49083a163806376a295a28061863195b885a7a287a596318681a4a16395a285b982b986a995b8a39886a7a28792a676a295a2))).map Grid.toRows)
private def box30612_5_gram10_run0 : Option (Grid 12) := box30612_5_gram10_run0Rows.map Grid.ofRows
private theorem box30612_5_gram10_run0_eq : (box30612_5_gram9_left.bind (run row30612Orientation.signs 32 0x80929082806186a782a792a6a29581a49083a163806376a295a28061863195b885a7a287a596318681a4a16395a285b982b986a995b8a39886a7a28792a676a295a2)) = box30612_5_gram10_run0 := by decide +kernel

private def box30612_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram10_run0.bind (run row30612Orientation.signs 1 0x8092))).map Grid.toRows)
private def box30612_5_gram10_run32 : Option (Grid 12) := box30612_5_gram10_run32Rows.map Grid.ofRows
private theorem box30612_5_gram10_run32_eq : (box30612_5_gram10_run0.bind (run row30612Orientation.signs 1 0x8092)) = box30612_5_gram10_run32 := by decide +kernel

private theorem box30612_5_gram10_run : box30612_5_gram9_left.bind (run row30612Orientation.signs 33 0x80929082806186a782a792a6a29581a49083a163806376a295a28061863195b885a7a287a596318681a4a16395a285b982b986a995b8a39886a7a28792a676a295a2) = box30612_5_gram10_run32 :=
  run_from_eq row30612Orientation.signs 32 1 0x80929082806186a782a792a6a29581a49083a163806376a295a28061863195b885a7a287a596318681a4a16395a285b982b986a995b8a39886a7a28792a676a295a2 box30612_5_gram10_run0_eq (box30612_5_gram10_run32_eq)

def box30612_5_gram10 : Tree 12 := .close 33 0x80929082806186a782a792a6a29581a49083a163806376a295a28061863195b885a7a287a596318681a4a16395a285b982b986a995b8a39886a7a28792a676a295a2
private theorem box30612_5_gram10_checked : box30612_5_gram10.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram10_run (by decide +kernel)

private def box30612_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram9_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_5_gram11_run0 : Option (Grid 12) := box30612_5_gram11_run0Rows.map Grid.ofRows
private theorem box30612_5_gram11_run0_eq : (box30612_5_gram9_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_5_gram11_run0 := by decide +kernel

private theorem box30612_5_gram11_run : box30612_5_gram9_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_5_gram11_run0 :=
  box30612_5_gram11_run0_eq

def box30612_5_gram11 : Tree 12 := .close 1 0xa098
private theorem box30612_5_gram11_checked : box30612_5_gram11.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box30612_5_gram11_run (by decide +kernel)

def box30612_5_gram9 : Tree 12 := .split 23 0x82b9a28798b282b992a698b2a28792a682b9a28792a682b9a28792a682b9a28798b282b998b282b985a782a7a897 8 9 (106168117527562) box30612_5_gram10 box30612_5_gram11
private theorem box30612_5_gram9_checked : box30612_5_gram9.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30612_5_gram9_run box30612_5_gram9_left_eq box30612_5_gram9_right_eq box30612_5_gram10_checked box30612_5_gram11_checked

def box30612_5_gram1 : Tree 12 := .split 6 0x42a7423032b9b3a898a782a7 8 9 (81668126819949) box30612_5_gram2 box30612_5_gram9
private theorem box30612_5_gram1_checked : box30612_5_gram1.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30612_5_gram1_run box30612_5_gram1_left_eq box30612_5_gram1_right_eq box30612_5_gram2_checked box30612_5_gram9_checked

private theorem box30612_5_gram12_run : box30612_5_gram0_right.bind (run row30612Orientation.signs 0 0x0) = box30612_5_gram0_right :=
  run_from_zero row30612Orientation.signs 0 box30612_5_gram0_right

private def box30612_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram0_right 0 0 8 9 (113718984572452) false).map Grid.toRows)
private def box30612_5_gram12_left : Option (Grid 12) := box30612_5_gram12_leftRows.map Grid.ofRows
private theorem box30612_5_gram12_left_eq : splitChild? row30612Orientation.signs box30612_5_gram0_right 0 0 8 9 (113718984572452) false = box30612_5_gram12_left := by decide +kernel

private def box30612_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram0_right 0 0 8 9 (113718984572452) true).map Grid.toRows)
private def box30612_5_gram12_right : Option (Grid 12) := box30612_5_gram12_rightRows.map Grid.ofRows
private theorem box30612_5_gram12_right_eq : splitChild? row30612Orientation.signs box30612_5_gram0_right 0 0 8 9 (113718984572452) true = box30612_5_gram12_right := by decide +kernel

private theorem box30612_5_gram13_run : box30612_5_gram12_left.bind (run row30612Orientation.signs 0 0x0) = box30612_5_gram12_left :=
  run_from_zero row30612Orientation.signs 0 box30612_5_gram12_left

private def box30612_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram12_left 0 0 8 10 (-70861200318567) false).map Grid.toRows)
private def box30612_5_gram13_left : Option (Grid 12) := box30612_5_gram13_leftRows.map Grid.ofRows
private theorem box30612_5_gram13_left_eq : splitChild? row30612Orientation.signs box30612_5_gram12_left 0 0 8 10 (-70861200318567) false = box30612_5_gram13_left := by decide +kernel

private def box30612_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram12_left 0 0 8 10 (-70861200318567) true).map Grid.toRows)
private def box30612_5_gram13_right : Option (Grid 12) := box30612_5_gram13_rightRows.map Grid.ofRows
private theorem box30612_5_gram13_right_eq : splitChild? row30612Orientation.signs box30612_5_gram12_left 0 0 8 10 (-70861200318567) true = box30612_5_gram13_right := by decide +kernel

private def box30612_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram13_left.bind (run row30612Orientation.signs 2 0x829782a7))).map Grid.toRows)
private def box30612_5_gram14_run0 : Option (Grid 12) := box30612_5_gram14_run0Rows.map Grid.ofRows
private theorem box30612_5_gram14_run0_eq : (box30612_5_gram13_left.bind (run row30612Orientation.signs 2 0x829782a7)) = box30612_5_gram14_run0 := by decide +kernel

private theorem box30612_5_gram14_run : box30612_5_gram13_left.bind (run row30612Orientation.signs 2 0x829782a7) = box30612_5_gram14_run0 :=
  box30612_5_gram14_run0_eq

private def box30612_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram14_run0 0 0 8 9 (70153573028455) false).map Grid.toRows)
private def box30612_5_gram14_left : Option (Grid 12) := box30612_5_gram14_leftRows.map Grid.ofRows
private theorem box30612_5_gram14_left_eq : splitChild? row30612Orientation.signs box30612_5_gram14_run0 0 0 8 9 (70153573028455) false = box30612_5_gram14_left := by decide +kernel

private def box30612_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram14_run0 0 0 8 9 (70153573028455) true).map Grid.toRows)
private def box30612_5_gram14_right : Option (Grid 12) := box30612_5_gram14_rightRows.map Grid.ofRows
private theorem box30612_5_gram14_right_eq : splitChild? row30612Orientation.signs box30612_5_gram14_run0 0 0 8 9 (70153573028455) true = box30612_5_gram14_right := by decide +kernel

private def box30612_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram14_left.bind (run row30612Orientation.signs 3 0xb39898b3b398))).map Grid.toRows)
private def box30612_5_gram15_run0 : Option (Grid 12) := box30612_5_gram15_run0Rows.map Grid.ofRows
private theorem box30612_5_gram15_run0_eq : (box30612_5_gram14_left.bind (run row30612Orientation.signs 3 0xb39898b3b398)) = box30612_5_gram15_run0 := by decide +kernel

private theorem box30612_5_gram15_run : box30612_5_gram14_left.bind (run row30612Orientation.signs 3 0xb39898b3b398) = box30612_5_gram15_run0 :=
  box30612_5_gram15_run0_eq

def box30612_5_gram15 : Tree 12 := .close 3 0xb39898b3b398
private theorem box30612_5_gram15_checked : box30612_5_gram15.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram15_run (by decide +kernel)

private theorem box30612_5_gram16_run : box30612_5_gram14_right.bind (run row30612Orientation.signs 0 0x0) = box30612_5_gram14_right :=
  run_from_zero row30612Orientation.signs 0 box30612_5_gram14_right

private def box30612_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram14_right 0 0 8 10 (-92997719735622) false).map Grid.toRows)
private def box30612_5_gram16_left : Option (Grid 12) := box30612_5_gram16_leftRows.map Grid.ofRows
private theorem box30612_5_gram16_left_eq : splitChild? row30612Orientation.signs box30612_5_gram14_right 0 0 8 10 (-92997719735622) false = box30612_5_gram16_left := by decide +kernel

private def box30612_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram14_right 0 0 8 10 (-92997719735622) true).map Grid.toRows)
private def box30612_5_gram16_right : Option (Grid 12) := box30612_5_gram16_rightRows.map Grid.ofRows
private theorem box30612_5_gram16_right_eq : splitChild? row30612Orientation.signs box30612_5_gram14_right 0 0 8 10 (-92997719735622) true = box30612_5_gram16_right := by decide +kernel

private def box30612_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram16_left.bind (run row30612Orientation.signs 2 0x74a885a7))).map Grid.toRows)
private def box30612_5_gram17_run0 : Option (Grid 12) := box30612_5_gram17_run0Rows.map Grid.ofRows
private theorem box30612_5_gram17_run0_eq : (box30612_5_gram16_left.bind (run row30612Orientation.signs 2 0x74a885a7)) = box30612_5_gram17_run0 := by decide +kernel

private theorem box30612_5_gram17_run : box30612_5_gram16_left.bind (run row30612Orientation.signs 2 0x74a885a7) = box30612_5_gram17_run0 :=
  box30612_5_gram17_run0_eq

private def box30612_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram17_run0 0 0 8 9 (91936278800453) false).map Grid.toRows)
private def box30612_5_gram17_left : Option (Grid 12) := box30612_5_gram17_leftRows.map Grid.ofRows
private theorem box30612_5_gram17_left_eq : splitChild? row30612Orientation.signs box30612_5_gram17_run0 0 0 8 9 (91936278800453) false = box30612_5_gram17_left := by decide +kernel

private def box30612_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram17_run0 0 0 8 9 (91936278800453) true).map Grid.toRows)
private def box30612_5_gram17_right : Option (Grid 12) := box30612_5_gram17_rightRows.map Grid.ofRows
private theorem box30612_5_gram17_right_eq : splitChild? row30612Orientation.signs box30612_5_gram17_run0 0 0 8 9 (91936278800453) true = box30612_5_gram17_right := by decide +kernel

private def box30612_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram17_left.bind (run row30612Orientation.signs 1 0xb398))).map Grid.toRows)
private def box30612_5_gram18_run0 : Option (Grid 12) := box30612_5_gram18_run0Rows.map Grid.ofRows
private theorem box30612_5_gram18_run0_eq : (box30612_5_gram17_left.bind (run row30612Orientation.signs 1 0xb398)) = box30612_5_gram18_run0 := by decide +kernel

private theorem box30612_5_gram18_run : box30612_5_gram17_left.bind (run row30612Orientation.signs 1 0xb398) = box30612_5_gram18_run0 :=
  box30612_5_gram18_run0_eq

private def box30612_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram18_run0 0 0 8 10 (-104065979444149) false).map Grid.toRows)
private def box30612_5_gram18_left : Option (Grid 12) := box30612_5_gram18_leftRows.map Grid.ofRows
private theorem box30612_5_gram18_left_eq : splitChild? row30612Orientation.signs box30612_5_gram18_run0 0 0 8 10 (-104065979444149) false = box30612_5_gram18_left := by decide +kernel

private def box30612_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram18_run0 0 0 8 10 (-104065979444149) true).map Grid.toRows)
private def box30612_5_gram18_right : Option (Grid 12) := box30612_5_gram18_rightRows.map Grid.ofRows
private theorem box30612_5_gram18_right_eq : splitChild? row30612Orientation.signs box30612_5_gram18_run0 0 0 8 10 (-104065979444149) true = box30612_5_gram18_right := by decide +kernel

private def box30612_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram18_left.bind (run row30612Orientation.signs 19 0xb0838061816042a7b683806386b9a2b786a781a4b683a163764373b9b7a874a873a8a39886a7))).map Grid.toRows)
private def box30612_5_gram19_run0 : Option (Grid 12) := box30612_5_gram19_run0Rows.map Grid.ofRows
private theorem box30612_5_gram19_run0_eq : (box30612_5_gram18_left.bind (run row30612Orientation.signs 19 0xb0838061816042a7b683806386b9a2b786a781a4b683a163764373b9b7a874a873a8a39886a7)) = box30612_5_gram19_run0 := by decide +kernel

private theorem box30612_5_gram19_run : box30612_5_gram18_left.bind (run row30612Orientation.signs 19 0xb0838061816042a7b683806386b9a2b786a781a4b683a163764373b9b7a874a873a8a39886a7) = box30612_5_gram19_run0 :=
  box30612_5_gram19_run0_eq

private def box30612_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram19_run0 0 0 8 9 (81044925914454) false).map Grid.toRows)
private def box30612_5_gram19_left : Option (Grid 12) := box30612_5_gram19_leftRows.map Grid.ofRows
private theorem box30612_5_gram19_left_eq : splitChild? row30612Orientation.signs box30612_5_gram19_run0 0 0 8 9 (81044925914454) false = box30612_5_gram19_left := by decide +kernel

private def box30612_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram19_run0 0 0 8 9 (81044925914454) true).map Grid.toRows)
private def box30612_5_gram19_right : Option (Grid 12) := box30612_5_gram19_rightRows.map Grid.ofRows
private theorem box30612_5_gram19_right_eq : splitChild? row30612Orientation.signs box30612_5_gram19_run0 0 0 8 9 (81044925914454) true = box30612_5_gram19_right := by decide +kernel

private def box30612_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram19_left.bind (run row30612Orientation.signs 5 0x31a6a386a184816386a9))).map Grid.toRows)
private def box30612_5_gram20_run0 : Option (Grid 12) := box30612_5_gram20_run0Rows.map Grid.ofRows
private theorem box30612_5_gram20_run0_eq : (box30612_5_gram19_left.bind (run row30612Orientation.signs 5 0x31a6a386a184816386a9)) = box30612_5_gram20_run0 := by decide +kernel

private theorem box30612_5_gram20_run : box30612_5_gram19_left.bind (run row30612Orientation.signs 5 0x31a6a386a184816386a9) = box30612_5_gram20_run0 :=
  box30612_5_gram20_run0_eq

def box30612_5_gram20 : Tree 12 := .close 5 0x31a6a386a184816386a9
private theorem box30612_5_gram20_checked : box30612_5_gram20.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram20_run (by decide +kernel)

private def box30612_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram19_right.bind (run row30612Orientation.signs 32 0x80969086908360525071806171b050b786a7b17581a471a47684a184b0837083a163806370b2b042806181603160423086b963b932b9b798b498b398a3987398))).map Grid.toRows)
private def box30612_5_gram21_run0 : Option (Grid 12) := box30612_5_gram21_run0Rows.map Grid.ofRows
private theorem box30612_5_gram21_run0_eq : (box30612_5_gram19_right.bind (run row30612Orientation.signs 32 0x80969086908360525071806171b050b786a7b17581a471a47684a184b0837083a163806370b2b042806181603160423086b963b932b9b798b498b398a3987398)) = box30612_5_gram21_run0 := by decide +kernel

private theorem box30612_5_gram21_run : box30612_5_gram19_right.bind (run row30612Orientation.signs 32 0x80969086908360525071806171b050b786a7b17581a471a47684a184b0837083a163806370b2b042806181603160423086b963b932b9b798b498b398a3987398) = box30612_5_gram21_run0 :=
  box30612_5_gram21_run0_eq

def box30612_5_gram21 : Tree 12 := .close 32 0x80969086908360525071806171b050b786a7b17581a471a47684a184b0837083a163806370b2b042806181603160423086b963b932b9b798b498b398a3987398
private theorem box30612_5_gram21_checked : box30612_5_gram21.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box30612_5_gram21_run (by decide +kernel)

def box30612_5_gram19 : Tree 12 := .split 19 0xb0838061816042a7b683806386b9a2b786a781a4b683a163764373b9b7a874a873a8a39886a7 8 9 (81044925914454) box30612_5_gram20 box30612_5_gram21
private theorem box30612_5_gram19_checked : box30612_5_gram19.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box30612_5_gram19_run box30612_5_gram19_left_eq box30612_5_gram19_right_eq box30612_5_gram20_checked box30612_5_gram21_checked

private def box30612_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram18_right.bind (run row30612Orientation.signs 7 0xb68386b986a7a287a2b78297b7a8))).map Grid.toRows)
private def box30612_5_gram22_run0 : Option (Grid 12) := box30612_5_gram22_run0Rows.map Grid.ofRows
private theorem box30612_5_gram22_run0_eq : (box30612_5_gram18_right.bind (run row30612Orientation.signs 7 0xb68386b986a7a287a2b78297b7a8)) = box30612_5_gram22_run0 := by decide +kernel

private theorem box30612_5_gram22_run : box30612_5_gram18_right.bind (run row30612Orientation.signs 7 0xb68386b986a7a287a2b78297b7a8) = box30612_5_gram22_run0 :=
  box30612_5_gram22_run0_eq

private def box30612_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram22_run0 0 0 8 9 (81044925914454) false).map Grid.toRows)
private def box30612_5_gram22_left : Option (Grid 12) := box30612_5_gram22_leftRows.map Grid.ofRows
private theorem box30612_5_gram22_left_eq : splitChild? row30612Orientation.signs box30612_5_gram22_run0 0 0 8 9 (81044925914454) false = box30612_5_gram22_left := by decide +kernel

private def box30612_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram22_run0 0 0 8 9 (81044925914454) true).map Grid.toRows)
private def box30612_5_gram22_right : Option (Grid 12) := box30612_5_gram22_rightRows.map Grid.ofRows
private theorem box30612_5_gram22_right_eq : splitChild? row30612Orientation.signs box30612_5_gram22_run0 0 0 8 9 (81044925914454) true = box30612_5_gram22_right := by decide +kernel

private def box30612_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram22_left.bind (run row30612Orientation.signs 4 0xa2b8b2a8ba98a298))).map Grid.toRows)
private def box30612_5_gram23_run0 : Option (Grid 12) := box30612_5_gram23_run0Rows.map Grid.ofRows
private theorem box30612_5_gram23_run0_eq : (box30612_5_gram22_left.bind (run row30612Orientation.signs 4 0xa2b8b2a8ba98a298)) = box30612_5_gram23_run0 := by decide +kernel

private theorem box30612_5_gram23_run : box30612_5_gram22_left.bind (run row30612Orientation.signs 4 0xa2b8b2a8ba98a298) = box30612_5_gram23_run0 :=
  box30612_5_gram23_run0_eq

def box30612_5_gram23 : Tree 12 := .close 4 0xa2b8b2a8ba98a298
private theorem box30612_5_gram23_checked : box30612_5_gram23.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram23_run (by decide +kernel)

private def box30612_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram22_right.bind (run row30612Orientation.signs 8 0x31a6a386a184816386b986a986a776a2))).map Grid.toRows)
private def box30612_5_gram24_run0 : Option (Grid 12) := box30612_5_gram24_run0Rows.map Grid.ofRows
private theorem box30612_5_gram24_run0_eq : (box30612_5_gram22_right.bind (run row30612Orientation.signs 8 0x31a6a386a184816386b986a986a776a2)) = box30612_5_gram24_run0 := by decide +kernel

private theorem box30612_5_gram24_run : box30612_5_gram22_right.bind (run row30612Orientation.signs 8 0x31a6a386a184816386b986a986a776a2) = box30612_5_gram24_run0 :=
  box30612_5_gram24_run0_eq

def box30612_5_gram24 : Tree 12 := .close 8 0x31a6a386a184816386b986a986a776a2
private theorem box30612_5_gram24_checked : box30612_5_gram24.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box30612_5_gram24_run (by decide +kernel)

def box30612_5_gram22 : Tree 12 := .split 7 0xb68386b986a7a287a2b78297b7a8 8 9 (81044925914454) box30612_5_gram23 box30612_5_gram24
private theorem box30612_5_gram22_checked : box30612_5_gram22.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box30612_5_gram22_run box30612_5_gram22_left_eq box30612_5_gram22_right_eq box30612_5_gram23_checked box30612_5_gram24_checked

def box30612_5_gram18 : Tree 12 := .split 1 0xb398 8 10 (-104065979444149) box30612_5_gram19 box30612_5_gram22
private theorem box30612_5_gram18_checked : box30612_5_gram18.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box30612_5_gram18_run box30612_5_gram18_left_eq box30612_5_gram18_right_eq box30612_5_gram19_checked box30612_5_gram22_checked

private def box30612_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram17_right.bind (run row30612Orientation.signs 32 0xa184819391838163a1536153914394a253a153414230312021ba32b931b854a742a7a28792a6a596a395a295b175917581a471a4a184a15395a25341816082b995b853b885a754a792a6a596a386a295806395a2316085ba86b963b995b885a7a287a596b69585ba85b982b995b885a792a6a59695a285b995b8a287b18581a485b982b986a792a676a295a2a287a16382b995b8b398a398))).map Grid.toRows)
private def box30612_5_gram25_run0 : Option (Grid 12) := box30612_5_gram25_run0Rows.map Grid.ofRows
private theorem box30612_5_gram25_run0_eq : (box30612_5_gram17_right.bind (run row30612Orientation.signs 32 0xa184819391838163a1536153914394a253a153414230312021ba32b931b854a742a7a28792a6a596a395a295b175917581a471a4a184a15395a25341816082b995b853b885a754a792a6a596a386a295806395a2316085ba86b963b995b885a7a287a596b69585ba85b982b995b885a792a6a59695a285b995b8a287b18581a485b982b986a792a676a295a2a287a16382b995b8b398a398)) = box30612_5_gram25_run0 := by decide +kernel

private def box30612_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram25_run0.bind (run row30612Orientation.signs 32 0xa184819391838163a1536153914394a253a153414230312021ba32b931b854a742a7a28792a6a596a395a295b175917581a471a4a184a15395a25341816082b995b853b885a754a792a6a596a386a295806395a2316085ba))).map Grid.toRows)
private def box30612_5_gram25_run32 : Option (Grid 12) := box30612_5_gram25_run32Rows.map Grid.ofRows
private theorem box30612_5_gram25_run32_eq : (box30612_5_gram25_run0.bind (run row30612Orientation.signs 32 0xa184819391838163a1536153914394a253a153414230312021ba32b931b854a742a7a28792a6a596a395a295b175917581a471a4a184a15395a25341816082b995b853b885a754a792a6a596a386a295806395a2316085ba)) = box30612_5_gram25_run32 := by decide +kernel

private def box30612_5_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram25_run32.bind (run row30612Orientation.signs 12 0xa184819391838163a1536153914394a253a1534142303120))).map Grid.toRows)
private def box30612_5_gram25_run64 : Option (Grid 12) := box30612_5_gram25_run64Rows.map Grid.ofRows
private theorem box30612_5_gram25_run64_eq : (box30612_5_gram25_run32.bind (run row30612Orientation.signs 12 0xa184819391838163a1536153914394a253a1534142303120)) = box30612_5_gram25_run64 := by decide +kernel

private theorem box30612_5_gram25_run : box30612_5_gram17_right.bind (run row30612Orientation.signs 76 0xa184819391838163a1536153914394a253a153414230312021ba32b931b854a742a7a28792a6a596a395a295b175917581a471a4a184a15395a25341816082b995b853b885a754a792a6a596a386a295806395a2316085ba86b963b995b885a7a287a596b69585ba85b982b995b885a792a6a59695a285b995b8a287b18581a485b982b986a792a676a295a2a287a16382b995b8b398a398) = box30612_5_gram25_run64 :=
  run_from_eq row30612Orientation.signs 32 44 0xa184819391838163a1536153914394a253a153414230312021ba32b931b854a742a7a28792a6a596a395a295b175917581a471a4a184a15395a25341816082b995b853b885a754a792a6a596a386a295806395a2316085ba86b963b995b885a7a287a596b69585ba85b982b995b885a792a6a59695a285b995b8a287b18581a485b982b986a792a676a295a2a287a16382b995b8b398a398 box30612_5_gram25_run0_eq (run_from_eq row30612Orientation.signs 32 12 0xa184819391838163a1536153914394a253a153414230312021ba32b931b854a742a7a28792a6a596a395a295b175917581a471a4a184a15395a25341816082b995b853b885a754a792a6a596a386a295806395a2316085ba box30612_5_gram25_run32_eq (box30612_5_gram25_run64_eq))

def box30612_5_gram25 : Tree 12 := .close 76 0xa184819391838163a1536153914394a253a153414230312021ba32b931b854a742a7a28792a6a596a395a295b175917581a471a4a184a15395a25341816082b995b853b885a754a792a6a596a386a295806395a2316085ba86b963b995b885a7a287a596b69585ba85b982b995b885a792a6a59695a285b995b8a287b18581a485b982b986a792a676a295a2a287a16382b995b8b398a398
private theorem box30612_5_gram25_checked : box30612_5_gram25.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box30612_5_gram25_run (by decide +kernel)

def box30612_5_gram17 : Tree 12 := .split 2 0x74a885a7 8 9 (91936278800453) box30612_5_gram18 box30612_5_gram25
private theorem box30612_5_gram17_checked : box30612_5_gram17.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box30612_5_gram17_run box30612_5_gram17_left_eq box30612_5_gram17_right_eq box30612_5_gram18_checked box30612_5_gram25_checked

private def box30612_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram16_right.bind (run row30612Orientation.signs 3 0x85ba86a785a7))).map Grid.toRows)
private def box30612_5_gram26_run0 : Option (Grid 12) := box30612_5_gram26_run0Rows.map Grid.ofRows
private theorem box30612_5_gram26_run0_eq : (box30612_5_gram16_right.bind (run row30612Orientation.signs 3 0x85ba86a785a7)) = box30612_5_gram26_run0 := by decide +kernel

private theorem box30612_5_gram26_run : box30612_5_gram16_right.bind (run row30612Orientation.signs 3 0x85ba86a785a7) = box30612_5_gram26_run0 :=
  box30612_5_gram26_run0_eq

private def box30612_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram26_run0 0 0 8 9 (91936278800453) false).map Grid.toRows)
private def box30612_5_gram26_left : Option (Grid 12) := box30612_5_gram26_leftRows.map Grid.ofRows
private theorem box30612_5_gram26_left_eq : splitChild? row30612Orientation.signs box30612_5_gram26_run0 0 0 8 9 (91936278800453) false = box30612_5_gram26_left := by decide +kernel

private def box30612_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram26_run0 0 0 8 9 (91936278800453) true).map Grid.toRows)
private def box30612_5_gram26_right : Option (Grid 12) := box30612_5_gram26_rightRows.map Grid.ofRows
private theorem box30612_5_gram26_right_eq : splitChild? row30612Orientation.signs box30612_5_gram26_run0 0 0 8 9 (91936278800453) true = box30612_5_gram26_right := by decide +kernel

private def box30612_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram26_left.bind (run row30612Orientation.signs 16 0x865282ba86b982a9a2b8b2a8a298a2b78297a287b68397a8ba98b39882978693))).map Grid.toRows)
private def box30612_5_gram27_run0 : Option (Grid 12) := box30612_5_gram27_run0Rows.map Grid.ofRows
private theorem box30612_5_gram27_run0_eq : (box30612_5_gram26_left.bind (run row30612Orientation.signs 16 0x865282ba86b982a9a2b8b2a8a298a2b78297a287b68397a8ba98b39882978693)) = box30612_5_gram27_run0 := by decide +kernel

private theorem box30612_5_gram27_run : box30612_5_gram26_left.bind (run row30612Orientation.signs 16 0x865282ba86b982a9a2b8b2a8a298a2b78297a287b68397a8ba98b39882978693) = box30612_5_gram27_run0 :=
  box30612_5_gram27_run0_eq

def box30612_5_gram27 : Tree 12 := .close 16 0x865282ba86b982a9a2b8b2a8a298a2b78297a287b68397a8ba98b39882978693
private theorem box30612_5_gram27_checked : box30612_5_gram27.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram27_run (by decide +kernel)

private def box30612_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram26_right.bind (run row30612Orientation.signs 1 0xb398))).map Grid.toRows)
private def box30612_5_gram28_run0 : Option (Grid 12) := box30612_5_gram28_run0Rows.map Grid.ofRows
private theorem box30612_5_gram28_run0_eq : (box30612_5_gram26_right.bind (run row30612Orientation.signs 1 0xb398)) = box30612_5_gram28_run0 := by decide +kernel

private theorem box30612_5_gram28_run : box30612_5_gram26_right.bind (run row30612Orientation.signs 1 0xb398) = box30612_5_gram28_run0 :=
  box30612_5_gram28_run0_eq

private def box30612_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram28_run0 0 0 8 10 (-81929460027095) false).map Grid.toRows)
private def box30612_5_gram28_left : Option (Grid 12) := box30612_5_gram28_leftRows.map Grid.ofRows
private theorem box30612_5_gram28_left_eq : splitChild? row30612Orientation.signs box30612_5_gram28_run0 0 0 8 10 (-81929460027095) false = box30612_5_gram28_left := by decide +kernel

private def box30612_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram28_run0 0 0 8 10 (-81929460027095) true).map Grid.toRows)
private def box30612_5_gram28_right : Option (Grid 12) := box30612_5_gram28_rightRows.map Grid.ofRows
private theorem box30612_5_gram28_right_eq : splitChild? row30612Orientation.signs box30612_5_gram28_run0 0 0 8 10 (-81929460027095) true = box30612_5_gram28_right := by decide +kernel

private def box30612_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram28_left.bind (run row30612Orientation.signs 24 0x6154546364536143435153415431316063b954b853b843b8b4a885a7b4a7a587b69585baa5b895b8b7a875a874a885a7))).map Grid.toRows)
private def box30612_5_gram29_run0 : Option (Grid 12) := box30612_5_gram29_run0Rows.map Grid.ofRows
private theorem box30612_5_gram29_run0_eq : (box30612_5_gram28_left.bind (run row30612Orientation.signs 24 0x6154546364536143435153415431316063b954b853b843b8b4a885a7b4a7a587b69585baa5b895b8b7a875a874a885a7)) = box30612_5_gram29_run0 := by decide +kernel

private theorem box30612_5_gram29_run : box30612_5_gram28_left.bind (run row30612Orientation.signs 24 0x6154546364536143435153415431316063b954b853b843b8b4a885a7b4a7a587b69585baa5b895b8b7a875a874a885a7) = box30612_5_gram29_run0 :=
  box30612_5_gram29_run0_eq

def box30612_5_gram29 : Tree 12 := .close 24 0x6154546364536143435153415431316063b954b853b843b8b4a885a7b4a7a587b69585baa5b895b8b7a875a874a885a7
private theorem box30612_5_gram29_checked : box30612_5_gram29.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram29_run (by decide +kernel)

private def box30612_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram28_right.bind (run row30612Orientation.signs 22 0x2165614321433160213063b932b9428792a6b69531646143604382b943b8b4a895b7a2b7b4a7b7a874a8a287))).map Grid.toRows)
private def box30612_5_gram30_run0 : Option (Grid 12) := box30612_5_gram30_run0Rows.map Grid.ofRows
private theorem box30612_5_gram30_run0_eq : (box30612_5_gram28_right.bind (run row30612Orientation.signs 22 0x2165614321433160213063b932b9428792a6b69531646143604382b943b8b4a895b7a2b7b4a7b7a874a8a287)) = box30612_5_gram30_run0 := by decide +kernel

private theorem box30612_5_gram30_run : box30612_5_gram28_right.bind (run row30612Orientation.signs 22 0x2165614321433160213063b932b9428792a6b69531646143604382b943b8b4a895b7a2b7b4a7b7a874a8a287) = box30612_5_gram30_run0 :=
  box30612_5_gram30_run0_eq

def box30612_5_gram30 : Tree 12 := .close 22 0x2165614321433160213063b932b9428792a6b69531646143604382b943b8b4a895b7a2b7b4a7b7a874a8a287
private theorem box30612_5_gram30_checked : box30612_5_gram30.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box30612_5_gram30_run (by decide +kernel)

def box30612_5_gram28 : Tree 12 := .split 1 0xb398 8 10 (-81929460027095) box30612_5_gram29 box30612_5_gram30
private theorem box30612_5_gram28_checked : box30612_5_gram28.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box30612_5_gram28_run box30612_5_gram28_left_eq box30612_5_gram28_right_eq box30612_5_gram29_checked box30612_5_gram30_checked

def box30612_5_gram26 : Tree 12 := .split 3 0x85ba86a785a7 8 9 (91936278800453) box30612_5_gram27 box30612_5_gram28
private theorem box30612_5_gram26_checked : box30612_5_gram26.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box30612_5_gram26_run box30612_5_gram26_left_eq box30612_5_gram26_right_eq box30612_5_gram27_checked box30612_5_gram28_checked

def box30612_5_gram16 : Tree 12 := .split 0 0x0 8 10 (-92997719735622) box30612_5_gram17 box30612_5_gram26
private theorem box30612_5_gram16_checked : box30612_5_gram16.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box30612_5_gram16_run box30612_5_gram16_left_eq box30612_5_gram16_right_eq box30612_5_gram17_checked box30612_5_gram26_checked

def box30612_5_gram14 : Tree 12 := .split 2 0x829782a7 8 9 (70153573028455) box30612_5_gram15 box30612_5_gram16
private theorem box30612_5_gram14_checked : box30612_5_gram14.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box30612_5_gram14_run box30612_5_gram14_left_eq box30612_5_gram14_right_eq box30612_5_gram15_checked box30612_5_gram16_checked

private def box30612_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram13_right.bind (run row30612Orientation.signs 4 0xa78474a8a87474a8))).map Grid.toRows)
private def box30612_5_gram31_run0 : Option (Grid 12) := box30612_5_gram31_run0Rows.map Grid.ofRows
private theorem box30612_5_gram31_run0_eq : (box30612_5_gram13_right.bind (run row30612Orientation.signs 4 0xa78474a8a87474a8)) = box30612_5_gram31_run0 := by decide +kernel

private theorem box30612_5_gram31_run : box30612_5_gram13_right.bind (run row30612Orientation.signs 4 0xa78474a8a87474a8) = box30612_5_gram31_run0 :=
  box30612_5_gram31_run0_eq

def box30612_5_gram31 : Tree 12 := .close 4 0xa78474a8a87474a8
private theorem box30612_5_gram31_checked : box30612_5_gram31.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box30612_5_gram31_run (by decide +kernel)

def box30612_5_gram13 : Tree 12 := .split 0 0x0 8 10 (-70861200318567) box30612_5_gram14 box30612_5_gram31
private theorem box30612_5_gram13_checked : box30612_5_gram13.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box30612_5_gram13_run box30612_5_gram13_left_eq box30612_5_gram13_right_eq box30612_5_gram14_checked box30612_5_gram31_checked

private def box30612_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram12_right.bind (run row30612Orientation.signs 2 0x90649483))).map Grid.toRows)
private def box30612_5_gram32_run0 : Option (Grid 12) := box30612_5_gram32_run0Rows.map Grid.ofRows
private theorem box30612_5_gram32_run0_eq : (box30612_5_gram12_right.bind (run row30612Orientation.signs 2 0x90649483)) = box30612_5_gram32_run0 := by decide +kernel

private theorem box30612_5_gram32_run : box30612_5_gram12_right.bind (run row30612Orientation.signs 2 0x90649483) = box30612_5_gram32_run0 :=
  box30612_5_gram32_run0_eq

private def box30612_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram32_run0 0 0 8 10 (-70861200318567) false).map Grid.toRows)
private def box30612_5_gram32_left : Option (Grid 12) := box30612_5_gram32_leftRows.map Grid.ofRows
private theorem box30612_5_gram32_left_eq : splitChild? row30612Orientation.signs box30612_5_gram32_run0 0 0 8 10 (-70861200318567) false = box30612_5_gram32_left := by decide +kernel

private def box30612_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram32_run0 0 0 8 10 (-70861200318567) true).map Grid.toRows)
private def box30612_5_gram32_right : Option (Grid 12) := box30612_5_gram32_rightRows.map Grid.ofRows
private theorem box30612_5_gram32_right_eq : splitChild? row30612Orientation.signs box30612_5_gram32_run0 0 0 8 10 (-70861200318567) true = box30612_5_gram32_right := by decide +kernel

private def box30612_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram32_left.bind (run row30612Orientation.signs 1 0x8093))).map Grid.toRows)
private def box30612_5_gram33_run0 : Option (Grid 12) := box30612_5_gram33_run0Rows.map Grid.ofRows
private theorem box30612_5_gram33_run0_eq : (box30612_5_gram32_left.bind (run row30612Orientation.signs 1 0x8093)) = box30612_5_gram33_run0 := by decide +kernel

private theorem box30612_5_gram33_run : box30612_5_gram32_left.bind (run row30612Orientation.signs 1 0x8093) = box30612_5_gram33_run0 :=
  box30612_5_gram33_run0_eq

private def box30612_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram33_run0 0 0 8 9 (151129955085180) false).map Grid.toRows)
private def box30612_5_gram33_left : Option (Grid 12) := box30612_5_gram33_leftRows.map Grid.ofRows
private theorem box30612_5_gram33_left_eq : splitChild? row30612Orientation.signs box30612_5_gram33_run0 0 0 8 9 (151129955085180) false = box30612_5_gram33_left := by decide +kernel

private def box30612_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram33_run0 0 0 8 9 (151129955085180) true).map Grid.toRows)
private def box30612_5_gram33_right : Option (Grid 12) := box30612_5_gram33_rightRows.map Grid.ofRows
private theorem box30612_5_gram33_right_eq : splitChild? row30612Orientation.signs box30612_5_gram33_run0 0 0 8 9 (151129955085180) true = box30612_5_gram33_right := by decide +kernel

private def box30612_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram33_left.bind (run row30612Orientation.signs 8 0x8164816086b9b6a786a776a2a28782b9))).map Grid.toRows)
private def box30612_5_gram34_run0 : Option (Grid 12) := box30612_5_gram34_run0Rows.map Grid.ofRows
private theorem box30612_5_gram34_run0_eq : (box30612_5_gram33_left.bind (run row30612Orientation.signs 8 0x8164816086b9b6a786a776a2a28782b9)) = box30612_5_gram34_run0 := by decide +kernel

private theorem box30612_5_gram34_run : box30612_5_gram33_left.bind (run row30612Orientation.signs 8 0x8164816086b9b6a786a776a2a28782b9) = box30612_5_gram34_run0 :=
  box30612_5_gram34_run0_eq

private def box30612_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram34_run0 0 0 8 10 (-92997719735622) false).map Grid.toRows)
private def box30612_5_gram34_left : Option (Grid 12) := box30612_5_gram34_leftRows.map Grid.ofRows
private theorem box30612_5_gram34_left_eq : splitChild? row30612Orientation.signs box30612_5_gram34_run0 0 0 8 10 (-92997719735622) false = box30612_5_gram34_left := by decide +kernel

private def box30612_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram34_run0 0 0 8 10 (-92997719735622) true).map Grid.toRows)
private def box30612_5_gram34_right : Option (Grid 12) := box30612_5_gram34_rightRows.map Grid.ofRows
private theorem box30612_5_gram34_right_eq : splitChild? row30612Orientation.signs box30612_5_gram34_run0 0 0 8 10 (-92997719735622) true = box30612_5_gram34_right := by decide +kernel

private def box30612_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram34_left.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_5_gram35_run0 : Option (Grid 12) := box30612_5_gram35_run0Rows.map Grid.ofRows
private theorem box30612_5_gram35_run0_eq : (box30612_5_gram34_left.bind (run row30612Orientation.signs 1 0xa098)) = box30612_5_gram35_run0 := by decide +kernel

private theorem box30612_5_gram35_run : box30612_5_gram34_left.bind (run row30612Orientation.signs 1 0xa098) = box30612_5_gram35_run0 :=
  box30612_5_gram35_run0_eq

def box30612_5_gram35 : Tree 12 := .close 1 0xa098
private theorem box30612_5_gram35_checked : box30612_5_gram35.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram35_run (by decide +kernel)

private def box30612_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram34_right.bind (run row30612Orientation.signs 17 0xb1a8b175a184718481648160864086b9b695809395b8b185906485ba94a874a885a7))).map Grid.toRows)
private def box30612_5_gram36_run0 : Option (Grid 12) := box30612_5_gram36_run0Rows.map Grid.ofRows
private theorem box30612_5_gram36_run0_eq : (box30612_5_gram34_right.bind (run row30612Orientation.signs 17 0xb1a8b175a184718481648160864086b9b695809395b8b185906485ba94a874a885a7)) = box30612_5_gram36_run0 := by decide +kernel

private theorem box30612_5_gram36_run : box30612_5_gram34_right.bind (run row30612Orientation.signs 17 0xb1a8b175a184718481648160864086b9b695809395b8b185906485ba94a874a885a7) = box30612_5_gram36_run0 :=
  box30612_5_gram36_run0_eq

private def box30612_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram36_run0 0 0 8 9 (132424469828816) false).map Grid.toRows)
private def box30612_5_gram36_left : Option (Grid 12) := box30612_5_gram36_leftRows.map Grid.ofRows
private theorem box30612_5_gram36_left_eq : splitChild? row30612Orientation.signs box30612_5_gram36_run0 0 0 8 9 (132424469828816) false = box30612_5_gram36_left := by decide +kernel

private def box30612_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_5_gram36_run0 0 0 8 9 (132424469828816) true).map Grid.toRows)
private def box30612_5_gram36_right : Option (Grid 12) := box30612_5_gram36_rightRows.map Grid.ofRows
private theorem box30612_5_gram36_right_eq : splitChild? row30612Orientation.signs box30612_5_gram36_run0 0 0 8 9 (132424469828816) true = box30612_5_gram36_right := by decide +kernel

private def box30612_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram36_left.bind (run row30612Orientation.signs 32 0x6321316061302130321063b931b8b1a8219791a6b175a184718481648193a16391637153615361435371b631316086b963b931b873a8b1a8b1759175a184718481647153b6318160316086b9a3b973b963b932b995b8a3b853b8b398))).map Grid.toRows)
private def box30612_5_gram37_run0 : Option (Grid 12) := box30612_5_gram37_run0Rows.map Grid.ofRows
private theorem box30612_5_gram37_run0_eq : (box30612_5_gram36_left.bind (run row30612Orientation.signs 32 0x6321316061302130321063b931b8b1a8219791a6b175a184718481648193a16391637153615361435371b631316086b963b931b873a8b1a8b1759175a184718481647153b6318160316086b9a3b973b963b932b995b8a3b853b8b398)) = box30612_5_gram37_run0 := by decide +kernel

private def box30612_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram37_run0.bind (run row30612Orientation.signs 14 0x6321316061302130321063b931b8b1a8219791a6b175a18471848164))).map Grid.toRows)
private def box30612_5_gram37_run32 : Option (Grid 12) := box30612_5_gram37_run32Rows.map Grid.ofRows
private theorem box30612_5_gram37_run32_eq : (box30612_5_gram37_run0.bind (run row30612Orientation.signs 14 0x6321316061302130321063b931b8b1a8219791a6b175a18471848164)) = box30612_5_gram37_run32 := by decide +kernel

private theorem box30612_5_gram37_run : box30612_5_gram36_left.bind (run row30612Orientation.signs 46 0x6321316061302130321063b931b8b1a8219791a6b175a184718481648193a16391637153615361435371b631316086b963b931b873a8b1a8b1759175a184718481647153b6318160316086b9a3b973b963b932b995b8a3b853b8b398) = box30612_5_gram37_run32 :=
  run_from_eq row30612Orientation.signs 32 14 0x6321316061302130321063b931b8b1a8219791a6b175a184718481648193a16391637153615361435371b631316086b963b931b873a8b1a8b1759175a184718481647153b6318160316086b9a3b973b963b932b995b8a3b853b8b398 box30612_5_gram37_run0_eq (box30612_5_gram37_run32_eq)

def box30612_5_gram37 : Tree 12 := .close 46 0x6321316061302130321063b931b8b1a8219791a6b175a184718481648193a16391637153615361435371b631316086b963b931b873a8b1a8b1759175a184718481647153b6318160316086b9a3b973b963b932b995b8a3b853b8b398
private theorem box30612_5_gram37_checked : box30612_5_gram37.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box30612_5_gram37_run (by decide +kernel)

private def box30612_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram36_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_5_gram38_run0 : Option (Grid 12) := box30612_5_gram38_run0Rows.map Grid.ofRows
private theorem box30612_5_gram38_run0_eq : (box30612_5_gram36_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_5_gram38_run0 := by decide +kernel

private theorem box30612_5_gram38_run : box30612_5_gram36_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_5_gram38_run0 :=
  box30612_5_gram38_run0_eq

def box30612_5_gram38 : Tree 12 := .close 1 0xa098
private theorem box30612_5_gram38_checked : box30612_5_gram38.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box30612_5_gram38_run (by decide +kernel)

def box30612_5_gram36 : Tree 12 := .split 17 0xb1a8b175a184718481648160864086b9b695809395b8b185906485ba94a874a885a7 8 9 (132424469828816) box30612_5_gram37 box30612_5_gram38
private theorem box30612_5_gram36_checked : box30612_5_gram36.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box30612_5_gram36_run box30612_5_gram36_left_eq box30612_5_gram36_right_eq box30612_5_gram37_checked box30612_5_gram38_checked

def box30612_5_gram34 : Tree 12 := .split 8 0x8164816086b9b6a786a776a2a28782b9 8 10 (-92997719735622) box30612_5_gram35 box30612_5_gram36
private theorem box30612_5_gram34_checked : box30612_5_gram34.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box30612_5_gram34_run box30612_5_gram34_left_eq box30612_5_gram34_right_eq box30612_5_gram35_checked box30612_5_gram36_checked

private def box30612_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram33_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_5_gram39_run0 : Option (Grid 12) := box30612_5_gram39_run0Rows.map Grid.ofRows
private theorem box30612_5_gram39_run0_eq : (box30612_5_gram33_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_5_gram39_run0 := by decide +kernel

private theorem box30612_5_gram39_run : box30612_5_gram33_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_5_gram39_run0 :=
  box30612_5_gram39_run0_eq

def box30612_5_gram39 : Tree 12 := .close 1 0xa098
private theorem box30612_5_gram39_checked : box30612_5_gram39.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box30612_5_gram39_run (by decide +kernel)

def box30612_5_gram33 : Tree 12 := .split 1 0x8093 8 9 (151129955085180) box30612_5_gram34 box30612_5_gram39
private theorem box30612_5_gram33_checked : box30612_5_gram33.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box30612_5_gram33_run box30612_5_gram33_left_eq box30612_5_gram33_right_eq box30612_5_gram34_checked box30612_5_gram39_checked

private def box30612_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_5_gram32_right.bind (run row30612Orientation.signs 4 0xa78474a8a87474a8))).map Grid.toRows)
private def box30612_5_gram40_run0 : Option (Grid 12) := box30612_5_gram40_run0Rows.map Grid.ofRows
private theorem box30612_5_gram40_run0_eq : (box30612_5_gram32_right.bind (run row30612Orientation.signs 4 0xa78474a8a87474a8)) = box30612_5_gram40_run0 := by decide +kernel

private theorem box30612_5_gram40_run : box30612_5_gram32_right.bind (run row30612Orientation.signs 4 0xa78474a8a87474a8) = box30612_5_gram40_run0 :=
  box30612_5_gram40_run0_eq

def box30612_5_gram40 : Tree 12 := .close 4 0xa78474a8a87474a8
private theorem box30612_5_gram40_checked : box30612_5_gram40.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box30612_5_gram40_run (by decide +kernel)

def box30612_5_gram32 : Tree 12 := .split 2 0x90649483 8 10 (-70861200318567) box30612_5_gram33 box30612_5_gram40
private theorem box30612_5_gram32_checked : box30612_5_gram32.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box30612_5_gram32_run box30612_5_gram32_left_eq box30612_5_gram32_right_eq box30612_5_gram33_checked box30612_5_gram40_checked

def box30612_5_gram12 : Tree 12 := .split 0 0x0 8 9 (113718984572452) box30612_5_gram13 box30612_5_gram32
private theorem box30612_5_gram12_checked : box30612_5_gram12.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30612_5_gram12_run box30612_5_gram12_left_eq box30612_5_gram12_right_eq box30612_5_gram13_checked box30612_5_gram32_checked

def box30612_5_gram0 : Tree 12 := .split 8 0x76a2a2b7a29774a3914395b240613160 8 10 (-115134239152676) box30612_5_gram1 box30612_5_gram12
private theorem box30612_5_gram0_checked : box30612_5_gram0.checkToFrom row30612Orientation.signs (fun _ => false) box30612_5_start = true :=
  Tree.checkToFrom_split_eq box30612_5_gram0_run box30612_5_gram0_left_eq box30612_5_gram0_right_eq box30612_5_gram1_checked box30612_5_gram12_checked

def box30612_5 : CoherenceTree 12 := .box box30612_5_gram0

theorem box30612_5_checked : box30612_5.withAngles row30612Pattern row30612Orientation.signs row30612Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30612Pattern) (s := row30612Orientation.signs) (cuts := row30612Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30612_5_gram0)
    box30612_5_start_eq box30612_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
