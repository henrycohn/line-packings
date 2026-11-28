module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27971 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27971_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27971Pattern row27971Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27971_12_start : Option (Grid 12) := box27971_12_startRows.map Grid.ofRows
private theorem box27971_12_start_eq : (some (angleStart row27971Pattern row27971Cuts (209329421742506, 209698857649439))) = box27971_12_start := by decide +kernel

private def box27971_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_start.bind (run row27971Orientation.signs 5 0x213063b861b88593b093))).map Grid.toRows)
private def box27971_12_gram0_run0 : Option (Grid 12) := box27971_12_gram0_run0Rows.map Grid.ofRows
private theorem box27971_12_gram0_run0_eq : (box27971_12_start.bind (run row27971Orientation.signs 5 0x213063b861b88593b093)) = box27971_12_gram0_run0 := by decide +kernel

private theorem box27971_12_gram0_run : box27971_12_start.bind (run row27971Orientation.signs 5 0x213063b861b88593b093) = box27971_12_gram0_run0 :=
  box27971_12_gram0_run0_eq

private def box27971_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_12_gram0_run0 0 0 1 11 (93911658186324) false).map Grid.toRows)
private def box27971_12_gram0_left : Option (Grid 12) := box27971_12_gram0_leftRows.map Grid.ofRows
private theorem box27971_12_gram0_left_eq : splitChild? row27971Orientation.signs box27971_12_gram0_run0 0 0 1 11 (93911658186324) false = box27971_12_gram0_left := by decide +kernel

private def box27971_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_12_gram0_run0 0 0 1 11 (93911658186324) true).map Grid.toRows)
private def box27971_12_gram0_right : Option (Grid 12) := box27971_12_gram0_rightRows.map Grid.ofRows
private theorem box27971_12_gram0_right_eq : splitChild? row27971Orientation.signs box27971_12_gram0_run0 0 0 1 11 (93911658186324) true = box27971_12_gram0_right := by decide +kernel

private def box27971_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27971_12_gram1_run0 : Option (Grid 12) := box27971_12_gram1_run0Rows.map Grid.ofRows
private theorem box27971_12_gram1_run0_eq : (box27971_12_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3)) = box27971_12_gram1_run0 := by decide +kernel

private theorem box27971_12_gram1_run : box27971_12_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3) = box27971_12_gram1_run0 :=
  box27971_12_gram1_run0_eq

private def box27971_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_12_gram1_run0 0 0 1 11 (61894015069963) false).map Grid.toRows)
private def box27971_12_gram1_left : Option (Grid 12) := box27971_12_gram1_leftRows.map Grid.ofRows
private theorem box27971_12_gram1_left_eq : splitChild? row27971Orientation.signs box27971_12_gram1_run0 0 0 1 11 (61894015069963) false = box27971_12_gram1_left := by decide +kernel

private def box27971_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_12_gram1_run0 0 0 1 11 (61894015069963) true).map Grid.toRows)
private def box27971_12_gram1_right : Option (Grid 12) := box27971_12_gram1_rightRows.map Grid.ofRows
private theorem box27971_12_gram1_right_eq : splitChild? row27971Orientation.signs box27971_12_gram1_run0 0 0 1 11 (61894015069963) true = box27971_12_gram1_right := by decide +kernel

private def box27971_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram1_left.bind (run row27971Orientation.signs 27 0x82b332b12180b210321082b332b1b281218082b3b2103210218082b382718031b210321061a8819392b121b0b210a19591b380b3b031))).map Grid.toRows)
private def box27971_12_gram2_run0 : Option (Grid 12) := box27971_12_gram2_run0Rows.map Grid.ofRows
private theorem box27971_12_gram2_run0_eq : (box27971_12_gram1_left.bind (run row27971Orientation.signs 27 0x82b332b12180b210321082b332b1b281218082b3b2103210218082b382718031b210321061a8819392b121b0b210a19591b380b3b031)) = box27971_12_gram2_run0 := by decide +kernel

private theorem box27971_12_gram2_run : box27971_12_gram1_left.bind (run row27971Orientation.signs 27 0x82b332b12180b210321082b332b1b281218082b3b2103210218082b382718031b210321061a8819392b121b0b210a19591b380b3b031) = box27971_12_gram2_run0 :=
  box27971_12_gram2_run0_eq

private def box27971_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_12_gram2_run0 0 0 1 11 (45885193511782) false).map Grid.toRows)
private def box27971_12_gram2_left : Option (Grid 12) := box27971_12_gram2_leftRows.map Grid.ofRows
private theorem box27971_12_gram2_left_eq : splitChild? row27971Orientation.signs box27971_12_gram2_run0 0 0 1 11 (45885193511782) false = box27971_12_gram2_left := by decide +kernel

private def box27971_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_12_gram2_run0 0 0 1 11 (45885193511782) true).map Grid.toRows)
private def box27971_12_gram2_right : Option (Grid 12) := box27971_12_gram2_rightRows.map Grid.ofRows
private theorem box27971_12_gram2_right_eq : splitChild? row27971Orientation.signs box27971_12_gram2_run0 0 0 1 11 (45885193511782) true = box27971_12_gram2_right := by decide +kernel

private def box27971_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram2_left.bind (run row27971Orientation.signs 9 0x321021b621b332b1b261b23161b021803210))).map Grid.toRows)
private def box27971_12_gram3_run0 : Option (Grid 12) := box27971_12_gram3_run0Rows.map Grid.ofRows
private theorem box27971_12_gram3_run0_eq : (box27971_12_gram2_left.bind (run row27971Orientation.signs 9 0x321021b621b332b1b261b23161b021803210)) = box27971_12_gram3_run0 := by decide +kernel

private theorem box27971_12_gram3_run : box27971_12_gram2_left.bind (run row27971Orientation.signs 9 0x321021b621b332b1b261b23161b021803210) = box27971_12_gram3_run0 :=
  box27971_12_gram3_run0_eq

def box27971_12_gram3 : Tree 12 := .close 9 0x321021b621b332b1b261b23161b021803210
private theorem box27971_12_gram3_checked : box27971_12_gram3.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27971_12_gram3_run (by decide +kernel)

private def box27971_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram2_right.bind (run row27971Orientation.signs 32 0xb2a6a29592b352b3b263ba435243637232b17681b2619231762161b021b0b2105210321076b973b8a39571b495b381b361b353b143b132b150b1b781b281b451ba41b0312180))).map Grid.toRows)
private def box27971_12_gram4_run0 : Option (Grid 12) := box27971_12_gram4_run0Rows.map Grid.ofRows
private theorem box27971_12_gram4_run0_eq : (box27971_12_gram2_right.bind (run row27971Orientation.signs 32 0xb2a6a29592b352b3b263ba435243637232b17681b2619231762161b021b0b2105210321076b973b8a39571b495b381b361b353b143b132b150b1b781b281b451ba41b0312180)) = box27971_12_gram4_run0 := by decide +kernel

private def box27971_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram4_run0.bind (run row27971Orientation.signs 3 0xb2a6a29592b3))).map Grid.toRows)
private def box27971_12_gram4_run32 : Option (Grid 12) := box27971_12_gram4_run32Rows.map Grid.ofRows
private theorem box27971_12_gram4_run32_eq : (box27971_12_gram4_run0.bind (run row27971Orientation.signs 3 0xb2a6a29592b3)) = box27971_12_gram4_run32 := by decide +kernel

private theorem box27971_12_gram4_run : box27971_12_gram2_right.bind (run row27971Orientation.signs 35 0xb2a6a29592b352b3b263ba435243637232b17681b2619231762161b021b0b2105210321076b973b8a39571b495b381b361b353b143b132b150b1b781b281b451ba41b0312180) = box27971_12_gram4_run32 :=
  run_from_eq row27971Orientation.signs 32 3 0xb2a6a29592b352b3b263ba435243637232b17681b2619231762161b021b0b2105210321076b973b8a39571b495b381b361b353b143b132b150b1b781b281b451ba41b0312180 box27971_12_gram4_run0_eq (box27971_12_gram4_run32_eq)

def box27971_12_gram4 : Tree 12 := .close 35 0xb2a6a29592b352b3b263ba435243637232b17681b2619231762161b021b0b2105210321076b973b8a39571b495b381b361b353b143b132b150b1b781b281b451ba41b0312180
private theorem box27971_12_gram4_checked : box27971_12_gram4.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box27971_12_gram4_run (by decide +kernel)

def box27971_12_gram2 : Tree 12 := .split 27 0x82b332b12180b210321082b332b1b281218082b3b2103210218082b382718031b210321061a8819392b121b0b210a19591b380b3b031 1 11 (45885193511782) box27971_12_gram3 box27971_12_gram4
private theorem box27971_12_gram2_checked : box27971_12_gram2.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27971_12_gram2_run box27971_12_gram2_left_eq box27971_12_gram2_right_eq box27971_12_gram3_checked box27971_12_gram4_checked

private def box27971_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram1_right.bind (run row27971Orientation.signs 4 0xa0939031a39591b3))).map Grid.toRows)
private def box27971_12_gram5_run0 : Option (Grid 12) := box27971_12_gram5_run0Rows.map Grid.ofRows
private theorem box27971_12_gram5_run0_eq : (box27971_12_gram1_right.bind (run row27971Orientation.signs 4 0xa0939031a39591b3)) = box27971_12_gram5_run0 := by decide +kernel

private theorem box27971_12_gram5_run : box27971_12_gram1_right.bind (run row27971Orientation.signs 4 0xa0939031a39591b3) = box27971_12_gram5_run0 :=
  box27971_12_gram5_run0_eq

private def box27971_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_12_gram5_run0 0 0 1 11 (77902836628143) false).map Grid.toRows)
private def box27971_12_gram5_left : Option (Grid 12) := box27971_12_gram5_leftRows.map Grid.ofRows
private theorem box27971_12_gram5_left_eq : splitChild? row27971Orientation.signs box27971_12_gram5_run0 0 0 1 11 (77902836628143) false = box27971_12_gram5_left := by decide +kernel

private def box27971_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_12_gram5_run0 0 0 1 11 (77902836628143) true).map Grid.toRows)
private def box27971_12_gram5_right : Option (Grid 12) := box27971_12_gram5_rightRows.map Grid.ofRows
private theorem box27971_12_gram5_right_eq : splitChild? row27971Orientation.signs box27971_12_gram5_run0 0 0 1 11 (77902836628143) true = box27971_12_gram5_right := by decide +kernel

private def box27971_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram5_left.bind (run row27971Orientation.signs 24 0xb0a6ba43a04360b260b1b26161b021b0b21061a8a395a095a194b27495b394b381b353b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27971_12_gram6_run0 : Option (Grid 12) := box27971_12_gram6_run0Rows.map Grid.ofRows
private theorem box27971_12_gram6_run0_eq : (box27971_12_gram5_left.bind (run row27971Orientation.signs 24 0xb0a6ba43a04360b260b1b26161b021b0b21061a8a395a095a194b27495b394b381b353b143b150b140b1b781b451b031)) = box27971_12_gram6_run0 := by decide +kernel

private theorem box27971_12_gram6_run : box27971_12_gram5_left.bind (run row27971Orientation.signs 24 0xb0a6ba43a04360b260b1b26161b021b0b21061a8a395a095a194b27495b394b381b353b143b150b140b1b781b451b031) = box27971_12_gram6_run0 :=
  box27971_12_gram6_run0_eq

def box27971_12_gram6 : Tree 12 := .close 24 0xb0a6ba43a04360b260b1b26161b021b0b21061a8a395a095a194b27495b394b381b353b143b150b140b1b781b451b031
private theorem box27971_12_gram6_checked : box27971_12_gram6.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27971_12_gram6_run (by decide +kernel)

private def box27971_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram5_right.bind (run row27971Orientation.signs 32 0x42a942a8a2b692b6b2a6a253ba43a54352b142b132b19681b2819281827121b03210a8b9a3b9b2a682a692a58193ba53a253ba4352b1b26152b061b021b0b2105210321061a8a395a184b27495b394b384b391b381b353b143b142b150b1b781b451b031))).map Grid.toRows)
private def box27971_12_gram7_run0 : Option (Grid 12) := box27971_12_gram7_run0Rows.map Grid.ofRows
private theorem box27971_12_gram7_run0_eq : (box27971_12_gram5_right.bind (run row27971Orientation.signs 32 0x42a942a8a2b692b6b2a6a253ba43a54352b142b132b19681b2819281827121b03210a8b9a3b9b2a682a692a58193ba53a253ba4352b1b26152b061b021b0b2105210321061a8a395a184b27495b394b384b391b381b353b143b142b150b1b781b451b031)) = box27971_12_gram7_run0 := by decide +kernel

private def box27971_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram7_run0.bind (run row27971Orientation.signs 18 0x42a942a8a2b692b6b2a6a253ba43a54352b142b132b19681b2819281827121b03210a8b9))).map Grid.toRows)
private def box27971_12_gram7_run32 : Option (Grid 12) := box27971_12_gram7_run32Rows.map Grid.ofRows
private theorem box27971_12_gram7_run32_eq : (box27971_12_gram7_run0.bind (run row27971Orientation.signs 18 0x42a942a8a2b692b6b2a6a253ba43a54352b142b132b19681b2819281827121b03210a8b9)) = box27971_12_gram7_run32 := by decide +kernel

private theorem box27971_12_gram7_run : box27971_12_gram5_right.bind (run row27971Orientation.signs 50 0x42a942a8a2b692b6b2a6a253ba43a54352b142b132b19681b2819281827121b03210a8b9a3b9b2a682a692a58193ba53a253ba4352b1b26152b061b021b0b2105210321061a8a395a184b27495b394b384b391b381b353b143b142b150b1b781b451b031) = box27971_12_gram7_run32 :=
  run_from_eq row27971Orientation.signs 32 18 0x42a942a8a2b692b6b2a6a253ba43a54352b142b132b19681b2819281827121b03210a8b9a3b9b2a682a692a58193ba53a253ba4352b1b26152b061b021b0b2105210321061a8a395a184b27495b394b384b391b381b353b143b142b150b1b781b451b031 box27971_12_gram7_run0_eq (box27971_12_gram7_run32_eq)

def box27971_12_gram7 : Tree 12 := .close 50 0x42a942a8a2b692b6b2a6a253ba43a54352b142b132b19681b2819281827121b03210a8b9a3b9b2a682a692a58193ba53a253ba4352b1b26152b061b021b0b2105210321061a8a395a184b27495b394b384b391b381b353b143b142b150b1b781b451b031
private theorem box27971_12_gram7_checked : box27971_12_gram7.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27971_12_gram7_run (by decide +kernel)

def box27971_12_gram5 : Tree 12 := .split 4 0xa0939031a39591b3 1 11 (77902836628143) box27971_12_gram6 box27971_12_gram7
private theorem box27971_12_gram5_checked : box27971_12_gram5.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27971_12_gram5_run box27971_12_gram5_left_eq box27971_12_gram5_right_eq box27971_12_gram6_checked box27971_12_gram7_checked

def box27971_12_gram1 : Tree 12 := .split 2 0x91b881b3 1 11 (61894015069963) box27971_12_gram2 box27971_12_gram5
private theorem box27971_12_gram1_checked : box27971_12_gram1.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27971_12_gram1_run box27971_12_gram1_left_eq box27971_12_gram1_right_eq box27971_12_gram2_checked box27971_12_gram5_checked

private def box27971_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram0_right.bind (run row27971Orientation.signs 32 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b381b3a253b04384b143b1b7818271b45175415341b031321097b894b843b852975287a39571b4b15495b385b382b343b1b7818271b451b7417541534121b0321071b4b274b154b04343b1b7819271b451b03197b843b881b471b4b15484b1b781b451b74171b4b154b451b154b451b154b45175b4b154b451b15464b3b781b451))).map Grid.toRows)
private def box27971_12_gram8_run0 : Option (Grid 12) := box27971_12_gram8_run0Rows.map Grid.ofRows
private theorem box27971_12_gram8_run0_eq : (box27971_12_gram0_right.bind (run row27971Orientation.signs 32 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b381b3a253b04384b143b1b7818271b45175415341b031321097b894b843b852975287a39571b4b15495b385b382b343b1b7818271b451b7417541534121b0321071b4b274b154b04343b1b7819271b451b03197b843b881b471b4b15484b1b781b451b74171b4b154b451b154b451b154b45175b4b154b451b15464b3b781b451)) = box27971_12_gram8_run0 := by decide +kernel

private def box27971_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram8_run0.bind (run row27971Orientation.signs 32 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b381b3a253b04384b143b1b7818271b45175415341b031321097b894b843b852975287a39571b4b15495b385b382b343b1b7818271b451b7417541534121b03210))).map Grid.toRows)
private def box27971_12_gram8_run32 : Option (Grid 12) := box27971_12_gram8_run32Rows.map Grid.ofRows
private theorem box27971_12_gram8_run32_eq : (box27971_12_gram8_run0.bind (run row27971Orientation.signs 32 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b381b3a253b04384b143b1b7818271b45175415341b031321097b894b843b852975287a39571b4b15495b385b382b343b1b7818271b451b7417541534121b03210)) = box27971_12_gram8_run32 := by decide +kernel

private def box27971_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram8_run32.bind (run row27971Orientation.signs 32 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b3))).map Grid.toRows)
private def box27971_12_gram8_run64 : Option (Grid 12) := box27971_12_gram8_run64Rows.map Grid.ofRows
private theorem box27971_12_gram8_run64_eq : (box27971_12_gram8_run32.bind (run row27971Orientation.signs 32 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b3)) = box27971_12_gram8_run64 := by decide +kernel

private def box27971_12_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram8_run64.bind (run row27971Orientation.signs 21 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287))).map Grid.toRows)
private def box27971_12_gram8_run96 : Option (Grid 12) := box27971_12_gram8_run96Rows.map Grid.ofRows
private theorem box27971_12_gram8_run96_eq : (box27971_12_gram8_run64.bind (run row27971Orientation.signs 21 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287)) = box27971_12_gram8_run96 := by decide +kernel

private theorem box27971_12_gram8_run : box27971_12_gram0_right.bind (run row27971Orientation.signs 117 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b381b3a253b04384b143b1b7818271b45175415341b031321097b894b843b852975287a39571b4b15495b385b382b343b1b7818271b451b7417541534121b0321071b4b274b154b04343b1b7819271b451b03197b843b881b471b4b15484b1b781b451b74171b4b154b451b154b451b154b45175b4b154b451b15464b3b781b451) = box27971_12_gram8_run96 :=
  run_from_eq row27971Orientation.signs 32 85 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b381b3a253b04384b143b1b7818271b45175415341b031321097b894b843b852975287a39571b4b15495b385b382b343b1b7818271b451b7417541534121b0321071b4b274b154b04343b1b7819271b451b03197b843b881b471b4b15484b1b781b451b74171b4b154b451b154b451b154b45175b4b154b451b15464b3b781b451 box27971_12_gram8_run0_eq (run_from_eq row27971Orientation.signs 32 53 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b381b3a253b04384b143b1b7818271b45175415341b031321097b894b843b852975287a39571b4b15495b385b382b343b1b7818271b451b7417541534121b03210 box27971_12_gram8_run32_eq (run_from_eq row27971Orientation.signs 32 21 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b3 box27971_12_gram8_run64_eq (box27971_12_gram8_run96_eq)))

private def box27971_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_12_gram8_run96 0 0 1 11 (106417494827708) false).map Grid.toRows)
private def box27971_12_gram8_left : Option (Grid 12) := box27971_12_gram8_leftRows.map Grid.ofRows
private theorem box27971_12_gram8_left_eq : splitChild? row27971Orientation.signs box27971_12_gram8_run96 0 0 1 11 (106417494827708) false = box27971_12_gram8_left := by decide +kernel

private def box27971_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_12_gram8_run96 0 0 1 11 (106417494827708) true).map Grid.toRows)
private def box27971_12_gram8_right : Option (Grid 12) := box27971_12_gram8_rightRows.map Grid.ofRows
private theorem box27971_12_gram8_right_eq : splitChild? row27971Orientation.signs box27971_12_gram8_run96 0 0 1 11 (106417494827708) true = box27971_12_gram8_right := by decide +kernel

private def box27971_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram8_left.bind (run row27971Orientation.signs 32 0x21a9a2b692a5ba84a184a57495b352b1a891a7919781a2819281b2718271b741534121b0a8b95287b2a682a686b471b4ba84a7847584a18485b391b381b3ba53a253915384b153b143b152b132b1b7818271b451b03121b03210))).map Grid.toRows)
private def box27971_12_gram9_run0 : Option (Grid 12) := box27971_12_gram9_run0Rows.map Grid.ofRows
private theorem box27971_12_gram9_run0_eq : (box27971_12_gram8_left.bind (run row27971Orientation.signs 32 0x21a9a2b692a5ba84a184a57495b352b1a891a7919781a2819281b2718271b741534121b0a8b95287b2a682a686b471b4ba84a7847584a18485b391b381b3ba53a253915384b153b143b152b132b1b7818271b451b03121b03210)) = box27971_12_gram9_run0 := by decide +kernel

private def box27971_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram9_run0.bind (run row27971Orientation.signs 13 0x21a9a2b692a5ba84a184a57495b352b1a891a7919781a2819281))).map Grid.toRows)
private def box27971_12_gram9_run32 : Option (Grid 12) := box27971_12_gram9_run32Rows.map Grid.ofRows
private theorem box27971_12_gram9_run32_eq : (box27971_12_gram9_run0.bind (run row27971Orientation.signs 13 0x21a9a2b692a5ba84a184a57495b352b1a891a7919781a2819281)) = box27971_12_gram9_run32 := by decide +kernel

private theorem box27971_12_gram9_run : box27971_12_gram8_left.bind (run row27971Orientation.signs 45 0x21a9a2b692a5ba84a184a57495b352b1a891a7919781a2819281b2718271b741534121b0a8b95287b2a682a686b471b4ba84a7847584a18485b391b381b3ba53a253915384b153b143b152b132b1b7818271b451b03121b03210) = box27971_12_gram9_run32 :=
  run_from_eq row27971Orientation.signs 32 13 0x21a9a2b692a5ba84a184a57495b352b1a891a7919781a2819281b2718271b741534121b0a8b95287b2a682a686b471b4ba84a7847584a18485b391b381b3ba53a253915384b153b143b152b132b1b7818271b451b03121b03210 box27971_12_gram9_run0_eq (box27971_12_gram9_run32_eq)

def box27971_12_gram9 : Tree 12 := .close 45 0x21a9a2b692a5ba84a184a57495b352b1a891a7919781a2819281b2718271b741534121b0a8b95287b2a682a686b471b4ba84a7847584a18485b391b381b3ba53a253915384b153b143b152b132b1b7818271b451b03121b03210
private theorem box27971_12_gram9_checked : box27971_12_gram9.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27971_12_gram9_run (by decide +kernel)

private def box27971_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_12_gram8_right.bind (run row27971Orientation.signs 3 0xb154b481b451))).map Grid.toRows)
private def box27971_12_gram10_run0 : Option (Grid 12) := box27971_12_gram10_run0Rows.map Grid.ofRows
private theorem box27971_12_gram10_run0_eq : (box27971_12_gram8_right.bind (run row27971Orientation.signs 3 0xb154b481b451)) = box27971_12_gram10_run0 := by decide +kernel

private theorem box27971_12_gram10_run : box27971_12_gram8_right.bind (run row27971Orientation.signs 3 0xb154b481b451) = box27971_12_gram10_run0 :=
  box27971_12_gram10_run0_eq

def box27971_12_gram10 : Tree 12 := .close 3 0xb154b481b451
private theorem box27971_12_gram10_checked : box27971_12_gram10.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27971_12_gram10_run (by decide +kernel)

def box27971_12_gram8 : Tree 12 := .split 117 0x64a85287b2a6a39571b4ba8495b385b3a253b04384b152b1b7818271b45175415341b03121b043b85287b2a6a39571b4ba84b15495b385b3a253b04384b143b1b7818271b45175415341b031321043b821b052975287b2a692a6a39596b471b4ba84b15495b385b382b381b3a253b04384b143b1b7818271b45175415341b031321097b894b843b852975287a39571b4b15495b385b382b343b1b7818271b451b7417541534121b0321071b4b274b154b04343b1b7819271b451b03197b843b881b471b4b15484b1b781b451b74171b4b154b451b154b451b154b45175b4b154b451b15464b3b781b451 1 11 (106417494827708) box27971_12_gram9 box27971_12_gram10
private theorem box27971_12_gram8_checked : box27971_12_gram8.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27971_12_gram8_run box27971_12_gram8_left_eq box27971_12_gram8_right_eq box27971_12_gram9_checked box27971_12_gram10_checked

def box27971_12_gram0 : Tree 12 := .split 5 0x213063b861b88593b093 1 11 (93911658186324) box27971_12_gram1 box27971_12_gram8
private theorem box27971_12_gram0_checked : box27971_12_gram0.checkToFrom row27971Orientation.signs (fun _ => false) box27971_12_start = true :=
  Tree.checkToFrom_split_eq box27971_12_gram0_run box27971_12_gram0_left_eq box27971_12_gram0_right_eq box27971_12_gram1_checked box27971_12_gram8_checked

def box27971_12 : CoherenceTree 12 := .box box27971_12_gram0

theorem box27971_12_checked : box27971_12.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27971Pattern) (s := row27971Orientation.signs) (cuts := row27971Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27971_12_gram0)
    box27971_12_start_eq box27971_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
