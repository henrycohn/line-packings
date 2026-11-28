module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27971 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27971_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27971Pattern row27971Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27971_11_start : Option (Grid 12) := box27971_11_startRows.map Grid.ofRows
private theorem box27971_11_start_eq : (some (angleStart row27971Pattern row27971Cuts (208959985835573, 209329421742506))) = box27971_11_start := by decide +kernel

private def box27971_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_start.bind (run row27971Orientation.signs 8 0x61b32130321063b8b2868593b0938271))).map Grid.toRows)
private def box27971_11_gram0_run0 : Option (Grid 12) := box27971_11_gram0_run0Rows.map Grid.ofRows
private theorem box27971_11_gram0_run0_eq : (box27971_11_start.bind (run row27971Orientation.signs 8 0x61b32130321063b8b2868593b0938271)) = box27971_11_gram0_run0 := by decide +kernel

private theorem box27971_11_gram0_run : box27971_11_start.bind (run row27971Orientation.signs 8 0x61b32130321063b8b2868593b0938271) = box27971_11_gram0_run0 :=
  box27971_11_gram0_run0_eq

private def box27971_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_11_gram0_run0 0 0 1 11 (94065559810084) false).map Grid.toRows)
private def box27971_11_gram0_left : Option (Grid 12) := box27971_11_gram0_leftRows.map Grid.ofRows
private theorem box27971_11_gram0_left_eq : splitChild? row27971Orientation.signs box27971_11_gram0_run0 0 0 1 11 (94065559810084) false = box27971_11_gram0_left := by decide +kernel

private def box27971_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_11_gram0_run0 0 0 1 11 (94065559810084) true).map Grid.toRows)
private def box27971_11_gram0_right : Option (Grid 12) := box27971_11_gram0_rightRows.map Grid.ofRows
private theorem box27971_11_gram0_right_eq : splitChild? row27971Orientation.signs box27971_11_gram0_run0 0 0 1 11 (94065559810084) true = box27971_11_gram0_right := by decide +kernel

private def box27971_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27971_11_gram1_run0 : Option (Grid 12) := box27971_11_gram1_run0Rows.map Grid.ofRows
private theorem box27971_11_gram1_run0_eq : (box27971_11_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3)) = box27971_11_gram1_run0 := by decide +kernel

private theorem box27971_11_gram1_run : box27971_11_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3) = box27971_11_gram1_run0 :=
  box27971_11_gram1_run0_eq

private def box27971_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_11_gram1_run0 0 0 1 11 (61421961034397) false).map Grid.toRows)
private def box27971_11_gram1_left : Option (Grid 12) := box27971_11_gram1_leftRows.map Grid.ofRows
private theorem box27971_11_gram1_left_eq : splitChild? row27971Orientation.signs box27971_11_gram1_run0 0 0 1 11 (61421961034397) false = box27971_11_gram1_left := by decide +kernel

private def box27971_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_11_gram1_run0 0 0 1 11 (61421961034397) true).map Grid.toRows)
private def box27971_11_gram1_right : Option (Grid 12) := box27971_11_gram1_rightRows.map Grid.ofRows
private theorem box27971_11_gram1_right_eq : splitChild? row27971Orientation.signs box27971_11_gram1_run0 0 0 1 11 (61421961034397) true = box27971_11_gram1_right := by decide +kernel

private def box27971_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram1_left.bind (run row27971Orientation.signs 32 0xb26363b26372763232b17681b261b2317621618021306320321073b832b671b460b2b261b23121306320321032b1b781b2612130321032b1b261218071b482b3b45343b132b1b781b2612180b210321082b3b45343b13280218082b360818031b210321061a88193439161b021b0b210a19591b380b376b1b781b451b031))).map Grid.toRows)
private def box27971_11_gram2_run0 : Option (Grid 12) := box27971_11_gram2_run0Rows.map Grid.ofRows
private theorem box27971_11_gram2_run0_eq : (box27971_11_gram1_left.bind (run row27971Orientation.signs 32 0xb26363b26372763232b17681b261b2317621618021306320321073b832b671b460b2b261b23121306320321032b1b781b2612130321032b1b261218071b482b3b45343b132b1b781b2612180b210321082b3b45343b13280218082b360818031b210321061a88193439161b021b0b210a19591b380b376b1b781b451b031)) = box27971_11_gram2_run0 := by decide +kernel

private def box27971_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram2_run0.bind (run row27971Orientation.signs 31 0xb26363b26372763232b17681b261b2317621618021306320321073b832b671b460b2b261b23121306320321032b1b781b2612130321032b1b261218071b4))).map Grid.toRows)
private def box27971_11_gram2_run32 : Option (Grid 12) := box27971_11_gram2_run32Rows.map Grid.ofRows
private theorem box27971_11_gram2_run32_eq : (box27971_11_gram2_run0.bind (run row27971Orientation.signs 31 0xb26363b26372763232b17681b261b2317621618021306320321073b832b671b460b2b261b23121306320321032b1b781b2612130321032b1b261218071b4)) = box27971_11_gram2_run32 := by decide +kernel

private theorem box27971_11_gram2_run : box27971_11_gram1_left.bind (run row27971Orientation.signs 63 0xb26363b26372763232b17681b261b2317621618021306320321073b832b671b460b2b261b23121306320321032b1b781b2612130321032b1b261218071b482b3b45343b132b1b781b2612180b210321082b3b45343b13280218082b360818031b210321061a88193439161b021b0b210a19591b380b376b1b781b451b031) = box27971_11_gram2_run32 :=
  run_from_eq row27971Orientation.signs 32 31 0xb26363b26372763232b17681b261b2317621618021306320321073b832b671b460b2b261b23121306320321032b1b781b2612130321032b1b261218071b482b3b45343b132b1b781b2612180b210321082b3b45343b13280218082b360818031b210321061a88193439161b021b0b210a19591b380b376b1b781b451b031 box27971_11_gram2_run0_eq (box27971_11_gram2_run32_eq)

def box27971_11_gram2 : Tree 12 := .close 63 0xb26363b26372763232b17681b261b2317621618021306320321073b832b671b460b2b261b23121306320321032b1b781b2612130321032b1b261218071b482b3b45343b132b1b781b2612180b210321082b3b45343b13280218082b360818031b210321061a88193439161b021b0b210a19591b380b376b1b781b451b031
private theorem box27971_11_gram2_checked : box27971_11_gram2.checkToFrom row27971Orientation.signs (fun _ => false) box27971_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27971_11_gram2_run (by decide +kernel)

private def box27971_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram1_right.bind (run row27971Orientation.signs 19 0x82b33210529775b1b781978121b0b27481939271a39575b495b391b353b152b1b781b451b031))).map Grid.toRows)
private def box27971_11_gram3_run0 : Option (Grid 12) := box27971_11_gram3_run0Rows.map Grid.ofRows
private theorem box27971_11_gram3_run0_eq : (box27971_11_gram1_right.bind (run row27971Orientation.signs 19 0x82b33210529775b1b781978121b0b27481939271a39575b495b391b353b152b1b781b451b031)) = box27971_11_gram3_run0 := by decide +kernel

private theorem box27971_11_gram3_run : box27971_11_gram1_right.bind (run row27971Orientation.signs 19 0x82b33210529775b1b781978121b0b27481939271a39575b495b391b353b152b1b781b451b031) = box27971_11_gram3_run0 :=
  box27971_11_gram3_run0_eq

private def box27971_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_11_gram3_run0 0 0 1 11 (77743760422240) false).map Grid.toRows)
private def box27971_11_gram3_left : Option (Grid 12) := box27971_11_gram3_leftRows.map Grid.ofRows
private theorem box27971_11_gram3_left_eq : splitChild? row27971Orientation.signs box27971_11_gram3_run0 0 0 1 11 (77743760422240) false = box27971_11_gram3_left := by decide +kernel

private def box27971_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_11_gram3_run0 0 0 1 11 (77743760422240) true).map Grid.toRows)
private def box27971_11_gram3_right : Option (Grid 12) := box27971_11_gram3_rightRows.map Grid.ofRows
private theorem box27971_11_gram3_right_eq : splitChild? row27971Orientation.signs box27971_11_gram3_run0 0 0 1 11 (77743760422240) true = box27971_11_gram3_right := by decide +kernel

private def box27971_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram3_left.bind (run row27971Orientation.signs 30 0x106363b261b260b2637276b163b132b160b1b781b26161b021b0b210321073b861a8b2a6a194735494b381b3a253ba4375b153b143b1b451b03121b0))).map Grid.toRows)
private def box27971_11_gram4_run0 : Option (Grid 12) := box27971_11_gram4_run0Rows.map Grid.ofRows
private theorem box27971_11_gram4_run0_eq : (box27971_11_gram3_left.bind (run row27971Orientation.signs 30 0x106363b261b260b2637276b163b132b160b1b781b26161b021b0b210321073b861a8b2a6a194735494b381b3a253ba4375b153b143b1b451b03121b0)) = box27971_11_gram4_run0 := by decide +kernel

private theorem box27971_11_gram4_run : box27971_11_gram3_left.bind (run row27971Orientation.signs 30 0x106363b261b260b2637276b163b132b160b1b781b26161b021b0b210321073b861a8b2a6a194735494b381b3a253ba4375b153b143b1b451b03121b0) = box27971_11_gram4_run0 :=
  box27971_11_gram4_run0_eq

def box27971_11_gram4 : Tree 12 := .close 30 0x106363b261b260b2637276b163b132b160b1b781b26161b021b0b210321073b861a8b2a6a194735494b381b3a253ba4375b153b143b1b451b03121b0
private theorem box27971_11_gram4_checked : box27971_11_gram4.checkToFrom row27971Orientation.signs (fun _ => false) box27971_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27971_11_gram4_run (by decide +kernel)

private def box27971_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram3_right.bind (run row27971Orientation.signs 32 0xa53252b132b13210a3b952a9a2b692b6b2a6ba53a253ba43a54352b1968192818271b26152b061b021b0b2105210b2a6a39595b391b381b361b39283a253ba4353b143b150b1b451b031))).map Grid.toRows)
private def box27971_11_gram5_run0 : Option (Grid 12) := box27971_11_gram5_run0Rows.map Grid.ofRows
private theorem box27971_11_gram5_run0_eq : (box27971_11_gram3_right.bind (run row27971Orientation.signs 32 0xa53252b132b13210a3b952a9a2b692b6b2a6ba53a253ba43a54352b1968192818271b26152b061b021b0b2105210b2a6a39595b391b381b361b39283a253ba4353b143b150b1b451b031)) = box27971_11_gram5_run0 := by decide +kernel

private def box27971_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram5_run0.bind (run row27971Orientation.signs 5 0xa53252b132b13210a3b9))).map Grid.toRows)
private def box27971_11_gram5_run32 : Option (Grid 12) := box27971_11_gram5_run32Rows.map Grid.ofRows
private theorem box27971_11_gram5_run32_eq : (box27971_11_gram5_run0.bind (run row27971Orientation.signs 5 0xa53252b132b13210a3b9)) = box27971_11_gram5_run32 := by decide +kernel

private theorem box27971_11_gram5_run : box27971_11_gram3_right.bind (run row27971Orientation.signs 37 0xa53252b132b13210a3b952a9a2b692b6b2a6ba53a253ba43a54352b1968192818271b26152b061b021b0b2105210b2a6a39595b391b381b361b39283a253ba4353b143b150b1b451b031) = box27971_11_gram5_run32 :=
  run_from_eq row27971Orientation.signs 32 5 0xa53252b132b13210a3b952a9a2b692b6b2a6ba53a253ba43a54352b1968192818271b26152b061b021b0b2105210b2a6a39595b391b381b361b39283a253ba4353b143b150b1b451b031 box27971_11_gram5_run0_eq (box27971_11_gram5_run32_eq)

def box27971_11_gram5 : Tree 12 := .close 37 0xa53252b132b13210a3b952a9a2b692b6b2a6ba53a253ba43a54352b1968192818271b26152b061b021b0b2105210b2a6a39595b391b381b361b39283a253ba4353b143b150b1b451b031
private theorem box27971_11_gram5_checked : box27971_11_gram5.checkToFrom row27971Orientation.signs (fun _ => false) box27971_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box27971_11_gram5_run (by decide +kernel)

def box27971_11_gram3 : Tree 12 := .split 19 0x82b33210529775b1b781978121b0b27481939271a39575b495b391b353b152b1b781b451b031 1 11 (77743760422240) box27971_11_gram4 box27971_11_gram5
private theorem box27971_11_gram3_checked : box27971_11_gram3.checkToFrom row27971Orientation.signs (fun _ => false) box27971_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27971_11_gram3_run box27971_11_gram3_left_eq box27971_11_gram3_right_eq box27971_11_gram4_checked box27971_11_gram5_checked

def box27971_11_gram1 : Tree 12 := .split 2 0x91b881b3 1 11 (61421961034397) box27971_11_gram2 box27971_11_gram3
private theorem box27971_11_gram1_checked : box27971_11_gram1.checkToFrom row27971Orientation.signs (fun _ => false) box27971_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27971_11_gram1_run box27971_11_gram1_left_eq box27971_11_gram1_right_eq box27971_11_gram2_checked box27971_11_gram3_checked

private def box27971_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram0_right.bind (run row27971Orientation.signs 32 0x64a8b2a6a395ba8495b3a25384b15341b031321043b8529743b1b451754121b05287b2a6a39571b4ba84b15495b385b3a25384b192718271321097b8b451b74175415341b03121b043b85287a39571b4b15495b385b343b1b7818271b45175415341b03171b4b15482b343b1b781b451321043b871b4b274b154b451b154b043b781b45143b875b471b4b154b451b15464b3b451b154b781b451))).map Grid.toRows)
private def box27971_11_gram6_run0 : Option (Grid 12) := box27971_11_gram6_run0Rows.map Grid.ofRows
private theorem box27971_11_gram6_run0_eq : (box27971_11_gram0_right.bind (run row27971Orientation.signs 32 0x64a8b2a6a395ba8495b3a25384b15341b031321043b8529743b1b451754121b05287b2a6a39571b4ba84b15495b385b3a25384b192718271321097b8b451b74175415341b03121b043b85287a39571b4b15495b385b343b1b7818271b45175415341b03171b4b15482b343b1b781b451321043b871b4b274b154b451b154b043b781b45143b875b471b4b154b451b15464b3b451b154b781b451)) = box27971_11_gram6_run0 := by decide +kernel

private def box27971_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram6_run0.bind (run row27971Orientation.signs 32 0x64a8b2a6a395ba8495b3a25384b15341b031321043b8529743b1b451754121b05287b2a6a39571b4ba84b15495b385b3a25384b192718271321097b8b451b74175415341b03121b043b85287a39571b4b15495b385b343b1b781))).map Grid.toRows)
private def box27971_11_gram6_run32 : Option (Grid 12) := box27971_11_gram6_run32Rows.map Grid.ofRows
private theorem box27971_11_gram6_run32_eq : (box27971_11_gram6_run0.bind (run row27971Orientation.signs 32 0x64a8b2a6a395ba8495b3a25384b15341b031321043b8529743b1b451754121b05287b2a6a39571b4ba84b15495b385b3a25384b192718271321097b8b451b74175415341b03121b043b85287a39571b4b15495b385b343b1b781)) = box27971_11_gram6_run32 := by decide +kernel

private def box27971_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram6_run32.bind (run row27971Orientation.signs 13 0x64a8b2a6a395ba8495b3a25384b15341b031321043b8529743b1))).map Grid.toRows)
private def box27971_11_gram6_run64 : Option (Grid 12) := box27971_11_gram6_run64Rows.map Grid.ofRows
private theorem box27971_11_gram6_run64_eq : (box27971_11_gram6_run32.bind (run row27971Orientation.signs 13 0x64a8b2a6a395ba8495b3a25384b15341b031321043b8529743b1)) = box27971_11_gram6_run64 := by decide +kernel

private theorem box27971_11_gram6_run : box27971_11_gram0_right.bind (run row27971Orientation.signs 77 0x64a8b2a6a395ba8495b3a25384b15341b031321043b8529743b1b451754121b05287b2a6a39571b4ba84b15495b385b3a25384b192718271321097b8b451b74175415341b03121b043b85287a39571b4b15495b385b343b1b7818271b45175415341b03171b4b15482b343b1b781b451321043b871b4b274b154b451b154b043b781b45143b875b471b4b154b451b15464b3b451b154b781b451) = box27971_11_gram6_run64 :=
  run_from_eq row27971Orientation.signs 32 45 0x64a8b2a6a395ba8495b3a25384b15341b031321043b8529743b1b451754121b05287b2a6a39571b4ba84b15495b385b3a25384b192718271321097b8b451b74175415341b03121b043b85287a39571b4b15495b385b343b1b7818271b45175415341b03171b4b15482b343b1b781b451321043b871b4b274b154b451b154b043b781b45143b875b471b4b154b451b15464b3b451b154b781b451 box27971_11_gram6_run0_eq (run_from_eq row27971Orientation.signs 32 13 0x64a8b2a6a395ba8495b3a25384b15341b031321043b8529743b1b451754121b05287b2a6a39571b4ba84b15495b385b3a25384b192718271321097b8b451b74175415341b03121b043b85287a39571b4b15495b385b343b1b781 box27971_11_gram6_run32_eq (box27971_11_gram6_run64_eq))

private def box27971_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_11_gram6_run64 0 0 1 11 (105454345733234) false).map Grid.toRows)
private def box27971_11_gram6_left : Option (Grid 12) := box27971_11_gram6_leftRows.map Grid.ofRows
private theorem box27971_11_gram6_left_eq : splitChild? row27971Orientation.signs box27971_11_gram6_run64 0 0 1 11 (105454345733234) false = box27971_11_gram6_left := by decide +kernel

private def box27971_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_11_gram6_run64 0 0 1 11 (105454345733234) true).map Grid.toRows)
private def box27971_11_gram6_right : Option (Grid 12) := box27971_11_gram6_rightRows.map Grid.ofRows
private theorem box27971_11_gram6_right_eq : splitChild? row27971Orientation.signs box27971_11_gram6_run64 0 0 1 11 (105454345733234) true = box27971_11_gram6_right := by decide +kernel

private def box27971_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram6_left.bind (run row27971Orientation.signs 26 0x10b3b162b062b281827161b021b061a8b2a682a686b460b4a18481b3ba53a253ba4384b153b143b152b132b140b1b451b03121b0))).map Grid.toRows)
private def box27971_11_gram7_run0 : Option (Grid 12) := box27971_11_gram7_run0Rows.map Grid.ofRows
private theorem box27971_11_gram7_run0_eq : (box27971_11_gram6_left.bind (run row27971Orientation.signs 26 0x10b3b162b062b281827161b021b061a8b2a682a686b460b4a18481b3ba53a253ba4384b153b143b152b132b140b1b451b03121b0)) = box27971_11_gram7_run0 := by decide +kernel

private theorem box27971_11_gram7_run : box27971_11_gram6_left.bind (run row27971Orientation.signs 26 0x10b3b162b062b281827161b021b061a8b2a682a686b460b4a18481b3ba53a253ba4384b153b143b152b132b140b1b451b03121b0) = box27971_11_gram7_run0 :=
  box27971_11_gram7_run0_eq

def box27971_11_gram7 : Tree 12 := .close 26 0x10b3b162b062b281827161b021b061a8b2a682a686b460b4a18481b3ba53a253ba4384b153b143b152b132b140b1b451b03121b0
private theorem box27971_11_gram7_checked : box27971_11_gram7.checkToFrom row27971Orientation.signs (fun _ => false) box27971_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27971_11_gram7_run (by decide +kernel)

private def box27971_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_11_gram6_right.bind (run row27971Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27971_11_gram8_run0 : Option (Grid 12) := box27971_11_gram8_run0Rows.map Grid.ofRows
private theorem box27971_11_gram8_run0_eq : (box27971_11_gram6_right.bind (run row27971Orientation.signs 1 0x41b5)) = box27971_11_gram8_run0 := by decide +kernel

private theorem box27971_11_gram8_run : box27971_11_gram6_right.bind (run row27971Orientation.signs 1 0x41b5) = box27971_11_gram8_run0 :=
  box27971_11_gram8_run0_eq

def box27971_11_gram8 : Tree 12 := .close 1 0x41b5
private theorem box27971_11_gram8_checked : box27971_11_gram8.checkToFrom row27971Orientation.signs (fun _ => false) box27971_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27971_11_gram8_run (by decide +kernel)

def box27971_11_gram6 : Tree 12 := .split 77 0x64a8b2a6a395ba8495b3a25384b15341b031321043b8529743b1b451754121b05287b2a6a39571b4ba84b15495b385b3a25384b192718271321097b8b451b74175415341b03121b043b85287a39571b4b15495b385b343b1b7818271b45175415341b03171b4b15482b343b1b781b451321043b871b4b274b154b451b154b043b781b45143b875b471b4b154b451b15464b3b451b154b781b451 1 11 (105454345733234) box27971_11_gram7 box27971_11_gram8
private theorem box27971_11_gram6_checked : box27971_11_gram6.checkToFrom row27971Orientation.signs (fun _ => false) box27971_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27971_11_gram6_run box27971_11_gram6_left_eq box27971_11_gram6_right_eq box27971_11_gram7_checked box27971_11_gram8_checked

def box27971_11_gram0 : Tree 12 := .split 8 0x61b32130321063b8b2868593b0938271 1 11 (94065559810084) box27971_11_gram1 box27971_11_gram6
private theorem box27971_11_gram0_checked : box27971_11_gram0.checkToFrom row27971Orientation.signs (fun _ => false) box27971_11_start = true :=
  Tree.checkToFrom_split_eq box27971_11_gram0_run box27971_11_gram0_left_eq box27971_11_gram0_right_eq box27971_11_gram1_checked box27971_11_gram6_checked

def box27971_11 : CoherenceTree 12 := .box box27971_11_gram0

theorem box27971_11_checked : box27971_11.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27971Pattern) (s := row27971Orientation.signs) (cuts := row27971Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27971_11_gram0)
    box27971_11_start_eq box27971_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
