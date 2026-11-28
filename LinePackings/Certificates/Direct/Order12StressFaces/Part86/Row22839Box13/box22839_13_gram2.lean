module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

/-! # Gram checks for row 22839 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram1_left.bind (run row22839Orientation.signs 32 0x5041403143a2423121303210a273215343a2a34121303210a154a2732153a341423121303210a574a1542153753221303210a5742153753221303210a2874375a7434351))).map Grid.toRows)
private def box22839_13_gram2_run0 : Option (Grid 12) := box22839_13_gram2_run0Rows.map Grid.ofRows
private theorem box22839_13_gram2_run0_eq : (box22839_13_gram1_left.bind (run row22839Orientation.signs 32 0x5041403143a2423121303210a273215343a2a34121303210a154a2732153a341423121303210a574a1542153753221303210a5742153753221303210a2874375a7434351)) = box22839_13_gram2_run0 := by decide +kernel

private def box22839_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram2_run0.bind (run row22839Orientation.signs 2 0x50414031))).map Grid.toRows)
private def box22839_13_gram2_run32 : Option (Grid 12) := box22839_13_gram2_run32Rows.map Grid.ofRows
private theorem box22839_13_gram2_run32_eq : (box22839_13_gram2_run0.bind (run row22839Orientation.signs 2 0x50414031)) = box22839_13_gram2_run32 := by decide +kernel

private theorem box22839_13_gram2_run : box22839_13_gram1_left.bind (run row22839Orientation.signs 34 0x5041403143a2423121303210a273215343a2a34121303210a154a2732153a341423121303210a574a1542153753221303210a5742153753221303210a2874375a7434351) = box22839_13_gram2_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x5041403143a2423121303210a273215343a2a34121303210a154a2732153a341423121303210a574a1542153753221303210a5742153753221303210a2874375a7434351 box22839_13_gram2_run0_eq (box22839_13_gram2_run32_eq)

private def box22839_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram2_run32 0 0 0 5 (177763266391302) false).map Grid.toRows)
private def box22839_13_gram2_left : Option (Grid 12) := box22839_13_gram2_leftRows.map Grid.ofRows
private theorem box22839_13_gram2_left_eq : splitChild? row22839Orientation.signs box22839_13_gram2_run32 0 0 0 5 (177763266391302) false = box22839_13_gram2_left := by decide +kernel

private def box22839_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram2_run32 0 0 0 5 (177763266391302) true).map Grid.toRows)
private def box22839_13_gram2_right : Option (Grid 12) := box22839_13_gram2_rightRows.map Grid.ofRows
private theorem box22839_13_gram2_right_eq : splitChild? row22839Orientation.signs box22839_13_gram2_run32 0 0 0 5 (177763266391302) true = box22839_13_gram2_right := by decide +kernel

private def box22839_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram2_left.bind (run row22839Orientation.signs 13 0x5041403143a7738573a4a354a573a74375327351435185315310))).map Grid.toRows)
private def box22839_13_gram3_run0 : Option (Grid 12) := box22839_13_gram3_run0Rows.map Grid.ofRows
private theorem box22839_13_gram3_run0_eq : (box22839_13_gram2_left.bind (run row22839Orientation.signs 13 0x5041403143a7738573a4a354a573a74375327351435185315310)) = box22839_13_gram3_run0 := by decide +kernel

private theorem box22839_13_gram3_run : box22839_13_gram2_left.bind (run row22839Orientation.signs 13 0x5041403143a7738573a4a354a573a74375327351435185315310) = box22839_13_gram3_run0 :=
  box22839_13_gram3_run0_eq

def box22839_13_gram3 : Tree 12 := .close 13 0x5041403143a7738573a4a354a573a74375327351435185315310
private theorem box22839_13_gram3_checked : box22839_13_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram3_run (by decide +kernel)

private theorem box22839_13_gram4_run : box22839_13_gram2_right.bind (run row22839Orientation.signs 0 0x0) = box22839_13_gram2_right :=
  run_from_zero row22839Orientation.signs 0 box22839_13_gram2_right

private def box22839_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram2_right 0 0 4 5 (52046204814092) false).map Grid.toRows)
private def box22839_13_gram4_left : Option (Grid 12) := box22839_13_gram4_leftRows.map Grid.ofRows
private theorem box22839_13_gram4_left_eq : splitChild? row22839Orientation.signs box22839_13_gram2_right 0 0 4 5 (52046204814092) false = box22839_13_gram4_left := by decide +kernel

private def box22839_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram2_right 0 0 4 5 (52046204814092) true).map Grid.toRows)
private def box22839_13_gram4_right : Option (Grid 12) := box22839_13_gram4_rightRows.map Grid.ofRows
private theorem box22839_13_gram4_right_eq : splitChild? row22839Orientation.signs box22839_13_gram2_right 0 0 4 5 (52046204814092) true = box22839_13_gram4_right := by decide +kernel

private def box22839_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_13_gram5_run0 : Option (Grid 12) := box22839_13_gram5_run0Rows.map Grid.ofRows
private theorem box22839_13_gram5_run0_eq : (box22839_13_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_13_gram5_run0 := by decide +kernel

private theorem box22839_13_gram5_run : box22839_13_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_13_gram5_run0 :=
  box22839_13_gram5_run0_eq

def box22839_13_gram5 : Tree 12 := .close 2 0xa7434351
private theorem box22839_13_gram5_checked : box22839_13_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram5_run (by decide +kernel)

private def box22839_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram4_right.bind (run row22839Orientation.signs 6 0xa273a3416490b154a154a574))).map Grid.toRows)
private def box22839_13_gram6_run0 : Option (Grid 12) := box22839_13_gram6_run0Rows.map Grid.ofRows
private theorem box22839_13_gram6_run0_eq : (box22839_13_gram4_right.bind (run row22839Orientation.signs 6 0xa273a3416490b154a154a574)) = box22839_13_gram6_run0 := by decide +kernel

private theorem box22839_13_gram6_run : box22839_13_gram4_right.bind (run row22839Orientation.signs 6 0xa273a3416490b154a154a574) = box22839_13_gram6_run0 :=
  box22839_13_gram6_run0_eq

private def box22839_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram6_run0 0 0 0 5 (193361626113437) false).map Grid.toRows)
private def box22839_13_gram6_left : Option (Grid 12) := box22839_13_gram6_leftRows.map Grid.ofRows
private theorem box22839_13_gram6_left_eq : splitChild? row22839Orientation.signs box22839_13_gram6_run0 0 0 0 5 (193361626113437) false = box22839_13_gram6_left := by decide +kernel

private def box22839_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram6_run0 0 0 0 5 (193361626113437) true).map Grid.toRows)
private def box22839_13_gram6_right : Option (Grid 12) := box22839_13_gram6_rightRows.map Grid.ofRows
private theorem box22839_13_gram6_right_eq : splitChild? row22839Orientation.signs box22839_13_gram6_run0 0 0 0 5 (193361626113437) true = box22839_13_gram6_right := by decide +kernel

private def box22839_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram6_left.bind (run row22839Orientation.signs 32 0x64b5b475b7a4b7546490b4606540b4a5a574b054b7a360527532a541a3414031649065403210b4a54375a574b3547354a193a743914343a26052753273514351b051423142503250215065405310))).map Grid.toRows)
private def box22839_13_gram7_run0 : Option (Grid 12) := box22839_13_gram7_run0Rows.map Grid.ofRows
private theorem box22839_13_gram7_run0_eq : (box22839_13_gram6_left.bind (run row22839Orientation.signs 32 0x64b5b475b7a4b7546490b4606540b4a5a574b054b7a360527532a541a3414031649065403210b4a54375a574b3547354a193a743914343a26052753273514351b051423142503250215065405310)) = box22839_13_gram7_run0 := by decide +kernel

private def box22839_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram7_run0.bind (run row22839Orientation.signs 7 0x64b5b475b7a4b7546490b4606540))).map Grid.toRows)
private def box22839_13_gram7_run32 : Option (Grid 12) := box22839_13_gram7_run32Rows.map Grid.ofRows
private theorem box22839_13_gram7_run32_eq : (box22839_13_gram7_run0.bind (run row22839Orientation.signs 7 0x64b5b475b7a4b7546490b4606540)) = box22839_13_gram7_run32 := by decide +kernel

private theorem box22839_13_gram7_run : box22839_13_gram6_left.bind (run row22839Orientation.signs 39 0x64b5b475b7a4b7546490b4606540b4a5a574b054b7a360527532a541a3414031649065403210b4a54375a574b3547354a193a743914343a26052753273514351b051423142503250215065405310) = box22839_13_gram7_run32 :=
  run_from_eq row22839Orientation.signs 32 7 0x64b5b475b7a4b7546490b4606540b4a5a574b054b7a360527532a541a3414031649065403210b4a54375a574b3547354a193a743914343a26052753273514351b051423142503250215065405310 box22839_13_gram7_run0_eq (box22839_13_gram7_run32_eq)

def box22839_13_gram7 : Tree 12 := .close 39 0x64b5b475b7a4b7546490b4606540b4a5a574b054b7a360527532a541a3414031649065403210b4a54375a574b3547354a193a743914343a26052753273514351b051423142503250215065405310
private theorem box22839_13_gram7_checked : box22839_13_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram7_run (by decide +kernel)

private def box22839_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram6_right.bind (run row22839Orientation.signs 32 0x54baa5747532b460321054baa5747354b0544031b4a06490b460b054a0542153a04343a2605275324031649065403210b4a5a574a273215343a2b06260527532a54142314031649065403210b2657354a193a2732153914343a26052753242313250215065405310))).map Grid.toRows)
private def box22839_13_gram8_run0 : Option (Grid 12) := box22839_13_gram8_run0Rows.map Grid.ofRows
private theorem box22839_13_gram8_run0_eq : (box22839_13_gram6_right.bind (run row22839Orientation.signs 32 0x54baa5747532b460321054baa5747354b0544031b4a06490b460b054a0542153a04343a2605275324031649065403210b4a5a574a273215343a2b06260527532a54142314031649065403210b2657354a193a2732153914343a26052753242313250215065405310)) = box22839_13_gram8_run0 := by decide +kernel

private def box22839_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram8_run0.bind (run row22839Orientation.signs 20 0x54baa5747532b460321054baa5747354b0544031b4a06490b460b054a0542153a04343a260527532))).map Grid.toRows)
private def box22839_13_gram8_run32 : Option (Grid 12) := box22839_13_gram8_run32Rows.map Grid.ofRows
private theorem box22839_13_gram8_run32_eq : (box22839_13_gram8_run0.bind (run row22839Orientation.signs 20 0x54baa5747532b460321054baa5747354b0544031b4a06490b460b054a0542153a04343a260527532)) = box22839_13_gram8_run32 := by decide +kernel

private theorem box22839_13_gram8_run : box22839_13_gram6_right.bind (run row22839Orientation.signs 52 0x54baa5747532b460321054baa5747354b0544031b4a06490b460b054a0542153a04343a2605275324031649065403210b4a5a574a273215343a2b06260527532a54142314031649065403210b2657354a193a2732153914343a26052753242313250215065405310) = box22839_13_gram8_run32 :=
  run_from_eq row22839Orientation.signs 32 20 0x54baa5747532b460321054baa5747354b0544031b4a06490b460b054a0542153a04343a2605275324031649065403210b4a5a574a273215343a2b06260527532a54142314031649065403210b2657354a193a2732153914343a26052753242313250215065405310 box22839_13_gram8_run0_eq (box22839_13_gram8_run32_eq)

def box22839_13_gram8 : Tree 12 := .close 52 0x54baa5747532b460321054baa5747354b0544031b4a06490b460b054a0542153a04343a2605275324031649065403210b4a5a574a273215343a2b06260527532a54142314031649065403210b2657354a193a2732153914343a26052753242313250215065405310
private theorem box22839_13_gram8_checked : box22839_13_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram8_run (by decide +kernel)

def box22839_13_gram6 : Tree 12 := .split 6 0xa273a3416490b154a154a574 0 5 (193361626113437) box22839_13_gram7 box22839_13_gram8
private theorem box22839_13_gram6_checked : box22839_13_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram6_run box22839_13_gram6_left_eq box22839_13_gram6_right_eq box22839_13_gram7_checked box22839_13_gram8_checked

def box22839_13_gram4 : Tree 12 := .split 0 0x0 4 5 (52046204814092) box22839_13_gram5 box22839_13_gram6
private theorem box22839_13_gram4_checked : box22839_13_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram4_run box22839_13_gram4_left_eq box22839_13_gram4_right_eq box22839_13_gram5_checked box22839_13_gram6_checked

def box22839_13_gram2 : Tree 12 := .split 34 0x5041403143a2423121303210a273215343a2a34121303210a154a2732153a341423121303210a574a1542153753221303210a5742153753221303210a2874375a7434351 0 5 (177763266391302) box22839_13_gram3 box22839_13_gram4
theorem box22839_13_gram2_checked : box22839_13_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram2_run box22839_13_gram2_left_eq box22839_13_gram2_right_eq box22839_13_gram3_checked box22839_13_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
