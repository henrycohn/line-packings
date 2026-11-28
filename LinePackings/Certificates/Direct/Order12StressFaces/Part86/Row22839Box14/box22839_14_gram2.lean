module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds

/-! # Gram checks for row 22839 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram1_left.bind (run row22839Orientation.signs 16 0x5031537171a4a193914343a2a273a34142313210a1542153a287a574a7434351))).map Grid.toRows)
private def box22839_14_gram2_run0 : Option (Grid 12) := box22839_14_gram2_run0Rows.map Grid.ofRows
private theorem box22839_14_gram2_run0_eq : (box22839_14_gram1_left.bind (run row22839Orientation.signs 16 0x5031537171a4a193914343a2a273a34142313210a1542153a287a574a7434351)) = box22839_14_gram2_run0 := by decide +kernel

private theorem box22839_14_gram2_run : box22839_14_gram1_left.bind (run row22839Orientation.signs 16 0x5031537171a4a193914343a2a273a34142313210a1542153a287a574a7434351) = box22839_14_gram2_run0 :=
  box22839_14_gram2_run0_eq

private def box22839_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram2_run0 0 0 0 5 (181346249952166) false).map Grid.toRows)
private def box22839_14_gram2_left : Option (Grid 12) := box22839_14_gram2_leftRows.map Grid.ofRows
private theorem box22839_14_gram2_left_eq : splitChild? row22839Orientation.signs box22839_14_gram2_run0 0 0 0 5 (181346249952166) false = box22839_14_gram2_left := by decide +kernel

private def box22839_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram2_run0 0 0 0 5 (181346249952166) true).map Grid.toRows)
private def box22839_14_gram2_right : Option (Grid 12) := box22839_14_gram2_rightRows.map Grid.ofRows
private theorem box22839_14_gram2_right_eq : splitChild? row22839Orientation.signs box22839_14_gram2_run0 0 0 0 5 (181346249952166) true = box22839_14_gram2_right := by decide +kernel

private def box22839_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram2_left.bind (run row22839Orientation.signs 3 0xa74343515310))).map Grid.toRows)
private def box22839_14_gram3_run0 : Option (Grid 12) := box22839_14_gram3_run0Rows.map Grid.ofRows
private theorem box22839_14_gram3_run0_eq : (box22839_14_gram2_left.bind (run row22839Orientation.signs 3 0xa74343515310)) = box22839_14_gram3_run0 := by decide +kernel

private theorem box22839_14_gram3_run : box22839_14_gram2_left.bind (run row22839Orientation.signs 3 0xa74343515310) = box22839_14_gram3_run0 :=
  box22839_14_gram3_run0_eq

def box22839_14_gram3 : Tree 12 := .close 3 0xa74343515310
private theorem box22839_14_gram3_checked : box22839_14_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram3_run (by decide +kernel)

private def box22839_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram2_right.bind (run row22839Orientation.signs 15 0x215321303210a574a2732153213032102153753221303210215321305310))).map Grid.toRows)
private def box22839_14_gram4_run0 : Option (Grid 12) := box22839_14_gram4_run0Rows.map Grid.ofRows
private theorem box22839_14_gram4_run0_eq : (box22839_14_gram2_right.bind (run row22839Orientation.signs 15 0x215321303210a574a2732153213032102153753221303210215321305310)) = box22839_14_gram4_run0 := by decide +kernel

private theorem box22839_14_gram4_run : box22839_14_gram2_right.bind (run row22839Orientation.signs 15 0x215321303210a574a2732153213032102153753221303210215321305310) = box22839_14_gram4_run0 :=
  box22839_14_gram4_run0_eq

private def box22839_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram4_run0 0 0 4 5 (52489827515111) false).map Grid.toRows)
private def box22839_14_gram4_left : Option (Grid 12) := box22839_14_gram4_leftRows.map Grid.ofRows
private theorem box22839_14_gram4_left_eq : splitChild? row22839Orientation.signs box22839_14_gram4_run0 0 0 4 5 (52489827515111) false = box22839_14_gram4_left := by decide +kernel

private def box22839_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram4_run0 0 0 4 5 (52489827515111) true).map Grid.toRows)
private def box22839_14_gram4_right : Option (Grid 12) := box22839_14_gram4_rightRows.map Grid.ofRows
private theorem box22839_14_gram4_right_eq : splitChild? row22839Orientation.signs box22839_14_gram4_run0 0 0 4 5 (52489827515111) true = box22839_14_gram4_right := by decide +kernel

private def box22839_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram4_left.bind (run row22839Orientation.signs 4 0xa54343a243514231))).map Grid.toRows)
private def box22839_14_gram5_run0 : Option (Grid 12) := box22839_14_gram5_run0Rows.map Grid.ofRows
private theorem box22839_14_gram5_run0_eq : (box22839_14_gram4_left.bind (run row22839Orientation.signs 4 0xa54343a243514231)) = box22839_14_gram5_run0 := by decide +kernel

private theorem box22839_14_gram5_run : box22839_14_gram4_left.bind (run row22839Orientation.signs 4 0xa54343a243514231) = box22839_14_gram5_run0 :=
  box22839_14_gram5_run0_eq

def box22839_14_gram5 : Tree 12 := .close 4 0xa54343a243514231
private theorem box22839_14_gram5_checked : box22839_14_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram5_run (by decide +kernel)

private def box22839_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram4_right.bind (run row22839Orientation.signs 32 0xb4a5b0546052a54140316490b4606540b4a5b054a193a273914343a2a541a341423140316490b4a5a15442a3a193a273914343a2a541a3414231a574a15442a3a193a273914343a27532a3414231a5747354a154a2737532a34140314375a5747354a1547532b051a5747354b15421303210))).map Grid.toRows)
private def box22839_14_gram6_run0 : Option (Grid 12) := box22839_14_gram6_run0Rows.map Grid.ofRows
private theorem box22839_14_gram6_run0_eq : (box22839_14_gram4_right.bind (run row22839Orientation.signs 32 0xb4a5b0546052a54140316490b4606540b4a5b054a193a273914343a2a541a341423140316490b4a5a15442a3a193a273914343a2a541a3414231a574a15442a3a193a273914343a27532a3414231a5747354a154a2737532a34140314375a5747354a1547532b051a5747354b15421303210)) = box22839_14_gram6_run0 := by decide +kernel

private def box22839_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram6_run0.bind (run row22839Orientation.signs 25 0xb4a5b0546052a54140316490b4606540b4a5b054a193a273914343a2a541a341423140316490b4a5a15442a3a193a2739143))).map Grid.toRows)
private def box22839_14_gram6_run32 : Option (Grid 12) := box22839_14_gram6_run32Rows.map Grid.ofRows
private theorem box22839_14_gram6_run32_eq : (box22839_14_gram6_run0.bind (run row22839Orientation.signs 25 0xb4a5b0546052a54140316490b4606540b4a5b054a193a273914343a2a541a341423140316490b4a5a15442a3a193a2739143)) = box22839_14_gram6_run32 := by decide +kernel

private theorem box22839_14_gram6_run : box22839_14_gram4_right.bind (run row22839Orientation.signs 57 0xb4a5b0546052a54140316490b4606540b4a5b054a193a273914343a2a541a341423140316490b4a5a15442a3a193a273914343a2a541a3414231a574a15442a3a193a273914343a27532a3414231a5747354a154a2737532a34140314375a5747354a1547532b051a5747354b15421303210) = box22839_14_gram6_run32 :=
  run_from_eq row22839Orientation.signs 32 25 0xb4a5b0546052a54140316490b4606540b4a5b054a193a273914343a2a541a341423140316490b4a5a15442a3a193a273914343a2a541a3414231a574a15442a3a193a273914343a27532a3414231a5747354a154a2737532a34140314375a5747354a1547532b051a5747354b15421303210 box22839_14_gram6_run0_eq (box22839_14_gram6_run32_eq)

private def box22839_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram6_run32 0 0 0 5 (195337835847336) false).map Grid.toRows)
private def box22839_14_gram6_left : Option (Grid 12) := box22839_14_gram6_leftRows.map Grid.ofRows
private theorem box22839_14_gram6_left_eq : splitChild? row22839Orientation.signs box22839_14_gram6_run32 0 0 0 5 (195337835847336) false = box22839_14_gram6_left := by decide +kernel

private def box22839_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram6_run32 0 0 0 5 (195337835847336) true).map Grid.toRows)
private def box22839_14_gram6_right : Option (Grid 12) := box22839_14_gram6_rightRows.map Grid.ofRows
private theorem box22839_14_gram6_right_eq : splitChild? row22839Orientation.signs box22839_14_gram6_run32 0 0 0 5 (195337835847336) true = box22839_14_gram6_right := by decide +kernel

private def box22839_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram6_left.bind (run row22839Orientation.signs 30 0x50414031439664b5b4a5a57463527532a5416490b4606540321073a4a354b054a193a743914343a26052435142316490b46042503250215065405310))).map Grid.toRows)
private def box22839_14_gram7_run0 : Option (Grid 12) := box22839_14_gram7_run0Rows.map Grid.ofRows
private theorem box22839_14_gram7_run0_eq : (box22839_14_gram6_left.bind (run row22839Orientation.signs 30 0x50414031439664b5b4a5a57463527532a5416490b4606540321073a4a354b054a193a743914343a26052435142316490b46042503250215065405310)) = box22839_14_gram7_run0 := by decide +kernel

private theorem box22839_14_gram7_run : box22839_14_gram6_left.bind (run row22839Orientation.signs 30 0x50414031439664b5b4a5a57463527532a5416490b4606540321073a4a354b054a193a743914343a26052435142316490b46042503250215065405310) = box22839_14_gram7_run0 :=
  box22839_14_gram7_run0_eq

def box22839_14_gram7 : Tree 12 := .close 30 0x50414031439664b5b4a5a57463527532a5416490b4606540321073a4a354b054a193a743914343a26052435142316490b46042503250215065405310
private theorem box22839_14_gram7_checked : box22839_14_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram7_run (by decide +kernel)

private def box22839_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram6_right.bind (run row22839Orientation.signs 20 0x54baa5747532b460321054baa5747354b054215360527532b46065407354b054b460325021505310))).map Grid.toRows)
private def box22839_14_gram8_run0 : Option (Grid 12) := box22839_14_gram8_run0Rows.map Grid.ofRows
private theorem box22839_14_gram8_run0_eq : (box22839_14_gram6_right.bind (run row22839Orientation.signs 20 0x54baa5747532b460321054baa5747354b054215360527532b46065407354b054b460325021505310)) = box22839_14_gram8_run0 := by decide +kernel

private theorem box22839_14_gram8_run : box22839_14_gram6_right.bind (run row22839Orientation.signs 20 0x54baa5747532b460321054baa5747354b054215360527532b46065407354b054b460325021505310) = box22839_14_gram8_run0 :=
  box22839_14_gram8_run0_eq

def box22839_14_gram8 : Tree 12 := .close 20 0x54baa5747532b460321054baa5747354b054215360527532b46065407354b054b460325021505310
private theorem box22839_14_gram8_checked : box22839_14_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram8_run (by decide +kernel)

def box22839_14_gram6 : Tree 12 := .split 57 0xb4a5b0546052a54140316490b4606540b4a5b054a193a273914343a2a541a341423140316490b4a5a15442a3a193a273914343a2a541a3414231a574a15442a3a193a273914343a27532a3414231a5747354a154a2737532a34140314375a5747354a1547532b051a5747354b15421303210 0 5 (195337835847336) box22839_14_gram7 box22839_14_gram8
private theorem box22839_14_gram6_checked : box22839_14_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram6_run box22839_14_gram6_left_eq box22839_14_gram6_right_eq box22839_14_gram7_checked box22839_14_gram8_checked

def box22839_14_gram4 : Tree 12 := .split 15 0x215321303210a574a2732153213032102153753221303210215321305310 4 5 (52489827515111) box22839_14_gram5 box22839_14_gram6
private theorem box22839_14_gram4_checked : box22839_14_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram4_run box22839_14_gram4_left_eq box22839_14_gram4_right_eq box22839_14_gram5_checked box22839_14_gram6_checked

def box22839_14_gram2 : Tree 12 := .split 16 0x5031537171a4a193914343a2a273a34142313210a1542153a287a574a7434351 0 5 (181346249952166) box22839_14_gram3 box22839_14_gram4
theorem box22839_14_gram2_checked : box22839_14_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram2_run box22839_14_gram2_left_eq box22839_14_gram2_right_eq box22839_14_gram3_checked box22839_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
