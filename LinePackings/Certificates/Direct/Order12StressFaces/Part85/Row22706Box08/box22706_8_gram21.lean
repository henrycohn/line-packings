module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.Bounds

/-! # Gram checks for row 22706 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram5_right.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
private def box22706_8_gram21_run0 : Option (Grid 12) := box22706_8_gram21_run0Rows.map Grid.ofRows
private theorem box22706_8_gram21_run0_eq : (box22706_8_gram5_right.bind (run row22706Orientation.signs 1 0xa154)) = box22706_8_gram21_run0 := by decide +kernel

private theorem box22706_8_gram21_run : box22706_8_gram5_right.bind (run row22706Orientation.signs 1 0xa154) = box22706_8_gram21_run0 :=
  box22706_8_gram21_run0_eq

private def box22706_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram21_run0 0 0 0 5 (185772444242345) false).map Grid.toRows)
private def box22706_8_gram21_left : Option (Grid 12) := box22706_8_gram21_leftRows.map Grid.ofRows
private theorem box22706_8_gram21_left_eq : splitChild? row22706Orientation.signs box22706_8_gram21_run0 0 0 0 5 (185772444242345) false = box22706_8_gram21_left := by decide +kernel

private def box22706_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram21_run0 0 0 0 5 (185772444242345) true).map Grid.toRows)
private def box22706_8_gram21_right : Option (Grid 12) := box22706_8_gram21_rightRows.map Grid.ofRows
private theorem box22706_8_gram21_right_eq : splitChild? row22706Orientation.signs box22706_8_gram21_run0 0 0 0 5 (185772444242345) true = box22706_8_gram21_right := by decide +kernel

private def box22706_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram21_left.bind (run row22706Orientation.signs 32 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2b1a2a321a6b0b9a0b4a0b083a253b3a2b264b064b4a0b064b4a0649021303210b4a5b1a5b583b083a253b3a2b06263526052a821a321654021303210b2a6a2536052857182718051a321a640654021303210b5a971a4a754a253a751a34142a064904250a9409540213032106052753273514351a05140513250215065405310))).map Grid.toRows)
private def box22706_8_gram22_run0 : Option (Grid 12) := box22706_8_gram22_run0Rows.map Grid.ofRows
private theorem box22706_8_gram22_run0_eq : (box22706_8_gram21_left.bind (run row22706Orientation.signs 32 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2b1a2a321a6b0b9a0b4a0b083a253b3a2b264b064b4a0b064b4a0649021303210b4a5b1a5b583b083a253b3a2b06263526052a821a321654021303210b2a6a2536052857182718051a321a640654021303210b5a971a4a754a253a751a34142a064904250a9409540213032106052753273514351a05140513250215065405310)) = box22706_8_gram22_run0 := by decide +kernel

private def box22706_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram22_run0.bind (run row22706Orientation.signs 32 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2b1a2a321a6b0b9a0b4a0b083a253b3a2b264b064b4a0b064b4a0649021303210b4a5b1a5b583b083a253b3a2b06263526052a821a321654021303210b2a6a253))).map Grid.toRows)
private def box22706_8_gram22_run32 : Option (Grid 12) := box22706_8_gram22_run32Rows.map Grid.ofRows
private theorem box22706_8_gram22_run32_eq : (box22706_8_gram22_run0.bind (run row22706Orientation.signs 32 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2b1a2a321a6b0b9a0b4a0b083a253b3a2b264b064b4a0b064b4a0649021303210b4a5b1a5b583b083a253b3a2b06263526052a821a321654021303210b2a6a253)) = box22706_8_gram22_run32 := by decide +kernel

private def box22706_8_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram22_run32.bind (run row22706Orientation.signs 32 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2))).map Grid.toRows)
private def box22706_8_gram22_run64 : Option (Grid 12) := box22706_8_gram22_run64Rows.map Grid.ofRows
private theorem box22706_8_gram22_run64_eq : (box22706_8_gram22_run32.bind (run row22706Orientation.signs 32 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2)) = box22706_8_gram22_run64 := by decide +kernel

private def box22706_8_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram22_run64.bind (run row22706Orientation.signs 32 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4))).map Grid.toRows)
private def box22706_8_gram22_run96 : Option (Grid 12) := box22706_8_gram22_run96Rows.map Grid.ofRows
private theorem box22706_8_gram22_run96_eq : (box22706_8_gram22_run64.bind (run row22706Orientation.signs 32 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4)) = box22706_8_gram22_run96 := by decide +kernel

private def box22706_8_gram22_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram22_run96.bind (run row22706Orientation.signs 6 0x73b870b8b37580b4b7a4b5a4))).map Grid.toRows)
private def box22706_8_gram22_run128 : Option (Grid 12) := box22706_8_gram22_run128Rows.map Grid.ofRows
private theorem box22706_8_gram22_run128_eq : (box22706_8_gram22_run96.bind (run row22706Orientation.signs 6 0x73b870b8b37580b4b7a4b5a4)) = box22706_8_gram22_run128 := by decide +kernel

private theorem box22706_8_gram22_run : box22706_8_gram21_left.bind (run row22706Orientation.signs 134 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2b1a2a321a6b0b9a0b4a0b083a253b3a2b264b064b4a0b064b4a0649021303210b4a5b1a5b583b083a253b3a2b06263526052a821a321654021303210b2a6a2536052857182718051a321a640654021303210b5a971a4a754a253a751a34142a064904250a9409540213032106052753273514351a05140513250215065405310) = box22706_8_gram22_run128 :=
  run_from_eq row22706Orientation.signs 32 102 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2b1a2a321a6b0b9a0b4a0b083a253b3a2b264b064b4a0b064b4a0649021303210b4a5b1a5b583b083a253b3a2b06263526052a821a321654021303210b2a6a2536052857182718051a321a640654021303210b5a971a4a754a253a751a34142a064904250a9409540213032106052753273514351a05140513250215065405310 box22706_8_gram22_run0_eq (run_from_eq row22706Orientation.signs 32 70 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2b1a2a321a6b0b9a0b4a0b083a253b3a2b264b064b4a0b064b4a0649021303210b4a5b1a5b583b083a253b3a2b06263526052a821a321654021303210b2a6a253 box22706_8_gram22_run32_eq (run_from_eq row22706Orientation.signs 32 38 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2 box22706_8_gram22_run64_eq (run_from_eq row22706Orientation.signs 32 6 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4 box22706_8_gram22_run96_eq (box22706_8_gram22_run128_eq))))

private def box22706_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram22_run128 0 0 0 5 (175102263213063) false).map Grid.toRows)
private def box22706_8_gram22_left : Option (Grid 12) := box22706_8_gram22_leftRows.map Grid.ofRows
private theorem box22706_8_gram22_left_eq : splitChild? row22706Orientation.signs box22706_8_gram22_run128 0 0 0 5 (175102263213063) false = box22706_8_gram22_left := by decide +kernel

private def box22706_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram22_run128 0 0 0 5 (175102263213063) true).map Grid.toRows)
private def box22706_8_gram22_right : Option (Grid 12) := box22706_8_gram22_rightRows.map Grid.ofRows
private theorem box22706_8_gram22_right_eq : splitChild? row22706Orientation.signs box22706_8_gram22_run128 0 0 0 5 (175102263213063) true = box22706_8_gram22_right := by decide +kernel

private def box22706_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram22_left.bind (run row22706Orientation.signs 1 0x7310))).map Grid.toRows)
private def box22706_8_gram23_run0 : Option (Grid 12) := box22706_8_gram23_run0Rows.map Grid.ofRows
private theorem box22706_8_gram23_run0_eq : (box22706_8_gram22_left.bind (run row22706Orientation.signs 1 0x7310)) = box22706_8_gram23_run0 := by decide +kernel

private theorem box22706_8_gram23_run : box22706_8_gram22_left.bind (run row22706Orientation.signs 1 0x7310) = box22706_8_gram23_run0 :=
  box22706_8_gram23_run0_eq

def box22706_8_gram23 : Tree 12 := .close 1 0x7310
private theorem box22706_8_gram23_checked : box22706_8_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram23_run (by decide +kernel)

private def box22706_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram22_right.bind (run row22706Orientation.signs 1 0x7310))).map Grid.toRows)
private def box22706_8_gram24_run0 : Option (Grid 12) := box22706_8_gram24_run0Rows.map Grid.ofRows
private theorem box22706_8_gram24_run0_eq : (box22706_8_gram22_right.bind (run row22706Orientation.signs 1 0x7310)) = box22706_8_gram24_run0 := by decide +kernel

private theorem box22706_8_gram24_run : box22706_8_gram22_right.bind (run row22706Orientation.signs 1 0x7310) = box22706_8_gram24_run0 :=
  box22706_8_gram24_run0_eq

def box22706_8_gram24 : Tree 12 := .close 1 0x7310
private theorem box22706_8_gram24_checked : box22706_8_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box22706_8_gram24_run (by decide +kernel)

def box22706_8_gram22 : Tree 12 := .split 134 0x73b870b8b37580b4b7a4b5a471a470a4b064b083b78164b0b4a06490b46090b8a0b6b375a7b480b4b5a4b1a4b064b083b78164b0b9a0b4a06490b960b460a640b54090b8a0b6b39680b4b1a4b064a754b0839863b4a0b960b460b940a6408430a0b6b39686b480b4b064b0836352753286b1b4a0b460b940a6408430b130321086bab39661a5b064b083b3a2b1a2a321a6b0b9a0b4a0b083a253b3a2b264b064b4a0b064b4a0649021303210b4a5b1a5b583b083a253b3a2b06263526052a821a321654021303210b2a6a2536052857182718051a321a640654021303210b5a971a4a754a253a751a34142a064904250a9409540213032106052753273514351a05140513250215065405310 0 5 (175102263213063) box22706_8_gram23 box22706_8_gram24
private theorem box22706_8_gram22_checked : box22706_8_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box22706_8_gram22_run box22706_8_gram22_left_eq box22706_8_gram22_right_eq box22706_8_gram23_checked box22706_8_gram24_checked

private def box22706_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram21_right.bind (run row22706Orientation.signs 8 0x7532649032102153a051405121505310))).map Grid.toRows)
private def box22706_8_gram25_run0 : Option (Grid 12) := box22706_8_gram25_run0Rows.map Grid.ofRows
private theorem box22706_8_gram25_run0_eq : (box22706_8_gram21_right.bind (run row22706Orientation.signs 8 0x7532649032102153a051405121505310)) = box22706_8_gram25_run0 := by decide +kernel

private theorem box22706_8_gram25_run : box22706_8_gram21_right.bind (run row22706Orientation.signs 8 0x7532649032102153a051405121505310) = box22706_8_gram25_run0 :=
  box22706_8_gram25_run0_eq

private def box22706_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram25_run0 0 0 4 5 (105548612530478) false).map Grid.toRows)
private def box22706_8_gram25_left : Option (Grid 12) := box22706_8_gram25_leftRows.map Grid.ofRows
private theorem box22706_8_gram25_left_eq : splitChild? row22706Orientation.signs box22706_8_gram25_run0 0 0 4 5 (105548612530478) false = box22706_8_gram25_left := by decide +kernel

private def box22706_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram25_run0 0 0 4 5 (105548612530478) true).map Grid.toRows)
private def box22706_8_gram25_right : Option (Grid 12) := box22706_8_gram25_rightRows.map Grid.ofRows
private theorem box22706_8_gram25_right_eq : splitChild? row22706Orientation.signs box22706_8_gram25_run0 0 0 4 5 (105548612530478) true = box22706_8_gram25_right := by decide +kernel

private def box22706_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram25_left.bind (run row22706Orientation.signs 20 0xb4a0b4a5b583b083b3a2b062b2a680738571a64071a470a4a754a253a751a051a341a15443514051))).map Grid.toRows)
private def box22706_8_gram26_run0 : Option (Grid 12) := box22706_8_gram26_run0Rows.map Grid.ofRows
private theorem box22706_8_gram26_run0_eq : (box22706_8_gram25_left.bind (run row22706Orientation.signs 20 0xb4a0b4a5b583b083b3a2b062b2a680738571a64071a470a4a754a253a751a051a341a15443514051)) = box22706_8_gram26_run0 := by decide +kernel

private theorem box22706_8_gram26_run : box22706_8_gram25_left.bind (run row22706Orientation.signs 20 0xb4a0b4a5b583b083b3a2b062b2a680738571a64071a470a4a754a253a751a051a341a15443514051) = box22706_8_gram26_run0 :=
  box22706_8_gram26_run0_eq

private def box22706_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram26_run0 0 0 0 5 (196442625271626) false).map Grid.toRows)
private def box22706_8_gram26_left : Option (Grid 12) := box22706_8_gram26_leftRows.map Grid.ofRows
private theorem box22706_8_gram26_left_eq : splitChild? row22706Orientation.signs box22706_8_gram26_run0 0 0 0 5 (196442625271626) false = box22706_8_gram26_left := by decide +kernel

private def box22706_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram26_run0 0 0 0 5 (196442625271626) true).map Grid.toRows)
private def box22706_8_gram26_right : Option (Grid 12) := box22706_8_gram26_rightRows.map Grid.ofRows
private theorem box22706_8_gram26_right_eq : splitChild? row22706Orientation.signs box22706_8_gram26_run0 0 0 0 5 (196442625271626) true = box22706_8_gram26_right := by decide +kernel

private def box22706_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram26_left.bind (run row22706Orientation.signs 32 0x32b8b296b3a2b9a092a0b296b064b083a253b3a280728271a341b9a0b4a092a06490a9403210b2a671a470a4a754b054b583b083a253b3a26052853275328271a3514351a051805140513250215065405310))).map Grid.toRows)
private def box22706_8_gram27_run0 : Option (Grid 12) := box22706_8_gram27_run0Rows.map Grid.ofRows
private theorem box22706_8_gram27_run0_eq : (box22706_8_gram26_left.bind (run row22706Orientation.signs 32 0x32b8b296b3a2b9a092a0b296b064b083a253b3a280728271a341b9a0b4a092a06490a9403210b2a671a470a4a754b054b583b083a253b3a26052853275328271a3514351a051805140513250215065405310)) = box22706_8_gram27_run0 := by decide +kernel

private def box22706_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram27_run0.bind (run row22706Orientation.signs 9 0x32b8b296b3a2b9a092a0b296b064b083a253))).map Grid.toRows)
private def box22706_8_gram27_run32 : Option (Grid 12) := box22706_8_gram27_run32Rows.map Grid.ofRows
private theorem box22706_8_gram27_run32_eq : (box22706_8_gram27_run0.bind (run row22706Orientation.signs 9 0x32b8b296b3a2b9a092a0b296b064b083a253)) = box22706_8_gram27_run32 := by decide +kernel

private theorem box22706_8_gram27_run : box22706_8_gram26_left.bind (run row22706Orientation.signs 41 0x32b8b296b3a2b9a092a0b296b064b083a253b3a280728271a341b9a0b4a092a06490a9403210b2a671a470a4a754b054b583b083a253b3a26052853275328271a3514351a051805140513250215065405310) = box22706_8_gram27_run32 :=
  run_from_eq row22706Orientation.signs 32 9 0x32b8b296b3a2b9a092a0b296b064b083a253b3a280728271a341b9a0b4a092a06490a9403210b2a671a470a4a754b054b583b083a253b3a26052853275328271a3514351a051805140513250215065405310 box22706_8_gram27_run0_eq (box22706_8_gram27_run32_eq)

def box22706_8_gram27 : Tree 12 := .close 41 0x32b8b296b3a2b9a092a0b296b064b083a253b3a280728271a341b9a0b4a092a06490a9403210b2a671a470a4a754b054b583b083a253b3a26052853275328271a3514351a051805140513250215065405310
private theorem box22706_8_gram27_checked : box22706_8_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram27_run (by decide +kernel)

private def box22706_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram26_right.bind (run row22706Orientation.signs 32 0x312032b8b296b3a2b9a092a03210b296b064b083a253b3a28271b9a0b4a0b29680b4b064b0838021b9a0b4a0b064b0832153b3a28072b4a092a06490a94084303210b2a671a470a4a754b054a054b583b0838073a2532153b043b3a26052853275328271a3514351405173213250215065405310))).map Grid.toRows)
private def box22706_8_gram28_run0 : Option (Grid 12) := box22706_8_gram28_run0Rows.map Grid.ofRows
private theorem box22706_8_gram28_run0_eq : (box22706_8_gram26_right.bind (run row22706Orientation.signs 32 0x312032b8b296b3a2b9a092a03210b296b064b083a253b3a28271b9a0b4a0b29680b4b064b0838021b9a0b4a0b064b0832153b3a28072b4a092a06490a94084303210b2a671a470a4a754b054a054b583b0838073a2532153b043b3a26052853275328271a3514351405173213250215065405310)) = box22706_8_gram28_run0 := by decide +kernel

private def box22706_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram28_run0.bind (run row22706Orientation.signs 26 0x312032b8b296b3a2b9a092a03210b296b064b083a253b3a28271b9a0b4a0b29680b4b064b0838021b9a0b4a0b064b0832153b3a2))).map Grid.toRows)
private def box22706_8_gram28_run32 : Option (Grid 12) := box22706_8_gram28_run32Rows.map Grid.ofRows
private theorem box22706_8_gram28_run32_eq : (box22706_8_gram28_run0.bind (run row22706Orientation.signs 26 0x312032b8b296b3a2b9a092a03210b296b064b083a253b3a28271b9a0b4a0b29680b4b064b0838021b9a0b4a0b064b0832153b3a2)) = box22706_8_gram28_run32 := by decide +kernel

private theorem box22706_8_gram28_run : box22706_8_gram26_right.bind (run row22706Orientation.signs 58 0x312032b8b296b3a2b9a092a03210b296b064b083a253b3a28271b9a0b4a0b29680b4b064b0838021b9a0b4a0b064b0832153b3a28072b4a092a06490a94084303210b2a671a470a4a754b054a054b583b0838073a2532153b043b3a26052853275328271a3514351405173213250215065405310) = box22706_8_gram28_run32 :=
  run_from_eq row22706Orientation.signs 32 26 0x312032b8b296b3a2b9a092a03210b296b064b083a253b3a28271b9a0b4a0b29680b4b064b0838021b9a0b4a0b064b0832153b3a28072b4a092a06490a94084303210b2a671a470a4a754b054a054b583b0838073a2532153b043b3a26052853275328271a3514351405173213250215065405310 box22706_8_gram28_run0_eq (box22706_8_gram28_run32_eq)

def box22706_8_gram28 : Tree 12 := .close 58 0x312032b8b296b3a2b9a092a03210b296b064b083a253b3a28271b9a0b4a0b29680b4b064b0838021b9a0b4a0b064b0832153b3a28072b4a092a06490a94084303210b2a671a470a4a754b054a054b583b0838073a2532153b043b3a26052853275328271a3514351405173213250215065405310
private theorem box22706_8_gram28_checked : box22706_8_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box22706_8_gram28_run (by decide +kernel)

def box22706_8_gram26 : Tree 12 := .split 20 0xb4a0b4a5b583b083b3a2b062b2a680738571a64071a470a4a754a253a751a051a341a15443514051 0 5 (196442625271626) box22706_8_gram27 box22706_8_gram28
private theorem box22706_8_gram26_checked : box22706_8_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box22706_8_gram26_run box22706_8_gram26_left_eq box22706_8_gram26_right_eq box22706_8_gram27_checked box22706_8_gram28_checked

private def box22706_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram25_right.bind (run row22706Orientation.signs 26 0xb4a0b083b3a2b062b2a6b4a5b5838073b3a28571a640b2a671a470a4a754a253a751a351a051a341a640a1547154a05443514051))).map Grid.toRows)
private def box22706_8_gram29_run0 : Option (Grid 12) := box22706_8_gram29_run0Rows.map Grid.ofRows
private theorem box22706_8_gram29_run0_eq : (box22706_8_gram25_right.bind (run row22706Orientation.signs 26 0xb4a0b083b3a2b062b2a6b4a5b5838073b3a28571a640b2a671a470a4a754a253a751a351a051a341a640a1547154a05443514051)) = box22706_8_gram29_run0 := by decide +kernel

private theorem box22706_8_gram29_run : box22706_8_gram25_right.bind (run row22706Orientation.signs 26 0xb4a0b083b3a2b062b2a6b4a5b5838073b3a28571a640b2a671a470a4a754a253a751a351a051a341a640a1547154a05443514051) = box22706_8_gram29_run0 :=
  box22706_8_gram29_run0_eq

private def box22706_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram29_run0 0 0 0 5 (196442625271626) false).map Grid.toRows)
private def box22706_8_gram29_left : Option (Grid 12) := box22706_8_gram29_leftRows.map Grid.ofRows
private theorem box22706_8_gram29_left_eq : splitChild? row22706Orientation.signs box22706_8_gram29_run0 0 0 0 5 (196442625271626) false = box22706_8_gram29_left := by decide +kernel

private def box22706_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram29_run0 0 0 0 5 (196442625271626) true).map Grid.toRows)
private def box22706_8_gram29_right : Option (Grid 12) := box22706_8_gram29_rightRows.map Grid.ofRows
private theorem box22706_8_gram29_right_eq : splitChild? row22706Orientation.signs box22706_8_gram29_run0 0 0 0 5 (196442625271626) true = box22706_8_gram29_right := by decide +kernel

private def box22706_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram29_left.bind (run row22706Orientation.signs 29 0x32b8b396b29663528271b9a092a0a9403210b0a671a4b064a754b054b583b0838073a253b3a260527532a3517351a05140513250215065405310))).map Grid.toRows)
private def box22706_8_gram30_run0 : Option (Grid 12) := box22706_8_gram30_run0Rows.map Grid.ofRows
private theorem box22706_8_gram30_run0_eq : (box22706_8_gram29_left.bind (run row22706Orientation.signs 29 0x32b8b396b29663528271b9a092a0a9403210b0a671a4b064a754b054b583b0838073a253b3a260527532a3517351a05140513250215065405310)) = box22706_8_gram30_run0 := by decide +kernel

private theorem box22706_8_gram30_run : box22706_8_gram29_left.bind (run row22706Orientation.signs 29 0x32b8b396b29663528271b9a092a0a9403210b0a671a4b064a754b054b583b0838073a253b3a260527532a3517351a05140513250215065405310) = box22706_8_gram30_run0 :=
  box22706_8_gram30_run0_eq

def box22706_8_gram30 : Tree 12 := .close 29 0x32b8b396b29663528271b9a092a0a9403210b0a671a4b064a754b054b583b0838073a253b3a260527532a3517351a05140513250215065405310
private theorem box22706_8_gram30_checked : box22706_8_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram30_run (by decide +kernel)

private def box22706_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram29_right.bind (run row22706Orientation.signs 32 0x21b8b187b29681b2b182b172b132b7818271b721b9a0b296b1a571a4a754b583b283b083b3a2b1a28021b9a03210b296b1a5b064b0832153b3a28072853275328271b9a0b4a092a0a9403210b2a671a470a4a754b054b083a2532153b043b3a27532a3514351a0514051325021505310))).map Grid.toRows)
private def box22706_8_gram31_run0 : Option (Grid 12) := box22706_8_gram31_run0Rows.map Grid.ofRows
private theorem box22706_8_gram31_run0_eq : (box22706_8_gram29_right.bind (run row22706Orientation.signs 32 0x21b8b187b29681b2b182b172b132b7818271b721b9a0b296b1a571a4a754b583b283b083b3a2b1a28021b9a03210b296b1a5b064b0832153b3a28072853275328271b9a0b4a092a0a9403210b2a671a470a4a754b054b083a2532153b043b3a27532a3514351a0514051325021505310)) = box22706_8_gram31_run0 := by decide +kernel

private def box22706_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram31_run0.bind (run row22706Orientation.signs 24 0x21b8b187b29681b2b182b172b132b7818271b721b9a0b296b1a571a4a754b583b283b083b3a2b1a28021b9a03210b296))).map Grid.toRows)
private def box22706_8_gram31_run32 : Option (Grid 12) := box22706_8_gram31_run32Rows.map Grid.ofRows
private theorem box22706_8_gram31_run32_eq : (box22706_8_gram31_run0.bind (run row22706Orientation.signs 24 0x21b8b187b29681b2b182b172b132b7818271b721b9a0b296b1a571a4a754b583b283b083b3a2b1a28021b9a03210b296)) = box22706_8_gram31_run32 := by decide +kernel

private theorem box22706_8_gram31_run : box22706_8_gram29_right.bind (run row22706Orientation.signs 56 0x21b8b187b29681b2b182b172b132b7818271b721b9a0b296b1a571a4a754b583b283b083b3a2b1a28021b9a03210b296b1a5b064b0832153b3a28072853275328271b9a0b4a092a0a9403210b2a671a470a4a754b054b083a2532153b043b3a27532a3514351a0514051325021505310) = box22706_8_gram31_run32 :=
  run_from_eq row22706Orientation.signs 32 24 0x21b8b187b29681b2b182b172b132b7818271b721b9a0b296b1a571a4a754b583b283b083b3a2b1a28021b9a03210b296b1a5b064b0832153b3a28072853275328271b9a0b4a092a0a9403210b2a671a470a4a754b054b083a2532153b043b3a27532a3514351a0514051325021505310 box22706_8_gram31_run0_eq (box22706_8_gram31_run32_eq)

def box22706_8_gram31 : Tree 12 := .close 56 0x21b8b187b29681b2b182b172b132b7818271b721b9a0b296b1a571a4a754b583b283b083b3a2b1a28021b9a03210b296b1a5b064b0832153b3a28072853275328271b9a0b4a092a0a9403210b2a671a470a4a754b054b083a2532153b043b3a27532a3514351a0514051325021505310
private theorem box22706_8_gram31_checked : box22706_8_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box22706_8_gram31_run (by decide +kernel)

def box22706_8_gram29 : Tree 12 := .split 26 0xb4a0b083b3a2b062b2a6b4a5b5838073b3a28571a640b2a671a470a4a754a253a751a351a051a341a640a1547154a05443514051 0 5 (196442625271626) box22706_8_gram30 box22706_8_gram31
private theorem box22706_8_gram29_checked : box22706_8_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram29_run box22706_8_gram29_left_eq box22706_8_gram29_right_eq box22706_8_gram30_checked box22706_8_gram31_checked

def box22706_8_gram25 : Tree 12 := .split 8 0x7532649032102153a051405121505310 4 5 (105548612530478) box22706_8_gram26 box22706_8_gram29
private theorem box22706_8_gram25_checked : box22706_8_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram25_run box22706_8_gram25_left_eq box22706_8_gram25_right_eq box22706_8_gram26_checked box22706_8_gram29_checked

def box22706_8_gram21 : Tree 12 := .split 1 0xa154 0 5 (185772444242345) box22706_8_gram22 box22706_8_gram25
theorem box22706_8_gram21_checked : box22706_8_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram21_run box22706_8_gram21_left_eq box22706_8_gram21_right_eq box22706_8_gram22_checked box22706_8_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
