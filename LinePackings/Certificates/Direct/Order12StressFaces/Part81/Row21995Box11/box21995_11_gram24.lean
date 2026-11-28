module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram12_right.bind (run row21995Orientation.signs 10 0x712021537032b720b3103210b251b05121505310))).map Grid.toRows)
private def box21995_11_gram24_run0 : Option (Grid 12) := box21995_11_gram24_run0Rows.map Grid.ofRows
private theorem box21995_11_gram24_run0_eq : (box21995_11_gram12_right.bind (run row21995Orientation.signs 10 0x712021537032b720b3103210b251b05121505310)) = box21995_11_gram24_run0 := by decide +kernel

private theorem box21995_11_gram24_run : box21995_11_gram12_right.bind (run row21995Orientation.signs 10 0x712021537032b720b3103210b251b05121505310) = box21995_11_gram24_run0 :=
  box21995_11_gram24_run0_eq

private def box21995_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram24_run0 0 0 1 11 (59079677828302) false).map Grid.toRows)
private def box21995_11_gram24_left : Option (Grid 12) := box21995_11_gram24_leftRows.map Grid.ofRows
private theorem box21995_11_gram24_left_eq : splitChild? row21995Orientation.signs box21995_11_gram24_run0 0 0 1 11 (59079677828302) false = box21995_11_gram24_left := by decide +kernel

private def box21995_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram24_run0 0 0 1 11 (59079677828302) true).map Grid.toRows)
private def box21995_11_gram24_right : Option (Grid 12) := box21995_11_gram24_rightRows.map Grid.ofRows
private theorem box21995_11_gram24_right_eq : splitChild? row21995Orientation.signs box21995_11_gram24_run0 0 0 1 11 (59079677828302) true = box21995_11_gram24_right := by decide +kernel

private def box21995_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram24_left.bind (run row21995Orientation.signs 10 0xa0b1a3b8a1b8a8b7b781b690b31071b5b351b051))).map Grid.toRows)
private def box21995_11_gram25_run0 : Option (Grid 12) := box21995_11_gram25_run0Rows.map Grid.ofRows
private theorem box21995_11_gram25_run0_eq : (box21995_11_gram24_left.bind (run row21995Orientation.signs 10 0xa0b1a3b8a1b8a8b7b781b690b31071b5b351b051)) = box21995_11_gram25_run0 := by decide +kernel

private theorem box21995_11_gram25_run : box21995_11_gram24_left.bind (run row21995Orientation.signs 10 0xa0b1a3b8a1b8a8b7b781b690b31071b5b351b051) = box21995_11_gram25_run0 :=
  box21995_11_gram25_run0_eq

private def box21995_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram25_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box21995_11_gram25_left : Option (Grid 12) := box21995_11_gram25_leftRows.map Grid.ofRows
private theorem box21995_11_gram25_left_eq : splitChild? row21995Orientation.signs box21995_11_gram25_run0 0 0 0 5 (197479361566427) false = box21995_11_gram25_left := by decide +kernel

private def box21995_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram25_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box21995_11_gram25_right : Option (Grid 12) := box21995_11_gram25_rightRows.map Grid.ofRows
private theorem box21995_11_gram25_right_eq : splitChild? row21995Orientation.signs box21995_11_gram25_run0 0 0 0 5 (197479361566427) true = box21995_11_gram25_right := by decide +kernel

private def box21995_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram25_left.bind (run row21995Orientation.signs 32 0x312032b992a621a6b39661a4a164b2a392a3a26363a2a362a632b640a64063b9a3b8a2b540b1b481b4909460b64084baa8b1a5b184b140b161b0b4a0b490946040b18451b4a0b46084a7a1b5a532a8b174b154b1a0b140b1b4a0b690b4607120b3103210a1b8a1b5a8b2a3b2a0b2a5327032a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram26_run0 : Option (Grid 12) := box21995_11_gram26_run0Rows.map Grid.ofRows
private theorem box21995_11_gram26_run0_eq : (box21995_11_gram25_left.bind (run row21995Orientation.signs 32 0x312032b992a621a6b39661a4a164b2a392a3a26363a2a362a632b640a64063b9a3b8a2b540b1b481b4909460b64084baa8b1a5b184b140b161b0b4a0b490946040b18451b4a0b46084a7a1b5a532a8b174b154b1a0b140b1b4a0b690b4607120b3103210a1b8a1b5a8b2a3b2a0b2a5327032a2b1b351b251b051325021505310)) = box21995_11_gram26_run0 := by decide +kernel

private def box21995_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram26_run0.bind (run row21995Orientation.signs 32 0x312032b992a621a6b39661a4a164b2a392a3a26363a2a362a632b640a64063b9a3b8a2b540b1b481b4909460b64084baa8b1a5b184b140b161b0b4a0b4909460))).map Grid.toRows)
private def box21995_11_gram26_run32 : Option (Grid 12) := box21995_11_gram26_run32Rows.map Grid.ofRows
private theorem box21995_11_gram26_run32_eq : (box21995_11_gram26_run0.bind (run row21995Orientation.signs 32 0x312032b992a621a6b39661a4a164b2a392a3a26363a2a362a632b640a64063b9a3b8a2b540b1b481b4909460b64084baa8b1a5b184b140b161b0b4a0b4909460)) = box21995_11_gram26_run32 := by decide +kernel

private theorem box21995_11_gram26_run : box21995_11_gram25_left.bind (run row21995Orientation.signs 64 0x312032b992a621a6b39661a4a164b2a392a3a26363a2a362a632b640a64063b9a3b8a2b540b1b481b4909460b64084baa8b1a5b184b140b161b0b4a0b490946040b18451b4a0b46084a7a1b5a532a8b174b154b1a0b140b1b4a0b690b4607120b3103210a1b8a1b5a8b2a3b2a0b2a5327032a2b1b351b251b051325021505310) = box21995_11_gram26_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0x312032b992a621a6b39661a4a164b2a392a3a26363a2a362a632b640a64063b9a3b8a2b540b1b481b4909460b64084baa8b1a5b184b140b161b0b4a0b490946040b18451b4a0b46084a7a1b5a532a8b174b154b1a0b140b1b4a0b690b4607120b3103210a1b8a1b5a8b2a3b2a0b2a5327032a2b1b351b251b051325021505310 box21995_11_gram26_run0_eq (box21995_11_gram26_run32_eq)

def box21995_11_gram26 : Tree 12 := .close 64 0x312032b992a621a6b39661a4a164b2a392a3a26363a2a362a632b640a64063b9a3b8a2b540b1b481b4909460b64084baa8b1a5b184b140b161b0b4a0b490946040b18451b4a0b46084a7a1b5a532a8b174b154b1a0b140b1b4a0b690b4607120b3103210a1b8a1b5a8b2a3b2a0b2a5327032a2b1b351b251b051325021505310
private theorem box21995_11_gram26_checked : box21995_11_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram26_run (by decide +kernel)

private def box21995_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram25_right.bind (run row21995Orientation.signs 32 0xa392a3623251213063b932b992a6a2b592a3a342a632a5b1b640a640321063b94296a2b5a1b521b5b2a340b1b251b4a094a0a690b6403210a3b821b5b2a392a3a532a8b1a5b1a0b140b1435143b0b4a0a3b8a2b5a1b5a3b2a532a8b1a5b154b1a0b140b1b4a0b4603210a2b5a1b5b2a32153a3b2a0b2a532a5b1a0b1b251b690b3103210a3b8a1b8a2b5b2a32153a8b2a3b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram27_run0 : Option (Grid 12) := box21995_11_gram27_run0Rows.map Grid.ofRows
private theorem box21995_11_gram27_run0_eq : (box21995_11_gram25_right.bind (run row21995Orientation.signs 32 0xa392a3623251213063b932b992a6a2b592a3a342a632a5b1b640a640321063b94296a2b5a1b521b5b2a340b1b251b4a094a0a690b6403210a3b821b5b2a392a3a532a8b1a5b1a0b140b1435143b0b4a0a3b8a2b5a1b5a3b2a532a8b1a5b154b1a0b140b1b4a0b4603210a2b5a1b5b2a32153a3b2a0b2a532a5b1a0b1b251b690b3103210a3b8a1b8a2b5b2a32153a8b2a3b2b351b251b051325021505310)) = box21995_11_gram27_run0 := by decide +kernel

private def box21995_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram27_run0.bind (run row21995Orientation.signs 32 0xa392a3623251213063b932b992a6a2b592a3a342a632a5b1b640a640321063b94296a2b5a1b521b5b2a340b1b251b4a094a0a690b6403210a3b821b5b2a392a3a532a8b1a5b1a0b140b1435143b0b4a0a3b8a2b5a1b5a3b2a532a8b1a5b1))).map Grid.toRows)
private def box21995_11_gram27_run32 : Option (Grid 12) := box21995_11_gram27_run32Rows.map Grid.ofRows
private theorem box21995_11_gram27_run32_eq : (box21995_11_gram27_run0.bind (run row21995Orientation.signs 32 0xa392a3623251213063b932b992a6a2b592a3a342a632a5b1b640a640321063b94296a2b5a1b521b5b2a340b1b251b4a094a0a690b6403210a3b821b5b2a392a3a532a8b1a5b1a0b140b1435143b0b4a0a3b8a2b5a1b5a3b2a532a8b1a5b1)) = box21995_11_gram27_run32 := by decide +kernel

private def box21995_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram27_run32.bind (run row21995Orientation.signs 15 0xa392a3623251213063b932b992a6a2b592a3a342a632a5b1b640a6403210))).map Grid.toRows)
private def box21995_11_gram27_run64 : Option (Grid 12) := box21995_11_gram27_run64Rows.map Grid.ofRows
private theorem box21995_11_gram27_run64_eq : (box21995_11_gram27_run32.bind (run row21995Orientation.signs 15 0xa392a3623251213063b932b992a6a2b592a3a342a632a5b1b640a6403210)) = box21995_11_gram27_run64 := by decide +kernel

private theorem box21995_11_gram27_run : box21995_11_gram25_right.bind (run row21995Orientation.signs 79 0xa392a3623251213063b932b992a6a2b592a3a342a632a5b1b640a640321063b94296a2b5a1b521b5b2a340b1b251b4a094a0a690b6403210a3b821b5b2a392a3a532a8b1a5b1a0b140b1435143b0b4a0a3b8a2b5a1b5a3b2a532a8b1a5b154b1a0b140b1b4a0b4603210a2b5a1b5b2a32153a3b2a0b2a532a5b1a0b1b251b690b3103210a3b8a1b8a2b5b2a32153a8b2a3b2b351b251b051325021505310) = box21995_11_gram27_run64 :=
  run_from_eq row21995Orientation.signs 32 47 0xa392a3623251213063b932b992a6a2b592a3a342a632a5b1b640a640321063b94296a2b5a1b521b5b2a340b1b251b4a094a0a690b6403210a3b821b5b2a392a3a532a8b1a5b1a0b140b1435143b0b4a0a3b8a2b5a1b5a3b2a532a8b1a5b154b1a0b140b1b4a0b4603210a2b5a1b5b2a32153a3b2a0b2a532a5b1a0b1b251b690b3103210a3b8a1b8a2b5b2a32153a8b2a3b2b351b251b051325021505310 box21995_11_gram27_run0_eq (run_from_eq row21995Orientation.signs 32 15 0xa392a3623251213063b932b992a6a2b592a3a342a632a5b1b640a640321063b94296a2b5a1b521b5b2a340b1b251b4a094a0a690b6403210a3b821b5b2a392a3a532a8b1a5b1a0b140b1435143b0b4a0a3b8a2b5a1b5a3b2a532a8b1a5b1 box21995_11_gram27_run32_eq (box21995_11_gram27_run64_eq))

def box21995_11_gram27 : Tree 12 := .close 79 0xa392a3623251213063b932b992a6a2b592a3a342a632a5b1b640a640321063b94296a2b5a1b521b5b2a340b1b251b4a094a0a690b6403210a3b821b5b2a392a3a532a8b1a5b1a0b140b1435143b0b4a0a3b8a2b5a1b5a3b2a532a8b1a5b154b1a0b140b1b4a0b4603210a2b5a1b5b2a32153a3b2a0b2a532a5b1a0b1b251b690b3103210a3b8a1b8a2b5b2a32153a8b2a3b2b351b251b051325021505310
private theorem box21995_11_gram27_checked : box21995_11_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram27_run (by decide +kernel)

def box21995_11_gram25 : Tree 12 := .split 10 0xa0b1a3b8a1b8a8b7b781b690b31071b5b351b051 0 5 (197479361566427) box21995_11_gram26 box21995_11_gram27
private theorem box21995_11_gram25_checked : box21995_11_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram25_run box21995_11_gram25_left_eq box21995_11_gram25_right_eq box21995_11_gram26_checked box21995_11_gram27_checked

private theorem box21995_11_gram28_run : box21995_11_gram24_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram24_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram24_right

private def box21995_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram24_right 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box21995_11_gram28_left : Option (Grid 12) := box21995_11_gram28_leftRows.map Grid.ofRows
private theorem box21995_11_gram28_left_eq : splitChild? row21995Orientation.signs box21995_11_gram24_right 0 0 0 5 (197479361566427) false = box21995_11_gram28_left := by decide +kernel

private def box21995_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram24_right 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box21995_11_gram28_right : Option (Grid 12) := box21995_11_gram28_rightRows.map Grid.ofRows
private theorem box21995_11_gram28_right_eq : splitChild? row21995Orientation.signs box21995_11_gram24_right 0 0 0 5 (197479361566427) true = box21995_11_gram28_right := by decide +kernel

private def box21995_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram28_left.bind (run row21995Orientation.signs 13 0xb69071203210a1b88053a8b2a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram29_run0 : Option (Grid 12) := box21995_11_gram29_run0Rows.map Grid.ofRows
private theorem box21995_11_gram29_run0_eq : (box21995_11_gram28_left.bind (run row21995Orientation.signs 13 0xb69071203210a1b88053a8b2a3b2a0b2b351b251b05121505310)) = box21995_11_gram29_run0 := by decide +kernel

private theorem box21995_11_gram29_run : box21995_11_gram28_left.bind (run row21995Orientation.signs 13 0xb69071203210a1b88053a8b2a3b2a0b2b351b251b05121505310) = box21995_11_gram29_run0 :=
  box21995_11_gram29_run0_eq

private def box21995_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram29_run0 0 0 1 11 (64676962398836) false).map Grid.toRows)
private def box21995_11_gram29_left : Option (Grid 12) := box21995_11_gram29_leftRows.map Grid.ofRows
private theorem box21995_11_gram29_left_eq : splitChild? row21995Orientation.signs box21995_11_gram29_run0 0 0 1 11 (64676962398836) false = box21995_11_gram29_left := by decide +kernel

private def box21995_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram29_run0 0 0 1 11 (64676962398836) true).map Grid.toRows)
private def box21995_11_gram29_right : Option (Grid 12) := box21995_11_gram29_rightRows.map Grid.ofRows
private theorem box21995_11_gram29_right_eq : splitChild? row21995Orientation.signs box21995_11_gram29_run0 0 0 1 11 (64676962398836) true = box21995_11_gram29_right := by decide +kernel

private def box21995_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram29_left.bind (run row21995Orientation.signs 32 0x8431436084ba81ba63b943b8a1b463a2a342a2b142b140b1b4814351b460b640a64084ba84b154b140b18451b4a0b460a3b884a7a1b5b2a3a532a8b174b154b1a2b1a0b140b1b4a0b690b460b310a3b8a1b8a1b5a8b2a3b2a532a0b1b781b351b251b051))).map Grid.toRows)
private def box21995_11_gram30_run0 : Option (Grid 12) := box21995_11_gram30_run0Rows.map Grid.ofRows
private theorem box21995_11_gram30_run0_eq : (box21995_11_gram29_left.bind (run row21995Orientation.signs 32 0x8431436084ba81ba63b943b8a1b463a2a342a2b142b140b1b4814351b460b640a64084ba84b154b140b18451b4a0b460a3b884a7a1b5b2a3a532a8b174b154b1a2b1a0b140b1b4a0b690b460b310a3b8a1b8a1b5a8b2a3b2a532a0b1b781b351b251b051)) = box21995_11_gram30_run0 := by decide +kernel

private def box21995_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram30_run0.bind (run row21995Orientation.signs 18 0x8431436084ba81ba63b943b8a1b463a2a342a2b142b140b1b4814351b460b640a64084ba))).map Grid.toRows)
private def box21995_11_gram30_run32 : Option (Grid 12) := box21995_11_gram30_run32Rows.map Grid.ofRows
private theorem box21995_11_gram30_run32_eq : (box21995_11_gram30_run0.bind (run row21995Orientation.signs 18 0x8431436084ba81ba63b943b8a1b463a2a342a2b142b140b1b4814351b460b640a64084ba)) = box21995_11_gram30_run32 := by decide +kernel

private theorem box21995_11_gram30_run : box21995_11_gram29_left.bind (run row21995Orientation.signs 50 0x8431436084ba81ba63b943b8a1b463a2a342a2b142b140b1b4814351b460b640a64084ba84b154b140b18451b4a0b460a3b884a7a1b5b2a3a532a8b174b154b1a2b1a0b140b1b4a0b690b460b310a3b8a1b8a1b5a8b2a3b2a532a0b1b781b351b251b051) = box21995_11_gram30_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x8431436084ba81ba63b943b8a1b463a2a342a2b142b140b1b4814351b460b640a64084ba84b154b140b18451b4a0b460a3b884a7a1b5b2a3a532a8b174b154b1a2b1a0b140b1b4a0b690b460b310a3b8a1b8a1b5a8b2a3b2a532a0b1b781b351b251b051 box21995_11_gram30_run0_eq (box21995_11_gram30_run32_eq)

def box21995_11_gram30 : Tree 12 := .close 50 0x8431436084ba81ba63b943b8a1b463a2a342a2b142b140b1b4814351b460b640a64084ba84b154b140b18451b4a0b460a3b884a7a1b5b2a3a532a8b174b154b1a2b1a0b140b1b4a0b690b460b310a3b8a1b8a1b5a8b2a3b2a532a0b1b781b351b251b051
private theorem box21995_11_gram30_checked : box21995_11_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram30_run (by decide +kernel)

private def box21995_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram29_right.bind (run row21995Orientation.signs 32 0x8641863161b0b69084ba81ba86b963b9a1b8a1b481b461b4908384b1b481b4a0b4609840b64084baa8b140b18491845161b0b4a0b690b4909460a1b48493908354b140b143b0b4a0b460946098b3a0b140b191b0b4a0b690b460b310a1b8a8b2a0b1b251b051))).map Grid.toRows)
private def box21995_11_gram31_run0 : Option (Grid 12) := box21995_11_gram31_run0Rows.map Grid.ofRows
private theorem box21995_11_gram31_run0_eq : (box21995_11_gram29_right.bind (run row21995Orientation.signs 32 0x8641863161b0b69084ba81ba86b963b9a1b8a1b481b461b4908384b1b481b4a0b4609840b64084baa8b140b18491845161b0b4a0b690b4909460a1b48493908354b140b143b0b4a0b460946098b3a0b140b191b0b4a0b690b460b310a1b8a8b2a0b1b251b051)) = box21995_11_gram31_run0 := by decide +kernel

private def box21995_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram31_run0.bind (run row21995Orientation.signs 19 0x8641863161b0b69084ba81ba86b963b9a1b8a1b481b461b4908384b1b481b4a0b4609840b640))).map Grid.toRows)
private def box21995_11_gram31_run32 : Option (Grid 12) := box21995_11_gram31_run32Rows.map Grid.ofRows
private theorem box21995_11_gram31_run32_eq : (box21995_11_gram31_run0.bind (run row21995Orientation.signs 19 0x8641863161b0b69084ba81ba86b963b9a1b8a1b481b461b4908384b1b481b4a0b4609840b640)) = box21995_11_gram31_run32 := by decide +kernel

private theorem box21995_11_gram31_run : box21995_11_gram29_right.bind (run row21995Orientation.signs 51 0x8641863161b0b69084ba81ba86b963b9a1b8a1b481b461b4908384b1b481b4a0b4609840b64084baa8b140b18491845161b0b4a0b690b4909460a1b48493908354b140b143b0b4a0b460946098b3a0b140b191b0b4a0b690b460b310a1b8a8b2a0b1b251b051) = box21995_11_gram31_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0x8641863161b0b69084ba81ba86b963b9a1b8a1b481b461b4908384b1b481b4a0b4609840b64084baa8b140b18491845161b0b4a0b690b4909460a1b48493908354b140b143b0b4a0b460946098b3a0b140b191b0b4a0b690b460b310a1b8a8b2a0b1b251b051 box21995_11_gram31_run0_eq (box21995_11_gram31_run32_eq)

def box21995_11_gram31 : Tree 12 := .close 51 0x8641863161b0b69084ba81ba86b963b9a1b8a1b481b461b4908384b1b481b4a0b4609840b64084baa8b140b18491845161b0b4a0b690b4909460a1b48493908354b140b143b0b4a0b460946098b3a0b140b191b0b4a0b690b460b310a1b8a8b2a0b1b251b051
private theorem box21995_11_gram31_checked : box21995_11_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram31_run (by decide +kernel)

def box21995_11_gram29 : Tree 12 := .split 13 0xb69071203210a1b88053a8b2a3b2a0b2b351b251b05121505310 1 11 (64676962398836) box21995_11_gram30 box21995_11_gram31
private theorem box21995_11_gram29_checked : box21995_11_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram29_run box21995_11_gram29_left_eq box21995_11_gram29_right_eq box21995_11_gram30_checked box21995_11_gram31_checked

private def box21995_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram28_right.bind (run row21995Orientation.signs 32 0x40b1b4a040b1b4a0b460a0b1a1b8a1b5a8b2a532a2b1b2512153a3b2a0b2b2513210a1b8a1b5b2a32153a3b2a532a2b1b2a3b6903210a3b821538053a8b2a3b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram32_run0 : Option (Grid 12) := box21995_11_gram32_run0Rows.map Grid.ofRows
private theorem box21995_11_gram32_run0_eq : (box21995_11_gram28_right.bind (run row21995Orientation.signs 32 0x40b1b4a040b1b4a0b460a0b1a1b8a1b5a8b2a532a2b1b2512153a3b2a0b2b2513210a1b8a1b5b2a32153a3b2a532a2b1b2a3b6903210a3b821538053a8b2a3b2b351b251b051325021505310)) = box21995_11_gram32_run0 := by decide +kernel

private def box21995_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram32_run0.bind (run row21995Orientation.signs 6 0x40b1b4a040b1b4a0b460a0b1))).map Grid.toRows)
private def box21995_11_gram32_run32 : Option (Grid 12) := box21995_11_gram32_run32Rows.map Grid.ofRows
private theorem box21995_11_gram32_run32_eq : (box21995_11_gram32_run0.bind (run row21995Orientation.signs 6 0x40b1b4a040b1b4a0b460a0b1)) = box21995_11_gram32_run32 := by decide +kernel

private theorem box21995_11_gram32_run : box21995_11_gram28_right.bind (run row21995Orientation.signs 38 0x40b1b4a040b1b4a0b460a0b1a1b8a1b5a8b2a532a2b1b2512153a3b2a0b2b2513210a1b8a1b5b2a32153a3b2a532a2b1b2a3b6903210a3b821538053a8b2a3b2b351b251b051325021505310) = box21995_11_gram32_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x40b1b4a040b1b4a0b460a0b1a1b8a1b5a8b2a532a2b1b2512153a3b2a0b2b2513210a1b8a1b5b2a32153a3b2a532a2b1b2a3b6903210a3b821538053a8b2a3b2b351b251b051325021505310 box21995_11_gram32_run0_eq (box21995_11_gram32_run32_eq)

private def box21995_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram32_run32 0 0 1 11 (64676962398836) false).map Grid.toRows)
private def box21995_11_gram32_left : Option (Grid 12) := box21995_11_gram32_leftRows.map Grid.ofRows
private theorem box21995_11_gram32_left_eq : splitChild? row21995Orientation.signs box21995_11_gram32_run32 0 0 1 11 (64676962398836) false = box21995_11_gram32_left := by decide +kernel

private def box21995_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram32_run32 0 0 1 11 (64676962398836) true).map Grid.toRows)
private def box21995_11_gram32_right : Option (Grid 12) := box21995_11_gram32_rightRows.map Grid.ofRows
private theorem box21995_11_gram32_right_eq : splitChild? row21995Orientation.signs box21995_11_gram32_run32 0 0 1 11 (64676962398836) true = box21995_11_gram32_right := by decide +kernel

private def box21995_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram32_left.bind (run row21995Orientation.signs 32 0xa09690a4a094a0549083a532a5b154b1a0b140b194b0b4a0b49094609840a64084ba9083a3b2a8b140b1b4a0b4909460a1b898b3a0b140b1b351b251b051b4a0))).map Grid.toRows)
private def box21995_11_gram33_run0 : Option (Grid 12) := box21995_11_gram33_run0Rows.map Grid.ofRows
private theorem box21995_11_gram33_run0_eq : (box21995_11_gram32_left.bind (run row21995Orientation.signs 32 0xa09690a4a094a0549083a532a5b154b1a0b140b194b0b4a0b49094609840a64084ba9083a3b2a8b140b1b4a0b4909460a1b898b3a0b140b1b351b251b051b4a0)) = box21995_11_gram33_run0 := by decide +kernel

private theorem box21995_11_gram33_run : box21995_11_gram32_left.bind (run row21995Orientation.signs 32 0xa09690a4a094a0549083a532a5b154b1a0b140b194b0b4a0b49094609840a64084ba9083a3b2a8b140b1b4a0b4909460a1b898b3a0b140b1b351b251b051b4a0) = box21995_11_gram33_run0 :=
  box21995_11_gram33_run0_eq

def box21995_11_gram33 : Tree 12 := .close 32 0xa09690a4a094a0549083a532a5b154b1a0b140b194b0b4a0b49094609840a64084ba9083a3b2a8b140b1b4a0b4909460a1b898b3a0b140b1b351b251b051b4a0
private theorem box21995_11_gram33_checked : box21995_11_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram33_run (by decide +kernel)

private def box21995_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram32_right.bind (run row21995Orientation.signs 28 0xa09690a4a094a0b140b194b0b4a09460a640a1b49083a0b140b1b4a0b4909460a1b898b39083a8b198b1a0b180b140b1b351b05191b0b4a0))).map Grid.toRows)
private def box21995_11_gram34_run0 : Option (Grid 12) := box21995_11_gram34_run0Rows.map Grid.ofRows
private theorem box21995_11_gram34_run0_eq : (box21995_11_gram32_right.bind (run row21995Orientation.signs 28 0xa09690a4a094a0b140b194b0b4a09460a640a1b49083a0b140b1b4a0b4909460a1b898b39083a8b198b1a0b180b140b1b351b05191b0b4a0)) = box21995_11_gram34_run0 := by decide +kernel

private theorem box21995_11_gram34_run : box21995_11_gram32_right.bind (run row21995Orientation.signs 28 0xa09690a4a094a0b140b194b0b4a09460a640a1b49083a0b140b1b4a0b4909460a1b898b39083a8b198b1a0b180b140b1b351b05191b0b4a0) = box21995_11_gram34_run0 :=
  box21995_11_gram34_run0_eq

def box21995_11_gram34 : Tree 12 := .close 28 0xa09690a4a094a0b140b194b0b4a09460a640a1b49083a0b140b1b4a0b4909460a1b898b39083a8b198b1a0b180b140b1b351b05191b0b4a0
private theorem box21995_11_gram34_checked : box21995_11_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram34_run (by decide +kernel)

def box21995_11_gram32 : Tree 12 := .split 38 0x40b1b4a040b1b4a0b460a0b1a1b8a1b5a8b2a532a2b1b2512153a3b2a0b2b2513210a1b8a1b5b2a32153a3b2a532a2b1b2a3b6903210a3b821538053a8b2a3b2b351b251b051325021505310 1 11 (64676962398836) box21995_11_gram33 box21995_11_gram34
private theorem box21995_11_gram32_checked : box21995_11_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram32_run box21995_11_gram32_left_eq box21995_11_gram32_right_eq box21995_11_gram33_checked box21995_11_gram34_checked

def box21995_11_gram28 : Tree 12 := .split 0 0x0 0 5 (197479361566427) box21995_11_gram29 box21995_11_gram32
private theorem box21995_11_gram28_checked : box21995_11_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram28_run box21995_11_gram28_left_eq box21995_11_gram28_right_eq box21995_11_gram29_checked box21995_11_gram32_checked

def box21995_11_gram24 : Tree 12 := .split 10 0x712021537032b720b3103210b251b05121505310 1 11 (59079677828302) box21995_11_gram25 box21995_11_gram28
theorem box21995_11_gram24_checked : box21995_11_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram24_run box21995_11_gram24_left_eq box21995_11_gram24_right_eq box21995_11_gram25_checked box21995_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
