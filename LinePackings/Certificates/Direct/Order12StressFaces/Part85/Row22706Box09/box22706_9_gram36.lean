module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.Bounds

/-! # Gram checks for row 22706 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram35_left.bind (run row22706Orientation.signs 3 0xa240a1549541))).map Grid.toRows)
private def box22706_9_gram36_run0 : Option (Grid 12) := box22706_9_gram36_run0Rows.map Grid.ofRows
private theorem box22706_9_gram36_run0_eq : (box22706_9_gram35_left.bind (run row22706Orientation.signs 3 0xa240a1549541)) = box22706_9_gram36_run0 := by decide +kernel

private theorem box22706_9_gram36_run : box22706_9_gram35_left.bind (run row22706Orientation.signs 3 0xa240a1549541) = box22706_9_gram36_run0 :=
  box22706_9_gram36_run0_eq

private def box22706_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram36_run0 0 0 0 5 (187138265336244) false).map Grid.toRows)
private def box22706_9_gram36_left : Option (Grid 12) := box22706_9_gram36_leftRows.map Grid.ofRows
private theorem box22706_9_gram36_left_eq : splitChild? row22706Orientation.signs box22706_9_gram36_run0 0 0 0 5 (187138265336244) false = box22706_9_gram36_left := by decide +kernel

private def box22706_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram36_run0 0 0 0 5 (187138265336244) true).map Grid.toRows)
private def box22706_9_gram36_right : Option (Grid 12) := box22706_9_gram36_rightRows.map Grid.ofRows
private theorem box22706_9_gram36_right_eq : splitChild? row22706Orientation.signs box22706_9_gram36_run0 0 0 0 5 (187138265336244) true = box22706_9_gram36_right := by decide +kernel

private def box22706_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram36_left.bind (run row22706Orientation.signs 30 0xb083b3a2a253b062a32121303210b2a6a253a32121303210a25321303210a321a64021303210a39564909540a2406052a05180514051215065405310))).map Grid.toRows)
private def box22706_9_gram37_run0 : Option (Grid 12) := box22706_9_gram37_run0Rows.map Grid.ofRows
private theorem box22706_9_gram37_run0_eq : (box22706_9_gram36_left.bind (run row22706Orientation.signs 30 0xb083b3a2a253b062a32121303210b2a6a253a32121303210a25321303210a321a64021303210a39564909540a2406052a05180514051215065405310)) = box22706_9_gram37_run0 := by decide +kernel

private theorem box22706_9_gram37_run : box22706_9_gram36_left.bind (run row22706Orientation.signs 30 0xb083b3a2a253b062a32121303210b2a6a253a32121303210a25321303210a321a64021303210a39564909540a2406052a05180514051215065405310) = box22706_9_gram37_run0 :=
  box22706_9_gram37_run0_eq

private def box22706_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram37_run0 0 0 4 5 (128179377662662) false).map Grid.toRows)
private def box22706_9_gram37_left : Option (Grid 12) := box22706_9_gram37_leftRows.map Grid.ofRows
private theorem box22706_9_gram37_left_eq : splitChild? row22706Orientation.signs box22706_9_gram37_run0 0 0 4 5 (128179377662662) false = box22706_9_gram37_left := by decide +kernel

private def box22706_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram37_run0 0 0 4 5 (128179377662662) true).map Grid.toRows)
private def box22706_9_gram37_right : Option (Grid 12) := box22706_9_gram37_rightRows.map Grid.ofRows
private theorem box22706_9_gram37_right_eq : splitChild? row22706Orientation.signs box22706_9_gram37_run0 0 0 4 5 (128179377662662) true = box22706_9_gram37_right := by decide +kernel

private def box22706_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram37_left.bind (run row22706Orientation.signs 32 0xb064b08364b0b4a06490b31090b8a0b680b460b4b1a4b064b083b3a264b0b9a0b4a0b960b4608430b264b064b083b3a2a321b4a0b2a6b0839853a253b3a2a051a341a321b4604250a640a154a054425343514051))).map Grid.toRows)
private def box22706_9_gram38_run0 : Option (Grid 12) := box22706_9_gram38_run0Rows.map Grid.ofRows
private theorem box22706_9_gram38_run0_eq : (box22706_9_gram37_left.bind (run row22706Orientation.signs 32 0xb064b08364b0b4a06490b31090b8a0b680b460b4b1a4b064b083b3a264b0b9a0b4a0b960b4608430b264b064b083b3a2a321b4a0b2a6b0839853a253b3a2a051a341a321b4604250a640a154a054425343514051)) = box22706_9_gram38_run0 := by decide +kernel

private def box22706_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram38_run0.bind (run row22706Orientation.signs 10 0xb064b08364b0b4a06490b31090b8a0b680b460b4))).map Grid.toRows)
private def box22706_9_gram38_run32 : Option (Grid 12) := box22706_9_gram38_run32Rows.map Grid.ofRows
private theorem box22706_9_gram38_run32_eq : (box22706_9_gram38_run0.bind (run row22706Orientation.signs 10 0xb064b08364b0b4a06490b31090b8a0b680b460b4)) = box22706_9_gram38_run32 := by decide +kernel

private theorem box22706_9_gram38_run : box22706_9_gram37_left.bind (run row22706Orientation.signs 42 0xb064b08364b0b4a06490b31090b8a0b680b460b4b1a4b064b083b3a264b0b9a0b4a0b960b4608430b264b064b083b3a2a321b4a0b2a6b0839853a253b3a2a051a341a321b4604250a640a154a054425343514051) = box22706_9_gram38_run32 :=
  run_from_eq row22706Orientation.signs 32 10 0xb064b08364b0b4a06490b31090b8a0b680b460b4b1a4b064b083b3a264b0b9a0b4a0b960b4608430b264b064b083b3a2a321b4a0b2a6b0839853a253b3a2a051a341a321b4604250a640a154a054425343514051 box22706_9_gram38_run0_eq (box22706_9_gram38_run32_eq)

def box22706_9_gram38 : Tree 12 := .close 42 0xb064b08364b0b4a06490b31090b8a0b680b460b4b1a4b064b083b3a264b0b9a0b4a0b960b4608430b264b064b083b3a2a321b4a0b2a6b0839853a253b3a2a051a341a321b4604250a640a154a054425343514051
private theorem box22706_9_gram38_checked : box22706_9_gram38.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box22706_9_gram38_run (by decide +kernel)

private def box22706_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram37_right.bind (run row22706Orientation.signs 32 0xb083b310b1a4b064b08364b0b4a0b460b340a0b6b064b083b3a2a321b4a0a640a395b264b083a253b3a2a051a321b4a0b46042509540a395a154a0544253435140519540))).map Grid.toRows)
private def box22706_9_gram39_run0 : Option (Grid 12) := box22706_9_gram39_run0Rows.map Grid.ofRows
private theorem box22706_9_gram39_run0_eq : (box22706_9_gram37_right.bind (run row22706Orientation.signs 32 0xb083b310b1a4b064b08364b0b4a0b460b340a0b6b064b083b3a2a321b4a0a640a395b264b083a253b3a2a051a321b4a0b46042509540a395a154a0544253435140519540)) = box22706_9_gram39_run0 := by decide +kernel

private def box22706_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram39_run0.bind (run row22706Orientation.signs 2 0xb083b310))).map Grid.toRows)
private def box22706_9_gram39_run32 : Option (Grid 12) := box22706_9_gram39_run32Rows.map Grid.ofRows
private theorem box22706_9_gram39_run32_eq : (box22706_9_gram39_run0.bind (run row22706Orientation.signs 2 0xb083b310)) = box22706_9_gram39_run32 := by decide +kernel

private theorem box22706_9_gram39_run : box22706_9_gram37_right.bind (run row22706Orientation.signs 34 0xb083b310b1a4b064b08364b0b4a0b460b340a0b6b064b083b3a2a321b4a0a640a395b264b083a253b3a2a051a321b4a0b46042509540a395a154a0544253435140519540) = box22706_9_gram39_run32 :=
  run_from_eq row22706Orientation.signs 32 2 0xb083b310b1a4b064b08364b0b4a0b460b340a0b6b064b083b3a2a321b4a0a640a395b264b083a253b3a2a051a321b4a0b46042509540a395a154a0544253435140519540 box22706_9_gram39_run0_eq (box22706_9_gram39_run32_eq)

def box22706_9_gram39 : Tree 12 := .close 34 0xb083b310b1a4b064b08364b0b4a0b460b340a0b6b064b083b3a2a321b4a0a640a395b264b083a253b3a2a051a321b4a0b46042509540a395a154a0544253435140519540
private theorem box22706_9_gram39_checked : box22706_9_gram39.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box22706_9_gram39_run (by decide +kernel)

def box22706_9_gram37 : Tree 12 := .split 30 0xb083b3a2a253b062a32121303210b2a6a253a32121303210a25321303210a321a64021303210a39564909540a2406052a05180514051215065405310 4 5 (128179377662662) box22706_9_gram38 box22706_9_gram39
private theorem box22706_9_gram37_checked : box22706_9_gram37.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box22706_9_gram37_run box22706_9_gram37_left_eq box22706_9_gram37_right_eq box22706_9_gram38_checked box22706_9_gram39_checked

private def box22706_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram36_right.bind (run row22706Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22706_9_gram40_run0 : Option (Grid 12) := box22706_9_gram40_run0Rows.map Grid.ofRows
private theorem box22706_9_gram40_run0_eq : (box22706_9_gram36_right.bind (run row22706Orientation.signs 3 0x914343515310)) = box22706_9_gram40_run0 := by decide +kernel

private theorem box22706_9_gram40_run : box22706_9_gram36_right.bind (run row22706Orientation.signs 3 0x914343515310) = box22706_9_gram40_run0 :=
  box22706_9_gram40_run0_eq

private def box22706_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram40_run0 0 0 4 5 (128179377662662) false).map Grid.toRows)
private def box22706_9_gram40_left : Option (Grid 12) := box22706_9_gram40_leftRows.map Grid.ofRows
private theorem box22706_9_gram40_left_eq : splitChild? row22706Orientation.signs box22706_9_gram40_run0 0 0 4 5 (128179377662662) false = box22706_9_gram40_left := by decide +kernel

private def box22706_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram40_run0 0 0 4 5 (128179377662662) true).map Grid.toRows)
private def box22706_9_gram40_right : Option (Grid 12) := box22706_9_gram40_rightRows.map Grid.ofRows
private theorem box22706_9_gram40_right_eq : splitChild? row22706Orientation.signs box22706_9_gram40_run0 0 0 4 5 (128179377662662) true = box22706_9_gram40_right := by decide +kernel

private def box22706_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram40_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051))).map Grid.toRows)
private def box22706_9_gram41_run0 : Option (Grid 12) := box22706_9_gram41_run0Rows.map Grid.ofRows
private theorem box22706_9_gram41_run0_eq : (box22706_9_gram40_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051)) = box22706_9_gram41_run0 := by decide +kernel

private theorem box22706_9_gram41_run : box22706_9_gram40_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051) = box22706_9_gram41_run0 :=
  box22706_9_gram41_run0_eq

private def box22706_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram41_run0 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22706_9_gram41_left : Option (Grid 12) := box22706_9_gram41_leftRows.map Grid.ofRows
private theorem box22706_9_gram41_left_eq : splitChild? row22706Orientation.signs box22706_9_gram41_run0 0 0 0 5 (197310253772042) false = box22706_9_gram41_left := by decide +kernel

private def box22706_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram41_run0 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22706_9_gram41_right : Option (Grid 12) := box22706_9_gram41_rightRows.map Grid.ofRows
private theorem box22706_9_gram41_right_eq : splitChild? row22706Orientation.signs box22706_9_gram41_run0 0 0 0 5 (197310253772042) true = box22706_9_gram41_right := by decide +kernel

private def box22706_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram41_left.bind (run row22706Orientation.signs 32 0x312032b8b296b28382b1b9a0b940b340b130b296b064b083b3a2b1a28271b9a0b4a080bab1a571a4b264b064a754b0834253b3a275328032b4a092a06490a940a8303210b2a6b4a5b583b083a753a253b043b3a2605275328271a35173514351a051805140513250215065405310))).map Grid.toRows)
private def box22706_9_gram42_run0 : Option (Grid 12) := box22706_9_gram42_run0Rows.map Grid.ofRows
private theorem box22706_9_gram42_run0_eq : (box22706_9_gram41_left.bind (run row22706Orientation.signs 32 0x312032b8b296b28382b1b9a0b940b340b130b296b064b083b3a2b1a28271b9a0b4a080bab1a571a4b264b064a754b0834253b3a275328032b4a092a06490a940a8303210b2a6b4a5b583b083a753a253b043b3a2605275328271a35173514351a051805140513250215065405310)) = box22706_9_gram42_run0 := by decide +kernel

private def box22706_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram42_run0.bind (run row22706Orientation.signs 23 0x312032b8b296b28382b1b9a0b940b340b130b296b064b083b3a2b1a28271b9a0b4a080bab1a571a4b264b064a754))).map Grid.toRows)
private def box22706_9_gram42_run32 : Option (Grid 12) := box22706_9_gram42_run32Rows.map Grid.ofRows
private theorem box22706_9_gram42_run32_eq : (box22706_9_gram42_run0.bind (run row22706Orientation.signs 23 0x312032b8b296b28382b1b9a0b940b340b130b296b064b083b3a2b1a28271b9a0b4a080bab1a571a4b264b064a754)) = box22706_9_gram42_run32 := by decide +kernel

private theorem box22706_9_gram42_run : box22706_9_gram41_left.bind (run row22706Orientation.signs 55 0x312032b8b296b28382b1b9a0b940b340b130b296b064b083b3a2b1a28271b9a0b4a080bab1a571a4b264b064a754b0834253b3a275328032b4a092a06490a940a8303210b2a6b4a5b583b083a753a253b043b3a2605275328271a35173514351a051805140513250215065405310) = box22706_9_gram42_run32 :=
  run_from_eq row22706Orientation.signs 32 23 0x312032b8b296b28382b1b9a0b940b340b130b296b064b083b3a2b1a28271b9a0b4a080bab1a571a4b264b064a754b0834253b3a275328032b4a092a06490a940a8303210b2a6b4a5b583b083a753a253b043b3a2605275328271a35173514351a051805140513250215065405310 box22706_9_gram42_run0_eq (box22706_9_gram42_run32_eq)

def box22706_9_gram42 : Tree 12 := .close 55 0x312032b8b296b28382b1b9a0b940b340b130b296b064b083b3a2b1a28271b9a0b4a080bab1a571a4b264b064a754b0834253b3a275328032b4a092a06490a940a8303210b2a6b4a5b583b083a753a253b043b3a2605275328271a35173514351a051805140513250215065405310
private theorem box22706_9_gram42_checked : box22706_9_gram42.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box22706_9_gram42_run (by decide +kernel)

private def box22706_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram41_right.bind (run row22706Orientation.signs 32 0x32b8b29682b192a0b940b340b296b064b193b083a253a3b2b1a2b4a0b960b940b3403210b29680b4b064b283b0832153b3a28271b9a0b4a080bab29671a4b064a754b083b3a2a821b9a0b4a0b296b1a5b064b083b3a275328021b9a0b4a084303210b264b064b08342532153b3a2b0428271b4a092a0a9403210b2a6a09571a4a754b0832153b043b3a2a73275328032827195416490a6403210b2a6b4a5b583a2534253215391439043b3a2a3514351a0514051325021505310))).map Grid.toRows)
private def box22706_9_gram43_run0 : Option (Grid 12) := box22706_9_gram43_run0Rows.map Grid.ofRows
private theorem box22706_9_gram43_run0_eq : (box22706_9_gram41_right.bind (run row22706Orientation.signs 32 0x32b8b29682b192a0b940b340b296b064b193b083a253a3b2b1a2b4a0b960b940b3403210b29680b4b064b283b0832153b3a28271b9a0b4a080bab29671a4b064a754b083b3a2a821b9a0b4a0b296b1a5b064b083b3a275328021b9a0b4a084303210b264b064b08342532153b3a2b0428271b4a092a0a9403210b2a6a09571a4a754b0832153b043b3a2a73275328032827195416490a6403210b2a6b4a5b583a2534253215391439043b3a2a3514351a0514051325021505310)) = box22706_9_gram43_run0 := by decide +kernel

private def box22706_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram43_run0.bind (run row22706Orientation.signs 32 0x32b8b29682b192a0b940b340b296b064b193b083a253a3b2b1a2b4a0b960b940b3403210b29680b4b064b283b0832153b3a28271b9a0b4a080bab29671a4b064a754b083b3a2a821b9a0b4a0b296b1a5b064b083b3a275328021b9a0b4a084303210b264b064b08342532153b3a2b0428271b4a092a0a9403210))).map Grid.toRows)
private def box22706_9_gram43_run32 : Option (Grid 12) := box22706_9_gram43_run32Rows.map Grid.ofRows
private theorem box22706_9_gram43_run32_eq : (box22706_9_gram43_run0.bind (run row22706Orientation.signs 32 0x32b8b29682b192a0b940b340b296b064b193b083a253a3b2b1a2b4a0b960b940b3403210b29680b4b064b283b0832153b3a28271b9a0b4a080bab29671a4b064a754b083b3a2a821b9a0b4a0b296b1a5b064b083b3a275328021b9a0b4a084303210b264b064b08342532153b3a2b0428271b4a092a0a9403210)) = box22706_9_gram43_run32 := by decide +kernel

private def box22706_9_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram43_run32.bind (run row22706Orientation.signs 29 0x32b8b29682b192a0b940b340b296b064b193b083a253a3b2b1a2b4a0b960b940b3403210b29680b4b064b283b0832153b3a28271b9a0b4a080ba))).map Grid.toRows)
private def box22706_9_gram43_run64 : Option (Grid 12) := box22706_9_gram43_run64Rows.map Grid.ofRows
private theorem box22706_9_gram43_run64_eq : (box22706_9_gram43_run32.bind (run row22706Orientation.signs 29 0x32b8b29682b192a0b940b340b296b064b193b083a253a3b2b1a2b4a0b960b940b3403210b29680b4b064b283b0832153b3a28271b9a0b4a080ba)) = box22706_9_gram43_run64 := by decide +kernel

private theorem box22706_9_gram43_run : box22706_9_gram41_right.bind (run row22706Orientation.signs 93 0x32b8b29682b192a0b940b340b296b064b193b083a253a3b2b1a2b4a0b960b940b3403210b29680b4b064b283b0832153b3a28271b9a0b4a080bab29671a4b064a754b083b3a2a821b9a0b4a0b296b1a5b064b083b3a275328021b9a0b4a084303210b264b064b08342532153b3a2b0428271b4a092a0a9403210b2a6a09571a4a754b0832153b043b3a2a73275328032827195416490a6403210b2a6b4a5b583a2534253215391439043b3a2a3514351a0514051325021505310) = box22706_9_gram43_run64 :=
  run_from_eq row22706Orientation.signs 32 61 0x32b8b29682b192a0b940b340b296b064b193b083a253a3b2b1a2b4a0b960b940b3403210b29680b4b064b283b0832153b3a28271b9a0b4a080bab29671a4b064a754b083b3a2a821b9a0b4a0b296b1a5b064b083b3a275328021b9a0b4a084303210b264b064b08342532153b3a2b0428271b4a092a0a9403210b2a6a09571a4a754b0832153b043b3a2a73275328032827195416490a6403210b2a6b4a5b583a2534253215391439043b3a2a3514351a0514051325021505310 box22706_9_gram43_run0_eq (run_from_eq row22706Orientation.signs 32 29 0x32b8b29682b192a0b940b340b296b064b193b083a253a3b2b1a2b4a0b960b940b3403210b29680b4b064b283b0832153b3a28271b9a0b4a080bab29671a4b064a754b083b3a2a821b9a0b4a0b296b1a5b064b083b3a275328021b9a0b4a084303210b264b064b08342532153b3a2b0428271b4a092a0a9403210 box22706_9_gram43_run32_eq (box22706_9_gram43_run64_eq))

def box22706_9_gram43 : Tree 12 := .close 93 0x32b8b29682b192a0b940b340b296b064b193b083a253a3b2b1a2b4a0b960b940b3403210b29680b4b064b283b0832153b3a28271b9a0b4a080bab29671a4b064a754b083b3a2a821b9a0b4a0b296b1a5b064b083b3a275328021b9a0b4a084303210b264b064b08342532153b3a2b0428271b4a092a0a9403210b2a6a09571a4a754b0832153b043b3a2a73275328032827195416490a6403210b2a6b4a5b583a2534253215391439043b3a2a3514351a0514051325021505310
private theorem box22706_9_gram43_checked : box22706_9_gram43.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box22706_9_gram43_run (by decide +kernel)

def box22706_9_gram41 : Tree 12 := .split 8 0xb2a6a640a253a351a051a354a1544051 0 5 (197310253772042) box22706_9_gram42 box22706_9_gram43
private theorem box22706_9_gram41_checked : box22706_9_gram41.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box22706_9_gram41_run box22706_9_gram41_left_eq box22706_9_gram41_right_eq box22706_9_gram42_checked box22706_9_gram43_checked

private def box22706_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram40_right.bind (run row22706Orientation.signs 21 0xa253a6403240b2a6a395a095a2539541a640a395a0959754a354a154a054425391434351405195419540))).map Grid.toRows)
private def box22706_9_gram44_run0 : Option (Grid 12) := box22706_9_gram44_run0Rows.map Grid.ofRows
private theorem box22706_9_gram44_run0_eq : (box22706_9_gram40_right.bind (run row22706Orientation.signs 21 0xa253a6403240b2a6a395a095a2539541a640a395a0959754a354a154a054425391434351405195419540)) = box22706_9_gram44_run0 := by decide +kernel

private theorem box22706_9_gram44_run : box22706_9_gram40_right.bind (run row22706Orientation.signs 21 0xa253a6403240b2a6a395a095a2539541a640a395a0959754a354a154a054425391434351405195419540) = box22706_9_gram44_run0 :=
  box22706_9_gram44_run0_eq

private def box22706_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram44_run0 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22706_9_gram44_left : Option (Grid 12) := box22706_9_gram44_leftRows.map Grid.ofRows
private theorem box22706_9_gram44_left_eq : splitChild? row22706Orientation.signs box22706_9_gram44_run0 0 0 0 5 (197310253772042) false = box22706_9_gram44_left := by decide +kernel

private def box22706_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram44_run0 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22706_9_gram44_right : Option (Grid 12) := box22706_9_gram44_rightRows.map Grid.ofRows
private theorem box22706_9_gram44_right_eq : splitChild? row22706Orientation.signs box22706_9_gram44_run0 0 0 0 5 (197310253772042) true = box22706_9_gram44_right := by decide +kernel

private def box22706_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram44_left.bind (run row22706Orientation.signs 32 0xa6406420a0b660b4b083a6b0b4a06490b460b34060b4b064b083b3a2b4a0a64080bab264b064b083a2534253b3a280328271b4a06490a8303210b2a6b4a5a395a0957194b583b0839753a253b0439043b3a260527532a35173514351a051805140513250215065405310))).map Grid.toRows)
private def box22706_9_gram45_run0 : Option (Grid 12) := box22706_9_gram45_run0Rows.map Grid.ofRows
private theorem box22706_9_gram45_run0_eq : (box22706_9_gram44_left.bind (run row22706Orientation.signs 32 0xa6406420a0b660b4b083a6b0b4a06490b460b34060b4b064b083b3a2b4a0a64080bab264b064b083a2534253b3a280328271b4a06490a8303210b2a6b4a5a395a0957194b583b0839753a253b0439043b3a260527532a35173514351a051805140513250215065405310)) = box22706_9_gram45_run0 := by decide +kernel

private def box22706_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram45_run0.bind (run row22706Orientation.signs 21 0xa6406420a0b660b4b083a6b0b4a06490b460b34060b4b064b083b3a2b4a0a64080bab264b064b083a253))).map Grid.toRows)
private def box22706_9_gram45_run32 : Option (Grid 12) := box22706_9_gram45_run32Rows.map Grid.ofRows
private theorem box22706_9_gram45_run32_eq : (box22706_9_gram45_run0.bind (run row22706Orientation.signs 21 0xa6406420a0b660b4b083a6b0b4a06490b460b34060b4b064b083b3a2b4a0a64080bab264b064b083a253)) = box22706_9_gram45_run32 := by decide +kernel

private theorem box22706_9_gram45_run : box22706_9_gram44_left.bind (run row22706Orientation.signs 53 0xa6406420a0b660b4b083a6b0b4a06490b460b34060b4b064b083b3a2b4a0a64080bab264b064b083a2534253b3a280328271b4a06490a8303210b2a6b4a5a395a0957194b583b0839753a253b0439043b3a260527532a35173514351a051805140513250215065405310) = box22706_9_gram45_run32 :=
  run_from_eq row22706Orientation.signs 32 21 0xa6406420a0b660b4b083a6b0b4a06490b460b34060b4b064b083b3a2b4a0a64080bab264b064b083a2534253b3a280328271b4a06490a8303210b2a6b4a5a395a0957194b583b0839753a253b0439043b3a260527532a35173514351a051805140513250215065405310 box22706_9_gram45_run0_eq (box22706_9_gram45_run32_eq)

def box22706_9_gram45 : Tree 12 := .close 53 0xa6406420a0b660b4b083a6b0b4a06490b460b34060b4b064b083b3a2b4a0a64080bab264b064b083a2534253b3a280328271b4a06490a8303210b2a6b4a5a395a0957194b583b0839753a253b0439043b3a260527532a35173514351a051805140513250215065405310
private theorem box22706_9_gram45_checked : box22706_9_gram45.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box22706_9_gram45_run (by decide +kernel)

private def box22706_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram44_right.bind (run row22706Orientation.signs 32 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0b960b340b240b296b064b083a2534253a3b2b3a2b9a0b4a080bab296a895b064b193b083b3a2b9a0b4a0b264b064b083b3a2b4a092a0321080a9b2a6b0839853a25342532153b043b3a2753285716490a940a6403210b2a6b4a5a395a09571948093b58398539753a253215395439043b3a2a3514351a0514051325021505310))).map Grid.toRows)
private def box22706_9_gram46_run0 : Option (Grid 12) := box22706_9_gram46_run0Rows.map Grid.ofRows
private theorem box22706_9_gram46_run0_eq : (box22706_9_gram44_right.bind (run row22706Orientation.signs 32 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0b960b340b240b296b064b083a2534253a3b2b3a2b9a0b4a080bab296a895b064b193b083b3a2b9a0b4a0b264b064b083b3a2b4a092a0321080a9b2a6b0839853a25342532153b043b3a2753285716490a940a6403210b2a6b4a5a395a09571948093b58398539753a253215395439043b3a2a3514351a0514051325021505310)) = box22706_9_gram46_run0 := by decide +kernel

private def box22706_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram46_run0.bind (run row22706Orientation.signs 32 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0b960b340b240b296b064b083a2534253a3b2b3a2b9a0b4a080bab296a895b064b193b083b3a2b9a0b4a0b264b064b083b3a2b4a092a0321080a9b2a6b0839853))).map Grid.toRows)
private def box22706_9_gram46_run32 : Option (Grid 12) := box22706_9_gram46_run32Rows.map Grid.ofRows
private theorem box22706_9_gram46_run32_eq : (box22706_9_gram46_run0.bind (run row22706Orientation.signs 32 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0b960b340b240b296b064b083a2534253a3b2b3a2b9a0b4a080bab296a895b064b193b083b3a2b9a0b4a0b264b064b083b3a2b4a092a0321080a9b2a6b0839853)) = box22706_9_gram46_run32 := by decide +kernel

private def box22706_9_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram46_run32.bind (run row22706Orientation.signs 32 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0))).map Grid.toRows)
private def box22706_9_gram46_run64 : Option (Grid 12) := box22706_9_gram46_run64Rows.map Grid.ofRows
private theorem box22706_9_gram46_run64_eq : (box22706_9_gram46_run32.bind (run row22706Orientation.signs 32 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0)) = box22706_9_gram46_run64 := by decide +kernel

private def box22706_9_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram46_run64.bind (run row22706Orientation.signs 4 0xb4a0b460642042b7))).map Grid.toRows)
private def box22706_9_gram46_run96 : Option (Grid 12) := box22706_9_gram46_run96Rows.map Grid.ofRows
private theorem box22706_9_gram46_run96_eq : (box22706_9_gram46_run64.bind (run row22706Orientation.signs 4 0xb4a0b460642042b7)) = box22706_9_gram46_run96 := by decide +kernel

private theorem box22706_9_gram46_run : box22706_9_gram44_right.bind (run row22706Orientation.signs 100 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0b960b340b240b296b064b083a2534253a3b2b3a2b9a0b4a080bab296a895b064b193b083b3a2b9a0b4a0b264b064b083b3a2b4a092a0321080a9b2a6b0839853a25342532153b043b3a2753285716490a940a6403210b2a6b4a5a395a09571948093b58398539753a253215395439043b3a2a3514351a0514051325021505310) = box22706_9_gram46_run96 :=
  run_from_eq row22706Orientation.signs 32 68 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0b960b340b240b296b064b083a2534253a3b2b3a2b9a0b4a080bab296a895b064b193b083b3a2b9a0b4a0b264b064b083b3a2b4a092a0321080a9b2a6b0839853a25342532153b043b3a2753285716490a940a6403210b2a6b4a5a395a09571948093b58398539753a253215395439043b3a2a3514351a0514051325021505310 box22706_9_gram46_run0_eq (run_from_eq row22706Orientation.signs 32 36 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0b960b340b240b296b064b083a2534253a3b2b3a2b9a0b4a080bab296a895b064b193b083b3a2b9a0b4a0b264b064b083b3a2b4a092a0321080a9b2a6b0839853 box22706_9_gram46_run32_eq (run_from_eq row22706Orientation.signs 32 4 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0 box22706_9_gram46_run64_eq (box22706_9_gram46_run96_eq)))

def box22706_9_gram46 : Tree 12 := .close 100 0xb4a0b460642042b7a0b6b29660b4b064b0836042b732b78164b042b0b4a092a06490b460b940a640b340b29660b47194b064b193b0839753a253a3b2b1a2604264b0b9a0b4a092a0b960b340b240b296b064b083a2534253a3b2b3a2b9a0b4a080bab296a895b064b193b083b3a2b9a0b4a0b264b064b083b3a2b4a092a0321080a9b2a6b0839853a25342532153b043b3a2753285716490a940a6403210b2a6b4a5a395a09571948093b58398539753a253215395439043b3a2a3514351a0514051325021505310
private theorem box22706_9_gram46_checked : box22706_9_gram46.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box22706_9_gram46_run (by decide +kernel)

def box22706_9_gram44 : Tree 12 := .split 21 0xa253a6403240b2a6a395a095a2539541a640a395a0959754a354a154a054425391434351405195419540 0 5 (197310253772042) box22706_9_gram45 box22706_9_gram46
private theorem box22706_9_gram44_checked : box22706_9_gram44.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram44_run box22706_9_gram44_left_eq box22706_9_gram44_right_eq box22706_9_gram45_checked box22706_9_gram46_checked

def box22706_9_gram40 : Tree 12 := .split 3 0x914343515310 4 5 (128179377662662) box22706_9_gram41 box22706_9_gram44
private theorem box22706_9_gram40_checked : box22706_9_gram40.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram40_run box22706_9_gram40_left_eq box22706_9_gram40_right_eq box22706_9_gram41_checked box22706_9_gram44_checked

def box22706_9_gram36 : Tree 12 := .split 3 0xa240a1549541 0 5 (187138265336244) box22706_9_gram37 box22706_9_gram40
theorem box22706_9_gram36_checked : box22706_9_gram36.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box22706_9_gram36_run box22706_9_gram36_left_eq box22706_9_gram36_right_eq box22706_9_gram37_checked box22706_9_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
