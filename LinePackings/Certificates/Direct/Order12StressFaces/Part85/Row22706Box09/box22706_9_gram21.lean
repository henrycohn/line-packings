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
private def box22706_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram5_right.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
private def box22706_9_gram21_run0 : Option (Grid 12) := box22706_9_gram21_run0Rows.map Grid.ofRows
private theorem box22706_9_gram21_run0_eq : (box22706_9_gram5_right.bind (run row22706Orientation.signs 1 0xa154)) = box22706_9_gram21_run0 := by decide +kernel

private theorem box22706_9_gram21_run : box22706_9_gram5_right.bind (run row22706Orientation.signs 1 0xa154) = box22706_9_gram21_run0 :=
  box22706_9_gram21_run0_eq

private def box22706_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram21_run0 0 0 0 5 (187138265336244) false).map Grid.toRows)
private def box22706_9_gram21_left : Option (Grid 12) := box22706_9_gram21_leftRows.map Grid.ofRows
private theorem box22706_9_gram21_left_eq : splitChild? row22706Orientation.signs box22706_9_gram21_run0 0 0 0 5 (187138265336244) false = box22706_9_gram21_left := by decide +kernel

private def box22706_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram21_run0 0 0 0 5 (187138265336244) true).map Grid.toRows)
private def box22706_9_gram21_right : Option (Grid 12) := box22706_9_gram21_rightRows.map Grid.ofRows
private theorem box22706_9_gram21_right_eq : splitChild? row22706Orientation.signs box22706_9_gram21_run0 0 0 0 5 (187138265336244) true = box22706_9_gram21_right := by decide +kernel

private def box22706_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram21_left.bind (run row22706Orientation.signs 32 0xb083b3a2b062b2a6a253a32121303210a253a6407532a3216490213032106052857165402130321071a4a754a253a751a34164902130321071546052753273514351a051805140513250215065405310))).map Grid.toRows)
private def box22706_9_gram22_run0 : Option (Grid 12) := box22706_9_gram22_run0Rows.map Grid.ofRows
private theorem box22706_9_gram22_run0_eq : (box22706_9_gram21_left.bind (run row22706Orientation.signs 32 0xb083b3a2b062b2a6a253a32121303210a253a6407532a3216490213032106052857165402130321071a4a754a253a751a34164902130321071546052753273514351a051805140513250215065405310)) = box22706_9_gram22_run0 := by decide +kernel

private def box22706_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram22_run0.bind (run row22706Orientation.signs 8 0xb083b3a2b062b2a6a253a32121303210))).map Grid.toRows)
private def box22706_9_gram22_run32 : Option (Grid 12) := box22706_9_gram22_run32Rows.map Grid.ofRows
private theorem box22706_9_gram22_run32_eq : (box22706_9_gram22_run0.bind (run row22706Orientation.signs 8 0xb083b3a2b062b2a6a253a32121303210)) = box22706_9_gram22_run32 := by decide +kernel

private theorem box22706_9_gram22_run : box22706_9_gram21_left.bind (run row22706Orientation.signs 40 0xb083b3a2b062b2a6a253a32121303210a253a6407532a3216490213032106052857165402130321071a4a754a253a751a34164902130321071546052753273514351a051805140513250215065405310) = box22706_9_gram22_run32 :=
  run_from_eq row22706Orientation.signs 32 8 0xb083b3a2b062b2a6a253a32121303210a253a6407532a3216490213032106052857165402130321071a4a754a253a751a34164902130321071546052753273514351a051805140513250215065405310 box22706_9_gram22_run0_eq (box22706_9_gram22_run32_eq)

private def box22706_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram22_run32 0 0 4 5 (105822826171425) false).map Grid.toRows)
private def box22706_9_gram22_left : Option (Grid 12) := box22706_9_gram22_leftRows.map Grid.ofRows
private theorem box22706_9_gram22_left_eq : splitChild? row22706Orientation.signs box22706_9_gram22_run32 0 0 4 5 (105822826171425) false = box22706_9_gram22_left := by decide +kernel

private def box22706_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram22_run32 0 0 4 5 (105822826171425) true).map Grid.toRows)
private def box22706_9_gram22_right : Option (Grid 12) := box22706_9_gram22_rightRows.map Grid.ofRows
private theorem box22706_9_gram22_right_eq : splitChild? row22706Orientation.signs box22706_9_gram22_run32 0 0 4 5 (105822826171425) true = box22706_9_gram22_right := by decide +kernel

private def box22706_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram22_left.bind (run row22706Orientation.signs 32 0x70b880b4b7a470a4b064b78164b0b4a0b460b083b3a2b1a28430b296b1a5a321b9a092a06490b0a6b054b083a253b3a26052a051a341b4a0a940a640b4a5a754a154a054b583b562435140516540))).map Grid.toRows)
private def box22706_9_gram23_run0 : Option (Grid 12) := box22706_9_gram23_run0Rows.map Grid.ofRows
private theorem box22706_9_gram23_run0_eq : (box22706_9_gram22_left.bind (run row22706Orientation.signs 32 0x70b880b4b7a470a4b064b78164b0b4a0b460b083b3a2b1a28430b296b1a5a321b9a092a06490b0a6b054b083a253b3a26052a051a341b4a0a940a640b4a5a754a154a054b583b562435140516540)) = box22706_9_gram23_run0 := by decide +kernel

private def box22706_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram23_run0.bind (run row22706Orientation.signs 7 0x70b880b4b7a470a4b064b78164b0))).map Grid.toRows)
private def box22706_9_gram23_run32 : Option (Grid 12) := box22706_9_gram23_run32Rows.map Grid.ofRows
private theorem box22706_9_gram23_run32_eq : (box22706_9_gram23_run0.bind (run row22706Orientation.signs 7 0x70b880b4b7a470a4b064b78164b0)) = box22706_9_gram23_run32 := by decide +kernel

private theorem box22706_9_gram23_run : box22706_9_gram22_left.bind (run row22706Orientation.signs 39 0x70b880b4b7a470a4b064b78164b0b4a0b460b083b3a2b1a28430b296b1a5a321b9a092a06490b0a6b054b083a253b3a26052a051a341b4a0a940a640b4a5a754a154a054b583b562435140516540) = box22706_9_gram23_run32 :=
  run_from_eq row22706Orientation.signs 32 7 0x70b880b4b7a470a4b064b78164b0b4a0b460b083b3a2b1a28430b296b1a5a321b9a092a06490b0a6b054b083a253b3a26052a051a341b4a0a940a640b4a5a754a154a054b583b562435140516540 box22706_9_gram23_run0_eq (box22706_9_gram23_run32_eq)

def box22706_9_gram23 : Tree 12 := .close 39 0x70b880b4b7a470a4b064b78164b0b4a0b460b083b3a2b1a28430b296b1a5a321b9a092a06490b0a6b054b083a253b3a26052a051a341b4a0a940a640b4a5a754a154a054b583b562435140516540
private theorem box22706_9_gram23_checked : box22706_9_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box22706_9_gram23_run (by decide +kernel)

private def box22706_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram22_right.bind (run row22706Orientation.signs 32 0x7530731070b8738580b4b7a4b064607276b1b781857164b0b4a0b460b13061a5b1a471a470a4b064b083b3a2a75170517621a321a6b0b4a06490b460a640654071a4b264b064b083a253b3a26052a751a051a341a321b4a042a0b46042506540843061a571a4a754a154a0547642435142514051))).map Grid.toRows)
private def box22706_9_gram24_run0 : Option (Grid 12) := box22706_9_gram24_run0Rows.map Grid.ofRows
private theorem box22706_9_gram24_run0_eq : (box22706_9_gram22_right.bind (run row22706Orientation.signs 32 0x7530731070b8738580b4b7a4b064607276b1b781857164b0b4a0b460b13061a5b1a471a470a4b064b083b3a2a75170517621a321a6b0b4a06490b460a640654071a4b264b064b083a253b3a26052a751a051a341a321b4a042a0b46042506540843061a571a4a754a154a0547642435142514051)) = box22706_9_gram24_run0 := by decide +kernel

private def box22706_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram24_run0.bind (run row22706Orientation.signs 26 0x7530731070b8738580b4b7a4b064607276b1b781857164b0b4a0b460b13061a5b1a471a470a4b064b083b3a2a75170517621a321))).map Grid.toRows)
private def box22706_9_gram24_run32 : Option (Grid 12) := box22706_9_gram24_run32Rows.map Grid.ofRows
private theorem box22706_9_gram24_run32_eq : (box22706_9_gram24_run0.bind (run row22706Orientation.signs 26 0x7530731070b8738580b4b7a4b064607276b1b781857164b0b4a0b460b13061a5b1a471a470a4b064b083b3a2a75170517621a321)) = box22706_9_gram24_run32 := by decide +kernel

private theorem box22706_9_gram24_run : box22706_9_gram22_right.bind (run row22706Orientation.signs 58 0x7530731070b8738580b4b7a4b064607276b1b781857164b0b4a0b460b13061a5b1a471a470a4b064b083b3a2a75170517621a321a6b0b4a06490b460a640654071a4b264b064b083a253b3a26052a751a051a341a321b4a042a0b46042506540843061a571a4a754a154a0547642435142514051) = box22706_9_gram24_run32 :=
  run_from_eq row22706Orientation.signs 32 26 0x7530731070b8738580b4b7a4b064607276b1b781857164b0b4a0b460b13061a5b1a471a470a4b064b083b3a2a75170517621a321a6b0b4a06490b460a640654071a4b264b064b083a253b3a26052a751a051a341a321b4a042a0b46042506540843061a571a4a754a154a0547642435142514051 box22706_9_gram24_run0_eq (box22706_9_gram24_run32_eq)

def box22706_9_gram24 : Tree 12 := .close 58 0x7530731070b8738580b4b7a4b064607276b1b781857164b0b4a0b460b13061a5b1a471a470a4b064b083b3a2a75170517621a321a6b0b4a06490b460a640654071a4b264b064b083a253b3a26052a751a051a341a321b4a042a0b46042506540843061a571a4a754a154a0547642435142514051
private theorem box22706_9_gram24_checked : box22706_9_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box22706_9_gram24_run (by decide +kernel)

def box22706_9_gram22 : Tree 12 := .split 40 0xb083b3a2b062b2a6a253a32121303210a253a6407532a3216490213032106052857165402130321071a4a754a253a751a34164902130321071546052753273514351a051805140513250215065405310 4 5 (105822826171425) box22706_9_gram23 box22706_9_gram24
private theorem box22706_9_gram22_checked : box22706_9_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box22706_9_gram22_run box22706_9_gram22_left_eq box22706_9_gram22_right_eq box22706_9_gram23_checked box22706_9_gram24_checked

private def box22706_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram21_right.bind (run row22706Orientation.signs 8 0x7532649032102153a051405121505310))).map Grid.toRows)
private def box22706_9_gram25_run0 : Option (Grid 12) := box22706_9_gram25_run0Rows.map Grid.ofRows
private theorem box22706_9_gram25_run0_eq : (box22706_9_gram21_right.bind (run row22706Orientation.signs 8 0x7532649032102153a051405121505310)) = box22706_9_gram25_run0 := by decide +kernel

private theorem box22706_9_gram25_run : box22706_9_gram21_right.bind (run row22706Orientation.signs 8 0x7532649032102153a051405121505310) = box22706_9_gram25_run0 :=
  box22706_9_gram25_run0_eq

private def box22706_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram25_run0 0 0 4 5 (105822826171425) false).map Grid.toRows)
private def box22706_9_gram25_left : Option (Grid 12) := box22706_9_gram25_leftRows.map Grid.ofRows
private theorem box22706_9_gram25_left_eq : splitChild? row22706Orientation.signs box22706_9_gram25_run0 0 0 4 5 (105822826171425) false = box22706_9_gram25_left := by decide +kernel

private def box22706_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram25_run0 0 0 4 5 (105822826171425) true).map Grid.toRows)
private def box22706_9_gram25_right : Option (Grid 12) := box22706_9_gram25_rightRows.map Grid.ofRows
private theorem box22706_9_gram25_right_eq : splitChild? row22706Orientation.signs box22706_9_gram25_run0 0 0 4 5 (105822826171425) true = box22706_9_gram25_right := by decide +kernel

private def box22706_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram25_left.bind (run row22706Orientation.signs 12 0xb2a670a4a754a253a751a051a341a640a154a05443514051))).map Grid.toRows)
private def box22706_9_gram26_run0 : Option (Grid 12) := box22706_9_gram26_run0Rows.map Grid.ofRows
private theorem box22706_9_gram26_run0_eq : (box22706_9_gram25_left.bind (run row22706Orientation.signs 12 0xb2a670a4a754a253a751a051a341a640a154a05443514051)) = box22706_9_gram26_run0 := by decide +kernel

private theorem box22706_9_gram26_run : box22706_9_gram25_left.bind (run row22706Orientation.signs 12 0xb2a670a4a754a253a751a051a341a640a154a05443514051) = box22706_9_gram26_run0 :=
  box22706_9_gram26_run0_eq

private def box22706_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram26_run0 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22706_9_gram26_left : Option (Grid 12) := box22706_9_gram26_leftRows.map Grid.ofRows
private theorem box22706_9_gram26_left_eq : splitChild? row22706Orientation.signs box22706_9_gram26_run0 0 0 0 5 (197310253772042) false = box22706_9_gram26_left := by decide +kernel

private def box22706_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram26_run0 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22706_9_gram26_right : Option (Grid 12) := box22706_9_gram26_rightRows.map Grid.ofRows
private theorem box22706_9_gram26_right_eq : splitChild? row22706Orientation.signs box22706_9_gram26_run0 0 0 0 5 (197310253772042) true = box22706_9_gram26_right := by decide +kernel

private def box22706_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram26_left.bind (run row22706Orientation.signs 32 0xb187b7a481b2b182b172b13282b1b781b460b296b1a5b283b083b3a2b1a2b9a0b540b296b064b083b3a2b9a0b4a06490b296b064a754b083b3a28072605275328271b9a0b4a092a06490a94065403210b2a6b4a571a470a4a754b583b0838073a253b043b3a260527532a35173514351a05140513250215065405310))).map Grid.toRows)
private def box22706_9_gram27_run0 : Option (Grid 12) := box22706_9_gram27_run0Rows.map Grid.ofRows
private theorem box22706_9_gram27_run0_eq : (box22706_9_gram26_left.bind (run row22706Orientation.signs 32 0xb187b7a481b2b182b172b13282b1b781b460b296b1a5b283b083b3a2b1a2b9a0b540b296b064b083b3a2b9a0b4a06490b296b064a754b083b3a28072605275328271b9a0b4a092a06490a94065403210b2a6b4a571a470a4a754b583b0838073a253b043b3a260527532a35173514351a05140513250215065405310)) = box22706_9_gram27_run0 := by decide +kernel

private def box22706_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram27_run0.bind (run row22706Orientation.signs 30 0xb187b7a481b2b182b172b13282b1b781b460b296b1a5b283b083b3a2b1a2b9a0b540b296b064b083b3a2b9a0b4a06490b296b064a754b083b3a28072))).map Grid.toRows)
private def box22706_9_gram27_run32 : Option (Grid 12) := box22706_9_gram27_run32Rows.map Grid.ofRows
private theorem box22706_9_gram27_run32_eq : (box22706_9_gram27_run0.bind (run row22706Orientation.signs 30 0xb187b7a481b2b182b172b13282b1b781b460b296b1a5b283b083b3a2b1a2b9a0b540b296b064b083b3a2b9a0b4a06490b296b064a754b083b3a28072)) = box22706_9_gram27_run32 := by decide +kernel

private theorem box22706_9_gram27_run : box22706_9_gram26_left.bind (run row22706Orientation.signs 62 0xb187b7a481b2b182b172b13282b1b781b460b296b1a5b283b083b3a2b1a2b9a0b540b296b064b083b3a2b9a0b4a06490b296b064a754b083b3a28072605275328271b9a0b4a092a06490a94065403210b2a6b4a571a470a4a754b583b0838073a253b043b3a260527532a35173514351a05140513250215065405310) = box22706_9_gram27_run32 :=
  run_from_eq row22706Orientation.signs 32 30 0xb187b7a481b2b182b172b13282b1b781b460b296b1a5b283b083b3a2b1a2b9a0b540b296b064b083b3a2b9a0b4a06490b296b064a754b083b3a28072605275328271b9a0b4a092a06490a94065403210b2a6b4a571a470a4a754b583b0838073a253b043b3a260527532a35173514351a05140513250215065405310 box22706_9_gram27_run0_eq (box22706_9_gram27_run32_eq)

def box22706_9_gram27 : Tree 12 := .close 62 0xb187b7a481b2b182b172b13282b1b781b460b296b1a5b283b083b3a2b1a2b9a0b540b296b064b083b3a2b9a0b4a06490b296b064a754b083b3a28072605275328271b9a0b4a092a06490a94065403210b2a6b4a571a470a4a754b583b0838073a253b043b3a260527532a35173514351a05140513250215065405310
private theorem box22706_9_gram27_checked : box22706_9_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box22706_9_gram27_run (by decide +kernel)

private def box22706_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram26_right.bind (run row22706Orientation.signs 32 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296b064b283b083b3a28072b9a0b4a0b29670a4b064a754b083b3a2807275328271b9a0b4a092a03210b296b064b083a2532153b9a2b3a2b4a03210b2a6b05492a3b583b0838073a2532153b3a2b4a092a0a940a64084303210b2a6b4a571a470a4a754a054b583b0838073a2532153b043b3a27532a35143514051325021505310))).map Grid.toRows)
private def box22706_9_gram28_run0 : Option (Grid 12) := box22706_9_gram28_run0Rows.map Grid.ofRows
private theorem box22706_9_gram28_run0_eq : (box22706_9_gram26_right.bind (run row22706Orientation.signs 32 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296b064b283b083b3a28072b9a0b4a0b29670a4b064a754b083b3a2807275328271b9a0b4a092a03210b296b064b083a2532153b9a2b3a2b4a03210b2a6b05492a3b583b0838073a2532153b3a2b4a092a0a940a64084303210b2a6b4a571a470a4a754a054b583b0838073a2532153b043b3a27532a35143514051325021505310)) = box22706_9_gram28_run0 := by decide +kernel

private def box22706_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram28_run0.bind (run row22706Orientation.signs 32 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296b064b283b083b3a28072b9a0b4a0b29670a4b064a754b083b3a2807275328271b9a0b4a092a03210b296b064b083a2532153b9a2b3a2b4a03210b2a6b05492a3))).map Grid.toRows)
private def box22706_9_gram28_run32 : Option (Grid 12) := box22706_9_gram28_run32Rows.map Grid.ofRows
private theorem box22706_9_gram28_run32_eq : (box22706_9_gram28_run0.bind (run row22706Orientation.signs 32 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296b064b283b083b3a28072b9a0b4a0b29670a4b064a754b083b3a2807275328271b9a0b4a092a03210b296b064b083a2532153b9a2b3a2b4a03210b2a6b05492a3)) = box22706_9_gram28_run32 := by decide +kernel

private def box22706_9_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram28_run32.bind (run row22706Orientation.signs 32 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296))).map Grid.toRows)
private def box22706_9_gram28_run64 : Option (Grid 12) := box22706_9_gram28_run64Rows.map Grid.ofRows
private theorem box22706_9_gram28_run64_eq : (box22706_9_gram28_run32.bind (run row22706Orientation.signs 32 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296)) = box22706_9_gram28_run64 := by decide +kernel

private def box22706_9_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram28_run64.bind (run row22706Orientation.signs 7 0x21b8b187b29681b2b182b17282b1))).map Grid.toRows)
private def box22706_9_gram28_run96 : Option (Grid 12) := box22706_9_gram28_run96Rows.map Grid.ofRows
private theorem box22706_9_gram28_run96_eq : (box22706_9_gram28_run64.bind (run row22706Orientation.signs 7 0x21b8b187b29681b2b182b17282b1)) = box22706_9_gram28_run96 := by decide +kernel

private theorem box22706_9_gram28_run : box22706_9_gram26_right.bind (run row22706Orientation.signs 103 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296b064b283b083b3a28072b9a0b4a0b29670a4b064a754b083b3a2807275328271b9a0b4a092a03210b296b064b083a2532153b9a2b3a2b4a03210b2a6b05492a3b583b0838073a2532153b3a2b4a092a0a940a64084303210b2a6b4a571a470a4a754a054b583b0838073a2532153b043b3a27532a35143514051325021505310) = box22706_9_gram28_run96 :=
  run_from_eq row22706Orientation.signs 32 71 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296b064b283b083b3a28072b9a0b4a0b29670a4b064a754b083b3a2807275328271b9a0b4a092a03210b296b064b083a2532153b9a2b3a2b4a03210b2a6b05492a3b583b0838073a2532153b3a2b4a092a0a940a64084303210b2a6b4a571a470a4a754a054b583b0838073a2532153b043b3a27532a35143514051325021505310 box22706_9_gram28_run0_eq (run_from_eq row22706Orientation.signs 32 39 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296b064b283b083b3a28072b9a0b4a0b29670a4b064a754b083b3a2807275328271b9a0b4a092a03210b296b064b083a2532153b9a2b3a2b4a03210b2a6b05492a3 box22706_9_gram28_run32_eq (run_from_eq row22706Orientation.signs 32 7 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296 box22706_9_gram28_run64_eq (box22706_9_gram28_run96_eq)))

def box22706_9_gram28 : Tree 12 := .close 103 0x21b8b187b29681b2b182b17282b1b781b721b940b296b283b3a2b1a2b172b072b7818271b4a0b940b29671a4b064b283b083b3a2b1a2b4a0b940b29680b4b064b283b0832153b3a2b9a0b4a0b296b064b283b083b3a28072b9a0b4a0b29670a4b064a754b083b3a2807275328271b9a0b4a092a03210b296b064b083a2532153b9a2b3a2b4a03210b2a6b05492a3b583b0838073a2532153b3a2b4a092a0a940a64084303210b2a6b4a571a470a4a754a054b583b0838073a2532153b043b3a27532a35143514051325021505310
private theorem box22706_9_gram28_checked : box22706_9_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box22706_9_gram28_run (by decide +kernel)

def box22706_9_gram26 : Tree 12 := .split 12 0xb2a670a4a754a253a751a051a341a640a154a05443514051 0 5 (197310253772042) box22706_9_gram27 box22706_9_gram28
private theorem box22706_9_gram26_checked : box22706_9_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box22706_9_gram26_run box22706_9_gram26_left_eq box22706_9_gram26_right_eq box22706_9_gram27_checked box22706_9_gram28_checked

private def box22706_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram25_right.bind (run row22706Orientation.signs 22 0xb4a0b4a5b583b0838073b3a28571b2a671a470a4a754a253a751a351a051a341a640a1547154a05443514051))).map Grid.toRows)
private def box22706_9_gram29_run0 : Option (Grid 12) := box22706_9_gram29_run0Rows.map Grid.ofRows
private theorem box22706_9_gram29_run0_eq : (box22706_9_gram25_right.bind (run row22706Orientation.signs 22 0xb4a0b4a5b583b0838073b3a28571b2a671a470a4a754a253a751a351a051a341a640a1547154a05443514051)) = box22706_9_gram29_run0 := by decide +kernel

private theorem box22706_9_gram29_run : box22706_9_gram25_right.bind (run row22706Orientation.signs 22 0xb4a0b4a5b583b0838073b3a28571b2a671a470a4a754a253a751a351a051a341a640a1547154a05443514051) = box22706_9_gram29_run0 :=
  box22706_9_gram29_run0_eq

private def box22706_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram29_run0 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22706_9_gram29_left : Option (Grid 12) := box22706_9_gram29_leftRows.map Grid.ofRows
private theorem box22706_9_gram29_left_eq : splitChild? row22706Orientation.signs box22706_9_gram29_run0 0 0 0 5 (197310253772042) false = box22706_9_gram29_left := by decide +kernel

private def box22706_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram29_run0 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22706_9_gram29_right : Option (Grid 12) := box22706_9_gram29_rightRows.map Grid.ofRows
private theorem box22706_9_gram29_right_eq : splitChild? row22706Orientation.signs box22706_9_gram29_run0 0 0 0 5 (197310253772042) true = box22706_9_gram29_right := by decide +kernel

private def box22706_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram29_left.bind (run row22706Orientation.signs 32 0x32b8b296b3a28271b9a0b29671a4b064a754b083b3a27532b9a0b4a092a0a9403210b2a6b054b583b0838073a253b043b3a2a35173514351a051325021505310))).map Grid.toRows)
private def box22706_9_gram30_run0 : Option (Grid 12) := box22706_9_gram30_run0Rows.map Grid.ofRows
private theorem box22706_9_gram30_run0_eq : (box22706_9_gram29_left.bind (run row22706Orientation.signs 32 0x32b8b296b3a28271b9a0b29671a4b064a754b083b3a27532b9a0b4a092a0a9403210b2a6b054b583b0838073a253b043b3a2a35173514351a051325021505310)) = box22706_9_gram30_run0 := by decide +kernel

private theorem box22706_9_gram30_run : box22706_9_gram29_left.bind (run row22706Orientation.signs 32 0x32b8b296b3a28271b9a0b29671a4b064a754b083b3a27532b9a0b4a092a0a9403210b2a6b054b583b0838073a253b043b3a2a35173514351a051325021505310) = box22706_9_gram30_run0 :=
  box22706_9_gram30_run0_eq

def box22706_9_gram30 : Tree 12 := .close 32 0x32b8b296b3a28271b9a0b29671a4b064a754b083b3a27532b9a0b4a092a0a9403210b2a6b054b583b0838073a253b043b3a2a35173514351a051325021505310
private theorem box22706_9_gram30_checked : box22706_9_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box22706_9_gram30_run (by decide +kernel)

private def box22706_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram29_right.bind (run row22706Orientation.signs 32 0x312032b8b296b3a28271b9a0b29671a4b064b083b3a2b9a0b4a03210b296b08380728271b9a070a4b064a754b054b0832153b3a27532b4a092a0a9403210b2a6b0838073a2532153b043b3a2a3514351a05140517321325021505310))).map Grid.toRows)
private def box22706_9_gram31_run0 : Option (Grid 12) := box22706_9_gram31_run0Rows.map Grid.ofRows
private theorem box22706_9_gram31_run0_eq : (box22706_9_gram29_right.bind (run row22706Orientation.signs 32 0x312032b8b296b3a28271b9a0b29671a4b064b083b3a2b9a0b4a03210b296b08380728271b9a070a4b064a754b054b0832153b3a27532b4a092a0a9403210b2a6b0838073a2532153b043b3a2a3514351a05140517321325021505310)) = box22706_9_gram31_run0 := by decide +kernel

private def box22706_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram31_run0.bind (run row22706Orientation.signs 14 0x312032b8b296b3a28271b9a0b29671a4b064b083b3a2b9a0b4a03210))).map Grid.toRows)
private def box22706_9_gram31_run32 : Option (Grid 12) := box22706_9_gram31_run32Rows.map Grid.ofRows
private theorem box22706_9_gram31_run32_eq : (box22706_9_gram31_run0.bind (run row22706Orientation.signs 14 0x312032b8b296b3a28271b9a0b29671a4b064b083b3a2b9a0b4a03210)) = box22706_9_gram31_run32 := by decide +kernel

private theorem box22706_9_gram31_run : box22706_9_gram29_right.bind (run row22706Orientation.signs 46 0x312032b8b296b3a28271b9a0b29671a4b064b083b3a2b9a0b4a03210b296b08380728271b9a070a4b064a754b054b0832153b3a27532b4a092a0a9403210b2a6b0838073a2532153b043b3a2a3514351a05140517321325021505310) = box22706_9_gram31_run32 :=
  run_from_eq row22706Orientation.signs 32 14 0x312032b8b296b3a28271b9a0b29671a4b064b083b3a2b9a0b4a03210b296b08380728271b9a070a4b064a754b054b0832153b3a27532b4a092a0a9403210b2a6b0838073a2532153b043b3a2a3514351a05140517321325021505310 box22706_9_gram31_run0_eq (box22706_9_gram31_run32_eq)

def box22706_9_gram31 : Tree 12 := .close 46 0x312032b8b296b3a28271b9a0b29671a4b064b083b3a2b9a0b4a03210b296b08380728271b9a070a4b064a754b054b0832153b3a27532b4a092a0a9403210b2a6b0838073a2532153b043b3a2a3514351a05140517321325021505310
private theorem box22706_9_gram31_checked : box22706_9_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box22706_9_gram31_run (by decide +kernel)

def box22706_9_gram29 : Tree 12 := .split 22 0xb4a0b4a5b583b0838073b3a28571b2a671a470a4a754a253a751a351a051a341a640a1547154a05443514051 0 5 (197310253772042) box22706_9_gram30 box22706_9_gram31
private theorem box22706_9_gram29_checked : box22706_9_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram29_run box22706_9_gram29_left_eq box22706_9_gram29_right_eq box22706_9_gram30_checked box22706_9_gram31_checked

def box22706_9_gram25 : Tree 12 := .split 8 0x7532649032102153a051405121505310 4 5 (105822826171425) box22706_9_gram26 box22706_9_gram29
private theorem box22706_9_gram25_checked : box22706_9_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram25_run box22706_9_gram25_left_eq box22706_9_gram25_right_eq box22706_9_gram26_checked box22706_9_gram29_checked

def box22706_9_gram21 : Tree 12 := .split 1 0xa154 0 5 (187138265336244) box22706_9_gram22 box22706_9_gram25
theorem box22706_9_gram21_checked : box22706_9_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram21_run box22706_9_gram21_left_eq box22706_9_gram21_right_eq box22706_9_gram22_checked box22706_9_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
