module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box06.Bounds

/-! # Gram checks for row 22706 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram0_right.bind (run row22706Orientation.signs 13 0x5021213032102153321021303210215321303210215321303210))).map Grid.toRows)
private def box22706_6_gram20_run0 : Option (Grid 12) := box22706_6_gram20_run0Rows.map Grid.ofRows
private theorem box22706_6_gram20_run0_eq : (box22706_6_gram0_right.bind (run row22706Orientation.signs 13 0x5021213032102153321021303210215321303210215321303210)) = box22706_6_gram20_run0 := by decide +kernel

private theorem box22706_6_gram20_run : box22706_6_gram0_right.bind (run row22706Orientation.signs 13 0x5021213032102153321021303210215321303210215321303210) = box22706_6_gram20_run0 :=
  box22706_6_gram20_run0_eq

private def box22706_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram20_run0 0 0 4 5 (160910657686000) false).map Grid.toRows)
private def box22706_6_gram20_left : Option (Grid 12) := box22706_6_gram20_leftRows.map Grid.ofRows
private theorem box22706_6_gram20_left_eq : splitChild? row22706Orientation.signs box22706_6_gram20_run0 0 0 4 5 (160910657686000) false = box22706_6_gram20_left := by decide +kernel

private def box22706_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram20_run0 0 0 4 5 (160910657686000) true).map Grid.toRows)
private def box22706_6_gram20_right : Option (Grid 12) := box22706_6_gram20_rightRows.map Grid.ofRows
private theorem box22706_6_gram20_right_eq : splitChild? row22706Orientation.signs box22706_6_gram20_run0 0 0 4 5 (160910657686000) true = box22706_6_gram20_right := by decide +kernel

private def box22706_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram20_left.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
private def box22706_6_gram21_run0 : Option (Grid 12) := box22706_6_gram21_run0Rows.map Grid.ofRows
private theorem box22706_6_gram21_run0_eq : (box22706_6_gram20_left.bind (run row22706Orientation.signs 1 0xa154)) = box22706_6_gram21_run0 := by decide +kernel

private theorem box22706_6_gram21_run : box22706_6_gram20_left.bind (run row22706Orientation.signs 1 0xa154) = box22706_6_gram21_run0 :=
  box22706_6_gram21_run0_eq

private def box22706_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram21_run0 0 0 0 5 (163466032778168) false).map Grid.toRows)
private def box22706_6_gram21_left : Option (Grid 12) := box22706_6_gram21_leftRows.map Grid.ofRows
private theorem box22706_6_gram21_left_eq : splitChild? row22706Orientation.signs box22706_6_gram21_run0 0 0 0 5 (163466032778168) false = box22706_6_gram21_left := by decide +kernel

private def box22706_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram21_run0 0 0 0 5 (163466032778168) true).map Grid.toRows)
private def box22706_6_gram21_right : Option (Grid 12) := box22706_6_gram21_rightRows.map Grid.ofRows
private theorem box22706_6_gram21_right_eq : splitChild? row22706Orientation.signs box22706_6_gram21_run0 0 0 0 5 (163466032778168) true = box22706_6_gram21_right := by decide +kernel

private def box22706_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram21_left.bind (run row22706Orientation.signs 25 0x3120215332515321215021305320321021535321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box22706_6_gram22_run0 : Option (Grid 12) := box22706_6_gram22_run0Rows.map Grid.ofRows
private theorem box22706_6_gram22_run0_eq : (box22706_6_gram21_left.bind (run row22706Orientation.signs 25 0x3120215332515321215021305320321021535321502121502130532032105021215021303210502121502130321050212150)) = box22706_6_gram22_run0 := by decide +kernel

private theorem box22706_6_gram22_run : box22706_6_gram21_left.bind (run row22706Orientation.signs 25 0x3120215332515321215021305320321021535321502121502130532032105021215021303210502121502130321050212150) = box22706_6_gram22_run0 :=
  box22706_6_gram22_run0_eq

def box22706_6_gram22 : Tree 12 := .close 25 0x3120215332515321215021305320321021535321502121502130532032105021215021303210502121502130321050212150
private theorem box22706_6_gram22_checked : box22706_6_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box22706_6_gram22_run (by decide +kernel)

private def box22706_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram21_right.bind (run row22706Orientation.signs 5 0xa34164904310a0514051))).map Grid.toRows)
private def box22706_6_gram23_run0 : Option (Grid 12) := box22706_6_gram23_run0Rows.map Grid.ofRows
private theorem box22706_6_gram23_run0_eq : (box22706_6_gram21_right.bind (run row22706Orientation.signs 5 0xa34164904310a0514051)) = box22706_6_gram23_run0 := by decide +kernel

private theorem box22706_6_gram23_run : box22706_6_gram21_right.bind (run row22706Orientation.signs 5 0xa34164904310a0514051) = box22706_6_gram23_run0 :=
  box22706_6_gram23_run0_eq

private def box22706_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram23_run0 0 0 4 5 (138179019285479) false).map Grid.toRows)
private def box22706_6_gram23_left : Option (Grid 12) := box22706_6_gram23_leftRows.map Grid.ofRows
private theorem box22706_6_gram23_left_eq : splitChild? row22706Orientation.signs box22706_6_gram23_run0 0 0 4 5 (138179019285479) false = box22706_6_gram23_left := by decide +kernel

private def box22706_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram23_run0 0 0 4 5 (138179019285479) true).map Grid.toRows)
private def box22706_6_gram23_right : Option (Grid 12) := box22706_6_gram23_rightRows.map Grid.ofRows
private theorem box22706_6_gram23_right_eq : splitChild? row22706Orientation.signs box22706_6_gram23_run0 0 0 4 5 (138179019285479) true = box22706_6_gram23_right := by decide +kernel

private def box22706_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram23_left.bind (run row22706Orientation.signs 3 0xa240a1549541))).map Grid.toRows)
private def box22706_6_gram24_run0 : Option (Grid 12) := box22706_6_gram24_run0Rows.map Grid.ofRows
private theorem box22706_6_gram24_run0_eq : (box22706_6_gram23_left.bind (run row22706Orientation.signs 3 0xa240a1549541)) = box22706_6_gram24_run0 := by decide +kernel

private theorem box22706_6_gram24_run : box22706_6_gram23_left.bind (run row22706Orientation.signs 3 0xa240a1549541) = box22706_6_gram24_run0 :=
  box22706_6_gram24_run0_eq

private def box22706_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram24_run0 0 0 0 5 (184919983632605) false).map Grid.toRows)
private def box22706_6_gram24_left : Option (Grid 12) := box22706_6_gram24_leftRows.map Grid.ofRows
private theorem box22706_6_gram24_left_eq : splitChild? row22706Orientation.signs box22706_6_gram24_run0 0 0 0 5 (184919983632605) false = box22706_6_gram24_left := by decide +kernel

private def box22706_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram24_run0 0 0 0 5 (184919983632605) true).map Grid.toRows)
private def box22706_6_gram24_right : Option (Grid 12) := box22706_6_gram24_rightRows.map Grid.ofRows
private theorem box22706_6_gram24_right_eq : splitChild? row22706Orientation.signs box22706_6_gram24_run0 0 0 0 5 (184919983632605) true = box22706_6_gram24_right := by decide +kernel

private def box22706_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram24_left.bind (run row22706Orientation.signs 32 0xb064b08364b0b4a0b340a0b6b064b083b4a0b340b064b4a0b460b083b3a2b062a3213210b2a6a253a321a64021303210a3956490954060524351a251a05180514051215065405310))).map Grid.toRows)
private def box22706_6_gram25_run0 : Option (Grid 12) := box22706_6_gram25_run0Rows.map Grid.ofRows
private theorem box22706_6_gram25_run0_eq : (box22706_6_gram24_left.bind (run row22706Orientation.signs 32 0xb064b08364b0b4a0b340a0b6b064b083b4a0b340b064b4a0b460b083b3a2b062a3213210b2a6a253a321a64021303210a3956490954060524351a251a05180514051215065405310)) = box22706_6_gram25_run0 := by decide +kernel

private def box22706_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram25_run0.bind (run row22706Orientation.signs 4 0xb064b08364b0b4a0))).map Grid.toRows)
private def box22706_6_gram25_run32 : Option (Grid 12) := box22706_6_gram25_run32Rows.map Grid.ofRows
private theorem box22706_6_gram25_run32_eq : (box22706_6_gram25_run0.bind (run row22706Orientation.signs 4 0xb064b08364b0b4a0)) = box22706_6_gram25_run32 := by decide +kernel

private theorem box22706_6_gram25_run : box22706_6_gram24_left.bind (run row22706Orientation.signs 36 0xb064b08364b0b4a0b340a0b6b064b083b4a0b340b064b4a0b460b083b3a2b062a3213210b2a6a253a321a64021303210a3956490954060524351a251a05180514051215065405310) = box22706_6_gram25_run32 :=
  run_from_eq row22706Orientation.signs 32 4 0xb064b08364b0b4a0b340a0b6b064b083b4a0b340b064b4a0b460b083b3a2b062a3213210b2a6a253a321a64021303210a3956490954060524351a251a05180514051215065405310 box22706_6_gram25_run0_eq (box22706_6_gram25_run32_eq)

def box22706_6_gram25 : Tree 12 := .close 36 0xb064b08364b0b4a0b340a0b6b064b083b4a0b340b064b4a0b460b083b3a2b062a3213210b2a6a253a321a64021303210a3956490954060524351a251a05180514051215065405310
private theorem box22706_6_gram25_checked : box22706_6_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box22706_6_gram25_run (by decide +kernel)

private def box22706_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram24_right.bind (run row22706Orientation.signs 6 0x321021539143435121505310))).map Grid.toRows)
private def box22706_6_gram26_run0 : Option (Grid 12) := box22706_6_gram26_run0Rows.map Grid.ofRows
private theorem box22706_6_gram26_run0_eq : (box22706_6_gram24_right.bind (run row22706Orientation.signs 6 0x321021539143435121505310)) = box22706_6_gram26_run0 := by decide +kernel

private theorem box22706_6_gram26_run : box22706_6_gram24_right.bind (run row22706Orientation.signs 6 0x321021539143435121505310) = box22706_6_gram26_run0 :=
  box22706_6_gram26_run0_eq

private def box22706_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram26_run0 0 0 4 5 (126813200085218) false).map Grid.toRows)
private def box22706_6_gram26_left : Option (Grid 12) := box22706_6_gram26_leftRows.map Grid.ofRows
private theorem box22706_6_gram26_left_eq : splitChild? row22706Orientation.signs box22706_6_gram26_run0 0 0 4 5 (126813200085218) false = box22706_6_gram26_left := by decide +kernel

private def box22706_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram26_run0 0 0 4 5 (126813200085218) true).map Grid.toRows)
private def box22706_6_gram26_right : Option (Grid 12) := box22706_6_gram26_rightRows.map Grid.ofRows
private theorem box22706_6_gram26_right_eq : splitChild? row22706Orientation.signs box22706_6_gram26_run0 0 0 4 5 (126813200085218) true = box22706_6_gram26_right := by decide +kernel

private def box22706_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram26_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051))).map Grid.toRows)
private def box22706_6_gram27_run0 : Option (Grid 12) := box22706_6_gram27_run0Rows.map Grid.ofRows
private theorem box22706_6_gram27_run0_eq : (box22706_6_gram26_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051)) = box22706_6_gram27_run0 := by decide +kernel

private theorem box22706_6_gram27_run : box22706_6_gram26_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051) = box22706_6_gram27_run0 :=
  box22706_6_gram27_run0_eq

private def box22706_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram27_run0 0 0 0 5 (195646959059824) false).map Grid.toRows)
private def box22706_6_gram27_left : Option (Grid 12) := box22706_6_gram27_leftRows.map Grid.ofRows
private theorem box22706_6_gram27_left_eq : splitChild? row22706Orientation.signs box22706_6_gram27_run0 0 0 0 5 (195646959059824) false = box22706_6_gram27_left := by decide +kernel

private def box22706_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram27_run0 0 0 0 5 (195646959059824) true).map Grid.toRows)
private def box22706_6_gram27_right : Option (Grid 12) := box22706_6_gram27_rightRows.map Grid.ofRows
private theorem box22706_6_gram27_right_eq : splitChild? row22706Orientation.signs box22706_6_gram27_run0 0 0 0 5 (195646959059824) true = box22706_6_gram27_right := by decide +kernel

private def box22706_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram27_left.bind (run row22706Orientation.signs 32 0xb064b08380726072764276b182b1b781b4a0b1a0b340b130b1a471a470a4b264b064a7546193b0838021b4a06490b4604250b083a753b043b3a263526152605275328271a3517351a051805140513250215065405310))).map Grid.toRows)
private def box22706_6_gram28_run0 : Option (Grid 12) := box22706_6_gram28_run0Rows.map Grid.ofRows
private theorem box22706_6_gram28_run0_eq : (box22706_6_gram27_left.bind (run row22706Orientation.signs 32 0xb064b08380726072764276b182b1b781b4a0b1a0b340b130b1a471a470a4b264b064a7546193b0838021b4a06490b4604250b083a753b043b3a263526152605275328271a3517351a051805140513250215065405310)) = box22706_6_gram28_run0 := by decide +kernel

private def box22706_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram28_run0.bind (run row22706Orientation.signs 11 0xb064b08380726072764276b182b1b781b4a0b1a0b340))).map Grid.toRows)
private def box22706_6_gram28_run32 : Option (Grid 12) := box22706_6_gram28_run32Rows.map Grid.ofRows
private theorem box22706_6_gram28_run32_eq : (box22706_6_gram28_run0.bind (run row22706Orientation.signs 11 0xb064b08380726072764276b182b1b781b4a0b1a0b340)) = box22706_6_gram28_run32 := by decide +kernel

private theorem box22706_6_gram28_run : box22706_6_gram27_left.bind (run row22706Orientation.signs 43 0xb064b08380726072764276b182b1b781b4a0b1a0b340b130b1a471a470a4b264b064a7546193b0838021b4a06490b4604250b083a753b043b3a263526152605275328271a3517351a051805140513250215065405310) = box22706_6_gram28_run32 :=
  run_from_eq row22706Orientation.signs 32 11 0xb064b08380726072764276b182b1b781b4a0b1a0b340b130b1a471a470a4b264b064a7546193b0838021b4a06490b4604250b083a753b043b3a263526152605275328271a3517351a051805140513250215065405310 box22706_6_gram28_run0_eq (box22706_6_gram28_run32_eq)

def box22706_6_gram28 : Tree 12 := .close 43 0xb064b08380726072764276b182b1b781b4a0b1a0b340b130b1a471a470a4b264b064a7546193b0838021b4a06490b4604250b083a753b043b3a263526152605275328271a3517351a051805140513250215065405310
private theorem box22706_6_gram28_checked : box22706_6_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box22706_6_gram28_run (by decide +kernel)

private def box22706_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram27_right.bind (run row22706Orientation.signs 32 0x32b8b396b2968271b9a092a0a9406340321071a4b064a754b0832153b3a2b042a732753280328271b4a03210b2a6b4a5b583b083a25342532153b0439043b3a280328271a3514351a0514051325021505310))).map Grid.toRows)
private def box22706_6_gram29_run0 : Option (Grid 12) := box22706_6_gram29_run0Rows.map Grid.ofRows
private theorem box22706_6_gram29_run0_eq : (box22706_6_gram27_right.bind (run row22706Orientation.signs 32 0x32b8b396b2968271b9a092a0a9406340321071a4b064a754b0832153b3a2b042a732753280328271b4a03210b2a6b4a5b583b083a25342532153b0439043b3a280328271a3514351a0514051325021505310)) = box22706_6_gram29_run0 := by decide +kernel

private def box22706_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram29_run0.bind (run row22706Orientation.signs 9 0x32b8b396b2968271b9a092a0a94063403210))).map Grid.toRows)
private def box22706_6_gram29_run32 : Option (Grid 12) := box22706_6_gram29_run32Rows.map Grid.ofRows
private theorem box22706_6_gram29_run32_eq : (box22706_6_gram29_run0.bind (run row22706Orientation.signs 9 0x32b8b396b2968271b9a092a0a94063403210)) = box22706_6_gram29_run32 := by decide +kernel

private theorem box22706_6_gram29_run : box22706_6_gram27_right.bind (run row22706Orientation.signs 41 0x32b8b396b2968271b9a092a0a9406340321071a4b064a754b0832153b3a2b042a732753280328271b4a03210b2a6b4a5b583b083a25342532153b0439043b3a280328271a3514351a0514051325021505310) = box22706_6_gram29_run32 :=
  run_from_eq row22706Orientation.signs 32 9 0x32b8b396b2968271b9a092a0a9406340321071a4b064a754b0832153b3a2b042a732753280328271b4a03210b2a6b4a5b583b083a25342532153b0439043b3a280328271a3514351a0514051325021505310 box22706_6_gram29_run0_eq (box22706_6_gram29_run32_eq)

def box22706_6_gram29 : Tree 12 := .close 41 0x32b8b396b2968271b9a092a0a9406340321071a4b064a754b0832153b3a2b042a732753280328271b4a03210b2a6b4a5b583b083a25342532153b0439043b3a280328271a3514351a0514051325021505310
private theorem box22706_6_gram29_checked : box22706_6_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box22706_6_gram29_run (by decide +kernel)

def box22706_6_gram27 : Tree 12 := .split 8 0xb2a6a640a253a351a051a354a1544051 0 5 (195646959059824) box22706_6_gram28 box22706_6_gram29
private theorem box22706_6_gram27_checked : box22706_6_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box22706_6_gram27_run box22706_6_gram27_left_eq box22706_6_gram27_right_eq box22706_6_gram28_checked box22706_6_gram29_checked

private def box22706_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram26_right.bind (run row22706Orientation.signs 32 0x41bab1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b1a2b4a0b34080bab064b083b4a0b34080bab064b4a0b083b043b3a2b264b4a0b4a9b0834253b043b3a2b9a0324080a9b2a6a895b083a2534253b043b3a2a940a640324080a9b2a6a395a0959853a253a351a0519541a940a640a395a354a154a054425391434351405195419540))).map Grid.toRows)
private def box22706_6_gram30_run0 : Option (Grid 12) := box22706_6_gram30_run0Rows.map Grid.ofRows
private theorem box22706_6_gram30_run0_eq : (box22706_6_gram26_right.bind (run row22706Orientation.signs 32 0x41bab1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b1a2b4a0b34080bab064b083b4a0b34080bab064b4a0b083b043b3a2b264b4a0b4a9b0834253b043b3a2b9a0324080a9b2a6a895b083a2534253b043b3a2a940a640324080a9b2a6a395a0959853a253a351a0519541a940a640a395a354a154a054425391434351405195419540)) = box22706_6_gram30_run0 := by decide +kernel

private def box22706_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram30_run0.bind (run row22706Orientation.signs 32 0x41bab1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b1a2b4a0b34080bab064b083b4a0b34080bab064b4a0b083b043b3a2b264b4a0b4a9b0834253b043b3a2b9a03240))).map Grid.toRows)
private def box22706_6_gram30_run32 : Option (Grid 12) := box22706_6_gram30_run32Rows.map Grid.ofRows
private theorem box22706_6_gram30_run32_eq : (box22706_6_gram30_run0.bind (run row22706Orientation.signs 32 0x41bab1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b1a2b4a0b34080bab064b083b4a0b34080bab064b4a0b083b043b3a2b264b4a0b4a9b0834253b043b3a2b9a03240)) = box22706_6_gram30_run32 := by decide +kernel

private def box22706_6_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram30_run32.bind (run row22706Orientation.signs 9 0x41bab1a5a1b4b5a4b1a4b193b541b9a0b4a0))).map Grid.toRows)
private def box22706_6_gram30_run64 : Option (Grid 12) := box22706_6_gram30_run64Rows.map Grid.ofRows
private theorem box22706_6_gram30_run64_eq : (box22706_6_gram30_run32.bind (run row22706Orientation.signs 9 0x41bab1a5a1b4b5a4b1a4b193b541b9a0b4a0)) = box22706_6_gram30_run64 := by decide +kernel

private theorem box22706_6_gram30_run : box22706_6_gram26_right.bind (run row22706Orientation.signs 73 0x41bab1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b1a2b4a0b34080bab064b083b4a0b34080bab064b4a0b083b043b3a2b264b4a0b4a9b0834253b043b3a2b9a0324080a9b2a6a895b083a2534253b043b3a2a940a640324080a9b2a6a395a0959853a253a351a0519541a940a640a395a354a154a054425391434351405195419540) = box22706_6_gram30_run64 :=
  run_from_eq row22706Orientation.signs 32 41 0x41bab1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b1a2b4a0b34080bab064b083b4a0b34080bab064b4a0b083b043b3a2b264b4a0b4a9b0834253b043b3a2b9a0324080a9b2a6a895b083a2534253b043b3a2a940a640324080a9b2a6a395a0959853a253a351a0519541a940a640a395a354a154a054425391434351405195419540 box22706_6_gram30_run0_eq (run_from_eq row22706Orientation.signs 32 9 0x41bab1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b1a2b4a0b34080bab064b083b4a0b34080bab064b4a0b083b043b3a2b264b4a0b4a9b0834253b043b3a2b9a03240 box22706_6_gram30_run32_eq (box22706_6_gram30_run64_eq))

def box22706_6_gram30 : Tree 12 := .close 73 0x41bab1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b1a2b4a0b34080bab064b083b4a0b34080bab064b4a0b083b043b3a2b264b4a0b4a9b0834253b043b3a2b9a0324080a9b2a6a895b083a2534253b043b3a2a940a640324080a9b2a6a395a0959853a253a351a0519541a940a640a395a354a154a054425391434351405195419540
private theorem box22706_6_gram30_checked : box22706_6_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box22706_6_gram30_run (by decide +kernel)

def box22706_6_gram26 : Tree 12 := .split 6 0x321021539143435121505310 4 5 (126813200085218) box22706_6_gram27 box22706_6_gram30
private theorem box22706_6_gram26_checked : box22706_6_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box22706_6_gram26_run box22706_6_gram26_left_eq box22706_6_gram26_right_eq box22706_6_gram27_checked box22706_6_gram30_checked

def box22706_6_gram24 : Tree 12 := .split 3 0xa240a1549541 0 5 (184919983632605) box22706_6_gram25 box22706_6_gram26
private theorem box22706_6_gram24_checked : box22706_6_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box22706_6_gram24_run box22706_6_gram24_left_eq box22706_6_gram24_right_eq box22706_6_gram25_checked box22706_6_gram26_checked

private def box22706_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram23_right.bind (run row22706Orientation.signs 3 0xa240a1544051))).map Grid.toRows)
private def box22706_6_gram31_run0 : Option (Grid 12) := box22706_6_gram31_run0Rows.map Grid.ofRows
private theorem box22706_6_gram31_run0_eq : (box22706_6_gram23_right.bind (run row22706Orientation.signs 3 0xa240a1544051)) = box22706_6_gram31_run0 := by decide +kernel

private theorem box22706_6_gram31_run : box22706_6_gram23_right.bind (run row22706Orientation.signs 3 0xa240a1544051) = box22706_6_gram31_run0 :=
  box22706_6_gram31_run0_eq

private def box22706_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram31_run0 0 0 0 5 (184919983632605) false).map Grid.toRows)
private def box22706_6_gram31_left : Option (Grid 12) := box22706_6_gram31_leftRows.map Grid.ofRows
private theorem box22706_6_gram31_left_eq : splitChild? row22706Orientation.signs box22706_6_gram31_run0 0 0 0 5 (184919983632605) false = box22706_6_gram31_left := by decide +kernel

private def box22706_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram31_run0 0 0 0 5 (184919983632605) true).map Grid.toRows)
private def box22706_6_gram31_right : Option (Grid 12) := box22706_6_gram31_rightRows.map Grid.ofRows
private theorem box22706_6_gram31_right_eq : splitChild? row22706Orientation.signs box22706_6_gram31_run0 0 0 0 5 (184919983632605) true = box22706_6_gram31_right := by decide +kernel

private def box22706_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram31_left.bind (run row22706Orientation.signs 32 0x40b6b4a5b5a4b083b573b781b4a0b460b340b130b310a0b6b1a47194b064b0839753b3a27532a321b4a0b460b14021303210a3b8b2a6b083a253b3a2b062a321a8902130321080a9b2a697549853a253a321a940a64021303210a395a095954164909540a240a05491436052735143514051215065405310))).map Grid.toRows)
private def box22706_6_gram32_run0 : Option (Grid 12) := box22706_6_gram32_run0Rows.map Grid.ofRows
private theorem box22706_6_gram32_run0_eq : (box22706_6_gram31_left.bind (run row22706Orientation.signs 32 0x40b6b4a5b5a4b083b573b781b4a0b460b340b130b310a0b6b1a47194b064b0839753b3a27532a321b4a0b460b14021303210a3b8b2a6b083a253b3a2b062a321a8902130321080a9b2a697549853a253a321a940a64021303210a395a095954164909540a240a05491436052735143514051215065405310)) = box22706_6_gram32_run0 := by decide +kernel

private def box22706_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram32_run0.bind (run row22706Orientation.signs 28 0x40b6b4a5b5a4b083b573b781b4a0b460b340b130b310a0b6b1a47194b064b0839753b3a27532a321b4a0b460b14021303210a3b8b2a6b083))).map Grid.toRows)
private def box22706_6_gram32_run32 : Option (Grid 12) := box22706_6_gram32_run32Rows.map Grid.ofRows
private theorem box22706_6_gram32_run32_eq : (box22706_6_gram32_run0.bind (run row22706Orientation.signs 28 0x40b6b4a5b5a4b083b573b781b4a0b460b340b130b310a0b6b1a47194b064b0839753b3a27532a321b4a0b460b14021303210a3b8b2a6b083)) = box22706_6_gram32_run32 := by decide +kernel

private theorem box22706_6_gram32_run : box22706_6_gram31_left.bind (run row22706Orientation.signs 60 0x40b6b4a5b5a4b083b573b781b4a0b460b340b130b310a0b6b1a47194b064b0839753b3a27532a321b4a0b460b14021303210a3b8b2a6b083a253b3a2b062a321a8902130321080a9b2a697549853a253a321a940a64021303210a395a095954164909540a240a05491436052735143514051215065405310) = box22706_6_gram32_run32 :=
  run_from_eq row22706Orientation.signs 32 28 0x40b6b4a5b5a4b083b573b781b4a0b460b340b130b310a0b6b1a47194b064b0839753b3a27532a321b4a0b460b14021303210a3b8b2a6b083a253b3a2b062a321a8902130321080a9b2a697549853a253a321a940a64021303210a395a095954164909540a240a05491436052735143514051215065405310 box22706_6_gram32_run0_eq (box22706_6_gram32_run32_eq)

def box22706_6_gram32 : Tree 12 := .close 60 0x40b6b4a5b5a4b083b573b781b4a0b460b340b130b310a0b6b1a47194b064b0839753b3a27532a321b4a0b460b14021303210a3b8b2a6b083a253b3a2b062a321a8902130321080a9b2a697549853a253a321a940a64021303210a395a095954164909540a240a05491436052735143514051215065405310
private theorem box22706_6_gram32_checked : box22706_6_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box22706_6_gram32_run (by decide +kernel)

private def box22706_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram31_right.bind (run row22706Orientation.signs 19 0x3240b2a6a25342534390a940a6403240a395a095a354425390439541439091434351a0515310))).map Grid.toRows)
private def box22706_6_gram33_run0 : Option (Grid 12) := box22706_6_gram33_run0Rows.map Grid.ofRows
private theorem box22706_6_gram33_run0_eq : (box22706_6_gram31_right.bind (run row22706Orientation.signs 19 0x3240b2a6a25342534390a940a6403240a395a095a354425390439541439091434351a0515310)) = box22706_6_gram33_run0 := by decide +kernel

private theorem box22706_6_gram33_run : box22706_6_gram31_right.bind (run row22706Orientation.signs 19 0x3240b2a6a25342534390a940a6403240a395a095a354425390439541439091434351a0515310) = box22706_6_gram33_run0 :=
  box22706_6_gram33_run0_eq

private def box22706_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram33_run0 0 0 4 5 (149544838485739) false).map Grid.toRows)
private def box22706_6_gram33_left : Option (Grid 12) := box22706_6_gram33_leftRows.map Grid.ofRows
private theorem box22706_6_gram33_left_eq : splitChild? row22706Orientation.signs box22706_6_gram33_run0 0 0 4 5 (149544838485739) false = box22706_6_gram33_left := by decide +kernel

private def box22706_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram33_run0 0 0 4 5 (149544838485739) true).map Grid.toRows)
private def box22706_6_gram33_right : Option (Grid 12) := box22706_6_gram33_rightRows.map Grid.ofRows
private theorem box22706_6_gram33_right_eq : splitChild? row22706Orientation.signs box22706_6_gram33_run0 0 0 4 5 (149544838485739) true = box22706_6_gram33_right := by decide +kernel

private def box22706_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram33_left.bind (run row22706Orientation.signs 32 0xb1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b4a0b34080bab064b083b3a2b4a03240b14080a9a3b8b2a6b0834253b043b3a2a940a640324080a9b2a6a8959853a25342538571a05195416490a940a640a395a09571949754a354a154a054975391439043435140519541))).map Grid.toRows)
private def box22706_6_gram34_run0 : Option (Grid 12) := box22706_6_gram34_run0Rows.map Grid.ofRows
private theorem box22706_6_gram34_run0_eq : (box22706_6_gram33_left.bind (run row22706Orientation.signs 32 0xb1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b4a0b34080bab064b083b3a2b4a03240b14080a9a3b8b2a6b0834253b043b3a2a940a640324080a9b2a6a8959853a25342538571a05195416490a940a640a395a09571949754a354a154a054975391439043435140519541)) = box22706_6_gram34_run0 := by decide +kernel

private def box22706_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram34_run0.bind (run row22706Orientation.signs 29 0xb1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b4a0b34080bab064b083b3a2b4a03240b14080a9a3b8b2a6))).map Grid.toRows)
private def box22706_6_gram34_run32 : Option (Grid 12) := box22706_6_gram34_run32Rows.map Grid.ofRows
private theorem box22706_6_gram34_run32_eq : (box22706_6_gram34_run0.bind (run row22706Orientation.signs 29 0xb1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b4a0b34080bab064b083b3a2b4a03240b14080a9a3b8b2a6)) = box22706_6_gram34_run32 := by decide +kernel

private theorem box22706_6_gram34_run : box22706_6_gram33_left.bind (run row22706Orientation.signs 61 0xb1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b4a0b34080bab064b083b3a2b4a03240b14080a9a3b8b2a6b0834253b043b3a2a940a640324080a9b2a6a8959853a25342538571a05195416490a940a640a395a09571949754a354a154a054975391439043435140519541) = box22706_6_gram34_run32 :=
  run_from_eq row22706Orientation.signs 32 29 0xb1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b4a0b34080bab064b083b3a2b4a03240b14080a9a3b8b2a6b0834253b043b3a2a940a640324080a9b2a6a8959853a25342538571a05195416490a940a640a395a09571949754a354a154a054975391439043435140519541 box22706_6_gram34_run0_eq (box22706_6_gram34_run32_eq)

def box22706_6_gram34 : Tree 12 := .close 61 0xb1a5a1b4b5a4b1a4b193b541b9a0b4a0b960b460a940b340b130a0b660b4b064b083b4a0b34080bab064b083b3a2b4a03240b14080a9a3b8b2a6b0834253b043b3a2a940a640324080a9b2a6a8959853a25342538571a05195416490a940a640a395a09571949754a354a154a054975391439043435140519541
private theorem box22706_6_gram34_checked : box22706_6_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box22706_6_gram34_run (by decide +kernel)

private def box22706_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram33_right.bind (run row22706Orientation.signs 32 0x32baa3b8a2b6b296b9a5a895b5a4a354b2a3b5839853a253954153418531b4a04390b460a940a640a2409240324085a9a3b8b396b9a5b4a5a895a095a354b583b083985342539143b0439043b3a26042a0519541534164904390a9406340a240324085a980a9a895a395a09598759754a354a154a0544253954391439043435140519541))).map Grid.toRows)
private def box22706_6_gram35_run0 : Option (Grid 12) := box22706_6_gram35_run0Rows.map Grid.ofRows
private theorem box22706_6_gram35_run0_eq : (box22706_6_gram33_right.bind (run row22706Orientation.signs 32 0x32baa3b8a2b6b296b9a5a895b5a4a354b2a3b5839853a253954153418531b4a04390b460a940a640a2409240324085a9a3b8b396b9a5b4a5a895a095a354b583b083985342539143b0439043b3a26042a0519541534164904390a9406340a240324085a980a9a895a395a09598759754a354a154a0544253954391439043435140519541)) = box22706_6_gram35_run0 := by decide +kernel

private def box22706_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram35_run0.bind (run row22706Orientation.signs 32 0x32baa3b8a2b6b296b9a5a895b5a4a354b2a3b5839853a253954153418531b4a04390b460a940a640a2409240324085a9a3b8b396b9a5b4a5a895a095a354b583b0839853))).map Grid.toRows)
private def box22706_6_gram35_run32 : Option (Grid 12) := box22706_6_gram35_run32Rows.map Grid.ofRows
private theorem box22706_6_gram35_run32_eq : (box22706_6_gram35_run0.bind (run row22706Orientation.signs 32 0x32baa3b8a2b6b296b9a5a895b5a4a354b2a3b5839853a253954153418531b4a04390b460a940a640a2409240324085a9a3b8b396b9a5b4a5a895a095a354b583b0839853)) = box22706_6_gram35_run32 := by decide +kernel

private def box22706_6_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram35_run32.bind (run row22706Orientation.signs 2 0x32baa3b8))).map Grid.toRows)
private def box22706_6_gram35_run64 : Option (Grid 12) := box22706_6_gram35_run64Rows.map Grid.ofRows
private theorem box22706_6_gram35_run64_eq : (box22706_6_gram35_run32.bind (run row22706Orientation.signs 2 0x32baa3b8)) = box22706_6_gram35_run64 := by decide +kernel

private theorem box22706_6_gram35_run : box22706_6_gram33_right.bind (run row22706Orientation.signs 66 0x32baa3b8a2b6b296b9a5a895b5a4a354b2a3b5839853a253954153418531b4a04390b460a940a640a2409240324085a9a3b8b396b9a5b4a5a895a095a354b583b083985342539143b0439043b3a26042a0519541534164904390a9406340a240324085a980a9a895a395a09598759754a354a154a0544253954391439043435140519541) = box22706_6_gram35_run64 :=
  run_from_eq row22706Orientation.signs 32 34 0x32baa3b8a2b6b296b9a5a895b5a4a354b2a3b5839853a253954153418531b4a04390b460a940a640a2409240324085a9a3b8b396b9a5b4a5a895a095a354b583b083985342539143b0439043b3a26042a0519541534164904390a9406340a240324085a980a9a895a395a09598759754a354a154a0544253954391439043435140519541 box22706_6_gram35_run0_eq (run_from_eq row22706Orientation.signs 32 2 0x32baa3b8a2b6b296b9a5a895b5a4a354b2a3b5839853a253954153418531b4a04390b460a940a640a2409240324085a9a3b8b396b9a5b4a5a895a095a354b583b0839853 box22706_6_gram35_run32_eq (box22706_6_gram35_run64_eq))

def box22706_6_gram35 : Tree 12 := .close 66 0x32baa3b8a2b6b296b9a5a895b5a4a354b2a3b5839853a253954153418531b4a04390b460a940a640a2409240324085a9a3b8b396b9a5b4a5a895a095a354b583b083985342539143b0439043b3a26042a0519541534164904390a9406340a240324085a980a9a895a395a09598759754a354a154a0544253954391439043435140519541
private theorem box22706_6_gram35_checked : box22706_6_gram35.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box22706_6_gram35_run (by decide +kernel)

def box22706_6_gram33 : Tree 12 := .split 19 0x3240b2a6a25342534390a940a6403240a395a095a354425390439541439091434351a0515310 4 5 (149544838485739) box22706_6_gram34 box22706_6_gram35
private theorem box22706_6_gram33_checked : box22706_6_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box22706_6_gram33_run box22706_6_gram33_left_eq box22706_6_gram33_right_eq box22706_6_gram34_checked box22706_6_gram35_checked

def box22706_6_gram31 : Tree 12 := .split 3 0xa240a1544051 0 5 (184919983632605) box22706_6_gram32 box22706_6_gram33
private theorem box22706_6_gram31_checked : box22706_6_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box22706_6_gram31_run box22706_6_gram31_left_eq box22706_6_gram31_right_eq box22706_6_gram32_checked box22706_6_gram33_checked

def box22706_6_gram23 : Tree 12 := .split 5 0xa34164904310a0514051 4 5 (138179019285479) box22706_6_gram24 box22706_6_gram31
private theorem box22706_6_gram23_checked : box22706_6_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box22706_6_gram23_run box22706_6_gram23_left_eq box22706_6_gram23_right_eq box22706_6_gram24_checked box22706_6_gram31_checked

def box22706_6_gram21 : Tree 12 := .split 1 0xa154 0 5 (163466032778168) box22706_6_gram22 box22706_6_gram23
private theorem box22706_6_gram21_checked : box22706_6_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box22706_6_gram21_run box22706_6_gram21_left_eq box22706_6_gram21_right_eq box22706_6_gram22_checked box22706_6_gram23_checked

private def box22706_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram20_right.bind (run row22706Orientation.signs 2 0xa3414375))).map Grid.toRows)
private def box22706_6_gram36_run0 : Option (Grid 12) := box22706_6_gram36_run0Rows.map Grid.ofRows
private theorem box22706_6_gram36_run0_eq : (box22706_6_gram20_right.bind (run row22706Orientation.signs 2 0xa3414375)) = box22706_6_gram36_run0 := by decide +kernel

private theorem box22706_6_gram36_run : box22706_6_gram20_right.bind (run row22706Orientation.signs 2 0xa3414375) = box22706_6_gram36_run0 :=
  box22706_6_gram36_run0_eq

private def box22706_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram36_run0 0 0 0 5 (163466032778168) false).map Grid.toRows)
private def box22706_6_gram36_left : Option (Grid 12) := box22706_6_gram36_leftRows.map Grid.ofRows
private theorem box22706_6_gram36_left_eq : splitChild? row22706Orientation.signs box22706_6_gram36_run0 0 0 0 5 (163466032778168) false = box22706_6_gram36_left := by decide +kernel

private def box22706_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram36_run0 0 0 0 5 (163466032778168) true).map Grid.toRows)
private def box22706_6_gram36_right : Option (Grid 12) := box22706_6_gram36_rightRows.map Grid.ofRows
private theorem box22706_6_gram36_right_eq : splitChild? row22706Orientation.signs box22706_6_gram36_run0 0 0 0 5 (163466032778168) true = box22706_6_gram36_right := by decide +kernel

private def box22706_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram36_left.bind (run row22706Orientation.signs 32 0x90a8a8b6a895a095957498539753905386427532827173514251954185315321502186902150a940a6408430213054205320321085a9a895a09573858475987495749754a05497539143605275325371735140519541853150216490439021506540213054205310321073858475437595749753805391436052753273514051502143902150954065408530213054205320321043756042753273514251a051805140515021215054205310))).map Grid.toRows)
private def box22706_6_gram37_run0 : Option (Grid 12) := box22706_6_gram37_run0Rows.map Grid.ofRows
private theorem box22706_6_gram37_run0_eq : (box22706_6_gram36_left.bind (run row22706Orientation.signs 32 0x90a8a8b6a895a095957498539753905386427532827173514251954185315321502186902150a940a6408430213054205320321085a9a895a09573858475987495749754a05497539143605275325371735140519541853150216490439021506540213054205310321073858475437595749753805391436052753273514051502143902150954065408530213054205320321043756042753273514251a051805140515021215054205310)) = box22706_6_gram37_run0 := by decide +kernel

private def box22706_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram37_run0.bind (run row22706Orientation.signs 32 0x90a8a8b6a895a095957498539753905386427532827173514251954185315321502186902150a940a6408430213054205320321085a9a895a09573858475987495749754a0549753914360527532537173514051954185315021649043902150654021305420531032107385))).map Grid.toRows)
private def box22706_6_gram37_run32 : Option (Grid 12) := box22706_6_gram37_run32Rows.map Grid.ofRows
private theorem box22706_6_gram37_run32_eq : (box22706_6_gram37_run0.bind (run row22706Orientation.signs 32 0x90a8a8b6a895a095957498539753905386427532827173514251954185315321502186902150a940a6408430213054205320321085a9a895a09573858475987495749754a0549753914360527532537173514051954185315021649043902150654021305420531032107385)) = box22706_6_gram37_run32 := by decide +kernel

private def box22706_6_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram37_run32.bind (run row22706Orientation.signs 22 0x90a8a8b6a895a095957498539753905386427532827173514251954185315321502186902150a940a6408430))).map Grid.toRows)
private def box22706_6_gram37_run64 : Option (Grid 12) := box22706_6_gram37_run64Rows.map Grid.ofRows
private theorem box22706_6_gram37_run64_eq : (box22706_6_gram37_run32.bind (run row22706Orientation.signs 22 0x90a8a8b6a895a095957498539753905386427532827173514251954185315321502186902150a940a6408430)) = box22706_6_gram37_run64 := by decide +kernel

private theorem box22706_6_gram37_run : box22706_6_gram36_left.bind (run row22706Orientation.signs 86 0x90a8a8b6a895a095957498539753905386427532827173514251954185315321502186902150a940a6408430213054205320321085a9a895a09573858475987495749754a05497539143605275325371735140519541853150216490439021506540213054205310321073858475437595749753805391436052753273514051502143902150954065408530213054205320321043756042753273514251a051805140515021215054205310) = box22706_6_gram37_run64 :=
  run_from_eq row22706Orientation.signs 32 54 0x90a8a8b6a895a095957498539753905386427532827173514251954185315321502186902150a940a6408430213054205320321085a9a895a09573858475987495749754a05497539143605275325371735140519541853150216490439021506540213054205310321073858475437595749753805391436052753273514051502143902150954065408530213054205320321043756042753273514251a051805140515021215054205310 box22706_6_gram37_run0_eq (run_from_eq row22706Orientation.signs 32 22 0x90a8a8b6a895a095957498539753905386427532827173514251954185315321502186902150a940a6408430213054205320321085a9a895a09573858475987495749754a0549753914360527532537173514051954185315021649043902150654021305420531032107385 box22706_6_gram37_run32_eq (box22706_6_gram37_run64_eq))

def box22706_6_gram37 : Tree 12 := .close 86 0x90a8a8b6a895a095957498539753905386427532827173514251954185315321502186902150a940a6408430213054205320321085a9a895a09573858475987495749754a05497539143605275325371735140519541853150216490439021506540213054205310321073858475437595749753805391436052753273514051502143902150954065408530213054205320321043756042753273514251a051805140515021215054205310
private theorem box22706_6_gram37_checked : box22706_6_gram37.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box22706_6_gram37_run (by decide +kernel)

private theorem box22706_6_gram38_run : box22706_6_gram36_right.bind (run row22706Orientation.signs 0 0x0) = box22706_6_gram36_right :=
  run_from_zero row22706Orientation.signs 0 box22706_6_gram36_right

private def box22706_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram36_right 0 0 4 5 (183642296086521) false).map Grid.toRows)
private def box22706_6_gram38_left : Option (Grid 12) := box22706_6_gram38_leftRows.map Grid.ofRows
private theorem box22706_6_gram38_left_eq : splitChild? row22706Orientation.signs box22706_6_gram36_right 0 0 4 5 (183642296086521) false = box22706_6_gram38_left := by decide +kernel

private def box22706_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram36_right 0 0 4 5 (183642296086521) true).map Grid.toRows)
private def box22706_6_gram38_right : Option (Grid 12) := box22706_6_gram38_rightRows.map Grid.ofRows
private theorem box22706_6_gram38_right_eq : splitChild? row22706Orientation.signs box22706_6_gram36_right 0 0 4 5 (183642296086521) true = box22706_6_gram38_right := by decide +kernel

private def box22706_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram38_left.bind (run row22706Orientation.signs 7 0x4253954164904390a15491434051))).map Grid.toRows)
private def box22706_6_gram39_run0 : Option (Grid 12) := box22706_6_gram39_run0Rows.map Grid.ofRows
private theorem box22706_6_gram39_run0_eq : (box22706_6_gram38_left.bind (run row22706Orientation.signs 7 0x4253954164904390a15491434051)) = box22706_6_gram39_run0 := by decide +kernel

private theorem box22706_6_gram39_run : box22706_6_gram38_left.bind (run row22706Orientation.signs 7 0x4253954164904390a15491434051) = box22706_6_gram39_run0 :=
  box22706_6_gram39_run0_eq

private def box22706_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram39_run0 0 0 0 5 (184919983632605) false).map Grid.toRows)
private def box22706_6_gram39_left : Option (Grid 12) := box22706_6_gram39_leftRows.map Grid.ofRows
private theorem box22706_6_gram39_left_eq : splitChild? row22706Orientation.signs box22706_6_gram39_run0 0 0 0 5 (184919983632605) false = box22706_6_gram39_left := by decide +kernel

private def box22706_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram39_run0 0 0 0 5 (184919983632605) true).map Grid.toRows)
private def box22706_6_gram39_right : Option (Grid 12) := box22706_6_gram39_rightRows.map Grid.ofRows
private theorem box22706_6_gram39_right_eq : splitChild? row22706Orientation.signs box22706_6_gram39_run0 0 0 0 5 (184919983632605) true = box22706_6_gram39_right := by decide +kernel

private def box22706_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram39_left.bind (run row22706Orientation.signs 32 0xa8b6a895957498a1a98195818690a64086ba85a981a980a9a6b8a198a098a8b6a89597859853805386906490a64086ba85a9a8b6a8958053604286906490a64086ba85a9a8b6a8958053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a640324085a980a9a895a0958475987497544253914360427532954164904390a9403240a0958475a0544253954391436042753273514351a051405185315310))).map Grid.toRows)
private def box22706_6_gram40_run0 : Option (Grid 12) := box22706_6_gram40_run0Rows.map Grid.ofRows
private theorem box22706_6_gram40_run0_eq : (box22706_6_gram39_left.bind (run row22706Orientation.signs 32 0xa8b6a895957498a1a98195818690a64086ba85a981a980a9a6b8a198a098a8b6a89597859853805386906490a64086ba85a9a8b6a8958053604286906490a64086ba85a9a8b6a8958053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a640324085a980a9a895a0958475987497544253914360427532954164904390a9403240a0958475a0544253954391436042753273514351a051405185315310)) = box22706_6_gram40_run0 := by decide +kernel

private def box22706_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram40_run0.bind (run row22706Orientation.signs 32 0xa8b6a895957498a1a98195818690a64086ba85a981a980a9a6b8a198a098a8b6a89597859853805386906490a64086ba85a9a8b6a8958053604286906490a64086ba85a9a8b6a8958053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940))).map Grid.toRows)
private def box22706_6_gram40_run32 : Option (Grid 12) := box22706_6_gram40_run32Rows.map Grid.ofRows
private theorem box22706_6_gram40_run32_eq : (box22706_6_gram40_run0.bind (run row22706Orientation.signs 32 0xa8b6a895957498a1a98195818690a64086ba85a981a980a9a6b8a198a098a8b6a89597859853805386906490a64086ba85a9a8b6a8958053604286906490a64086ba85a9a8b6a8958053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940)) = box22706_6_gram40_run32 := by decide +kernel

private def box22706_6_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram40_run32.bind (run row22706Orientation.signs 22 0xa8b6a895957498a1a98195818690a64086ba85a981a980a9a6b8a198a098a8b6a89597859853805386906490))).map Grid.toRows)
private def box22706_6_gram40_run64 : Option (Grid 12) := box22706_6_gram40_run64Rows.map Grid.ofRows
private theorem box22706_6_gram40_run64_eq : (box22706_6_gram40_run32.bind (run row22706Orientation.signs 22 0xa8b6a895957498a1a98195818690a64086ba85a981a980a9a6b8a198a098a8b6a89597859853805386906490)) = box22706_6_gram40_run64 := by decide +kernel

private theorem box22706_6_gram40_run : box22706_6_gram39_left.bind (run row22706Orientation.signs 86 0xa8b6a895957498a1a98195818690a64086ba85a981a980a9a6b8a198a098a8b6a89597859853805386906490a64086ba85a9a8b6a8958053604286906490a64086ba85a9a8b6a8958053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a640324085a980a9a895a0958475987497544253914360427532954164904390a9403240a0958475a0544253954391436042753273514351a051405185315310) = box22706_6_gram40_run64 :=
  run_from_eq row22706Orientation.signs 32 54 0xa8b6a895957498a1a98195818690a64086ba85a981a980a9a6b8a198a098a8b6a89597859853805386906490a64086ba85a9a8b6a8958053604286906490a64086ba85a9a8b6a8958053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a640324085a980a9a895a0958475987497544253914360427532954164904390a9403240a0958475a0544253954391436042753273514351a051405185315310 box22706_6_gram40_run0_eq (run_from_eq row22706Orientation.signs 32 22 0xa8b6a895957498a1a98195818690a64086ba85a981a980a9a6b8a198a098a8b6a89597859853805386906490a64086ba85a9a8b6a8958053604286906490a64086ba85a9a8b6a8958053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940 box22706_6_gram40_run32_eq (box22706_6_gram40_run64_eq))

def box22706_6_gram40 : Tree 12 := .close 86 0xa8b6a895957498a1a98195818690a64086ba85a981a980a9a6b8a198a098a8b6a89597859853805386906490a64086ba85a9a8b6a8958053604286906490a64086ba85a9a8b6a8958053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a640324085a980a9a895a0958475987497544253914360427532954164904390a9403240a0958475a0544253954391436042753273514351a051405185315310
private theorem box22706_6_gram40_checked : box22706_6_gram40.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box22706_6_gram40_run (by decide +kernel)

private def box22706_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram39_right.bind (run row22706Orientation.signs 32 0xb096b986b9a5b583b08398539543b3a260424351534195318531543140316490a3904390a940a24032405310431086ba85a980a9b2a6a895a395a0959853a25342539543904350435341953154314031a3904390a940a640a240a095a35440939543914390434351405195305310))).map Grid.toRows)
private def box22706_6_gram41_run0 : Option (Grid 12) := box22706_6_gram41_run0Rows.map Grid.ofRows
private theorem box22706_6_gram41_run0_eq : (box22706_6_gram39_right.bind (run row22706Orientation.signs 32 0xb096b986b9a5b583b08398539543b3a260424351534195318531543140316490a3904390a940a24032405310431086ba85a980a9b2a6a895a395a0959853a25342539543904350435341953154314031a3904390a940a640a240a095a35440939543914390434351405195305310)) = box22706_6_gram41_run0 := by decide +kernel

private def box22706_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram41_run0.bind (run row22706Orientation.signs 23 0xb096b986b9a5b583b08398539543b3a260424351534195318531543140316490a3904390a940a240324053104310))).map Grid.toRows)
private def box22706_6_gram41_run32 : Option (Grid 12) := box22706_6_gram41_run32Rows.map Grid.ofRows
private theorem box22706_6_gram41_run32_eq : (box22706_6_gram41_run0.bind (run row22706Orientation.signs 23 0xb096b986b9a5b583b08398539543b3a260424351534195318531543140316490a3904390a940a240324053104310)) = box22706_6_gram41_run32 := by decide +kernel

private theorem box22706_6_gram41_run : box22706_6_gram39_right.bind (run row22706Orientation.signs 55 0xb096b986b9a5b583b08398539543b3a260424351534195318531543140316490a3904390a940a24032405310431086ba85a980a9b2a6a895a395a0959853a25342539543904350435341953154314031a3904390a940a640a240a095a35440939543914390434351405195305310) = box22706_6_gram41_run32 :=
  run_from_eq row22706Orientation.signs 32 23 0xb096b986b9a5b583b08398539543b3a260424351534195318531543140316490a3904390a940a24032405310431086ba85a980a9b2a6a895a395a0959853a25342539543904350435341953154314031a3904390a940a640a240a095a35440939543914390434351405195305310 box22706_6_gram41_run0_eq (box22706_6_gram41_run32_eq)

def box22706_6_gram41 : Tree 12 := .close 55 0xb096b986b9a5b583b08398539543b3a260424351534195318531543140316490a3904390a940a24032405310431086ba85a980a9b2a6a895a395a0959853a25342539543904350435341953154314031a3904390a940a640a240a095a35440939543914390434351405195305310
private theorem box22706_6_gram41_checked : box22706_6_gram41.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box22706_6_gram41_run (by decide +kernel)

def box22706_6_gram39 : Tree 12 := .split 7 0x4253954164904390a15491434051 0 5 (184919983632605) box22706_6_gram40 box22706_6_gram41
private theorem box22706_6_gram39_checked : box22706_6_gram39.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box22706_6_gram39_run box22706_6_gram39_left_eq box22706_6_gram39_right_eq box22706_6_gram40_checked box22706_6_gram41_checked

private def box22706_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram38_right.bind (run row22706Orientation.signs 1 0x5042))).map Grid.toRows)
private def box22706_6_gram42_run0 : Option (Grid 12) := box22706_6_gram42_run0Rows.map Grid.ofRows
private theorem box22706_6_gram42_run0_eq : (box22706_6_gram38_right.bind (run row22706Orientation.signs 1 0x5042)) = box22706_6_gram42_run0 := by decide +kernel

private theorem box22706_6_gram42_run : box22706_6_gram38_right.bind (run row22706Orientation.signs 1 0x5042) = box22706_6_gram42_run0 :=
  box22706_6_gram42_run0_eq

def box22706_6_gram42 : Tree 12 := .close 1 0x5042
private theorem box22706_6_gram42_checked : box22706_6_gram42.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box22706_6_gram42_run (by decide +kernel)

def box22706_6_gram38 : Tree 12 := .split 0 0x0 4 5 (183642296086521) box22706_6_gram39 box22706_6_gram42
private theorem box22706_6_gram38_checked : box22706_6_gram38.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box22706_6_gram38_run box22706_6_gram38_left_eq box22706_6_gram38_right_eq box22706_6_gram39_checked box22706_6_gram42_checked

def box22706_6_gram36 : Tree 12 := .split 2 0xa3414375 0 5 (163466032778168) box22706_6_gram37 box22706_6_gram38
private theorem box22706_6_gram36_checked : box22706_6_gram36.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box22706_6_gram36_run box22706_6_gram36_left_eq box22706_6_gram36_right_eq box22706_6_gram37_checked box22706_6_gram38_checked

def box22706_6_gram20 : Tree 12 := .split 13 0x5021213032102153321021303210215321303210215321303210 4 5 (160910657686000) box22706_6_gram21 box22706_6_gram36
theorem box22706_6_gram20_checked : box22706_6_gram20.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_6_gram20_run box22706_6_gram20_left_eq box22706_6_gram20_right_eq box22706_6_gram21_checked box22706_6_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
