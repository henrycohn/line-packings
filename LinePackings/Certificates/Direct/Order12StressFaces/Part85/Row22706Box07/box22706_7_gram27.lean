module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.Bounds

/-! # Gram checks for row 22706 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram26_left.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
private def box22706_7_gram27_run0 : Option (Grid 12) := box22706_7_gram27_run0Rows.map Grid.ofRows
private theorem box22706_7_gram27_run0_eq : (box22706_7_gram26_left.bind (run row22706Orientation.signs 1 0xa154)) = box22706_7_gram27_run0 := by decide +kernel

private theorem box22706_7_gram27_run : box22706_7_gram26_left.bind (run row22706Orientation.signs 1 0xa154) = box22706_7_gram27_run0 :=
  box22706_7_gram27_run0_eq

private def box22706_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram27_run0 0 0 0 5 (163941665322826) false).map Grid.toRows)
private def box22706_7_gram27_left : Option (Grid 12) := box22706_7_gram27_leftRows.map Grid.ofRows
private theorem box22706_7_gram27_left_eq : splitChild? row22706Orientation.signs box22706_7_gram27_run0 0 0 0 5 (163941665322826) false = box22706_7_gram27_left := by decide +kernel

private def box22706_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram27_run0 0 0 0 5 (163941665322826) true).map Grid.toRows)
private def box22706_7_gram27_right : Option (Grid 12) := box22706_7_gram27_rightRows.map Grid.ofRows
private theorem box22706_7_gram27_right_eq : splitChild? row22706Orientation.signs box22706_7_gram27_run0 0 0 0 5 (163941665322826) true = box22706_7_gram27_right := by decide +kernel

private def box22706_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram27_left.bind (run row22706Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box22706_7_gram28_run0 : Option (Grid 12) := box22706_7_gram28_run0Rows.map Grid.ofRows
private theorem box22706_7_gram28_run0_eq : (box22706_7_gram27_left.bind (run row22706Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150)) = box22706_7_gram28_run0 := by decide +kernel

private theorem box22706_7_gram28_run : box22706_7_gram27_left.bind (run row22706Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150) = box22706_7_gram28_run0 :=
  box22706_7_gram28_run0_eq

def box22706_7_gram28 : Tree 12 := .close 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150
private theorem box22706_7_gram28_checked : box22706_7_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box22706_7_gram28_run (by decide +kernel)

private def box22706_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram27_right.bind (run row22706Orientation.signs 5 0x4375a3416490a0514051))).map Grid.toRows)
private def box22706_7_gram29_run0 : Option (Grid 12) := box22706_7_gram29_run0Rows.map Grid.ofRows
private theorem box22706_7_gram29_run0_eq : (box22706_7_gram27_right.bind (run row22706Orientation.signs 5 0x4375a3416490a0514051)) = box22706_7_gram29_run0 := by decide +kernel

private theorem box22706_7_gram29_run : box22706_7_gram27_right.bind (run row22706Orientation.signs 5 0x4375a3416490a0514051) = box22706_7_gram29_run0 :=
  box22706_7_gram29_run0_eq

private def box22706_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram29_run0 0 0 4 5 (138790687257739) false).map Grid.toRows)
private def box22706_7_gram29_left : Option (Grid 12) := box22706_7_gram29_leftRows.map Grid.ofRows
private theorem box22706_7_gram29_left_eq : splitChild? row22706Orientation.signs box22706_7_gram29_run0 0 0 4 5 (138790687257739) false = box22706_7_gram29_left := by decide +kernel

private def box22706_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram29_run0 0 0 4 5 (138790687257739) true).map Grid.toRows)
private def box22706_7_gram29_right : Option (Grid 12) := box22706_7_gram29_rightRows.map Grid.ofRows
private theorem box22706_7_gram29_right_eq : splitChild? row22706Orientation.signs box22706_7_gram29_run0 0 0 4 5 (138790687257739) true = box22706_7_gram29_right := by decide +kernel

private def box22706_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram29_left.bind (run row22706Orientation.signs 3 0xa240a1549541))).map Grid.toRows)
private def box22706_7_gram30_run0 : Option (Grid 12) := box22706_7_gram30_run0Rows.map Grid.ofRows
private theorem box22706_7_gram30_run0_eq : (box22706_7_gram29_left.bind (run row22706Orientation.signs 3 0xa240a1549541)) = box22706_7_gram30_run0 := by decide +kernel

private theorem box22706_7_gram30_run : box22706_7_gram29_left.bind (run row22706Orientation.signs 3 0xa240a1549541) = box22706_7_gram30_run0 :=
  box22706_7_gram30_run0_eq

private def box22706_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram30_run0 0 0 0 5 (185342517858401) false).map Grid.toRows)
private def box22706_7_gram30_left : Option (Grid 12) := box22706_7_gram30_leftRows.map Grid.ofRows
private theorem box22706_7_gram30_left_eq : splitChild? row22706Orientation.signs box22706_7_gram30_run0 0 0 0 5 (185342517858401) false = box22706_7_gram30_left := by decide +kernel

private def box22706_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram30_run0 0 0 0 5 (185342517858401) true).map Grid.toRows)
private def box22706_7_gram30_right : Option (Grid 12) := box22706_7_gram30_rightRows.map Grid.ofRows
private theorem box22706_7_gram30_right_eq : splitChild? row22706Orientation.signs box22706_7_gram30_run0 0 0 0 5 (185342517858401) true = box22706_7_gram30_right := by decide +kernel

private def box22706_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram30_left.bind (run row22706Orientation.signs 32 0x64b0b4a0649090b8a0b680b460b4b064b08364b0b9a0b4a0b960b460a640b340a0b6b064b083b3a2a321b4a0b264b064b083b3a2b4a0b46021303210b2a6b083a2534253b3a2b062a32121303210b2a6a253a321a64021303210a3959853a253a321649042509540843021303210a39560524351a251a051805140512150954065405310))).map Grid.toRows)
private def box22706_7_gram31_run0 : Option (Grid 12) := box22706_7_gram31_run0Rows.map Grid.ofRows
private theorem box22706_7_gram31_run0_eq : (box22706_7_gram30_left.bind (run row22706Orientation.signs 32 0x64b0b4a0649090b8a0b680b460b4b064b08364b0b9a0b4a0b960b460a640b340a0b6b064b083b3a2a321b4a0b264b064b083b3a2b4a0b46021303210b2a6b083a2534253b3a2b062a32121303210b2a6a253a321a64021303210a3959853a253a321649042509540843021303210a39560524351a251a051805140512150954065405310)) = box22706_7_gram31_run0 := by decide +kernel

private def box22706_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram31_run0.bind (run row22706Orientation.signs 32 0x64b0b4a0649090b8a0b680b460b4b064b08364b0b9a0b4a0b960b460a640b340a0b6b064b083b3a2a321b4a0b264b064b083b3a2b4a0b46021303210b2a6b083a2534253))).map Grid.toRows)
private def box22706_7_gram31_run32 : Option (Grid 12) := box22706_7_gram31_run32Rows.map Grid.ofRows
private theorem box22706_7_gram31_run32_eq : (box22706_7_gram31_run0.bind (run row22706Orientation.signs 32 0x64b0b4a0649090b8a0b680b460b4b064b08364b0b9a0b4a0b960b460a640b340a0b6b064b083b3a2a321b4a0b264b064b083b3a2b4a0b46021303210b2a6b083a2534253)) = box22706_7_gram31_run32 := by decide +kernel

private def box22706_7_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram31_run32.bind (run row22706Orientation.signs 2 0x64b0b4a0))).map Grid.toRows)
private def box22706_7_gram31_run64 : Option (Grid 12) := box22706_7_gram31_run64Rows.map Grid.ofRows
private theorem box22706_7_gram31_run64_eq : (box22706_7_gram31_run32.bind (run row22706Orientation.signs 2 0x64b0b4a0)) = box22706_7_gram31_run64 := by decide +kernel

private theorem box22706_7_gram31_run : box22706_7_gram30_left.bind (run row22706Orientation.signs 66 0x64b0b4a0649090b8a0b680b460b4b064b08364b0b9a0b4a0b960b460a640b340a0b6b064b083b3a2a321b4a0b264b064b083b3a2b4a0b46021303210b2a6b083a2534253b3a2b062a32121303210b2a6a253a321a64021303210a3959853a253a321649042509540843021303210a39560524351a251a051805140512150954065405310) = box22706_7_gram31_run64 :=
  run_from_eq row22706Orientation.signs 32 34 0x64b0b4a0649090b8a0b680b460b4b064b08364b0b9a0b4a0b960b460a640b340a0b6b064b083b3a2a321b4a0b264b064b083b3a2b4a0b46021303210b2a6b083a2534253b3a2b062a32121303210b2a6a253a321a64021303210a3959853a253a321649042509540843021303210a39560524351a251a051805140512150954065405310 box22706_7_gram31_run0_eq (run_from_eq row22706Orientation.signs 32 2 0x64b0b4a0649090b8a0b680b460b4b064b08364b0b9a0b4a0b960b460a640b340a0b6b064b083b3a2a321b4a0b264b064b083b3a2b4a0b46021303210b2a6b083a2534253 box22706_7_gram31_run32_eq (box22706_7_gram31_run64_eq))

def box22706_7_gram31 : Tree 12 := .close 66 0x64b0b4a0649090b8a0b680b460b4b064b08364b0b9a0b4a0b960b460a640b340a0b6b064b083b3a2a321b4a0b264b064b083b3a2b4a0b46021303210b2a6b083a2534253b3a2b062a32121303210b2a6a253a321a64021303210a3959853a253a321649042509540843021303210a39560524351a251a051805140512150954065405310
private theorem box22706_7_gram31_checked : box22706_7_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box22706_7_gram31_run (by decide +kernel)

private def box22706_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram30_right.bind (run row22706Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22706_7_gram32_run0 : Option (Grid 12) := box22706_7_gram32_run0Rows.map Grid.ofRows
private theorem box22706_7_gram32_run0_eq : (box22706_7_gram30_right.bind (run row22706Orientation.signs 1 0x5310)) = box22706_7_gram32_run0 := by decide +kernel

private theorem box22706_7_gram32_run : box22706_7_gram30_right.bind (run row22706Orientation.signs 1 0x5310) = box22706_7_gram32_run0 :=
  box22706_7_gram32_run0_eq

private def box22706_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram32_run0 0 0 4 5 (127465240068366) false).map Grid.toRows)
private def box22706_7_gram32_left : Option (Grid 12) := box22706_7_gram32_leftRows.map Grid.ofRows
private theorem box22706_7_gram32_left_eq : splitChild? row22706Orientation.signs box22706_7_gram32_run0 0 0 4 5 (127465240068366) false = box22706_7_gram32_left := by decide +kernel

private def box22706_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram32_run0 0 0 4 5 (127465240068366) true).map Grid.toRows)
private def box22706_7_gram32_right : Option (Grid 12) := box22706_7_gram32_rightRows.map Grid.ofRows
private theorem box22706_7_gram32_right_eq : splitChild? row22706Orientation.signs box22706_7_gram32_run0 0 0 4 5 (127465240068366) true = box22706_7_gram32_right := by decide +kernel

private def box22706_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram32_left.bind (run row22706Orientation.signs 9 0xb2a6a640a253a351a051a354a15443514051))).map Grid.toRows)
private def box22706_7_gram33_run0 : Option (Grid 12) := box22706_7_gram33_run0Rows.map Grid.ofRows
private theorem box22706_7_gram33_run0_eq : (box22706_7_gram32_left.bind (run row22706Orientation.signs 9 0xb2a6a640a253a351a051a354a15443514051)) = box22706_7_gram33_run0 := by decide +kernel

private theorem box22706_7_gram33_run : box22706_7_gram32_left.bind (run row22706Orientation.signs 9 0xb2a6a640a253a351a051a354a15443514051) = box22706_7_gram33_run0 :=
  box22706_7_gram33_run0_eq

private def box22706_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram33_run0 0 0 0 5 (196042944126188) false).map Grid.toRows)
private def box22706_7_gram33_left : Option (Grid 12) := box22706_7_gram33_leftRows.map Grid.ofRows
private theorem box22706_7_gram33_left_eq : splitChild? row22706Orientation.signs box22706_7_gram33_run0 0 0 0 5 (196042944126188) false = box22706_7_gram33_left := by decide +kernel

private def box22706_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram33_run0 0 0 0 5 (196042944126188) true).map Grid.toRows)
private def box22706_7_gram33_right : Option (Grid 12) := box22706_7_gram33_rightRows.map Grid.ofRows
private theorem box22706_7_gram33_right_eq : splitChild? row22706Orientation.signs box22706_7_gram33_run0 0 0 0 5 (196042944126188) true = box22706_7_gram33_right := by decide +kernel

private def box22706_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram33_left.bind (run row22706Orientation.signs 32 0x21b8b296829698b586b485b4b5a4b1a498b3b19386b18571827164b0b9a0b4a0b960b460b3408430b13086ba80bab1a571a4b064a7546193b583b083b3a2807263527532b4a092a06490a9403210b2a670a4a754b083a253a7439143b043b3a2605275328271a851a35173514351a251a05180514051853132502150954065405310))).map Grid.toRows)
private def box22706_7_gram34_run0 : Option (Grid 12) := box22706_7_gram34_run0Rows.map Grid.ofRows
private theorem box22706_7_gram34_run0_eq : (box22706_7_gram33_left.bind (run row22706Orientation.signs 32 0x21b8b296829698b586b485b4b5a4b1a498b3b19386b18571827164b0b9a0b4a0b960b460b3408430b13086ba80bab1a571a4b064a7546193b583b083b3a2807263527532b4a092a06490a9403210b2a670a4a754b083a253a7439143b043b3a2605275328271a851a35173514351a251a05180514051853132502150954065405310)) = box22706_7_gram34_run0 := by decide +kernel

private def box22706_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram34_run0.bind (run row22706Orientation.signs 32 0x21b8b296829698b586b485b4b5a4b1a498b3b19386b18571827164b0b9a0b4a0b960b460b3408430b13086ba80bab1a571a4b064a7546193b583b083b3a280726352))).map Grid.toRows)
private def box22706_7_gram34_run32 : Option (Grid 12) := box22706_7_gram34_run32Rows.map Grid.ofRows
private theorem box22706_7_gram34_run32_eq : (box22706_7_gram34_run0.bind (run row22706Orientation.signs 32 0x21b8b296829698b586b485b4b5a4b1a498b3b19386b18571827164b0b9a0b4a0b960b460b3408430b13086ba80bab1a571a4b064a7546193b583b083b3a280726352)) = box22706_7_gram34_run32 := by decide +kernel

private def box22706_7_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram34_run32.bind (run row22706Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box22706_7_gram34_run64 : Option (Grid 12) := box22706_7_gram34_run64Rows.map Grid.ofRows
private theorem box22706_7_gram34_run64_eq : (box22706_7_gram34_run32.bind (run row22706Orientation.signs 1 0x21b8)) = box22706_7_gram34_run64 := by decide +kernel

private theorem box22706_7_gram34_run : box22706_7_gram33_left.bind (run row22706Orientation.signs 65 0x21b8b296829698b586b485b4b5a4b1a498b3b19386b18571827164b0b9a0b4a0b960b460b3408430b13086ba80bab1a571a4b064a7546193b583b083b3a2807263527532b4a092a06490a9403210b2a670a4a754b083a253a7439143b043b3a2605275328271a851a35173514351a251a05180514051853132502150954065405310) = box22706_7_gram34_run64 :=
  run_from_eq row22706Orientation.signs 32 33 0x21b8b296829698b586b485b4b5a4b1a498b3b19386b18571827164b0b9a0b4a0b960b460b3408430b13086ba80bab1a571a4b064a7546193b583b083b3a2807263527532b4a092a06490a9403210b2a670a4a754b083a253a7439143b043b3a2605275328271a851a35173514351a251a05180514051853132502150954065405310 box22706_7_gram34_run0_eq (run_from_eq row22706Orientation.signs 32 1 0x21b8b296829698b586b485b4b5a4b1a498b3b19386b18571827164b0b9a0b4a0b960b460b3408430b13086ba80bab1a571a4b064a7546193b583b083b3a280726352 box22706_7_gram34_run32_eq (box22706_7_gram34_run64_eq))

def box22706_7_gram34 : Tree 12 := .close 65 0x21b8b296829698b586b485b4b5a4b1a498b3b19386b18571827164b0b9a0b4a0b960b460b3408430b13086ba80bab1a571a4b064a7546193b583b083b3a2807263527532b4a092a06490a9403210b2a670a4a754b083a253a7439143b043b3a2605275328271a851a35173514351a251a05180514051853132502150954065405310
private theorem box22706_7_gram34_checked : box22706_7_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box22706_7_gram34_run (by decide +kernel)

private def box22706_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram33_right.bind (run row22706Orientation.signs 32 0x312032b8b296b9a0b340b064b083b3a280328271b4a092a0a940321071a4b264b064a754b054b08342532153b043b3a2a73275328032b4a03210b2a6b4a5b583b083a2532153b0439043b3a280328271a3514351a0514051325021505310))).map Grid.toRows)
private def box22706_7_gram35_run0 : Option (Grid 12) := box22706_7_gram35_run0Rows.map Grid.ofRows
private theorem box22706_7_gram35_run0_eq : (box22706_7_gram33_right.bind (run row22706Orientation.signs 32 0x312032b8b296b9a0b340b064b083b3a280328271b4a092a0a940321071a4b264b064a754b054b08342532153b043b3a2a73275328032b4a03210b2a6b4a5b583b083a2532153b0439043b3a280328271a3514351a0514051325021505310)) = box22706_7_gram35_run0 := by decide +kernel

private def box22706_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram35_run0.bind (run row22706Orientation.signs 15 0x312032b8b296b9a0b340b064b083b3a280328271b4a092a0a940321071a4))).map Grid.toRows)
private def box22706_7_gram35_run32 : Option (Grid 12) := box22706_7_gram35_run32Rows.map Grid.ofRows
private theorem box22706_7_gram35_run32_eq : (box22706_7_gram35_run0.bind (run row22706Orientation.signs 15 0x312032b8b296b9a0b340b064b083b3a280328271b4a092a0a940321071a4)) = box22706_7_gram35_run32 := by decide +kernel

private theorem box22706_7_gram35_run : box22706_7_gram33_right.bind (run row22706Orientation.signs 47 0x312032b8b296b9a0b340b064b083b3a280328271b4a092a0a940321071a4b264b064a754b054b08342532153b043b3a2a73275328032b4a03210b2a6b4a5b583b083a2532153b0439043b3a280328271a3514351a0514051325021505310) = box22706_7_gram35_run32 :=
  run_from_eq row22706Orientation.signs 32 15 0x312032b8b296b9a0b340b064b083b3a280328271b4a092a0a940321071a4b264b064a754b054b08342532153b043b3a2a73275328032b4a03210b2a6b4a5b583b083a2532153b0439043b3a280328271a3514351a0514051325021505310 box22706_7_gram35_run0_eq (box22706_7_gram35_run32_eq)

def box22706_7_gram35 : Tree 12 := .close 47 0x312032b8b296b9a0b340b064b083b3a280328271b4a092a0a940321071a4b264b064a754b054b08342532153b043b3a2a73275328032b4a03210b2a6b4a5b583b083a2532153b0439043b3a280328271a3514351a0514051325021505310
private theorem box22706_7_gram35_checked : box22706_7_gram35.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box22706_7_gram35_run (by decide +kernel)

def box22706_7_gram33 : Tree 12 := .split 9 0xb2a6a640a253a351a051a354a15443514051 0 5 (196042944126188) box22706_7_gram34 box22706_7_gram35
private theorem box22706_7_gram33_checked : box22706_7_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box22706_7_gram33_run box22706_7_gram33_left_eq box22706_7_gram33_right_eq box22706_7_gram34_checked box22706_7_gram35_checked

private def box22706_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram32_right.bind (run row22706Orientation.signs 17 0xb2a6a253a940a6403240a395a09580939853a0519541a354a1544253914343514051))).map Grid.toRows)
private def box22706_7_gram36_run0 : Option (Grid 12) := box22706_7_gram36_run0Rows.map Grid.ofRows
private theorem box22706_7_gram36_run0_eq : (box22706_7_gram32_right.bind (run row22706Orientation.signs 17 0xb2a6a253a940a6403240a395a09580939853a0519541a354a1544253914343514051)) = box22706_7_gram36_run0 := by decide +kernel

private theorem box22706_7_gram36_run : box22706_7_gram32_right.bind (run row22706Orientation.signs 17 0xb2a6a253a940a6403240a395a09580939853a0519541a354a1544253914343514051) = box22706_7_gram36_run0 :=
  box22706_7_gram36_run0_eq

private def box22706_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram36_run0 0 0 0 5 (196042944126188) false).map Grid.toRows)
private def box22706_7_gram36_left : Option (Grid 12) := box22706_7_gram36_leftRows.map Grid.ofRows
private theorem box22706_7_gram36_left_eq : splitChild? row22706Orientation.signs box22706_7_gram36_run0 0 0 0 5 (196042944126188) false = box22706_7_gram36_left := by decide +kernel

private def box22706_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram36_run0 0 0 0 5 (196042944126188) true).map Grid.toRows)
private def box22706_7_gram36_right : Option (Grid 12) := box22706_7_gram36_rightRows.map Grid.ofRows
private theorem box22706_7_gram36_right_eq : splitChild? row22706Orientation.signs box22706_7_gram36_run0 0 0 0 5 (196042944126188) true = box22706_7_gram36_right := by decide +kernel

private def box22706_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram36_left.bind (run row22706Orientation.signs 30 0xa0b660b4b083b4a0a640b34080bab064b083b3a2b4a06490a8958095b0839853a2539543b0439043b3a26052a3514351a05180514051325065405310))).map Grid.toRows)
private def box22706_7_gram37_run0 : Option (Grid 12) := box22706_7_gram37_run0Rows.map Grid.ofRows
private theorem box22706_7_gram37_run0_eq : (box22706_7_gram36_left.bind (run row22706Orientation.signs 30 0xa0b660b4b083b4a0a640b34080bab064b083b3a2b4a06490a8958095b0839853a2539543b0439043b3a26052a3514351a05180514051325065405310)) = box22706_7_gram37_run0 := by decide +kernel

private theorem box22706_7_gram37_run : box22706_7_gram36_left.bind (run row22706Orientation.signs 30 0xa0b660b4b083b4a0a640b34080bab064b083b3a2b4a06490a8958095b0839853a2539543b0439043b3a26052a3514351a05180514051325065405310) = box22706_7_gram37_run0 :=
  box22706_7_gram37_run0_eq

def box22706_7_gram37 : Tree 12 := .close 30 0xa0b660b4b083b4a0a640b34080bab064b083b3a2b4a06490a8958095b0839853a2539543b0439043b3a26052a3514351a05180514051325065405310
private theorem box22706_7_gram37_checked : box22706_7_gram37.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box22706_7_gram37_run (by decide +kernel)

private def box22706_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram36_right.bind (run row22706Orientation.signs 32 0xb640642042b7b29660b4b0836042b78164b0b9a0b4a0b1a0b960b460b340b13080bab064b083b3a2b1a2b4a092a0321080a9b264b064b083a25342532153b3a2b042b4a06490a940321080a9b2a6b4a5b1a5a895a395a095b583b0839853a253425321539543b0439043b3a2a35143514051325021505310))).map Grid.toRows)
private def box22706_7_gram38_run0 : Option (Grid 12) := box22706_7_gram38_run0Rows.map Grid.ofRows
private theorem box22706_7_gram38_run0_eq : (box22706_7_gram36_right.bind (run row22706Orientation.signs 32 0xb640642042b7b29660b4b0836042b78164b0b9a0b4a0b1a0b960b460b340b13080bab064b083b3a2b1a2b4a092a0321080a9b264b064b083a25342532153b3a2b042b4a06490a940321080a9b2a6b4a5b1a5a895a395a095b583b0839853a253425321539543b0439043b3a2a35143514051325021505310)) = box22706_7_gram38_run0 := by decide +kernel

private def box22706_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram38_run0.bind (run row22706Orientation.signs 28 0xb640642042b7b29660b4b0836042b78164b0b9a0b4a0b1a0b960b460b340b13080bab064b083b3a2b1a2b4a092a0321080a9b264b064b083))).map Grid.toRows)
private def box22706_7_gram38_run32 : Option (Grid 12) := box22706_7_gram38_run32Rows.map Grid.ofRows
private theorem box22706_7_gram38_run32_eq : (box22706_7_gram38_run0.bind (run row22706Orientation.signs 28 0xb640642042b7b29660b4b0836042b78164b0b9a0b4a0b1a0b960b460b340b13080bab064b083b3a2b1a2b4a092a0321080a9b264b064b083)) = box22706_7_gram38_run32 := by decide +kernel

private theorem box22706_7_gram38_run : box22706_7_gram36_right.bind (run row22706Orientation.signs 60 0xb640642042b7b29660b4b0836042b78164b0b9a0b4a0b1a0b960b460b340b13080bab064b083b3a2b1a2b4a092a0321080a9b264b064b083a25342532153b3a2b042b4a06490a940321080a9b2a6b4a5b1a5a895a395a095b583b0839853a253425321539543b0439043b3a2a35143514051325021505310) = box22706_7_gram38_run32 :=
  run_from_eq row22706Orientation.signs 32 28 0xb640642042b7b29660b4b0836042b78164b0b9a0b4a0b1a0b960b460b340b13080bab064b083b3a2b1a2b4a092a0321080a9b264b064b083a25342532153b3a2b042b4a06490a940321080a9b2a6b4a5b1a5a895a395a095b583b0839853a253425321539543b0439043b3a2a35143514051325021505310 box22706_7_gram38_run0_eq (box22706_7_gram38_run32_eq)

def box22706_7_gram38 : Tree 12 := .close 60 0xb640642042b7b29660b4b0836042b78164b0b9a0b4a0b1a0b960b460b340b13080bab064b083b3a2b1a2b4a092a0321080a9b264b064b083a25342532153b3a2b042b4a06490a940321080a9b2a6b4a5b1a5a895a395a095b583b0839853a253425321539543b0439043b3a2a35143514051325021505310
private theorem box22706_7_gram38_checked : box22706_7_gram38.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box22706_7_gram38_run (by decide +kernel)

def box22706_7_gram36 : Tree 12 := .split 17 0xb2a6a253a940a6403240a395a09580939853a0519541a354a1544253914343514051 0 5 (196042944126188) box22706_7_gram37 box22706_7_gram38
private theorem box22706_7_gram36_checked : box22706_7_gram36.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram36_run box22706_7_gram36_left_eq box22706_7_gram36_right_eq box22706_7_gram37_checked box22706_7_gram38_checked

def box22706_7_gram32 : Tree 12 := .split 1 0x5310 4 5 (127465240068366) box22706_7_gram33 box22706_7_gram36
private theorem box22706_7_gram32_checked : box22706_7_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram32_run box22706_7_gram32_left_eq box22706_7_gram32_right_eq box22706_7_gram33_checked box22706_7_gram36_checked

def box22706_7_gram30 : Tree 12 := .split 3 0xa240a1549541 0 5 (185342517858401) box22706_7_gram31 box22706_7_gram32
private theorem box22706_7_gram30_checked : box22706_7_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box22706_7_gram30_run box22706_7_gram30_left_eq box22706_7_gram30_right_eq box22706_7_gram31_checked box22706_7_gram32_checked

private def box22706_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram29_right.bind (run row22706Orientation.signs 4 0xa240a154a0544051))).map Grid.toRows)
private def box22706_7_gram39_run0 : Option (Grid 12) := box22706_7_gram39_run0Rows.map Grid.ofRows
private theorem box22706_7_gram39_run0_eq : (box22706_7_gram29_right.bind (run row22706Orientation.signs 4 0xa240a154a0544051)) = box22706_7_gram39_run0 := by decide +kernel

private theorem box22706_7_gram39_run : box22706_7_gram29_right.bind (run row22706Orientation.signs 4 0xa240a154a0544051) = box22706_7_gram39_run0 :=
  box22706_7_gram39_run0_eq

private def box22706_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram39_run0 0 0 0 5 (185342517858401) false).map Grid.toRows)
private def box22706_7_gram39_left : Option (Grid 12) := box22706_7_gram39_leftRows.map Grid.ofRows
private theorem box22706_7_gram39_left_eq : splitChild? row22706Orientation.signs box22706_7_gram39_run0 0 0 0 5 (185342517858401) false = box22706_7_gram39_left := by decide +kernel

private def box22706_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram39_run0 0 0 0 5 (185342517858401) true).map Grid.toRows)
private def box22706_7_gram39_right : Option (Grid 12) := box22706_7_gram39_rightRows.map Grid.ofRows
private theorem box22706_7_gram39_right_eq : splitChild? row22706Orientation.signs box22706_7_gram39_run0 0 0 0 5 (185342517858401) true = box22706_7_gram39_right := by decide +kernel

private def box22706_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram39_left.bind (run row22706Orientation.signs 32 0xa6b0a640a0b660b4b083b4a0b340b064b083b3a2a321b4a0b46021303210a3b8b083b3a2b0628051a321a890a94021303210b2a69853a253a321a64021303210a395a095954164909540a240a0549143605243514051215065405310))).map Grid.toRows)
private def box22706_7_gram40_run0 : Option (Grid 12) := box22706_7_gram40_run0Rows.map Grid.ofRows
private theorem box22706_7_gram40_run0_eq : (box22706_7_gram39_left.bind (run row22706Orientation.signs 32 0xa6b0a640a0b660b4b083b4a0b340b064b083b3a2a321b4a0b46021303210a3b8b083b3a2b0628051a321a890a94021303210b2a69853a253a321a64021303210a395a095954164909540a240a0549143605243514051215065405310)) = box22706_7_gram40_run0 := by decide +kernel

private def box22706_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram40_run0.bind (run row22706Orientation.signs 14 0xa6b0a640a0b660b4b083b4a0b340b064b083b3a2a321b4a0b4602130))).map Grid.toRows)
private def box22706_7_gram40_run32 : Option (Grid 12) := box22706_7_gram40_run32Rows.map Grid.ofRows
private theorem box22706_7_gram40_run32_eq : (box22706_7_gram40_run0.bind (run row22706Orientation.signs 14 0xa6b0a640a0b660b4b083b4a0b340b064b083b3a2a321b4a0b4602130)) = box22706_7_gram40_run32 := by decide +kernel

private theorem box22706_7_gram40_run : box22706_7_gram39_left.bind (run row22706Orientation.signs 46 0xa6b0a640a0b660b4b083b4a0b340b064b083b3a2a321b4a0b46021303210a3b8b083b3a2b0628051a321a890a94021303210b2a69853a253a321a64021303210a395a095954164909540a240a0549143605243514051215065405310) = box22706_7_gram40_run32 :=
  run_from_eq row22706Orientation.signs 32 14 0xa6b0a640a0b660b4b083b4a0b340b064b083b3a2a321b4a0b46021303210a3b8b083b3a2b0628051a321a890a94021303210b2a69853a253a321a64021303210a395a095954164909540a240a0549143605243514051215065405310 box22706_7_gram40_run0_eq (box22706_7_gram40_run32_eq)

def box22706_7_gram40 : Tree 12 := .close 46 0xa6b0a640a0b660b4b083b4a0b340b064b083b3a2a321b4a0b46021303210a3b8b083b3a2b0628051a321a890a94021303210b2a69853a253a321a64021303210a395a095954164909540a240a0549143605243514051215065405310
private theorem box22706_7_gram40_checked : box22706_7_gram40.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box22706_7_gram40_run (by decide +kernel)

private def box22706_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram39_right.bind (run row22706Orientation.signs 26 0x3240b2a6a25342537532a6403240a395a095a354954164904390a940a09542539143904395414390321091439043435121505310))).map Grid.toRows)
private def box22706_7_gram41_run0 : Option (Grid 12) := box22706_7_gram41_run0Rows.map Grid.ofRows
private theorem box22706_7_gram41_run0_eq : (box22706_7_gram39_right.bind (run row22706Orientation.signs 26 0x3240b2a6a25342537532a6403240a395a095a354954164904390a940a09542539143904395414390321091439043435121505310)) = box22706_7_gram41_run0 := by decide +kernel

private theorem box22706_7_gram41_run : box22706_7_gram39_right.bind (run row22706Orientation.signs 26 0x3240b2a6a25342537532a6403240a395a095a354954164904390a940a09542539143904395414390321091439043435121505310) = box22706_7_gram41_run0 :=
  box22706_7_gram41_run0_eq

private def box22706_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram41_run0 0 0 4 5 (150116134447112) false).map Grid.toRows)
private def box22706_7_gram41_left : Option (Grid 12) := box22706_7_gram41_leftRows.map Grid.ofRows
private theorem box22706_7_gram41_left_eq : splitChild? row22706Orientation.signs box22706_7_gram41_run0 0 0 4 5 (150116134447112) false = box22706_7_gram41_left := by decide +kernel

private def box22706_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram41_run0 0 0 4 5 (150116134447112) true).map Grid.toRows)
private def box22706_7_gram41_right : Option (Grid 12) := box22706_7_gram41_rightRows.map Grid.ofRows
private theorem box22706_7_gram41_right_eq : splitChild? row22706Orientation.signs box22706_7_gram41_run0 0 0 4 5 (150116134447112) true = box22706_7_gram41_right := by decide +kernel

private def box22706_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram41_left.bind (run row22706Orientation.signs 32 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a080a9a3b8a895b264b08398539753a253b043b3a275328571b4a0324080a9a3b8b2a6b4a5a8957194b583b083985397534253b0439043b3a2753285719541a940a6406340324080a9b2a6a0957194a35498539753a25342539143a051954164904390a940a6403240a395a0959754a354a154a054425391439043435140519541))).map Grid.toRows)
private def box22706_7_gram42_run0 : Option (Grid 12) := box22706_7_gram42_run0Rows.map Grid.ofRows
private theorem box22706_7_gram42_run0_eq : (box22706_7_gram41_left.bind (run row22706Orientation.signs 32 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a080a9a3b8a895b264b08398539753a253b043b3a275328571b4a0324080a9a3b8b2a6b4a5a8957194b583b083985397534253b0439043b3a2753285719541a940a6406340324080a9b2a6a0957194a35498539753a25342539143a051954164904390a940a6403240a395a0959754a354a154a054425391439043435140519541)) = box22706_7_gram42_run0 := by decide +kernel

private def box22706_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram42_run0.bind (run row22706Orientation.signs 32 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a080a9a3b8a895b264b08398539753a253b043b3a275328571b4a0324080a9a3b8b2a6b4a5a8957194b583b083985397534253b0439043b3a2753285719541a940))).map Grid.toRows)
private def box22706_7_gram42_run32 : Option (Grid 12) := box22706_7_gram42_run32Rows.map Grid.ofRows
private theorem box22706_7_gram42_run32_eq : (box22706_7_gram42_run0.bind (run row22706Orientation.signs 32 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a080a9a3b8a895b264b08398539753a253b043b3a275328571b4a0324080a9a3b8b2a6b4a5a8957194b583b083985397534253b0439043b3a2753285719541a940)) = box22706_7_gram42_run32 := by decide +kernel

private def box22706_7_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram42_run32.bind (run row22706Orientation.signs 32 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a0))).map Grid.toRows)
private def box22706_7_gram42_run64 : Option (Grid 12) := box22706_7_gram42_run64Rows.map Grid.ofRows
private theorem box22706_7_gram42_run64_eq : (box22706_7_gram42_run32.bind (run row22706Orientation.signs 32 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a0)) = box22706_7_gram42_run64 := by decide +kernel

private def box22706_7_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram42_run64.bind (run row22706Orientation.signs 11 0xb064b08360727062764276b1b78164b042b061b0b4a0))).map Grid.toRows)
private def box22706_7_gram42_run96 : Option (Grid 12) := box22706_7_gram42_run96Rows.map Grid.ofRows
private theorem box22706_7_gram42_run96_eq : (box22706_7_gram42_run64.bind (run row22706Orientation.signs 11 0xb064b08360727062764276b1b78164b042b061b0b4a0)) = box22706_7_gram42_run96 := by decide +kernel

private theorem box22706_7_gram42_run : box22706_7_gram41_left.bind (run row22706Orientation.signs 107 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a080a9a3b8a895b264b08398539753a253b043b3a275328571b4a0324080a9a3b8b2a6b4a5a8957194b583b083985397534253b0439043b3a2753285719541a940a6406340324080a9b2a6a0957194a35498539753a25342539143a051954164904390a940a6403240a395a0959754a354a154a054425391439043435140519541) = box22706_7_gram42_run96 :=
  run_from_eq row22706Orientation.signs 32 75 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a080a9a3b8a895b264b08398539753a253b043b3a275328571b4a0324080a9a3b8b2a6b4a5a8957194b583b083985397534253b0439043b3a2753285719541a940a6406340324080a9b2a6a0957194a35498539753a25342539143a051954164904390a940a6403240a395a0959754a354a154a054425391439043435140519541 box22706_7_gram42_run0_eq (run_from_eq row22706Orientation.signs 32 43 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a080a9a3b8a895b264b08398539753a253b043b3a275328571b4a0324080a9a3b8b2a6b4a5a8957194b583b083985397534253b0439043b3a2753285719541a940 box22706_7_gram42_run32_eq (run_from_eq row22706Orientation.signs 32 11 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a0 box22706_7_gram42_run64_eq (box22706_7_gram42_run96_eq)))

def box22706_7_gram42 : Tree 12 := .close 107 0xb064b08360727062764276b1b78164b042b061b0b4a0b1a06490b340b130a0b661b460b4b1a4b264b064b1936193b08364b0b4a0b960b460b940b34080b971947094b064b083b4a0b960b34080bab064b083b3a2b4a080a9a3b8a895b264b08398539753a253b043b3a275328571b4a0324080a9a3b8b2a6b4a5a8957194b583b083985397534253b0439043b3a2753285719541a940a6406340324080a9b2a6a0957194a35498539753a25342539143a051954164904390a940a6403240a395a0959754a354a154a054425391439043435140519541
private theorem box22706_7_gram42_checked : box22706_7_gram42.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box22706_7_gram42_run (by decide +kernel)

private def box22706_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram41_right.bind (run row22706Orientation.signs 32 0x41a5a1b4b1a4b193b342b9a0b4a0b960b460a9403240a0b6b296b096b9a5b583b0834253b3a2604295415341853164904390a940a640a2409240324085a980a9a3b8b296b9a5a895a095a354b5839853a253425391439043b3a26042a0519541534164904390a940a2409240324085a9a395a09598759754a354a154a0544253954391439043435140519541))).map Grid.toRows)
private def box22706_7_gram43_run0 : Option (Grid 12) := box22706_7_gram43_run0Rows.map Grid.ofRows
private theorem box22706_7_gram43_run0_eq : (box22706_7_gram41_right.bind (run row22706Orientation.signs 32 0x41a5a1b4b1a4b193b342b9a0b4a0b960b460a9403240a0b6b296b096b9a5b583b0834253b3a2604295415341853164904390a940a640a2409240324085a980a9a3b8b296b9a5a895a095a354b5839853a253425391439043b3a26042a0519541534164904390a940a2409240324085a9a395a09598759754a354a154a0544253954391439043435140519541)) = box22706_7_gram43_run0 := by decide +kernel

private def box22706_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram43_run0.bind (run row22706Orientation.signs 32 0x41a5a1b4b1a4b193b342b9a0b4a0b960b460a9403240a0b6b296b096b9a5b583b0834253b3a2604295415341853164904390a940a640a2409240324085a980a9a3b8b296b9a5a895a095a354))).map Grid.toRows)
private def box22706_7_gram43_run32 : Option (Grid 12) := box22706_7_gram43_run32Rows.map Grid.ofRows
private theorem box22706_7_gram43_run32_eq : (box22706_7_gram43_run0.bind (run row22706Orientation.signs 32 0x41a5a1b4b1a4b193b342b9a0b4a0b960b460a9403240a0b6b296b096b9a5b583b0834253b3a2604295415341853164904390a940a640a2409240324085a980a9a3b8b296b9a5a895a095a354)) = box22706_7_gram43_run32 := by decide +kernel

private def box22706_7_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram43_run32.bind (run row22706Orientation.signs 6 0x41a5a1b4b1a4b193b342b9a0))).map Grid.toRows)
private def box22706_7_gram43_run64 : Option (Grid 12) := box22706_7_gram43_run64Rows.map Grid.ofRows
private theorem box22706_7_gram43_run64_eq : (box22706_7_gram43_run32.bind (run row22706Orientation.signs 6 0x41a5a1b4b1a4b193b342b9a0)) = box22706_7_gram43_run64 := by decide +kernel

private theorem box22706_7_gram43_run : box22706_7_gram41_right.bind (run row22706Orientation.signs 70 0x41a5a1b4b1a4b193b342b9a0b4a0b960b460a9403240a0b6b296b096b9a5b583b0834253b3a2604295415341853164904390a940a640a2409240324085a980a9a3b8b296b9a5a895a095a354b5839853a253425391439043b3a26042a0519541534164904390a940a2409240324085a9a395a09598759754a354a154a0544253954391439043435140519541) = box22706_7_gram43_run64 :=
  run_from_eq row22706Orientation.signs 32 38 0x41a5a1b4b1a4b193b342b9a0b4a0b960b460a9403240a0b6b296b096b9a5b583b0834253b3a2604295415341853164904390a940a640a2409240324085a980a9a3b8b296b9a5a895a095a354b5839853a253425391439043b3a26042a0519541534164904390a940a2409240324085a9a395a09598759754a354a154a0544253954391439043435140519541 box22706_7_gram43_run0_eq (run_from_eq row22706Orientation.signs 32 6 0x41a5a1b4b1a4b193b342b9a0b4a0b960b460a9403240a0b6b296b096b9a5b583b0834253b3a2604295415341853164904390a940a640a2409240324085a980a9a3b8b296b9a5a895a095a354 box22706_7_gram43_run32_eq (box22706_7_gram43_run64_eq))

def box22706_7_gram43 : Tree 12 := .close 70 0x41a5a1b4b1a4b193b342b9a0b4a0b960b460a9403240a0b6b296b096b9a5b583b0834253b3a2604295415341853164904390a940a640a2409240324085a980a9a3b8b296b9a5a895a095a354b5839853a253425391439043b3a26042a0519541534164904390a940a2409240324085a9a395a09598759754a354a154a0544253954391439043435140519541
private theorem box22706_7_gram43_checked : box22706_7_gram43.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box22706_7_gram43_run (by decide +kernel)

def box22706_7_gram41 : Tree 12 := .split 26 0x3240b2a6a25342537532a6403240a395a095a354954164904390a940a09542539143904395414390321091439043435121505310 4 5 (150116134447112) box22706_7_gram42 box22706_7_gram43
private theorem box22706_7_gram41_checked : box22706_7_gram41.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram41_run box22706_7_gram41_left_eq box22706_7_gram41_right_eq box22706_7_gram42_checked box22706_7_gram43_checked

def box22706_7_gram39 : Tree 12 := .split 4 0xa240a154a0544051 0 5 (185342517858401) box22706_7_gram40 box22706_7_gram41
private theorem box22706_7_gram39_checked : box22706_7_gram39.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram39_run box22706_7_gram39_left_eq box22706_7_gram39_right_eq box22706_7_gram40_checked box22706_7_gram41_checked

def box22706_7_gram29 : Tree 12 := .split 5 0x4375a3416490a0514051 4 5 (138790687257739) box22706_7_gram30 box22706_7_gram39
private theorem box22706_7_gram29_checked : box22706_7_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram29_run box22706_7_gram29_left_eq box22706_7_gram29_right_eq box22706_7_gram30_checked box22706_7_gram39_checked

def box22706_7_gram27 : Tree 12 := .split 1 0xa154 0 5 (163941665322826) box22706_7_gram28 box22706_7_gram29
theorem box22706_7_gram27_checked : box22706_7_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box22706_7_gram27_run box22706_7_gram27_left_eq box22706_7_gram27_right_eq box22706_7_gram28_checked box22706_7_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
