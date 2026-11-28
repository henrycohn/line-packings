module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box05.Bounds

/-! # Gram checks for row 22706 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram0_right.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22706_5_gram16_run0 : Option (Grid 12) := box22706_5_gram16_run0Rows.map Grid.ofRows
private theorem box22706_5_gram16_run0_eq : (box22706_5_gram0_right.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box22706_5_gram16_run0 := by decide +kernel

private theorem box22706_5_gram16_run : box22706_5_gram0_right.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box22706_5_gram16_run0 :=
  box22706_5_gram16_run0_eq

private def box22706_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram16_run0 0 0 4 5 (160380393783412) false).map Grid.toRows)
private def box22706_5_gram16_left : Option (Grid 12) := box22706_5_gram16_leftRows.map Grid.ofRows
private theorem box22706_5_gram16_left_eq : splitChild? row22706Orientation.signs box22706_5_gram16_run0 0 0 4 5 (160380393783412) false = box22706_5_gram16_left := by decide +kernel

private def box22706_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram16_run0 0 0 4 5 (160380393783412) true).map Grid.toRows)
private def box22706_5_gram16_right : Option (Grid 12) := box22706_5_gram16_rightRows.map Grid.ofRows
private theorem box22706_5_gram16_right_eq : splitChild? row22706Orientation.signs box22706_5_gram16_run0 0 0 4 5 (160380393783412) true = box22706_5_gram16_right := by decide +kernel

private def box22706_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154))).map Grid.toRows)
private def box22706_5_gram17_run0 : Option (Grid 12) := box22706_5_gram17_run0Rows.map Grid.ofRows
private theorem box22706_5_gram17_run0_eq : (box22706_5_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154)) = box22706_5_gram17_run0 := by decide +kernel

private theorem box22706_5_gram17_run : box22706_5_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154) = box22706_5_gram17_run0 :=
  box22706_5_gram17_run0_eq

private def box22706_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram17_run0 0 0 0 5 (163003265537630) false).map Grid.toRows)
private def box22706_5_gram17_left : Option (Grid 12) := box22706_5_gram17_leftRows.map Grid.ofRows
private theorem box22706_5_gram17_left_eq : splitChild? row22706Orientation.signs box22706_5_gram17_run0 0 0 0 5 (163003265537630) false = box22706_5_gram17_left := by decide +kernel

private def box22706_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram17_run0 0 0 0 5 (163003265537630) true).map Grid.toRows)
private def box22706_5_gram17_right : Option (Grid 12) := box22706_5_gram17_rightRows.map Grid.ofRows
private theorem box22706_5_gram17_right_eq : splitChild? row22706Orientation.signs box22706_5_gram17_run0 0 0 0 5 (163003265537630) true = box22706_5_gram17_right := by decide +kernel

private def box22706_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram17_left.bind (run row22706Orientation.signs 32 0xa520a2b6a0b6b283b083a25382538053b3a2803232518531a321532150212150a640213053203210b2a6a395a095a2532153a321532150212150a6409540213053203210a395a095a05440515021649021509540a240213053103210a0546052a051405150219560215065402130321050212150))).map Grid.toRows)
private def box22706_5_gram18_run0 : Option (Grid 12) := box22706_5_gram18_run0Rows.map Grid.ofRows
private theorem box22706_5_gram18_run0_eq : (box22706_5_gram17_left.bind (run row22706Orientation.signs 32 0xa520a2b6a0b6b283b083a25382538053b3a2803232518531a321532150212150a640213053203210b2a6a395a095a2532153a321532150212150a6409540213053203210a395a095a05440515021649021509540a240213053103210a0546052a051405150219560215065402130321050212150)) = box22706_5_gram18_run0 := by decide +kernel

private def box22706_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram18_run0.bind (run row22706Orientation.signs 26 0xa520a2b6a0b6b283b083a25382538053b3a2803232518531a321532150212150a640213053203210b2a6a395a095a2532153a321))).map Grid.toRows)
private def box22706_5_gram18_run32 : Option (Grid 12) := box22706_5_gram18_run32Rows.map Grid.ofRows
private theorem box22706_5_gram18_run32_eq : (box22706_5_gram18_run0.bind (run row22706Orientation.signs 26 0xa520a2b6a0b6b283b083a25382538053b3a2803232518531a321532150212150a640213053203210b2a6a395a095a2532153a321)) = box22706_5_gram18_run32 := by decide +kernel

private theorem box22706_5_gram18_run : box22706_5_gram17_left.bind (run row22706Orientation.signs 58 0xa520a2b6a0b6b283b083a25382538053b3a2803232518531a321532150212150a640213053203210b2a6a395a095a2532153a321532150212150a6409540213053203210a395a095a05440515021649021509540a240213053103210a0546052a051405150219560215065402130321050212150) = box22706_5_gram18_run32 :=
  run_from_eq row22706Orientation.signs 32 26 0xa520a2b6a0b6b283b083a25382538053b3a2803232518531a321532150212150a640213053203210b2a6a395a095a2532153a321532150212150a6409540213053203210a395a095a05440515021649021509540a240213053103210a0546052a051405150219560215065402130321050212150 box22706_5_gram18_run0_eq (box22706_5_gram18_run32_eq)

def box22706_5_gram18 : Tree 12 := .close 58 0xa520a2b6a0b6b283b083a25382538053b3a2803232518531a321532150212150a640213053203210b2a6a395a095a2532153a321532150212150a6409540213053203210a395a095a05440515021649021509540a240213053103210a0546052a051405150219560215065402130321050212150
private theorem box22706_5_gram18_checked : box22706_5_gram18.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram18_run (by decide +kernel)

private def box22706_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051))).map Grid.toRows)
private def box22706_5_gram19_run0 : Option (Grid 12) := box22706_5_gram19_run0Rows.map Grid.ofRows
private theorem box22706_5_gram19_run0_eq : (box22706_5_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051)) = box22706_5_gram19_run0 := by decide +kernel

private theorem box22706_5_gram19_run : box22706_5_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051) = box22706_5_gram19_run0 :=
  box22706_5_gram19_run0_eq

private def box22706_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram19_run0 0 0 4 5 (137568341385063) false).map Grid.toRows)
private def box22706_5_gram19_left : Option (Grid 12) := box22706_5_gram19_leftRows.map Grid.ofRows
private theorem box22706_5_gram19_left_eq : splitChild? row22706Orientation.signs box22706_5_gram19_run0 0 0 4 5 (137568341385063) false = box22706_5_gram19_left := by decide +kernel

private def box22706_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram19_run0 0 0 4 5 (137568341385063) true).map Grid.toRows)
private def box22706_5_gram19_right : Option (Grid 12) := box22706_5_gram19_rightRows.map Grid.ofRows
private theorem box22706_5_gram19_right_eq : splitChild? row22706Orientation.signs box22706_5_gram19_run0 0 0 4 5 (137568341385063) true = box22706_5_gram19_right := by decide +kernel

private def box22706_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram19_left.bind (run row22706Orientation.signs 3 0xa240a1549541))).map Grid.toRows)
private def box22706_5_gram20_run0 : Option (Grid 12) := box22706_5_gram20_run0Rows.map Grid.ofRows
private theorem box22706_5_gram20_run0_eq : (box22706_5_gram19_left.bind (run row22706Orientation.signs 3 0xa240a1549541)) = box22706_5_gram20_run0 := by decide +kernel

private theorem box22706_5_gram20_run : box22706_5_gram19_left.bind (run row22706Orientation.signs 3 0xa240a1549541) = box22706_5_gram20_run0 :=
  box22706_5_gram20_run0_eq

private def box22706_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram20_run0 0 0 0 5 (184503882058870) false).map Grid.toRows)
private def box22706_5_gram20_left : Option (Grid 12) := box22706_5_gram20_leftRows.map Grid.ofRows
private theorem box22706_5_gram20_left_eq : splitChild? row22706Orientation.signs box22706_5_gram20_run0 0 0 0 5 (184503882058870) false = box22706_5_gram20_left := by decide +kernel

private def box22706_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram20_run0 0 0 0 5 (184503882058870) true).map Grid.toRows)
private def box22706_5_gram20_right : Option (Grid 12) := box22706_5_gram20_rightRows.map Grid.ofRows
private theorem box22706_5_gram20_right_eq : splitChild? row22706Orientation.signs box22706_5_gram20_run0 0 0 0 5 (184503882058870) true = box22706_5_gram20_right := by decide +kernel

private def box22706_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram20_left.bind (run row22706Orientation.signs 32 0xa0b660b4b083a6b0b4a0b460a640b310a0b680b4b1a4b064b083b3a2a321b4a0b4603210b2a6b083a253b3a2b062a32121303210b2a6a2532153a321a64021303210a39564909540a2408430213032106052a05180514051215065405310))).map Grid.toRows)
private def box22706_5_gram21_run0 : Option (Grid 12) := box22706_5_gram21_run0Rows.map Grid.ofRows
private theorem box22706_5_gram21_run0_eq : (box22706_5_gram20_left.bind (run row22706Orientation.signs 32 0xa0b660b4b083a6b0b4a0b460a640b310a0b680b4b1a4b064b083b3a2a321b4a0b4603210b2a6b083a253b3a2b062a32121303210b2a6a2532153a321a64021303210a39564909540a2408430213032106052a05180514051215065405310)) = box22706_5_gram21_run0 := by decide +kernel

private def box22706_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram21_run0.bind (run row22706Orientation.signs 15 0xa0b660b4b083a6b0b4a0b460a640b310a0b680b4b1a4b064b083b3a2a321))).map Grid.toRows)
private def box22706_5_gram21_run32 : Option (Grid 12) := box22706_5_gram21_run32Rows.map Grid.ofRows
private theorem box22706_5_gram21_run32_eq : (box22706_5_gram21_run0.bind (run row22706Orientation.signs 15 0xa0b660b4b083a6b0b4a0b460a640b310a0b680b4b1a4b064b083b3a2a321)) = box22706_5_gram21_run32 := by decide +kernel

private theorem box22706_5_gram21_run : box22706_5_gram20_left.bind (run row22706Orientation.signs 47 0xa0b660b4b083a6b0b4a0b460a640b310a0b680b4b1a4b064b083b3a2a321b4a0b4603210b2a6b083a253b3a2b062a32121303210b2a6a2532153a321a64021303210a39564909540a2408430213032106052a05180514051215065405310) = box22706_5_gram21_run32 :=
  run_from_eq row22706Orientation.signs 32 15 0xa0b660b4b083a6b0b4a0b460a640b310a0b680b4b1a4b064b083b3a2a321b4a0b4603210b2a6b083a253b3a2b062a32121303210b2a6a2532153a321a64021303210a39564909540a2408430213032106052a05180514051215065405310 box22706_5_gram21_run0_eq (box22706_5_gram21_run32_eq)

def box22706_5_gram21 : Tree 12 := .close 47 0xa0b660b4b083a6b0b4a0b460a640b310a0b680b4b1a4b064b083b3a2a321b4a0b4603210b2a6b083a253b3a2b062a32121303210b2a6a2532153a321a64021303210a39564909540a2408430213032106052a05180514051215065405310
private theorem box22706_5_gram21_checked : box22706_5_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram21_run (by decide +kernel)

private def box22706_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram20_right.bind (run row22706Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22706_5_gram22_run0 : Option (Grid 12) := box22706_5_gram22_run0Rows.map Grid.ofRows
private theorem box22706_5_gram22_run0_eq : (box22706_5_gram20_right.bind (run row22706Orientation.signs 3 0x914343515310)) = box22706_5_gram22_run0 := by decide +kernel

private theorem box22706_5_gram22_run : box22706_5_gram20_right.bind (run row22706Orientation.signs 3 0x914343515310) = box22706_5_gram22_run0 :=
  box22706_5_gram22_run0_eq

private def box22706_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram22_run0 0 0 4 5 (126162315185888) false).map Grid.toRows)
private def box22706_5_gram22_left : Option (Grid 12) := box22706_5_gram22_leftRows.map Grid.ofRows
private theorem box22706_5_gram22_left_eq : splitChild? row22706Orientation.signs box22706_5_gram22_run0 0 0 4 5 (126162315185888) false = box22706_5_gram22_left := by decide +kernel

private def box22706_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram22_run0 0 0 4 5 (126162315185888) true).map Grid.toRows)
private def box22706_5_gram22_right : Option (Grid 12) := box22706_5_gram22_rightRows.map Grid.ofRows
private theorem box22706_5_gram22_right_eq : splitChild? row22706Orientation.signs box22706_5_gram22_run0 0 0 4 5 (126162315185888) true = box22706_5_gram22_right := by decide +kernel

private def box22706_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram22_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051))).map Grid.toRows)
private def box22706_5_gram23_run0 : Option (Grid 12) := box22706_5_gram23_run0Rows.map Grid.ofRows
private theorem box22706_5_gram23_run0_eq : (box22706_5_gram22_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051)) = box22706_5_gram23_run0 := by decide +kernel

private theorem box22706_5_gram23_run : box22706_5_gram22_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051) = box22706_5_gram23_run0 :=
  box22706_5_gram23_run0_eq

private def box22706_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram23_run0 0 0 0 5 (195254190319490) false).map Grid.toRows)
private def box22706_5_gram23_left : Option (Grid 12) := box22706_5_gram23_leftRows.map Grid.ofRows
private theorem box22706_5_gram23_left_eq : splitChild? row22706Orientation.signs box22706_5_gram23_run0 0 0 0 5 (195254190319490) false = box22706_5_gram23_left := by decide +kernel

private def box22706_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram23_run0 0 0 0 5 (195254190319490) true).map Grid.toRows)
private def box22706_5_gram23_right : Option (Grid 12) := box22706_5_gram23_rightRows.map Grid.ofRows
private theorem box22706_5_gram23_right_eq : splitChild? row22706Orientation.signs box22706_5_gram23_run0 0 0 0 5 (195254190319490) true = box22706_5_gram23_right := by decide +kernel

private def box22706_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram23_left.bind (run row22706Orientation.signs 32 0x312032b8b375b5a4b2644253b78182717321b4a06490b460b1a571a4a754b583b083a743b043b3a260527532a35173514351a251a0518051405185313250215065405310))).map Grid.toRows)
private def box22706_5_gram24_run0 : Option (Grid 12) := box22706_5_gram24_run0Rows.map Grid.ofRows
private theorem box22706_5_gram24_run0_eq : (box22706_5_gram23_left.bind (run row22706Orientation.signs 32 0x312032b8b375b5a4b2644253b78182717321b4a06490b460b1a571a4a754b583b083a743b043b3a260527532a35173514351a251a0518051405185313250215065405310)) = box22706_5_gram24_run0 := by decide +kernel

private def box22706_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram24_run0.bind (run row22706Orientation.signs 2 0x312032b8))).map Grid.toRows)
private def box22706_5_gram24_run32 : Option (Grid 12) := box22706_5_gram24_run32Rows.map Grid.ofRows
private theorem box22706_5_gram24_run32_eq : (box22706_5_gram24_run0.bind (run row22706Orientation.signs 2 0x312032b8)) = box22706_5_gram24_run32 := by decide +kernel

private theorem box22706_5_gram24_run : box22706_5_gram23_left.bind (run row22706Orientation.signs 34 0x312032b8b375b5a4b2644253b78182717321b4a06490b460b1a571a4a754b583b083a743b043b3a260527532a35173514351a251a0518051405185313250215065405310) = box22706_5_gram24_run32 :=
  run_from_eq row22706Orientation.signs 32 2 0x312032b8b375b5a4b2644253b78182717321b4a06490b460b1a571a4a754b583b083a743b043b3a260527532a35173514351a251a0518051405185313250215065405310 box22706_5_gram24_run0_eq (box22706_5_gram24_run32_eq)

def box22706_5_gram24 : Tree 12 := .close 34 0x312032b8b375b5a4b2644253b78182717321b4a06490b460b1a571a4a754b583b083a743b043b3a260527532a35173514351a251a0518051405185313250215065405310
private theorem box22706_5_gram24_checked : box22706_5_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram24_run (by decide +kernel)

private def box22706_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram23_right.bind (run row22706Orientation.signs 32 0x21b8b296b1a4b193b3a28271b9a0b4a092a0b960b460a94071a4b264b064a754b0834253b3a2a732753280328271b4a03210b2a6b4a5b583b083a2532153b3a280328271a351a051325021505310))).map Grid.toRows)
private def box22706_5_gram25_run0 : Option (Grid 12) := box22706_5_gram25_run0Rows.map Grid.ofRows
private theorem box22706_5_gram25_run0_eq : (box22706_5_gram23_right.bind (run row22706Orientation.signs 32 0x21b8b296b1a4b193b3a28271b9a0b4a092a0b960b460a94071a4b264b064a754b0834253b3a2a732753280328271b4a03210b2a6b4a5b583b083a2532153b3a280328271a351a051325021505310)) = box22706_5_gram25_run0 := by decide +kernel

private def box22706_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram25_run0.bind (run row22706Orientation.signs 7 0x21b8b296b1a4b193b3a28271b9a0))).map Grid.toRows)
private def box22706_5_gram25_run32 : Option (Grid 12) := box22706_5_gram25_run32Rows.map Grid.ofRows
private theorem box22706_5_gram25_run32_eq : (box22706_5_gram25_run0.bind (run row22706Orientation.signs 7 0x21b8b296b1a4b193b3a28271b9a0)) = box22706_5_gram25_run32 := by decide +kernel

private theorem box22706_5_gram25_run : box22706_5_gram23_right.bind (run row22706Orientation.signs 39 0x21b8b296b1a4b193b3a28271b9a0b4a092a0b960b460a94071a4b264b064a754b0834253b3a2a732753280328271b4a03210b2a6b4a5b583b083a2532153b3a280328271a351a051325021505310) = box22706_5_gram25_run32 :=
  run_from_eq row22706Orientation.signs 32 7 0x21b8b296b1a4b193b3a28271b9a0b4a092a0b960b460a94071a4b264b064a754b0834253b3a2a732753280328271b4a03210b2a6b4a5b583b083a2532153b3a280328271a351a051325021505310 box22706_5_gram25_run0_eq (box22706_5_gram25_run32_eq)

def box22706_5_gram25 : Tree 12 := .close 39 0x21b8b296b1a4b193b3a28271b9a0b4a092a0b960b460a94071a4b264b064a754b0834253b3a2a732753280328271b4a03210b2a6b4a5b583b083a2532153b3a280328271a351a051325021505310
private theorem box22706_5_gram25_checked : box22706_5_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box22706_5_gram25_run (by decide +kernel)

def box22706_5_gram23 : Tree 12 := .split 8 0xb2a6a640a253a351a051a354a1544051 0 5 (195254190319490) box22706_5_gram24 box22706_5_gram25
private theorem box22706_5_gram23_checked : box22706_5_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box22706_5_gram23_run box22706_5_gram23_left_eq box22706_5_gram23_right_eq box22706_5_gram24_checked box22706_5_gram25_checked

private def box22706_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram22_right.bind (run row22706Orientation.signs 32 0x642042b760b4b264b083b78164b0b4a0b1a0b460b340b064b193b083b9a0b4a0b960b34080bab064b083b3a2b1a2b2644253b4a0b4a9b1a4b083b043b3a2b9a080a9b2a6a895b083a253b043b3a2a940a6403240b2a6a395a09580939853a2534253a351a0519541a640a395a354a154a0549143435140519541))).map Grid.toRows)
private def box22706_5_gram26_run0 : Option (Grid 12) := box22706_5_gram26_run0Rows.map Grid.ofRows
private theorem box22706_5_gram26_run0_eq : (box22706_5_gram22_right.bind (run row22706Orientation.signs 32 0x642042b760b4b264b083b78164b0b4a0b1a0b460b340b064b193b083b9a0b4a0b960b34080bab064b083b3a2b1a2b2644253b4a0b4a9b1a4b083b043b3a2b9a080a9b2a6a895b083a253b043b3a2a940a6403240b2a6a395a09580939853a2534253a351a0519541a640a395a354a154a0549143435140519541)) = box22706_5_gram26_run0 := by decide +kernel

private def box22706_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram26_run0.bind (run row22706Orientation.signs 29 0x642042b760b4b264b083b78164b0b4a0b1a0b460b340b064b193b083b9a0b4a0b960b34080bab064b083b3a2b1a2b2644253b4a0b4a9b1a4b083))).map Grid.toRows)
private def box22706_5_gram26_run32 : Option (Grid 12) := box22706_5_gram26_run32Rows.map Grid.ofRows
private theorem box22706_5_gram26_run32_eq : (box22706_5_gram26_run0.bind (run row22706Orientation.signs 29 0x642042b760b4b264b083b78164b0b4a0b1a0b460b340b064b193b083b9a0b4a0b960b34080bab064b083b3a2b1a2b2644253b4a0b4a9b1a4b083)) = box22706_5_gram26_run32 := by decide +kernel

private theorem box22706_5_gram26_run : box22706_5_gram22_right.bind (run row22706Orientation.signs 61 0x642042b760b4b264b083b78164b0b4a0b1a0b460b340b064b193b083b9a0b4a0b960b34080bab064b083b3a2b1a2b2644253b4a0b4a9b1a4b083b043b3a2b9a080a9b2a6a895b083a253b043b3a2a940a6403240b2a6a395a09580939853a2534253a351a0519541a640a395a354a154a0549143435140519541) = box22706_5_gram26_run32 :=
  run_from_eq row22706Orientation.signs 32 29 0x642042b760b4b264b083b78164b0b4a0b1a0b460b340b064b193b083b9a0b4a0b960b34080bab064b083b3a2b1a2b2644253b4a0b4a9b1a4b083b043b3a2b9a080a9b2a6a895b083a253b043b3a2a940a6403240b2a6a395a09580939853a2534253a351a0519541a640a395a354a154a0549143435140519541 box22706_5_gram26_run0_eq (box22706_5_gram26_run32_eq)

def box22706_5_gram26 : Tree 12 := .close 61 0x642042b760b4b264b083b78164b0b4a0b1a0b460b340b064b193b083b9a0b4a0b960b34080bab064b083b3a2b1a2b2644253b4a0b4a9b1a4b083b043b3a2b9a080a9b2a6a895b083a253b043b3a2a940a6403240b2a6a395a09580939853a2534253a351a0519541a640a395a354a154a0549143435140519541
private theorem box22706_5_gram26_checked : box22706_5_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box22706_5_gram26_run (by decide +kernel)

def box22706_5_gram22 : Tree 12 := .split 3 0x914343515310 4 5 (126162315185888) box22706_5_gram23 box22706_5_gram26
private theorem box22706_5_gram22_checked : box22706_5_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram22_run box22706_5_gram22_left_eq box22706_5_gram22_right_eq box22706_5_gram23_checked box22706_5_gram26_checked

def box22706_5_gram20 : Tree 12 := .split 3 0xa240a1549541 0 5 (184503882058870) box22706_5_gram21 box22706_5_gram22
private theorem box22706_5_gram20_checked : box22706_5_gram20.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box22706_5_gram20_run box22706_5_gram20_left_eq box22706_5_gram20_right_eq box22706_5_gram21_checked box22706_5_gram22_checked

private def box22706_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram19_right.bind (run row22706Orientation.signs 4 0xa2404375a1544051))).map Grid.toRows)
private def box22706_5_gram27_run0 : Option (Grid 12) := box22706_5_gram27_run0Rows.map Grid.ofRows
private theorem box22706_5_gram27_run0_eq : (box22706_5_gram19_right.bind (run row22706Orientation.signs 4 0xa2404375a1544051)) = box22706_5_gram27_run0 := by decide +kernel

private theorem box22706_5_gram27_run : box22706_5_gram19_right.bind (run row22706Orientation.signs 4 0xa2404375a1544051) = box22706_5_gram27_run0 :=
  box22706_5_gram27_run0_eq

private def box22706_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram27_run0 0 0 0 5 (184503882058870) false).map Grid.toRows)
private def box22706_5_gram27_left : Option (Grid 12) := box22706_5_gram27_leftRows.map Grid.ofRows
private theorem box22706_5_gram27_left_eq : splitChild? row22706Orientation.signs box22706_5_gram27_run0 0 0 0 5 (184503882058870) false = box22706_5_gram27_left := by decide +kernel

private def box22706_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram27_run0 0 0 0 5 (184503882058870) true).map Grid.toRows)
private def box22706_5_gram27_right : Option (Grid 12) := box22706_5_gram27_rightRows.map Grid.ofRows
private theorem box22706_5_gram27_right_eq : splitChild? row22706Orientation.signs box22706_5_gram27_run0 0 0 0 5 (184503882058870) true = box22706_5_gram27_right := by decide +kernel

private def box22706_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram27_left.bind (run row22706Orientation.signs 32 0xb541b4a0b130b5a4b0a4b064b083b3a2b4a0b460b140a3b8b083b3a2b062a321a8902130321080a9b2a6a253a940a64021303210a395a09598539541a32164909540a240a0549143605243514051215065405310))).map Grid.toRows)
private def box22706_5_gram28_run0 : Option (Grid 12) := box22706_5_gram28_run0Rows.map Grid.ofRows
private theorem box22706_5_gram28_run0_eq : (box22706_5_gram27_left.bind (run row22706Orientation.signs 32 0xb541b4a0b130b5a4b0a4b064b083b3a2b4a0b460b140a3b8b083b3a2b062a321a8902130321080a9b2a6a253a940a64021303210a395a09598539541a32164909540a240a0549143605243514051215065405310)) = box22706_5_gram28_run0 := by decide +kernel

private def box22706_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram28_run0.bind (run row22706Orientation.signs 10 0xb541b4a0b130b5a4b0a4b064b083b3a2b4a0b460))).map Grid.toRows)
private def box22706_5_gram28_run32 : Option (Grid 12) := box22706_5_gram28_run32Rows.map Grid.ofRows
private theorem box22706_5_gram28_run32_eq : (box22706_5_gram28_run0.bind (run row22706Orientation.signs 10 0xb541b4a0b130b5a4b0a4b064b083b3a2b4a0b460)) = box22706_5_gram28_run32 := by decide +kernel

private theorem box22706_5_gram28_run : box22706_5_gram27_left.bind (run row22706Orientation.signs 42 0xb541b4a0b130b5a4b0a4b064b083b3a2b4a0b460b140a3b8b083b3a2b062a321a8902130321080a9b2a6a253a940a64021303210a395a09598539541a32164909540a240a0549143605243514051215065405310) = box22706_5_gram28_run32 :=
  run_from_eq row22706Orientation.signs 32 10 0xb541b4a0b130b5a4b0a4b064b083b3a2b4a0b460b140a3b8b083b3a2b062a321a8902130321080a9b2a6a253a940a64021303210a395a09598539541a32164909540a240a0549143605243514051215065405310 box22706_5_gram28_run0_eq (box22706_5_gram28_run32_eq)

def box22706_5_gram28 : Tree 12 := .close 42 0xb541b4a0b130b5a4b0a4b064b083b3a2b4a0b460b140a3b8b083b3a2b062a321a8902130321080a9b2a6a253a940a64021303210a395a09598539541a32164909540a240a0549143605243514051215065405310
private theorem box22706_5_gram28_checked : box22706_5_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram28_run (by decide +kernel)

private def box22706_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram27_right.bind (run row22706Orientation.signs 30 0xb2a6b083b3a27532a940a6403240b2a6a095a25342539143a940a6403240a395a095a3548093985342539043954164904390914390434351a0515310))).map Grid.toRows)
private def box22706_5_gram29_run0 : Option (Grid 12) := box22706_5_gram29_run0Rows.map Grid.ofRows
private theorem box22706_5_gram29_run0_eq : (box22706_5_gram27_right.bind (run row22706Orientation.signs 30 0xb2a6b083b3a27532a940a6403240b2a6a095a25342539143a940a6403240a395a095a3548093985342539043954164904390914390434351a0515310)) = box22706_5_gram29_run0 := by decide +kernel

private theorem box22706_5_gram29_run : box22706_5_gram27_right.bind (run row22706Orientation.signs 30 0xb2a6b083b3a27532a940a6403240b2a6a095a25342539143a940a6403240a395a095a3548093985342539043954164904390914390434351a0515310) = box22706_5_gram29_run0 :=
  box22706_5_gram29_run0_eq

private def box22706_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram29_run0 0 0 4 5 (148974367584237) false).map Grid.toRows)
private def box22706_5_gram29_left : Option (Grid 12) := box22706_5_gram29_leftRows.map Grid.ofRows
private theorem box22706_5_gram29_left_eq : splitChild? row22706Orientation.signs box22706_5_gram29_run0 0 0 4 5 (148974367584237) false = box22706_5_gram29_left := by decide +kernel

private def box22706_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram29_run0 0 0 4 5 (148974367584237) true).map Grid.toRows)
private def box22706_5_gram29_right : Option (Grid 12) := box22706_5_gram29_rightRows.map Grid.ofRows
private theorem box22706_5_gram29_right_eq : splitChild? row22706Orientation.signs box22706_5_gram29_run0 0 0 4 5 (148974367584237) true = box22706_5_gram29_right := by decide +kernel

private def box22706_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram29_left.bind (run row22706Orientation.signs 32 0xa6b1b1a061a0a640b1306420a0b660b4b0646193b083b1a26352b342a6b064b0b4a0b4603240b14080bab264b0646593b0834253b043b3a26352b4a03240b4a980a9a3b8b2a6a895a3546593b0839853a2534253b0439043b3a28571a0519541b9a064904390a940a6406340324080a9a395a09571949754a354a154a0549853975342539143b0439043435140519541))).map Grid.toRows)
private def box22706_5_gram30_run0 : Option (Grid 12) := box22706_5_gram30_run0Rows.map Grid.ofRows
private theorem box22706_5_gram30_run0_eq : (box22706_5_gram29_left.bind (run row22706Orientation.signs 32 0xa6b1b1a061a0a640b1306420a0b660b4b0646193b083b1a26352b342a6b064b0b4a0b4603240b14080bab264b0646593b0834253b043b3a26352b4a03240b4a980a9a3b8b2a6a895a3546593b0839853a2534253b0439043b3a28571a0519541b9a064904390a940a6406340324080a9a395a09571949754a354a154a0549853975342539143b0439043435140519541)) = box22706_5_gram30_run0 := by decide +kernel

private def box22706_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram30_run0.bind (run row22706Orientation.signs 32 0xa6b1b1a061a0a640b1306420a0b660b4b0646193b083b1a26352b342a6b064b0b4a0b4603240b14080bab264b0646593b0834253b043b3a26352b4a03240b4a980a9a3b8b2a6a895a3546593b0839853))).map Grid.toRows)
private def box22706_5_gram30_run32 : Option (Grid 12) := box22706_5_gram30_run32Rows.map Grid.ofRows
private theorem box22706_5_gram30_run32_eq : (box22706_5_gram30_run0.bind (run row22706Orientation.signs 32 0xa6b1b1a061a0a640b1306420a0b660b4b0646193b083b1a26352b342a6b064b0b4a0b4603240b14080bab264b0646593b0834253b043b3a26352b4a03240b4a980a9a3b8b2a6a895a3546593b0839853)) = box22706_5_gram30_run32 := by decide +kernel

private def box22706_5_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram30_run32.bind (run row22706Orientation.signs 8 0xa6b1b1a061a0a640b1306420a0b660b4))).map Grid.toRows)
private def box22706_5_gram30_run64 : Option (Grid 12) := box22706_5_gram30_run64Rows.map Grid.ofRows
private theorem box22706_5_gram30_run64_eq : (box22706_5_gram30_run32.bind (run row22706Orientation.signs 8 0xa6b1b1a061a0a640b1306420a0b660b4)) = box22706_5_gram30_run64 := by decide +kernel

private theorem box22706_5_gram30_run : box22706_5_gram29_left.bind (run row22706Orientation.signs 72 0xa6b1b1a061a0a640b1306420a0b660b4b0646193b083b1a26352b342a6b064b0b4a0b4603240b14080bab264b0646593b0834253b043b3a26352b4a03240b4a980a9a3b8b2a6a895a3546593b0839853a2534253b0439043b3a28571a0519541b9a064904390a940a6406340324080a9a395a09571949754a354a154a0549853975342539143b0439043435140519541) = box22706_5_gram30_run64 :=
  run_from_eq row22706Orientation.signs 32 40 0xa6b1b1a061a0a640b1306420a0b660b4b0646193b083b1a26352b342a6b064b0b4a0b4603240b14080bab264b0646593b0834253b043b3a26352b4a03240b4a980a9a3b8b2a6a895a3546593b0839853a2534253b0439043b3a28571a0519541b9a064904390a940a6406340324080a9a395a09571949754a354a154a0549853975342539143b0439043435140519541 box22706_5_gram30_run0_eq (run_from_eq row22706Orientation.signs 32 8 0xa6b1b1a061a0a640b1306420a0b660b4b0646193b083b1a26352b342a6b064b0b4a0b4603240b14080bab264b0646593b0834253b043b3a26352b4a03240b4a980a9a3b8b2a6a895a3546593b0839853 box22706_5_gram30_run32_eq (box22706_5_gram30_run64_eq))

def box22706_5_gram30 : Tree 12 := .close 72 0xa6b1b1a061a0a640b1306420a0b660b4b0646193b083b1a26352b342a6b064b0b4a0b4603240b14080bab264b0646593b0834253b043b3a26352b4a03240b4a980a9a3b8b2a6a895a3546593b0839853a2534253b0439043b3a28571a0519541b9a064904390a940a6406340324080a9a395a09571949754a354a154a0549853975342539143b0439043435140519541
private theorem box22706_5_gram30_checked : box22706_5_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram30_run (by decide +kernel)

private def box22706_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram29_right.bind (run row22706Orientation.signs 32 0x32b5b5a4b264b2a3b583a2535341b4a04390b460a240324085a9a3b8a895a095a354b083985342539043b3a26042a0519541534164904390a940a240324085a980a9a3b8a895a354a154a0549853425395439143904343514051))).map Grid.toRows)
private def box22706_5_gram31_run0 : Option (Grid 12) := box22706_5_gram31_run0Rows.map Grid.ofRows
private theorem box22706_5_gram31_run0_eq : (box22706_5_gram29_right.bind (run row22706Orientation.signs 32 0x32b5b5a4b264b2a3b583a2535341b4a04390b460a240324085a9a3b8a895a095a354b083985342539043b3a26042a0519541534164904390a940a240324085a980a9a3b8a895a354a154a0549853425395439143904343514051)) = box22706_5_gram31_run0 := by decide +kernel

private def box22706_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram31_run0.bind (run row22706Orientation.signs 13 0x32b5b5a4b264b2a3b583a2535341b4a04390b460a240324085a9))).map Grid.toRows)
private def box22706_5_gram31_run32 : Option (Grid 12) := box22706_5_gram31_run32Rows.map Grid.ofRows
private theorem box22706_5_gram31_run32_eq : (box22706_5_gram31_run0.bind (run row22706Orientation.signs 13 0x32b5b5a4b264b2a3b583a2535341b4a04390b460a240324085a9)) = box22706_5_gram31_run32 := by decide +kernel

private theorem box22706_5_gram31_run : box22706_5_gram29_right.bind (run row22706Orientation.signs 45 0x32b5b5a4b264b2a3b583a2535341b4a04390b460a240324085a9a3b8a895a095a354b083985342539043b3a26042a0519541534164904390a940a240324085a980a9a3b8a895a354a154a0549853425395439143904343514051) = box22706_5_gram31_run32 :=
  run_from_eq row22706Orientation.signs 32 13 0x32b5b5a4b264b2a3b583a2535341b4a04390b460a240324085a9a3b8a895a095a354b083985342539043b3a26042a0519541534164904390a940a240324085a980a9a3b8a895a354a154a0549853425395439143904343514051 box22706_5_gram31_run0_eq (box22706_5_gram31_run32_eq)

def box22706_5_gram31 : Tree 12 := .close 45 0x32b5b5a4b264b2a3b583a2535341b4a04390b460a240324085a9a3b8a895a095a354b083985342539043b3a26042a0519541534164904390a940a240324085a980a9a3b8a895a354a154a0549853425395439143904343514051
private theorem box22706_5_gram31_checked : box22706_5_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box22706_5_gram31_run (by decide +kernel)

def box22706_5_gram29 : Tree 12 := .split 30 0xb2a6b083b3a27532a940a6403240b2a6a095a25342539143a940a6403240a395a095a3548093985342539043954164904390914390434351a0515310 4 5 (148974367584237) box22706_5_gram30 box22706_5_gram31
private theorem box22706_5_gram29_checked : box22706_5_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram29_run box22706_5_gram29_left_eq box22706_5_gram29_right_eq box22706_5_gram30_checked box22706_5_gram31_checked

def box22706_5_gram27 : Tree 12 := .split 4 0xa2404375a1544051 0 5 (184503882058870) box22706_5_gram28 box22706_5_gram29
private theorem box22706_5_gram27_checked : box22706_5_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram27_run box22706_5_gram27_left_eq box22706_5_gram27_right_eq box22706_5_gram28_checked box22706_5_gram29_checked

def box22706_5_gram19 : Tree 12 := .split 3 0x6490a0514051 4 5 (137568341385063) box22706_5_gram20 box22706_5_gram27
private theorem box22706_5_gram19_checked : box22706_5_gram19.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram19_run box22706_5_gram19_left_eq box22706_5_gram19_right_eq box22706_5_gram20_checked box22706_5_gram27_checked

def box22706_5_gram17 : Tree 12 := .split 2 0xa341a154 0 5 (163003265537630) box22706_5_gram18 box22706_5_gram19
private theorem box22706_5_gram17_checked : box22706_5_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box22706_5_gram17_run box22706_5_gram17_left_eq box22706_5_gram17_right_eq box22706_5_gram18_checked box22706_5_gram19_checked

private def box22706_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram16_right.bind (run row22706Orientation.signs 3 0x9143a3414375))).map Grid.toRows)
private def box22706_5_gram32_run0 : Option (Grid 12) := box22706_5_gram32_run0Rows.map Grid.ofRows
private theorem box22706_5_gram32_run0_eq : (box22706_5_gram16_right.bind (run row22706Orientation.signs 3 0x9143a3414375)) = box22706_5_gram32_run0 := by decide +kernel

private theorem box22706_5_gram32_run : box22706_5_gram16_right.bind (run row22706Orientation.signs 3 0x9143a3414375) = box22706_5_gram32_run0 :=
  box22706_5_gram32_run0_eq

private def box22706_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram32_run0 0 0 0 5 (163003265537630) false).map Grid.toRows)
private def box22706_5_gram32_left : Option (Grid 12) := box22706_5_gram32_leftRows.map Grid.ofRows
private theorem box22706_5_gram32_left_eq : splitChild? row22706Orientation.signs box22706_5_gram32_run0 0 0 0 5 (163003265537630) false = box22706_5_gram32_left := by decide +kernel

private def box22706_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram32_run0 0 0 0 5 (163003265537630) true).map Grid.toRows)
private def box22706_5_gram32_right : Option (Grid 12) := box22706_5_gram32_rightRows.map Grid.ofRows
private theorem box22706_5_gram32_right_eq : splitChild? row22706Orientation.signs box22706_5_gram32_run0 0 0 0 5 (163003265537630) true = box22706_5_gram32_right := by decide +kernel

private def box22706_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram32_left.bind (run row22706Orientation.signs 32 0x85a995a8a8b6a89598749574975386429532753282717351425185319231532186902150a940a640924084302130542053203210a095738584759574a054985397538053605275328571537173514251405195418531502164904390215065402130542053103210a095738571949574975497539143605275327351405195415021439021509540654085302130542053203210738543756042753273514251805140518531502121505310))).map Grid.toRows)
private def box22706_5_gram33_run0 : Option (Grid 12) := box22706_5_gram33_run0Rows.map Grid.ofRows
private theorem box22706_5_gram33_run0_eq : (box22706_5_gram32_left.bind (run row22706Orientation.signs 32 0x85a995a8a8b6a89598749574975386429532753282717351425185319231532186902150a940a640924084302130542053203210a095738584759574a054985397538053605275328571537173514251405195418531502164904390215065402130542053103210a095738571949574975497539143605275327351405195415021439021509540654085302130542053203210738543756042753273514251805140518531502121505310)) = box22706_5_gram33_run0 := by decide +kernel

private def box22706_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram33_run0.bind (run row22706Orientation.signs 32 0x85a995a8a8b6a89598749574975386429532753282717351425185319231532186902150a940a640924084302130542053203210a095738584759574a054985397538053605275328571537173514251405195418531502164904390215065402130542053103210a0957385))).map Grid.toRows)
private def box22706_5_gram33_run32 : Option (Grid 12) := box22706_5_gram33_run32Rows.map Grid.ofRows
private theorem box22706_5_gram33_run32_eq : (box22706_5_gram33_run0.bind (run row22706Orientation.signs 32 0x85a995a8a8b6a89598749574975386429532753282717351425185319231532186902150a940a640924084302130542053203210a095738584759574a054985397538053605275328571537173514251405195418531502164904390215065402130542053103210a0957385)) = box22706_5_gram33_run32 := by decide +kernel

private def box22706_5_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram33_run32.bind (run row22706Orientation.signs 22 0x85a995a8a8b6a89598749574975386429532753282717351425185319231532186902150a940a64092408430))).map Grid.toRows)
private def box22706_5_gram33_run64 : Option (Grid 12) := box22706_5_gram33_run64Rows.map Grid.ofRows
private theorem box22706_5_gram33_run64_eq : (box22706_5_gram33_run32.bind (run row22706Orientation.signs 22 0x85a995a8a8b6a89598749574975386429532753282717351425185319231532186902150a940a64092408430)) = box22706_5_gram33_run64 := by decide +kernel

private theorem box22706_5_gram33_run : box22706_5_gram32_left.bind (run row22706Orientation.signs 86 0x85a995a8a8b6a89598749574975386429532753282717351425185319231532186902150a940a640924084302130542053203210a095738584759574a054985397538053605275328571537173514251405195418531502164904390215065402130542053103210a095738571949574975497539143605275327351405195415021439021509540654085302130542053203210738543756042753273514251805140518531502121505310) = box22706_5_gram33_run64 :=
  run_from_eq row22706Orientation.signs 32 54 0x85a995a8a8b6a89598749574975386429532753282717351425185319231532186902150a940a640924084302130542053203210a095738584759574a054985397538053605275328571537173514251405195418531502164904390215065402130542053103210a095738571949574975497539143605275327351405195415021439021509540654085302130542053203210738543756042753273514251805140518531502121505310 box22706_5_gram33_run0_eq (run_from_eq row22706Orientation.signs 32 22 0x85a995a8a8b6a89598749574975386429532753282717351425185319231532186902150a940a640924084302130542053203210a095738584759574a054985397538053605275328571537173514251405195418531502164904390215065402130542053103210a0957385 box22706_5_gram33_run32_eq (box22706_5_gram33_run64_eq))

def box22706_5_gram33 : Tree 12 := .close 86 0x85a995a8a8b6a89598749574975386429532753282717351425185319231532186902150a940a640924084302130542053203210a095738584759574a054985397538053605275328571537173514251405195418531502164904390215065402130542053103210a095738571949574975497539143605275327351405195415021439021509540654085302130542053203210738543756042753273514251805140518531502121505310
private theorem box22706_5_gram33_checked : box22706_5_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram33_run (by decide +kernel)

private def box22706_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram32_right.bind (run row22706Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22706_5_gram34_run0 : Option (Grid 12) := box22706_5_gram34_run0Rows.map Grid.ofRows
private theorem box22706_5_gram34_run0_eq : (box22706_5_gram32_right.bind (run row22706Orientation.signs 1 0x5310)) = box22706_5_gram34_run0 := by decide +kernel

private theorem box22706_5_gram34_run : box22706_5_gram32_right.bind (run row22706Orientation.signs 1 0x5310) = box22706_5_gram34_run0 :=
  box22706_5_gram34_run0_eq

private def box22706_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram34_run0 0 0 4 5 (183192446181761) false).map Grid.toRows)
private def box22706_5_gram34_left : Option (Grid 12) := box22706_5_gram34_leftRows.map Grid.ofRows
private theorem box22706_5_gram34_left_eq : splitChild? row22706Orientation.signs box22706_5_gram34_run0 0 0 4 5 (183192446181761) false = box22706_5_gram34_left := by decide +kernel

private def box22706_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram34_run0 0 0 4 5 (183192446181761) true).map Grid.toRows)
private def box22706_5_gram34_right : Option (Grid 12) := box22706_5_gram34_rightRows.map Grid.ofRows
private theorem box22706_5_gram34_right_eq : splitChild? row22706Orientation.signs box22706_5_gram34_run0 0 0 4 5 (183192446181761) true = box22706_5_gram34_right := by decide +kernel

private def box22706_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram34_left.bind (run row22706Orientation.signs 10 0x42536042649043903240a1544253435140519541))).map Grid.toRows)
private def box22706_5_gram35_run0 : Option (Grid 12) := box22706_5_gram35_run0Rows.map Grid.ofRows
private theorem box22706_5_gram35_run0_eq : (box22706_5_gram34_left.bind (run row22706Orientation.signs 10 0x42536042649043903240a1544253435140519541)) = box22706_5_gram35_run0 := by decide +kernel

private theorem box22706_5_gram35_run : box22706_5_gram34_left.bind (run row22706Orientation.signs 10 0x42536042649043903240a1544253435140519541) = box22706_5_gram35_run0 :=
  box22706_5_gram35_run0_eq

private def box22706_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram35_run0 0 0 0 5 (184503882058870) false).map Grid.toRows)
private def box22706_5_gram35_left : Option (Grid 12) := box22706_5_gram35_leftRows.map Grid.ofRows
private theorem box22706_5_gram35_left_eq : splitChild? row22706Orientation.signs box22706_5_gram35_run0 0 0 0 5 (184503882058870) false = box22706_5_gram35_left := by decide +kernel

private def box22706_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram35_run0 0 0 0 5 (184503882058870) true).map Grid.toRows)
private def box22706_5_gram35_right : Option (Grid 12) := box22706_5_gram35_rightRows.map Grid.ofRows
private theorem box22706_5_gram35_right_eq : splitChild? row22706Orientation.signs box22706_5_gram35_run0 0 0 0 5 (184503882058870) true = box22706_5_gram35_right := by decide +kernel

private def box22706_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram35_left.bind (run row22706Orientation.signs 32 0x98b6b9a6b9a5b583b3a298a1a981958186909860a64086ba85a981a980a9a6b8a3b8b398a198a098a8b6b2a6a89598538053604286906490a940a640a24086ba85a9a8b6a895a09598538053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a640324085a980a9a09584759874975442539143604275329541a89064904390a9403240a09598758475a354a0549753425395439143604273514351a051405185315310))).map Grid.toRows)
private def box22706_5_gram36_run0 : Option (Grid 12) := box22706_5_gram36_run0Rows.map Grid.ofRows
private theorem box22706_5_gram36_run0_eq : (box22706_5_gram35_left.bind (run row22706Orientation.signs 32 0x98b6b9a6b9a5b583b3a298a1a981958186909860a64086ba85a981a980a9a6b8a3b8b398a198a098a8b6b2a6a89598538053604286906490a940a640a24086ba85a9a8b6a895a09598538053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a640324085a980a9a09584759874975442539143604275329541a89064904390a9403240a09598758475a354a0549753425395439143604273514351a051405185315310)) = box22706_5_gram36_run0 := by decide +kernel

private def box22706_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram36_run0.bind (run row22706Orientation.signs 32 0x98b6b9a6b9a5b583b3a298a1a981958186909860a64086ba85a981a980a9a6b8a3b8b398a198a098a8b6b2a6a89598538053604286906490a940a640a24086ba85a9a8b6a895a09598538053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a6403240))).map Grid.toRows)
private def box22706_5_gram36_run32 : Option (Grid 12) := box22706_5_gram36_run32Rows.map Grid.ofRows
private theorem box22706_5_gram36_run32_eq : (box22706_5_gram36_run0.bind (run row22706Orientation.signs 32 0x98b6b9a6b9a5b583b3a298a1a981958186909860a64086ba85a981a980a9a6b8a3b8b398a198a098a8b6b2a6a89598538053604286906490a940a640a24086ba85a9a8b6a895a09598538053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a6403240)) = box22706_5_gram36_run32 := by decide +kernel

private def box22706_5_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram36_run32.bind (run row22706Orientation.signs 25 0x98b6b9a6b9a5b583b3a298a1a981958186909860a64086ba85a981a980a9a6b8a3b8b398a198a098a8b6b2a6a89598538053))).map Grid.toRows)
private def box22706_5_gram36_run64 : Option (Grid 12) := box22706_5_gram36_run64Rows.map Grid.ofRows
private theorem box22706_5_gram36_run64_eq : (box22706_5_gram36_run32.bind (run row22706Orientation.signs 25 0x98b6b9a6b9a5b583b3a298a1a981958186909860a64086ba85a981a980a9a6b8a3b8b398a198a098a8b6b2a6a89598538053)) = box22706_5_gram36_run64 := by decide +kernel

private theorem box22706_5_gram36_run : box22706_5_gram35_left.bind (run row22706Orientation.signs 89 0x98b6b9a6b9a5b583b3a298a1a981958186909860a64086ba85a981a980a9a6b8a3b8b398a198a098a8b6b2a6a89598538053604286906490a940a640a24086ba85a9a8b6a895a09598538053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a640324085a980a9a09584759874975442539143604275329541a89064904390a9403240a09598758475a354a0549753425395439143604273514351a051405185315310) = box22706_5_gram36_run64 :=
  run_from_eq row22706Orientation.signs 32 57 0x98b6b9a6b9a5b583b3a298a1a981958186909860a64086ba85a981a980a9a6b8a3b8b398a198a098a8b6b2a6a89598538053604286906490a940a640a24086ba85a9a8b6a895a09598538053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a640324085a980a9a09584759874975442539143604275329541a89064904390a9403240a09598758475a354a0549753425395439143604273514351a051405185315310 box22706_5_gram36_run0_eq (run_from_eq row22706Orientation.signs 32 25 0x98b6b9a6b9a5b583b3a298a1a981958186909860a64086ba85a981a980a9a6b8a3b8b398a198a098a8b6b2a6a89598538053604286906490a940a640a24086ba85a9a8b6a895a09598538053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a6403240 box22706_5_gram36_run32_eq (box22706_5_gram36_run64_eq))

def box22706_5_gram36 : Tree 12 := .close 89 0x98b6b9a6b9a5b583b3a298a1a981958186909860a64086ba85a981a980a9a6b8a3b8b398a198a098a8b6b2a6a89598538053604286906490a940a640a24086ba85a9a8b6a895a09598538053604286906490a940a64086ba85a9a895a0959874975442538053604295416490a940a640324085a980a9a09584759874975442539143604275329541a89064904390a9403240a09598758475a354a0549753425395439143604273514351a051405185315310
private theorem box22706_5_gram36_checked : box22706_5_gram36.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram36_run (by decide +kernel)

private def box22706_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram35_right.bind (run row22706Orientation.signs 32 0xb986b9a5b5a4b583b46398539543b3a26352634243515341953185315431869064904390a940a2403240531086ba85a980a9b2a6a895a395a095859365939853a253425395439043504363426042435153419531543140316490a3904390a940a640a240324085a9a895a0954093985342539543914390434351405195305310))).map Grid.toRows)
private def box22706_5_gram37_run0 : Option (Grid 12) := box22706_5_gram37_run0Rows.map Grid.ofRows
private theorem box22706_5_gram37_run0_eq : (box22706_5_gram35_right.bind (run row22706Orientation.signs 32 0xb986b9a5b5a4b583b46398539543b3a26352634243515341953185315431869064904390a940a2403240531086ba85a980a9b2a6a895a395a095859365939853a253425395439043504363426042435153419531543140316490a3904390a940a640a240324085a9a895a0954093985342539543914390434351405195305310)) = box22706_5_gram37_run0 := by decide +kernel

private def box22706_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram37_run0.bind (run row22706Orientation.signs 32 0xb986b9a5b5a4b583b46398539543b3a26352634243515341953185315431869064904390a940a2403240531086ba85a980a9b2a6a895a395a095859365939853))).map Grid.toRows)
private def box22706_5_gram37_run32 : Option (Grid 12) := box22706_5_gram37_run32Rows.map Grid.ofRows
private theorem box22706_5_gram37_run32_eq : (box22706_5_gram37_run0.bind (run row22706Orientation.signs 32 0xb986b9a5b5a4b583b46398539543b3a26352634243515341953185315431869064904390a940a2403240531086ba85a980a9b2a6a895a395a095859365939853)) = box22706_5_gram37_run32 := by decide +kernel

private theorem box22706_5_gram37_run : box22706_5_gram35_right.bind (run row22706Orientation.signs 64 0xb986b9a5b5a4b583b46398539543b3a26352634243515341953185315431869064904390a940a2403240531086ba85a980a9b2a6a895a395a095859365939853a253425395439043504363426042435153419531543140316490a3904390a940a640a240324085a9a895a0954093985342539543914390434351405195305310) = box22706_5_gram37_run32 :=
  run_from_eq row22706Orientation.signs 32 32 0xb986b9a5b5a4b583b46398539543b3a26352634243515341953185315431869064904390a940a2403240531086ba85a980a9b2a6a895a395a095859365939853a253425395439043504363426042435153419531543140316490a3904390a940a640a240324085a9a895a0954093985342539543914390434351405195305310 box22706_5_gram37_run0_eq (box22706_5_gram37_run32_eq)

def box22706_5_gram37 : Tree 12 := .close 64 0xb986b9a5b5a4b583b46398539543b3a26352634243515341953185315431869064904390a940a2403240531086ba85a980a9b2a6a895a395a095859365939853a253425395439043504363426042435153419531543140316490a3904390a940a640a240324085a9a895a0954093985342539543914390434351405195305310
private theorem box22706_5_gram37_checked : box22706_5_gram37.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box22706_5_gram37_run (by decide +kernel)

def box22706_5_gram35 : Tree 12 := .split 10 0x42536042649043903240a1544253435140519541 0 5 (184503882058870) box22706_5_gram36 box22706_5_gram37
private theorem box22706_5_gram35_checked : box22706_5_gram35.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box22706_5_gram35_run box22706_5_gram35_left_eq box22706_5_gram35_right_eq box22706_5_gram36_checked box22706_5_gram37_checked

private def box22706_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram34_right.bind (run row22706Orientation.signs 1 0x5042))).map Grid.toRows)
private def box22706_5_gram38_run0 : Option (Grid 12) := box22706_5_gram38_run0Rows.map Grid.ofRows
private theorem box22706_5_gram38_run0_eq : (box22706_5_gram34_right.bind (run row22706Orientation.signs 1 0x5042)) = box22706_5_gram38_run0 := by decide +kernel

private theorem box22706_5_gram38_run : box22706_5_gram34_right.bind (run row22706Orientation.signs 1 0x5042) = box22706_5_gram38_run0 :=
  box22706_5_gram38_run0_eq

def box22706_5_gram38 : Tree 12 := .close 1 0x5042
private theorem box22706_5_gram38_checked : box22706_5_gram38.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box22706_5_gram38_run (by decide +kernel)

def box22706_5_gram34 : Tree 12 := .split 1 0x5310 4 5 (183192446181761) box22706_5_gram35 box22706_5_gram38
private theorem box22706_5_gram34_checked : box22706_5_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram34_run box22706_5_gram34_left_eq box22706_5_gram34_right_eq box22706_5_gram35_checked box22706_5_gram38_checked

def box22706_5_gram32 : Tree 12 := .split 3 0x9143a3414375 0 5 (163003265537630) box22706_5_gram33 box22706_5_gram34
private theorem box22706_5_gram32_checked : box22706_5_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram32_run box22706_5_gram32_left_eq box22706_5_gram32_right_eq box22706_5_gram33_checked box22706_5_gram34_checked

def box22706_5_gram16 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 4 5 (160380393783412) box22706_5_gram17 box22706_5_gram32
theorem box22706_5_gram16_checked : box22706_5_gram16.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram16_run box22706_5_gram16_left_eq box22706_5_gram16_right_eq box22706_5_gram17_checked box22706_5_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
