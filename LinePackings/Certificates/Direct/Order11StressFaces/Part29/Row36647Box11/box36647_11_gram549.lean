module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram469_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
private def box36647_11_gram549_run0 : Option (Grid 11) := box36647_11_gram549_run0Rows.map Grid.ofRows
private theorem box36647_11_gram549_run0_eq : (box36647_11_gram469_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_11_gram549_run0 := by decide +kernel

private theorem box36647_11_gram549_run : box36647_11_gram469_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_11_gram549_run0 :=
  box36647_11_gram549_run0_eq

private def box36647_11_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram549_run0 0 0 4 5 (74612961007904) false).map Grid.toRows)
private def box36647_11_gram549_left : Option (Grid 11) := box36647_11_gram549_leftRows.map Grid.ofRows
private theorem box36647_11_gram549_left_eq : splitChild? row36647Orientation.signs box36647_11_gram549_run0 0 0 4 5 (74612961007904) false = box36647_11_gram549_left := by decide +kernel

private def box36647_11_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram549_run0 0 0 4 5 (74612961007904) true).map Grid.toRows)
private def box36647_11_gram549_right : Option (Grid 11) := box36647_11_gram549_rightRows.map Grid.ofRows
private theorem box36647_11_gram549_right_eq : splitChild? row36647Orientation.signs box36647_11_gram549_run0 0 0 4 5 (74612961007904) true = box36647_11_gram549_right := by decide +kernel

private theorem box36647_11_gram550_run : box36647_11_gram549_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram549_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram549_left

private def box36647_11_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram549_left 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram550_left : Option (Grid 11) := box36647_11_gram550_leftRows.map Grid.ofRows
private theorem box36647_11_gram550_left_eq : splitChild? row36647Orientation.signs box36647_11_gram549_left 0 0 5 6 (174423483979417) false = box36647_11_gram550_left := by decide +kernel

private def box36647_11_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram549_left 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram550_right : Option (Grid 11) := box36647_11_gram550_rightRows.map Grid.ofRows
private theorem box36647_11_gram550_right_eq : splitChild? row36647Orientation.signs box36647_11_gram549_left 0 0 5 6 (174423483979417) true = box36647_11_gram550_right := by decide +kernel

private def box36647_11_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram550_left.bind (run row36647Orientation.signs 6 0xa06261526052425121a5a265))).map Grid.toRows)
private def box36647_11_gram551_run0 : Option (Grid 11) := box36647_11_gram551_run0Rows.map Grid.ofRows
private theorem box36647_11_gram551_run0_eq : (box36647_11_gram550_left.bind (run row36647Orientation.signs 6 0xa06261526052425121a5a265)) = box36647_11_gram551_run0 := by decide +kernel

private theorem box36647_11_gram551_run : box36647_11_gram550_left.bind (run row36647Orientation.signs 6 0xa06261526052425121a5a265) = box36647_11_gram551_run0 :=
  box36647_11_gram551_run0_eq

private def box36647_11_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram551_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram551_left : Option (Grid 11) := box36647_11_gram551_leftRows.map Grid.ofRows
private theorem box36647_11_gram551_left_eq : splitChild? row36647Orientation.signs box36647_11_gram551_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram551_left := by decide +kernel

private def box36647_11_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram551_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram551_right : Option (Grid 11) := box36647_11_gram551_rightRows.map Grid.ofRows
private theorem box36647_11_gram551_right_eq : splitChild? row36647Orientation.signs box36647_11_gram551_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram551_right := by decide +kernel

private def box36647_11_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram551_left.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a9649154a49674659564))).map Grid.toRows)
private def box36647_11_gram552_run0 : Option (Grid 11) := box36647_11_gram552_run0Rows.map Grid.ofRows
private theorem box36647_11_gram552_run0_eq : (box36647_11_gram551_left.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a9649154a49674659564)) = box36647_11_gram552_run0 := by decide +kernel

private def box36647_11_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram552_run0.bind (run row36647Orientation.signs 3 0x429692a1a964))).map Grid.toRows)
private def box36647_11_gram552_run8 : Option (Grid 11) := box36647_11_gram552_run8Rows.map Grid.ofRows
private theorem box36647_11_gram552_run8_eq : (box36647_11_gram552_run0.bind (run row36647Orientation.signs 3 0x429692a1a964)) = box36647_11_gram552_run8 := by decide +kernel

private theorem box36647_11_gram552_run : box36647_11_gram551_left.bind (run row36647Orientation.signs 11 0x429692a1a964a452429692a1a9649154a49674659564) = box36647_11_gram552_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x429692a1a964a452429692a1a9649154a49674659564 box36647_11_gram552_run0_eq (box36647_11_gram552_run8_eq)

private def box36647_11_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram552_run8 0 0 4 5 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram552_left : Option (Grid 11) := box36647_11_gram552_leftRows.map Grid.ofRows
private theorem box36647_11_gram552_left_eq : splitChild? row36647Orientation.signs box36647_11_gram552_run8 0 0 4 5 (62136645636465) false = box36647_11_gram552_left := by decide +kernel

private def box36647_11_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram552_run8 0 0 4 5 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram552_right : Option (Grid 11) := box36647_11_gram552_rightRows.map Grid.ofRows
private theorem box36647_11_gram552_right_eq : splitChild? row36647Orientation.signs box36647_11_gram552_run8 0 0 4 5 (62136645636465) true = box36647_11_gram552_right := by decide +kernel

private def box36647_11_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram552_left.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a942969254a961425121a985a642966194a964986495648654925491546154a4524251))).map Grid.toRows)
private def box36647_11_gram553_run0 : Option (Grid 11) := box36647_11_gram553_run0Rows.map Grid.ofRows
private theorem box36647_11_gram553_run0_eq : (box36647_11_gram552_left.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a942969254a961425121a985a642966194a964986495648654925491546154a4524251)) = box36647_11_gram553_run0 := by decide +kernel

private def box36647_11_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram553_run0.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a942969254a961425121a985a642966194a964))).map Grid.toRows)
private def box36647_11_gram553_run8 : Option (Grid 11) := box36647_11_gram553_run8Rows.map Grid.ofRows
private theorem box36647_11_gram553_run8_eq : (box36647_11_gram553_run0.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a942969254a961425121a985a642966194a964)) = box36647_11_gram553_run8 := by decide +kernel

private def box36647_11_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram553_run8.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a94296))).map Grid.toRows)
private def box36647_11_gram553_run16 : Option (Grid 11) := box36647_11_gram553_run16Rows.map Grid.ofRows
private theorem box36647_11_gram553_run16_eq : (box36647_11_gram553_run8.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a94296)) = box36647_11_gram553_run16 := by decide +kernel

private def box36647_11_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram553_run16.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a9429692549154956261523120429692542154))).map Grid.toRows)
private def box36647_11_gram553_run24 : Option (Grid 11) := box36647_11_gram553_run24Rows.map Grid.ofRows
private theorem box36647_11_gram553_run24_eq : (box36647_11_gram553_run16.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a9429692549154956261523120429692542154)) = box36647_11_gram553_run24 := by decide +kernel

private def box36647_11_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram553_run24.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296))).map Grid.toRows)
private def box36647_11_gram553_run32 : Option (Grid 11) := box36647_11_gram553_run32Rows.map Grid.ofRows
private theorem box36647_11_gram553_run32_eq : (box36647_11_gram553_run24.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296)) = box36647_11_gram553_run32 := by decide +kernel

private def box36647_11_gram553_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram553_run32.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a492))).map Grid.toRows)
private def box36647_11_gram553_run40 : Option (Grid 11) := box36647_11_gram553_run40Rows.map Grid.ofRows
private theorem box36647_11_gram553_run40_eq : (box36647_11_gram553_run32.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a492)) = box36647_11_gram553_run40 := by decide +kernel

private def box36647_11_gram553_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram553_run40.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a342))).map Grid.toRows)
private def box36647_11_gram553_run48 : Option (Grid 11) := box36647_11_gram553_run48Rows.map Grid.ofRows
private theorem box36647_11_gram553_run48_eq : (box36647_11_gram553_run40.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02143a84296925481549562a342)) = box36647_11_gram553_run48 := by decide +kernel

private def box36647_11_gram553_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram553_run48.bind (run row36647Orientation.signs 6 0x21a0a120a2102154a083a342))).map Grid.toRows)
private def box36647_11_gram553_run56 : Option (Grid 11) := box36647_11_gram553_run56Rows.map Grid.ofRows
private theorem box36647_11_gram553_run56_eq : (box36647_11_gram553_run48.bind (run row36647Orientation.signs 6 0x21a0a120a2102154a083a342)) = box36647_11_gram553_run56 := by decide +kernel

private theorem box36647_11_gram553_run : box36647_11_gram552_left.bind (run row36647Orientation.signs 62 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a942969254a961425121a985a642966194a964986495648654925491546154a4524251) = box36647_11_gram553_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a942969254a961425121a985a642966194a964986495648654925491546154a4524251 box36647_11_gram553_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a942969254a961425121a985a642966194a964 box36647_11_gram553_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a94296 box36647_11_gram553_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a9429692549154956261523120429692542154 box36647_11_gram553_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296 box36647_11_gram553_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a492 box36647_11_gram553_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x21a0a120a2102154a083a3428041a02143a84296925481549562a342 box36647_11_gram553_run48_eq (box36647_11_gram553_run56_eq)))))))

def box36647_11_gram553 : Tree 11 := .close 62 0x21a0a120a2102154a083a3428041a02143a84296925481549562a34240515021321085a9429692542154a49243729562a452a9613120321081a94296925491549562615231204296925421549562a961429692549154425121a942969254a961425121a985a642966194a964986495648654925491546154a4524251
private theorem box36647_11_gram553_checked : box36647_11_gram553.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram552_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram553_run (by decide +kernel)

private def box36647_11_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram552_right.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a561949254915421546152a961425121a985a6429674656194a96498649564865492549154a4524251))).map Grid.toRows)
private def box36647_11_gram554_run0 : Option (Grid 11) := box36647_11_gram554_run0Rows.map Grid.ofRows
private theorem box36647_11_gram554_run0_eq : (box36647_11_gram552_right.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a561949254915421546152a961425121a985a6429674656194a96498649564865492549154a4524251)) = box36647_11_gram554_run0 := by decide +kernel

private def box36647_11_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram554_run0.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a561949254915421546152a961425121a985a6429674656194))).map Grid.toRows)
private def box36647_11_gram554_run8 : Option (Grid 11) := box36647_11_gram554_run8Rows.map Grid.ofRows
private theorem box36647_11_gram554_run8_eq : (box36647_11_gram554_run0.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a561949254915421546152a961425121a985a6429674656194)) = box36647_11_gram554_run8 := by decide +kernel

private def box36647_11_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram554_run8.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a56194925491542154))).map Grid.toRows)
private def box36647_11_gram554_run16 : Option (Grid 11) := box36647_11_gram554_run16Rows.map Grid.ofRows
private theorem box36647_11_gram554_run16_eq : (box36647_11_gram554_run8.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a56194925491542154)) = box36647_11_gram554_run16 := by decide +kernel

private def box36647_11_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram554_run16.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a961))).map Grid.toRows)
private def box36647_11_gram554_run24 : Option (Grid 11) := box36647_11_gram554_run24Rows.map Grid.ofRows
private theorem box36647_11_gram554_run24_eq : (box36647_11_gram554_run16.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a961)) = box36647_11_gram554_run24 := by decide +kernel

private def box36647_11_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram554_run24.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154))).map Grid.toRows)
private def box36647_11_gram554_run32 : Option (Grid 11) := box36647_11_gram554_run32Rows.map Grid.ofRows
private theorem box36647_11_gram554_run32_eq : (box36647_11_gram554_run24.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154)) = box36647_11_gram554_run32 := by decide +kernel

private def box36647_11_gram554_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram554_run32.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a342))).map Grid.toRows)
private def box36647_11_gram554_run40 : Option (Grid 11) := box36647_11_gram554_run40Rows.map Grid.ofRows
private theorem box36647_11_gram554_run40_eq : (box36647_11_gram554_run32.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a342)) = box36647_11_gram554_run40 := by decide +kernel

private def box36647_11_gram554_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram554_run40.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a265))).map Grid.toRows)
private def box36647_11_gram554_run48 : Option (Grid 11) := box36647_11_gram554_run48Rows.map Grid.ofRows
private theorem box36647_11_gram554_run48_eq : (box36647_11_gram554_run40.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a265)) = box36647_11_gram554_run48 := by decide +kernel

private def box36647_11_gram554_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram554_run48.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a0839562))).map Grid.toRows)
private def box36647_11_gram554_run56 : Option (Grid 11) := box36647_11_gram554_run56Rows.map Grid.ofRows
private theorem box36647_11_gram554_run56_eq : (box36647_11_gram554_run48.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a0839562)) = box36647_11_gram554_run56 := by decide +kernel

private def box36647_11_gram554_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram554_run56.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_11_gram554_run64 : Option (Grid 11) := box36647_11_gram554_run64Rows.map Grid.ofRows
private theorem box36647_11_gram554_run64_eq : (box36647_11_gram554_run56.bind (run row36647Orientation.signs 1 0xa120)) = box36647_11_gram554_run64 := by decide +kernel

private theorem box36647_11_gram554_run : box36647_11_gram552_right.bind (run row36647Orientation.signs 65 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a561949254915421546152a961425121a985a6429674656194a96498649564865492549154a4524251) = box36647_11_gram554_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a561949254915421546152a961425121a985a6429674656194a96498649564865492549154a4524251 box36647_11_gram554_run0_eq (run_from_eq row36647Orientation.signs 8 49 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a561949254915421546152a961425121a985a6429674656194 box36647_11_gram554_run8_eq (run_from_eq row36647Orientation.signs 8 41 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a56194925491542154 box36647_11_gram554_run16_eq (run_from_eq row36647Orientation.signs 8 33 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a961 box36647_11_gram554_run24_eq (run_from_eq row36647Orientation.signs 8 25 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154 box36647_11_gram554_run32_eq (run_from_eq row36647Orientation.signs 8 17 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a342 box36647_11_gram554_run40_eq (run_from_eq row36647Orientation.signs 8 9 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a265 box36647_11_gram554_run48_eq (run_from_eq row36647Orientation.signs 8 1 0xa120a210a195a265659491542154a0839562 box36647_11_gram554_run56_eq (box36647_11_gram554_run64_eq))))))))

def box36647_11_gram554 : Tree 11 := .close 65 0xa120a210a195a265659491542154a08395629542a34292a1a961804143a84296a2656594925491548154a49295626152a34292a1a9614051a021502185a998549154215443729562a4526152954292a1a96181a985a6429686a561949254915421546152a961425121a985a6429674656194a96498649564865492549154a4524251
private theorem box36647_11_gram554_checked : box36647_11_gram554.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram552_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram554_run (by decide +kernel)

def box36647_11_gram552 : Tree 11 := .split 11 0x429692a1a964a452429692a1a9649154a49674659564 4 5 (62136645636465) box36647_11_gram553 box36647_11_gram554
private theorem box36647_11_gram552_checked : box36647_11_gram552.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram551_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram552_run box36647_11_gram552_left_eq box36647_11_gram552_right_eq box36647_11_gram553_checked box36647_11_gram554_checked

private def box36647_11_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram551_right.bind (run row36647Orientation.signs 5 0x429692a19154a9649564))).map Grid.toRows)
private def box36647_11_gram555_run0 : Option (Grid 11) := box36647_11_gram555_run0Rows.map Grid.ofRows
private theorem box36647_11_gram555_run0_eq : (box36647_11_gram551_right.bind (run row36647Orientation.signs 5 0x429692a19154a9649564)) = box36647_11_gram555_run0 := by decide +kernel

private theorem box36647_11_gram555_run : box36647_11_gram551_right.bind (run row36647Orientation.signs 5 0x429692a19154a9649564) = box36647_11_gram555_run0 :=
  box36647_11_gram555_run0_eq

private def box36647_11_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram555_run0 0 0 4 5 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram555_left : Option (Grid 11) := box36647_11_gram555_leftRows.map Grid.ofRows
private theorem box36647_11_gram555_left_eq : splitChild? row36647Orientation.signs box36647_11_gram555_run0 0 0 4 5 (62136645636465) false = box36647_11_gram555_left := by decide +kernel

private def box36647_11_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram555_run0 0 0 4 5 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram555_right : Option (Grid 11) := box36647_11_gram555_rightRows.map Grid.ofRows
private theorem box36647_11_gram555_right_eq : splitChild? row36647Orientation.signs box36647_11_gram555_run0 0 0 4 5 (62136645636465) true = box36647_11_gram555_right := by decide +kernel

private def box36647_11_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram555_left.bind (run row36647Orientation.signs 8 0x52414296926492542154956242969254425121a9429692a1a96161949154a9649564a4524251))).map Grid.toRows)
private def box36647_11_gram556_run0 : Option (Grid 11) := box36647_11_gram556_run0Rows.map Grid.ofRows
private theorem box36647_11_gram556_run0_eq : (box36647_11_gram555_left.bind (run row36647Orientation.signs 8 0x52414296926492542154956242969254425121a9429692a1a96161949154a9649564a4524251)) = box36647_11_gram556_run0 := by decide +kernel

private def box36647_11_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram556_run0.bind (run row36647Orientation.signs 8 0x52414296926492542154956242969254425121a94296))).map Grid.toRows)
private def box36647_11_gram556_run8 : Option (Grid 11) := box36647_11_gram556_run8Rows.map Grid.ofRows
private theorem box36647_11_gram556_run8_eq : (box36647_11_gram556_run0.bind (run row36647Orientation.signs 8 0x52414296926492542154956242969254425121a94296)) = box36647_11_gram556_run8 := by decide +kernel

private def box36647_11_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram556_run8.bind (run row36647Orientation.signs 3 0x524142969264))).map Grid.toRows)
private def box36647_11_gram556_run16 : Option (Grid 11) := box36647_11_gram556_run16Rows.map Grid.ofRows
private theorem box36647_11_gram556_run16_eq : (box36647_11_gram556_run8.bind (run row36647Orientation.signs 3 0x524142969264)) = box36647_11_gram556_run16 := by decide +kernel

private theorem box36647_11_gram556_run : box36647_11_gram555_left.bind (run row36647Orientation.signs 19 0x52414296926492542154956242969254425121a9429692a1a96161949154a9649564a4524251) = box36647_11_gram556_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x52414296926492542154956242969254425121a9429692a1a96161949154a9649564a4524251 box36647_11_gram556_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x52414296926492542154956242969254425121a94296 box36647_11_gram556_run8_eq (box36647_11_gram556_run16_eq))

def box36647_11_gram556 : Tree 11 := .close 19 0x52414296926492542154956242969254425121a9429692a1a96161949154a9649564a4524251
private theorem box36647_11_gram556_checked : box36647_11_gram556.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram555_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram556_run (by decide +kernel)

private def box36647_11_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram555_right.bind (run row36647Orientation.signs 8 0x524142969264925421549562425121a9429692a1a96161949154))).map Grid.toRows)
private def box36647_11_gram557_run0 : Option (Grid 11) := box36647_11_gram557_run0Rows.map Grid.ofRows
private theorem box36647_11_gram557_run0_eq : (box36647_11_gram555_right.bind (run row36647Orientation.signs 8 0x524142969264925421549562425121a9429692a1a96161949154)) = box36647_11_gram557_run0 := by decide +kernel

private def box36647_11_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram557_run0.bind (run row36647Orientation.signs 5 0x52414296926492542154))).map Grid.toRows)
private def box36647_11_gram557_run8 : Option (Grid 11) := box36647_11_gram557_run8Rows.map Grid.ofRows
private theorem box36647_11_gram557_run8_eq : (box36647_11_gram557_run0.bind (run row36647Orientation.signs 5 0x52414296926492542154)) = box36647_11_gram557_run8 := by decide +kernel

private theorem box36647_11_gram557_run : box36647_11_gram555_right.bind (run row36647Orientation.signs 13 0x524142969264925421549562425121a9429692a1a96161949154) = box36647_11_gram557_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x524142969264925421549562425121a9429692a1a96161949154 box36647_11_gram557_run0_eq (box36647_11_gram557_run8_eq)

def box36647_11_gram557 : Tree 11 := .close 13 0x524142969264925421549562425121a9429692a1a96161949154
private theorem box36647_11_gram557_checked : box36647_11_gram557.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram555_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram557_run (by decide +kernel)

def box36647_11_gram555 : Tree 11 := .split 5 0x429692a19154a9649564 4 5 (62136645636465) box36647_11_gram556 box36647_11_gram557
private theorem box36647_11_gram555_checked : box36647_11_gram555.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram551_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram555_run box36647_11_gram555_left_eq box36647_11_gram555_right_eq box36647_11_gram556_checked box36647_11_gram557_checked

def box36647_11_gram551 : Tree 11 := .split 6 0xa06261526052425121a5a265 4 6 (-174423483979418) box36647_11_gram552 box36647_11_gram555
private theorem box36647_11_gram551_checked : box36647_11_gram551.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram550_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram551_run box36647_11_gram551_left_eq box36647_11_gram551_right_eq box36647_11_gram552_checked box36647_11_gram555_checked

private def box36647_11_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram550_right.bind (run row36647Orientation.signs 8 0x749676a5a75261524251429721a57465a265))).map Grid.toRows)
private def box36647_11_gram558_run0 : Option (Grid 11) := box36647_11_gram558_run0Rows.map Grid.ofRows
private theorem box36647_11_gram558_run0_eq : (box36647_11_gram550_right.bind (run row36647Orientation.signs 8 0x749676a5a75261524251429721a57465a265)) = box36647_11_gram558_run0 := by decide +kernel

private def box36647_11_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram558_run0.bind (run row36647Orientation.signs 1 0x7496))).map Grid.toRows)
private def box36647_11_gram558_run8 : Option (Grid 11) := box36647_11_gram558_run8Rows.map Grid.ofRows
private theorem box36647_11_gram558_run8_eq : (box36647_11_gram558_run0.bind (run row36647Orientation.signs 1 0x7496)) = box36647_11_gram558_run8 := by decide +kernel

private theorem box36647_11_gram558_run : box36647_11_gram550_right.bind (run row36647Orientation.signs 9 0x749676a5a75261524251429721a57465a265) = box36647_11_gram558_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x749676a5a75261524251429721a57465a265 box36647_11_gram558_run0_eq (box36647_11_gram558_run8_eq)

private def box36647_11_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram558_run8 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram558_left : Option (Grid 11) := box36647_11_gram558_leftRows.map Grid.ofRows
private theorem box36647_11_gram558_left_eq : splitChild? row36647Orientation.signs box36647_11_gram558_run8 0 0 4 6 (-174423483979418) false = box36647_11_gram558_left := by decide +kernel

private def box36647_11_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram558_run8 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram558_right : Option (Grid 11) := box36647_11_gram558_rightRows.map Grid.ofRows
private theorem box36647_11_gram558_right_eq : splitChild? row36647Orientation.signs box36647_11_gram558_run8 0 0 4 6 (-174423483979418) true = box36647_11_gram558_right := by decide +kernel

private def box36647_11_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram558_left.bind (run row36647Orientation.signs 4 0x7496769464977465))).map Grid.toRows)
private def box36647_11_gram559_run0 : Option (Grid 11) := box36647_11_gram559_run0Rows.map Grid.ofRows
private theorem box36647_11_gram559_run0_eq : (box36647_11_gram558_left.bind (run row36647Orientation.signs 4 0x7496769464977465)) = box36647_11_gram559_run0 := by decide +kernel

private theorem box36647_11_gram559_run : box36647_11_gram558_left.bind (run row36647Orientation.signs 4 0x7496769464977465) = box36647_11_gram559_run0 :=
  box36647_11_gram559_run0_eq

def box36647_11_gram559 : Tree 11 := .close 4 0x7496769464977465
private theorem box36647_11_gram559_checked : box36647_11_gram559.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram558_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram559_run (by decide +kernel)

private def box36647_11_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram558_right.bind (run row36647Orientation.signs 8 0x52414296925421549562429692649254425121a94296a9616175a964925491547154a452749642769564))).map Grid.toRows)
private def box36647_11_gram560_run0 : Option (Grid 11) := box36647_11_gram560_run0Rows.map Grid.ofRows
private theorem box36647_11_gram560_run0_eq : (box36647_11_gram558_right.bind (run row36647Orientation.signs 8 0x52414296925421549562429692649254425121a94296a9616175a964925491547154a452749642769564)) = box36647_11_gram560_run0 := by decide +kernel

private def box36647_11_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram560_run0.bind (run row36647Orientation.signs 8 0x52414296925421549562429692649254425121a94296a9616175))).map Grid.toRows)
private def box36647_11_gram560_run8 : Option (Grid 11) := box36647_11_gram560_run8Rows.map Grid.ofRows
private theorem box36647_11_gram560_run8_eq : (box36647_11_gram560_run0.bind (run row36647Orientation.signs 8 0x52414296925421549562429692649254425121a94296a9616175)) = box36647_11_gram560_run8 := by decide +kernel

private def box36647_11_gram560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram560_run8.bind (run row36647Orientation.signs 5 0x52414296925421549562))).map Grid.toRows)
private def box36647_11_gram560_run16 : Option (Grid 11) := box36647_11_gram560_run16Rows.map Grid.ofRows
private theorem box36647_11_gram560_run16_eq : (box36647_11_gram560_run8.bind (run row36647Orientation.signs 5 0x52414296925421549562)) = box36647_11_gram560_run16 := by decide +kernel

private theorem box36647_11_gram560_run : box36647_11_gram558_right.bind (run row36647Orientation.signs 21 0x52414296925421549562429692649254425121a94296a9616175a964925491547154a452749642769564) = box36647_11_gram560_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x52414296925421549562429692649254425121a94296a9616175a964925491547154a452749642769564 box36647_11_gram560_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x52414296925421549562429692649254425121a94296a9616175 box36647_11_gram560_run8_eq (box36647_11_gram560_run16_eq))

def box36647_11_gram560 : Tree 11 := .close 21 0x52414296925421549562429692649254425121a94296a9616175a964925491547154a452749642769564
private theorem box36647_11_gram560_checked : box36647_11_gram560.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram558_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram560_run (by decide +kernel)

def box36647_11_gram558 : Tree 11 := .split 9 0x749676a5a75261524251429721a57465a265 4 6 (-174423483979418) box36647_11_gram559 box36647_11_gram560
private theorem box36647_11_gram558_checked : box36647_11_gram558.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram550_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram558_run box36647_11_gram558_left_eq box36647_11_gram558_right_eq box36647_11_gram559_checked box36647_11_gram560_checked

def box36647_11_gram550 : Tree 11 := .split 0 0x0 5 6 (174423483979417) box36647_11_gram551 box36647_11_gram558
private theorem box36647_11_gram550_checked : box36647_11_gram550.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram549_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram550_run box36647_11_gram550_left_eq box36647_11_gram550_right_eq box36647_11_gram551_checked box36647_11_gram558_checked

private theorem box36647_11_gram561_run : box36647_11_gram549_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram549_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram549_right

private def box36647_11_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram549_right 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram561_left : Option (Grid 11) := box36647_11_gram561_leftRows.map Grid.ofRows
private theorem box36647_11_gram561_left_eq : splitChild? row36647Orientation.signs box36647_11_gram549_right 0 0 5 6 (174423483979417) false = box36647_11_gram561_left := by decide +kernel

private def box36647_11_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram549_right 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram561_right : Option (Grid 11) := box36647_11_gram561_rightRows.map Grid.ofRows
private theorem box36647_11_gram561_right_eq : splitChild? row36647Orientation.signs box36647_11_gram549_right 0 0 5 6 (174423483979417) true = box36647_11_gram561_right := by decide +kernel

private def box36647_11_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram561_left.bind (run row36647Orientation.signs 6 0xa4526152425142a521a5a265))).map Grid.toRows)
private def box36647_11_gram562_run0 : Option (Grid 11) := box36647_11_gram562_run0Rows.map Grid.ofRows
private theorem box36647_11_gram562_run0_eq : (box36647_11_gram561_left.bind (run row36647Orientation.signs 6 0xa4526152425142a521a5a265)) = box36647_11_gram562_run0 := by decide +kernel

private theorem box36647_11_gram562_run : box36647_11_gram561_left.bind (run row36647Orientation.signs 6 0xa4526152425142a521a5a265) = box36647_11_gram562_run0 :=
  box36647_11_gram562_run0_eq

private def box36647_11_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram562_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram562_left : Option (Grid 11) := box36647_11_gram562_leftRows.map Grid.ofRows
private theorem box36647_11_gram562_left_eq : splitChild? row36647Orientation.signs box36647_11_gram562_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram562_left := by decide +kernel

private def box36647_11_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram562_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram562_right : Option (Grid 11) := box36647_11_gram562_rightRows.map Grid.ofRows
private theorem box36647_11_gram562_right_eq : splitChild? row36647Orientation.signs box36647_11_gram562_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram562_right := by decide +kernel

private def box36647_11_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram562_left.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a561757694a964915471544372429785a6a4967496a46574659864956486546354))).map Grid.toRows)
private def box36647_11_gram563_run0 : Option (Grid 11) := box36647_11_gram563_run0Rows.map Grid.ofRows
private theorem box36647_11_gram563_run0_eq : (box36647_11_gram562_left.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a561757694a964915471544372429785a6a4967496a46574659864956486546354)) = box36647_11_gram563_run0 := by decide +kernel

private def box36647_11_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram563_run0.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a561757694a964915471544372429785a6))).map Grid.toRows)
private def box36647_11_gram563_run8 : Option (Grid 11) := box36647_11_gram563_run8Rows.map Grid.ofRows
private theorem box36647_11_gram563_run8_eq : (box36647_11_gram563_run0.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a561757694a964915471544372429785a6)) = box36647_11_gram563_run8 := by decide +kernel

private def box36647_11_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram563_run8.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a5))).map Grid.toRows)
private def box36647_11_gram563_run16 : Option (Grid 11) := box36647_11_gram563_run16Rows.map Grid.ofRows
private theorem box36647_11_gram563_run16_eq : (box36647_11_gram563_run8.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a5)) = box36647_11_gram563_run16 := by decide +kernel

private def box36647_11_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram563_run16.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a342))).map Grid.toRows)
private def box36647_11_gram563_run24 : Option (Grid 11) := box36647_11_gram563_run24Rows.map Grid.ofRows
private theorem box36647_11_gram563_run24_eq : (box36647_11_gram563_run16.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a342)) = box36647_11_gram563_run24 := by decide +kernel

private def box36647_11_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram563_run24.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a67496))).map Grid.toRows)
private def box36647_11_gram563_run32 : Option (Grid 11) := box36647_11_gram563_run32Rows.map Grid.ofRows
private theorem box36647_11_gram563_run32_eq : (box36647_11_gram563_run24.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a67496)) = box36647_11_gram563_run32 := by decide +kernel

private def box36647_11_gram563_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram563_run32.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021))).map Grid.toRows)
private def box36647_11_gram563_run40 : Option (Grid 11) := box36647_11_gram563_run40Rows.map Grid.ofRows
private theorem box36647_11_gram563_run40_eq : (box36647_11_gram563_run32.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021)) = box36647_11_gram563_run40 := by decide +kernel

private def box36647_11_gram563_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram563_run40.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a45261526052))).map Grid.toRows)
private def box36647_11_gram563_run48 : Option (Grid 11) := box36647_11_gram563_run48Rows.map Grid.ofRows
private theorem box36647_11_gram563_run48_eq : (box36647_11_gram563_run40.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a45261526052)) = box36647_11_gram563_run48 := by decide +kernel

private def box36647_11_gram563_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram563_run48.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a4769465949864))).map Grid.toRows)
private def box36647_11_gram563_run56 : Option (Grid 11) := box36647_11_gram563_run56Rows.map Grid.ofRows
private theorem box36647_11_gram563_run56_eq : (box36647_11_gram563_run48.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a4769465949864)) = box36647_11_gram563_run56 := by decide +kernel

private def box36647_11_gram563_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram563_run56.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176))).map Grid.toRows)
private def box36647_11_gram563_run64 : Option (Grid 11) := box36647_11_gram563_run64Rows.map Grid.ofRows
private theorem box36647_11_gram563_run64_eq : (box36647_11_gram563_run56.bind (run row36647Orientation.signs 8 0x8742873232a1823021303120321082a9749642963176)) = box36647_11_gram563_run64 := by decide +kernel

private def box36647_11_gram563_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram563_run64.bind (run row36647Orientation.signs 3 0x8742873232a1))).map Grid.toRows)
private def box36647_11_gram563_run72 : Option (Grid 11) := box36647_11_gram563_run72Rows.map Grid.ofRows
private theorem box36647_11_gram563_run72_eq : (box36647_11_gram563_run64.bind (run row36647Orientation.signs 3 0x8742873232a1)) = box36647_11_gram563_run72 := by decide +kernel

private theorem box36647_11_gram563_run : box36647_11_gram562_left.bind (run row36647Orientation.signs 75 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a561757694a964915471544372429785a6a4967496a46574659864956486546354) = box36647_11_gram563_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a561757694a964915471544372429785a6a4967496a46574659864956486546354 box36647_11_gram563_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a561757694a964915471544372429785a6 box36647_11_gram563_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a5 box36647_11_gram563_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a342 box36647_11_gram563_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a67496 box36647_11_gram563_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021 box36647_11_gram563_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a45261526052 box36647_11_gram563_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a4769465949864 box36647_11_gram563_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x8742873232a1823021303120321082a9749642963176 box36647_11_gram563_run64_eq (box36647_11_gram563_run72_eq)))))))))

def box36647_11_gram563 : Tree 11 := .close 75 0x8742873232a1823021303120321082a9749642963176807686a56175a26532a47694659498647254715421547063a492a4526152605287429542a342504292a1a96140515021312082a921a963a843a885a682a674964296927686a56175769461849864a34292a1a961425181a921a985a6749686a561757694a964915471544372429785a6a4967496a46574659864956486546354
private theorem box36647_11_gram563_checked : box36647_11_gram563.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram562_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram563_run (by decide +kernel)

private def box36647_11_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram562_right.bind (run row36647Orientation.signs 8 0x54212154429692649254425121a94296956292a1a9619154a9649564))).map Grid.toRows)
private def box36647_11_gram564_run0 : Option (Grid 11) := box36647_11_gram564_run0Rows.map Grid.ofRows
private theorem box36647_11_gram564_run0_eq : (box36647_11_gram562_right.bind (run row36647Orientation.signs 8 0x54212154429692649254425121a94296956292a1a9619154a9649564)) = box36647_11_gram564_run0 := by decide +kernel

private def box36647_11_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram564_run0.bind (run row36647Orientation.signs 6 0x542121544296926492544251))).map Grid.toRows)
private def box36647_11_gram564_run8 : Option (Grid 11) := box36647_11_gram564_run8Rows.map Grid.ofRows
private theorem box36647_11_gram564_run8_eq : (box36647_11_gram564_run0.bind (run row36647Orientation.signs 6 0x542121544296926492544251)) = box36647_11_gram564_run8 := by decide +kernel

private theorem box36647_11_gram564_run : box36647_11_gram562_right.bind (run row36647Orientation.signs 14 0x54212154429692649254425121a94296956292a1a9619154a9649564) = box36647_11_gram564_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x54212154429692649254425121a94296956292a1a9619154a9649564 box36647_11_gram564_run0_eq (box36647_11_gram564_run8_eq)

def box36647_11_gram564 : Tree 11 := .close 14 0x54212154429692649254425121a94296956292a1a9619154a9649564
private theorem box36647_11_gram564_checked : box36647_11_gram564.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram562_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram564_run (by decide +kernel)

def box36647_11_gram562 : Tree 11 := .split 6 0xa4526152425142a521a5a265 4 6 (-174423483979418) box36647_11_gram563 box36647_11_gram564
private theorem box36647_11_gram562_checked : box36647_11_gram562.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram561_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram562_run box36647_11_gram562_left_eq box36647_11_gram562_right_eq box36647_11_gram563_checked box36647_11_gram564_checked

private def box36647_11_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram561_right.bind (run row36647Orientation.signs 8 0x9465954242969274425164974297749621a57465a2657652))).map Grid.toRows)
private def box36647_11_gram565_run0 : Option (Grid 11) := box36647_11_gram565_run0Rows.map Grid.ofRows
private theorem box36647_11_gram565_run0_eq : (box36647_11_gram561_right.bind (run row36647Orientation.signs 8 0x9465954242969274425164974297749621a57465a2657652)) = box36647_11_gram565_run0 := by decide +kernel

private def box36647_11_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram565_run0.bind (run row36647Orientation.signs 4 0x9465954242969274))).map Grid.toRows)
private def box36647_11_gram565_run8 : Option (Grid 11) := box36647_11_gram565_run8Rows.map Grid.ofRows
private theorem box36647_11_gram565_run8_eq : (box36647_11_gram565_run0.bind (run row36647Orientation.signs 4 0x9465954242969274)) = box36647_11_gram565_run8 := by decide +kernel

private theorem box36647_11_gram565_run : box36647_11_gram561_right.bind (run row36647Orientation.signs 12 0x9465954242969274425164974297749621a57465a2657652) = box36647_11_gram565_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x9465954242969274425164974297749621a57465a2657652 box36647_11_gram565_run0_eq (box36647_11_gram565_run8_eq)

def box36647_11_gram565 : Tree 11 := .close 12 0x9465954242969274425164974297749621a57465a2657652
private theorem box36647_11_gram565_checked : box36647_11_gram565.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram561_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram565_run (by decide +kernel)

def box36647_11_gram561 : Tree 11 := .split 0 0x0 5 6 (174423483979417) box36647_11_gram562 box36647_11_gram565
private theorem box36647_11_gram561_checked : box36647_11_gram561.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram549_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram561_run box36647_11_gram561_left_eq box36647_11_gram561_right_eq box36647_11_gram562_checked box36647_11_gram565_checked

def box36647_11_gram549 : Tree 11 := .split 2 0x92767652 4 5 (74612961007904) box36647_11_gram550 box36647_11_gram561
theorem box36647_11_gram549_checked : box36647_11_gram549.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram469_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram549_run box36647_11_gram549_left_eq box36647_11_gram549_right_eq box36647_11_gram550_checked box36647_11_gram561_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
