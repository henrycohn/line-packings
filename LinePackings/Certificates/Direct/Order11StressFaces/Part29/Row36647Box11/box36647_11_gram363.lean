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
private theorem box36647_11_gram363_run : box36647_11_gram323_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram323_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram323_right

private def box36647_11_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram323_right 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram363_left : Option (Grid 11) := box36647_11_gram363_leftRows.map Grid.ofRows
private theorem box36647_11_gram363_left_eq : splitChild? row36647Orientation.signs box36647_11_gram323_right 0 0 4 6 (-174423483979418) false = box36647_11_gram363_left := by decide +kernel

private def box36647_11_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram323_right 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram363_right : Option (Grid 11) := box36647_11_gram363_rightRows.map Grid.ofRows
private theorem box36647_11_gram363_right_eq : splitChild? row36647Orientation.signs box36647_11_gram323_right 0 0 4 6 (-174423483979418) true = box36647_11_gram363_right := by decide +kernel

private def box36647_11_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram363_left.bind (run row36647Orientation.signs 5 0xa96485a682a6a4968694))).map Grid.toRows)
private def box36647_11_gram364_run0 : Option (Grid 11) := box36647_11_gram364_run0Rows.map Grid.ofRows
private theorem box36647_11_gram364_run0_eq : (box36647_11_gram363_left.bind (run row36647Orientation.signs 5 0xa96485a682a6a4968694)) = box36647_11_gram364_run0 := by decide +kernel

private theorem box36647_11_gram364_run : box36647_11_gram363_left.bind (run row36647Orientation.signs 5 0xa96485a682a6a4968694) = box36647_11_gram364_run0 :=
  box36647_11_gram364_run0_eq

private def box36647_11_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram364_run0 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram364_left : Option (Grid 11) := box36647_11_gram364_leftRows.map Grid.ofRows
private theorem box36647_11_gram364_left_eq : splitChild? row36647Orientation.signs box36647_11_gram364_run0 0 0 4 5 (37184014893587) false = box36647_11_gram364_left := by decide +kernel

private def box36647_11_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram364_run0 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram364_right : Option (Grid 11) := box36647_11_gram364_rightRows.map Grid.ofRows
private theorem box36647_11_gram364_right_eq : splitChild? row36647Orientation.signs box36647_11_gram364_run0 0 0 4 5 (37184014893587) true = box36647_11_gram364_right := by decide +kernel

private theorem box36647_11_gram365_run : box36647_11_gram364_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram364_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram364_left

private def box36647_11_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram364_left 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram365_left : Option (Grid 11) := box36647_11_gram365_leftRows.map Grid.ofRows
private theorem box36647_11_gram365_left_eq : splitChild? row36647Orientation.signs box36647_11_gram364_left 0 0 4 6 (-186899799350857) false = box36647_11_gram365_left := by decide +kernel

private def box36647_11_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram364_left 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram365_right : Option (Grid 11) := box36647_11_gram365_rightRows.map Grid.ofRows
private theorem box36647_11_gram365_right_eq : splitChild? row36647Orientation.signs box36647_11_gram364_left 0 0 4 6 (-186899799350857) true = box36647_11_gram365_right := by decide +kernel

private def box36647_11_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram365_left.bind (run row36647Orientation.signs 8 0x425121a9429692a1a96161949854915485a686949564))).map Grid.toRows)
private def box36647_11_gram366_run0 : Option (Grid 11) := box36647_11_gram366_run0Rows.map Grid.ofRows
private theorem box36647_11_gram366_run0_eq : (box36647_11_gram365_left.bind (run row36647Orientation.signs 8 0x425121a9429692a1a96161949854915485a686949564)) = box36647_11_gram366_run0 := by decide +kernel

private def box36647_11_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram366_run0.bind (run row36647Orientation.signs 3 0x425121a94296))).map Grid.toRows)
private def box36647_11_gram366_run8 : Option (Grid 11) := box36647_11_gram366_run8Rows.map Grid.ofRows
private theorem box36647_11_gram366_run8_eq : (box36647_11_gram366_run0.bind (run row36647Orientation.signs 3 0x425121a94296)) = box36647_11_gram366_run8 := by decide +kernel

private theorem box36647_11_gram366_run : box36647_11_gram365_left.bind (run row36647Orientation.signs 11 0x425121a9429692a1a96161949854915485a686949564) = box36647_11_gram366_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x425121a9429692a1a96161949854915485a686949564 box36647_11_gram366_run0_eq (box36647_11_gram366_run8_eq)

private def box36647_11_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram366_run8 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram366_left : Option (Grid 11) := box36647_11_gram366_leftRows.map Grid.ofRows
private theorem box36647_11_gram366_left_eq : splitChild? row36647Orientation.signs box36647_11_gram366_run8 0 0 5 6 (161947168607978) false = box36647_11_gram366_left := by decide +kernel

private def box36647_11_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram366_run8 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram366_right : Option (Grid 11) := box36647_11_gram366_rightRows.map Grid.ofRows
private theorem box36647_11_gram366_right_eq : splitChild? row36647Orientation.signs box36647_11_gram366_run8 0 0 5 6 (161947168607978) true = box36647_11_gram366_right := by decide +kernel

private def box36647_11_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram366_left.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6867282a9429650626052a96150616152a2652165925461548230))).map Grid.toRows)
private def box36647_11_gram367_run0 : Option (Grid 11) := box36647_11_gram367_run0Rows.map Grid.ofRows
private theorem box36647_11_gram367_run0_eq : (box36647_11_gram366_left.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6867282a9429650626052a96150616152a2652165925461548230)) = box36647_11_gram367_run0 := by decide +kernel

private def box36647_11_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram367_run0.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6867282a9429650626052))).map Grid.toRows)
private def box36647_11_gram367_run8 : Option (Grid 11) := box36647_11_gram367_run8Rows.map Grid.ofRows
private theorem box36647_11_gram367_run8_eq : (box36647_11_gram367_run0.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6867282a9429650626052)) = box36647_11_gram367_run8 := by decide +kernel

private def box36647_11_gram367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram367_run8.bind (run row36647Orientation.signs 2 0x85a68672))).map Grid.toRows)
private def box36647_11_gram367_run16 : Option (Grid 11) := box36647_11_gram367_run16Rows.map Grid.ofRows
private theorem box36647_11_gram367_run16_eq : (box36647_11_gram367_run8.bind (run row36647Orientation.signs 2 0x85a68672)) = box36647_11_gram367_run16 := by decide +kernel

private theorem box36647_11_gram367_run : box36647_11_gram366_left.bind (run row36647Orientation.signs 18 0x85a6867282a9985485a6867282a9429650626052a96150616152a2652165925461548230) = box36647_11_gram367_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6867282a9985485a6867282a9429650626052a96150616152a2652165925461548230 box36647_11_gram367_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6867282a9985485a6867282a9429650626052 box36647_11_gram367_run8_eq (box36647_11_gram367_run16_eq))

private def box36647_11_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram367_run16 0 0 4 5 (30945857207867) false).map Grid.toRows)
private def box36647_11_gram367_left : Option (Grid 11) := box36647_11_gram367_leftRows.map Grid.ofRows
private theorem box36647_11_gram367_left_eq : splitChild? row36647Orientation.signs box36647_11_gram367_run16 0 0 4 5 (30945857207867) false = box36647_11_gram367_left := by decide +kernel

private def box36647_11_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram367_run16 0 0 4 5 (30945857207867) true).map Grid.toRows)
private def box36647_11_gram367_right : Option (Grid 11) := box36647_11_gram367_rightRows.map Grid.ofRows
private theorem box36647_11_gram367_right_eq : splitChild? row36647Orientation.signs box36647_11_gram367_run16 0 0 4 5 (30945857207867) true = box36647_11_gram367_right := by decide +kernel

private def box36647_11_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram367_left.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052a9615061804181a985a6a4654265216561949564865491548154615442514051))).map Grid.toRows)
private def box36647_11_gram368_run0 : Option (Grid 11) := box36647_11_gram368_run0Rows.map Grid.ofRows
private theorem box36647_11_gram368_run0_eq : (box36647_11_gram367_left.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052a9615061804181a985a6a4654265216561949564865491548154615442514051)) = box36647_11_gram368_run0 := by decide +kernel

private def box36647_11_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram368_run0.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052a9615061804181a985a6a46542652165))).map Grid.toRows)
private def box36647_11_gram368_run8 : Option (Grid 11) := box36647_11_gram368_run8Rows.map Grid.ofRows
private theorem box36647_11_gram368_run8_eq : (box36647_11_gram368_run0.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052a9615061804181a985a6a46542652165)) = box36647_11_gram368_run8 := by decide +kernel

private def box36647_11_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram368_run8.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052))).map Grid.toRows)
private def box36647_11_gram368_run16 : Option (Grid 11) := box36647_11_gram368_run16Rows.map Grid.ofRows
private theorem box36647_11_gram368_run16_eq : (box36647_11_gram368_run8.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052)) = box36647_11_gram368_run16 := by decide +kernel

private def box36647_11_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram368_run16.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a9))).map Grid.toRows)
private def box36647_11_gram368_run24 : Option (Grid 11) := box36647_11_gram368_run24Rows.map Grid.ofRows
private theorem box36647_11_gram368_run24_eq : (box36647_11_gram368_run16.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a9)) = box36647_11_gram368_run24 := by decide +kernel

private def box36647_11_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram368_run24.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a9))).map Grid.toRows)
private def box36647_11_gram368_run32 : Option (Grid 11) := box36647_11_gram368_run32Rows.map Grid.ofRows
private theorem box36647_11_gram368_run32_eq : (box36647_11_gram368_run24.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a9)) = box36647_11_gram368_run32 := by decide +kernel

private def box36647_11_gram368_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram368_run32.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a0845084985492548054))).map Grid.toRows)
private def box36647_11_gram368_run40 : Option (Grid 11) := box36647_11_gram368_run40Rows.map Grid.ofRows
private theorem box36647_11_gram368_run40_eq : (box36647_11_gram368_run32.bind (run row36647Orientation.signs 8 0x428082408210421082a940a84296a065a0845084985492548054)) = box36647_11_gram368_run40 := by decide +kernel

private def box36647_11_gram368_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram368_run40.bind (run row36647Orientation.signs 5 0x428082408210421082a9))).map Grid.toRows)
private def box36647_11_gram368_run48 : Option (Grid 11) := box36647_11_gram368_run48Rows.map Grid.ofRows
private theorem box36647_11_gram368_run48_eq : (box36647_11_gram368_run40.bind (run row36647Orientation.signs 5 0x428082408210421082a9)) = box36647_11_gram368_run48 := by decide +kernel

private theorem box36647_11_gram368_run : box36647_11_gram367_left.bind (run row36647Orientation.signs 53 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052a9615061804181a985a6a4654265216561949564865491548154615442514051) = box36647_11_gram368_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052a9615061804181a985a6a4654265216561949564865491548154615442514051 box36647_11_gram368_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052a9615061804181a985a6a46542652165 box36647_11_gram368_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052 box36647_11_gram368_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a9 box36647_11_gram368_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a9 box36647_11_gram368_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x428082408210421082a940a84296a065a0845084985492548054 box36647_11_gram368_run40_eq (box36647_11_gram368_run48_eq))))))

def box36647_11_gram368 : Tree 11 := .close 53 0x428082408210421082a940a84296a065a084508498549254805460525042408140515021812085a982a998542154a9618041812085a982a981a942966194985492549154805450626052a9615061804181a985a6a4654265216561949564865491548154615442514051
private theorem box36647_11_gram368_checked : box36647_11_gram368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram367_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram368_run (by decide +kernel)

private def box36647_11_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram367_right.bind (run row36647Orientation.signs 8 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9915481542154a961405185a981a94296a46561949564925491546154a4524251))).map Grid.toRows)
private def box36647_11_gram369_run0 : Option (Grid 11) := box36647_11_gram369_run0Rows.map Grid.ofRows
private theorem box36647_11_gram369_run0_eq : (box36647_11_gram367_right.bind (run row36647Orientation.signs 8 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9915481542154a961405185a981a94296a46561949564925491546154a4524251)) = box36647_11_gram369_run0 := by decide +kernel

private def box36647_11_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram369_run0.bind (run row36647Orientation.signs 8 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9915481542154a961405185a981a94296))).map Grid.toRows)
private def box36647_11_gram369_run8 : Option (Grid 11) := box36647_11_gram369_run8Rows.map Grid.ofRows
private theorem box36647_11_gram369_run8_eq : (box36647_11_gram369_run0.bind (run row36647Orientation.signs 8 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9915481542154a961405185a981a94296)) = box36647_11_gram369_run8 := by decide +kernel

private def box36647_11_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram369_run8.bind (run row36647Orientation.signs 8 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9))).map Grid.toRows)
private def box36647_11_gram369_run16 : Option (Grid 11) := box36647_11_gram369_run16Rows.map Grid.ofRows
private theorem box36647_11_gram369_run16_eq : (box36647_11_gram369_run8.bind (run row36647Orientation.signs 8 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9)) = box36647_11_gram369_run16 := by decide +kernel

private def box36647_11_gram369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram369_run16.bind (run row36647Orientation.signs 8 0x40a8a065a084508480545082605250424081821085a982a94296508498549254))).map Grid.toRows)
private def box36647_11_gram369_run24 : Option (Grid 11) := box36647_11_gram369_run24Rows.map Grid.ofRows
private theorem box36647_11_gram369_run24_eq : (box36647_11_gram369_run16.bind (run row36647Orientation.signs 8 0x40a8a065a084508480545082605250424081821085a982a94296508498549254)) = box36647_11_gram369_run24 := by decide +kernel

private def box36647_11_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram369_run24.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054508260525042))).map Grid.toRows)
private def box36647_11_gram369_run32 : Option (Grid 11) := box36647_11_gram369_run32Rows.map Grid.ofRows
private theorem box36647_11_gram369_run32_eq : (box36647_11_gram369_run24.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054508260525042)) = box36647_11_gram369_run32 := by decide +kernel

private theorem box36647_11_gram369_run : box36647_11_gram367_right.bind (run row36647Orientation.signs 40 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9915481542154a961405185a981a94296a46561949564925491546154a4524251) = box36647_11_gram369_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9915481542154a961405185a981a94296a46561949564925491546154a4524251 box36647_11_gram369_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9915481542154a961405185a981a94296 box36647_11_gram369_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9 box36647_11_gram369_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a065a084508480545082605250424081821085a982a94296508498549254 box36647_11_gram369_run24_eq (box36647_11_gram369_run32_eq))))

def box36647_11_gram369 : Tree 11 := .close 40 0x40a8a065a084508480545082605250424081821085a982a94296508498549254815480544081a96140518041502185a9915481542154a961405185a981a94296a46561949564925491546154a4524251
private theorem box36647_11_gram369_checked : box36647_11_gram369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram367_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram369_run (by decide +kernel)

def box36647_11_gram367 : Tree 11 := .split 18 0x85a6867282a9985485a6867282a9429650626052a96150616152a2652165925461548230 4 5 (30945857207867) box36647_11_gram368 box36647_11_gram369
private theorem box36647_11_gram367_checked : box36647_11_gram367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram366_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram367_run box36647_11_gram367_left_eq box36647_11_gram367_right_eq box36647_11_gram368_checked box36647_11_gram369_checked

private def box36647_11_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram366_right.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052a9615061405185a9749642967465a26595649254615450627652605250618230))).map Grid.toRows)
private def box36647_11_gram370_run0 : Option (Grid 11) := box36647_11_gram370_run0Rows.map Grid.ofRows
private theorem box36647_11_gram370_run0_eq : (box36647_11_gram366_right.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052a9615061405185a9749642967465a26595649254615450627652605250618230)) = box36647_11_gram370_run0 := by decide +kernel

private def box36647_11_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram370_run0.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052a9615061405185a9749642967465a265))).map Grid.toRows)
private def box36647_11_gram370_run8 : Option (Grid 11) := box36647_11_gram370_run8Rows.map Grid.ofRows
private theorem box36647_11_gram370_run8_eq : (box36647_11_gram370_run0.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052a9615061405185a9749642967465a265)) = box36647_11_gram370_run8 := by decide +kernel

private def box36647_11_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram370_run8.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052))).map Grid.toRows)
private def box36647_11_gram370_run16 : Option (Grid 11) := box36647_11_gram370_run16Rows.map Grid.ofRows
private theorem box36647_11_gram370_run16_eq : (box36647_11_gram370_run8.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052)) = box36647_11_gram370_run16 := by decide +kernel

private def box36647_11_gram370_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram370_run16.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a97496))).map Grid.toRows)
private def box36647_11_gram370_run24 : Option (Grid 11) := box36647_11_gram370_run24Rows.map Grid.ofRows
private theorem box36647_11_gram370_run24_eq : (box36647_11_gram370_run16.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a97496)) = box36647_11_gram370_run24 := by decide +kernel

private def box36647_11_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram370_run24.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a974969854765421548054))).map Grid.toRows)
private def box36647_11_gram370_run32 : Option (Grid 11) := box36647_11_gram370_run32Rows.map Grid.ofRows
private theorem box36647_11_gram370_run32_eq : (box36647_11_gram370_run24.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a974969854765421548054)) = box36647_11_gram370_run32 := by decide +kernel

private def box36647_11_gram370_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram370_run32.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021))).map Grid.toRows)
private def box36647_11_gram370_run40 : Option (Grid 11) := box36647_11_gram370_run40Rows.map Grid.ofRows
private theorem box36647_11_gram370_run40_eq : (box36647_11_gram370_run32.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021)) = box36647_11_gram370_run40 := by decide +kernel

private def box36647_11_gram370_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram370_run40.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a3855084))).map Grid.toRows)
private def box36647_11_gram370_run48 : Option (Grid 11) := box36647_11_gram370_run48Rows.map Grid.ofRows
private theorem box36647_11_gram370_run48_eq : (box36647_11_gram370_run40.bind (run row36647Orientation.signs 8 0xa08380737082a052a34250428732408132808120821082a94296a3855084)) = box36647_11_gram370_run48 := by decide +kernel

private def box36647_11_gram370_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram370_run48.bind (run row36647Orientation.signs 7 0xa08380737082a052a34250428732))).map Grid.toRows)
private def box36647_11_gram370_run56 : Option (Grid 11) := box36647_11_gram370_run56Rows.map Grid.ofRows
private theorem box36647_11_gram370_run56_eq : (box36647_11_gram370_run48.bind (run row36647Orientation.signs 7 0xa08380737082a052a34250428732)) = box36647_11_gram370_run56 := by decide +kernel

private theorem box36647_11_gram370_run : box36647_11_gram366_right.bind (run row36647Orientation.signs 63 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052a9615061405185a9749642967465a26595649254615450627652605250618230) = box36647_11_gram370_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052a9615061405185a9749642967465a26595649254615450627652605250618230 box36647_11_gram370_run0_eq (run_from_eq row36647Orientation.signs 8 47 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052a9615061405185a9749642967465a265 box36647_11_gram370_run8_eq (run_from_eq row36647Orientation.signs 8 39 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052 box36647_11_gram370_run16_eq (run_from_eq row36647Orientation.signs 8 31 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a97496 box36647_11_gram370_run24_eq (run_from_eq row36647Orientation.signs 8 23 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a974969854765421548054 box36647_11_gram370_run32_eq (run_from_eq row36647Orientation.signs 8 15 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021 box36647_11_gram370_run40_eq (run_from_eq row36647Orientation.signs 8 7 0xa08380737082a052a34250428732408132808120821082a94296a3855084 box36647_11_gram370_run48_eq (box36647_11_gram370_run56_eq)))))))

def box36647_11_gram370 : Tree 11 := .close 63 0xa08380737082a052a34250428732408132808120821082a94296a385508498548754925481548054408140515021812085a982a9749698547654215480544372a452a9614051804185a921a9749642968195769461949254915450626052a9615061405185a9749642967465a26595649254615450627652605250618230
private theorem box36647_11_gram370_checked : box36647_11_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram366_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram370_run (by decide +kernel)

def box36647_11_gram366 : Tree 11 := .split 11 0x425121a9429692a1a96161949854915485a686949564 5 6 (161947168607978) box36647_11_gram367 box36647_11_gram370
private theorem box36647_11_gram366_checked : box36647_11_gram366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram365_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram366_run box36647_11_gram366_left_eq box36647_11_gram366_right_eq box36647_11_gram367_checked box36647_11_gram370_checked

private def box36647_11_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram365_right.bind (run row36647Orientation.signs 5 0x6194915442a698649564))).map Grid.toRows)
private def box36647_11_gram371_run0 : Option (Grid 11) := box36647_11_gram371_run0Rows.map Grid.ofRows
private theorem box36647_11_gram371_run0_eq : (box36647_11_gram365_right.bind (run row36647Orientation.signs 5 0x6194915442a698649564)) = box36647_11_gram371_run0 := by decide +kernel

private theorem box36647_11_gram371_run : box36647_11_gram365_right.bind (run row36647Orientation.signs 5 0x6194915442a698649564) = box36647_11_gram371_run0 :=
  box36647_11_gram371_run0_eq

private def box36647_11_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram371_run0 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram371_left : Option (Grid 11) := box36647_11_gram371_leftRows.map Grid.ofRows
private theorem box36647_11_gram371_left_eq : splitChild? row36647Orientation.signs box36647_11_gram371_run0 0 0 5 6 (161947168607978) false = box36647_11_gram371_left := by decide +kernel

private def box36647_11_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram371_run0 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram371_right : Option (Grid 11) := box36647_11_gram371_rightRows.map Grid.ofRows
private theorem box36647_11_gram371_right_eq : splitChild? row36647Orientation.signs box36647_11_gram371_run0 0 0 5 6 (161947168607978) true = box36647_11_gram371_right := by decide +kernel

private def box36647_11_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram371_left.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9a165985461546152a96140515021215461522165425185a621a6a465a2654265))).map Grid.toRows)
private def box36647_11_gram372_run0 : Option (Grid 11) := box36647_11_gram372_run0Rows.map Grid.ofRows
private theorem box36647_11_gram372_run0_eq : (box36647_11_gram371_left.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9a165985461546152a96140515021215461522165425185a621a6a465a2654265)) = box36647_11_gram372_run0 := by decide +kernel

private def box36647_11_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram372_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9a165985461546152a961405150212154))).map Grid.toRows)
private def box36647_11_gram372_run8 : Option (Grid 11) := box36647_11_gram372_run8Rows.map Grid.ofRows
private theorem box36647_11_gram372_run8_eq : (box36647_11_gram372_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9a165985461546152a961405150212154)) = box36647_11_gram372_run8 := by decide +kernel

private def box36647_11_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram372_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9))).map Grid.toRows)
private def box36647_11_gram372_run16 : Option (Grid 11) := box36647_11_gram372_run16Rows.map Grid.ofRows
private theorem box36647_11_gram372_run16_eq : (box36647_11_gram372_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9)) = box36647_11_gram372_run16 := by decide +kernel

private def box36647_11_gram372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram372_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812050618041812082a99854))).map Grid.toRows)
private def box36647_11_gram372_run24 : Option (Grid 11) := box36647_11_gram372_run24Rows.map Grid.ofRows
private theorem box36647_11_gram372_run24_eq : (box36647_11_gram372_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812050618041812082a99854)) = box36647_11_gram372_run24 := by decide +kernel

private def box36647_11_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram372_run24.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054605250424081))).map Grid.toRows)
private def box36647_11_gram372_run32 : Option (Grid 11) := box36647_11_gram372_run32Rows.map Grid.ofRows
private theorem box36647_11_gram372_run32_eq : (box36647_11_gram372_run24.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054605250424081)) = box36647_11_gram372_run32 := by decide +kernel

private theorem box36647_11_gram372_run : box36647_11_gram371_left.bind (run row36647Orientation.signs 40 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9a165985461546152a96140515021215461522165425185a621a6a465a2654265) = box36647_11_gram372_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9a165985461546152a96140515021215461522165425185a621a6a465a2654265 box36647_11_gram372_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9a165985461546152a961405150212154 box36647_11_gram372_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9 box36647_11_gram372_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a065a0845084805460525042408140518541812050618041812082a99854 box36647_11_gram372_run24_eq (box36647_11_gram372_run32_eq))))

def box36647_11_gram372 : Tree 11 := .close 40 0x40a8a065a0845084805460525042408140518541812050618041812082a9985480546052a96150618041823085a981a9a165985461546152a96140515021215461522165425185a621a6a465a2654265
private theorem box36647_11_gram372_checked : box36647_11_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram371_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram372_run (by decide +kernel)

private def box36647_11_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram371_right.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a9614051502185a94296925421546152429621656194a96492549154425121a6a465a2659564))).map Grid.toRows)
private def box36647_11_gram373_run0 : Option (Grid 11) := box36647_11_gram373_run0Rows.map Grid.ofRows
private theorem box36647_11_gram373_run0_eq : (box36647_11_gram371_right.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a9614051502185a94296925421546152429621656194a96492549154425121a6a465a2659564)) = box36647_11_gram373_run0 := by decide +kernel

private def box36647_11_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram373_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a9614051502185a94296925421546152429621656194))).map Grid.toRows)
private def box36647_11_gram373_run8 : Option (Grid 11) := box36647_11_gram373_run8Rows.map Grid.ofRows
private theorem box36647_11_gram373_run8_eq : (box36647_11_gram373_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a9614051502185a94296925421546152429621656194)) = box36647_11_gram373_run8 := by decide +kernel

private def box36647_11_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram373_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a96140515021))).map Grid.toRows)
private def box36647_11_gram373_run16 : Option (Grid 11) := box36647_11_gram373_run16Rows.map Grid.ofRows
private theorem box36647_11_gram373_run16_eq : (box36647_11_gram373_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a96140515021)) = box36647_11_gram373_run16 := by decide +kernel

private def box36647_11_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram373_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a9))).map Grid.toRows)
private def box36647_11_gram373_run24 : Option (Grid 11) := box36647_11_gram373_run24Rows.map Grid.ofRows
private theorem box36647_11_gram373_run24_eq : (box36647_11_gram373_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a9)) = box36647_11_gram373_run24 := by decide +kernel

private def box36647_11_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram373_run24.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240815061405150218120821085a982a9985421548054))).map Grid.toRows)
private def box36647_11_gram373_run32 : Option (Grid 11) := box36647_11_gram373_run32Rows.map Grid.ofRows
private theorem box36647_11_gram373_run32_eq : (box36647_11_gram373_run24.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240815061405150218120821085a982a9985421548054)) = box36647_11_gram373_run32 := by decide +kernel

private def box36647_11_gram373_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram373_run32.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a05260525042408150614051))).map Grid.toRows)
private def box36647_11_gram373_run40 : Option (Grid 11) := box36647_11_gram373_run40Rows.map Grid.ofRows
private theorem box36647_11_gram373_run40_eq : (box36647_11_gram373_run32.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a05260525042408150614051)) = box36647_11_gram373_run40 := by decide +kernel

private def box36647_11_gram373_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram373_run40.bind (run row36647Orientation.signs 2 0x40a8a065))).map Grid.toRows)
private def box36647_11_gram373_run48 : Option (Grid 11) := box36647_11_gram373_run48Rows.map Grid.ofRows
private theorem box36647_11_gram373_run48_eq : (box36647_11_gram373_run40.bind (run row36647Orientation.signs 2 0x40a8a065)) = box36647_11_gram373_run48 := by decide +kernel

private theorem box36647_11_gram373_run : box36647_11_gram371_right.bind (run row36647Orientation.signs 50 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a9614051502185a94296925421546152429621656194a96492549154425121a6a465a2659564) = box36647_11_gram373_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a9614051502185a94296925421546152429621656194a96492549154425121a6a465a2659564 box36647_11_gram373_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a9614051502185a94296925421546152429621656194 box36647_11_gram373_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a96140515021 box36647_11_gram373_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a9 box36647_11_gram373_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x40a8a065a0845084a0526052504240815061405150218120821085a982a9985421548054 box36647_11_gram373_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8a065a0845084a05260525042408150614051 box36647_11_gram373_run40_eq (box36647_11_gram373_run48_eq))))))

def box36647_11_gram373 : Tree 11 := .close 50 0x40a8a065a0845084a0526052504240815061405150218120821085a982a99854215480546152a961506140518041502185a981a942969854925421546152a9614051502185a94296925421546152429621656194a96492549154425121a6a465a2659564
private theorem box36647_11_gram373_checked : box36647_11_gram373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram371_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram373_run (by decide +kernel)

def box36647_11_gram371 : Tree 11 := .split 5 0x6194915442a698649564 5 6 (161947168607978) box36647_11_gram372 box36647_11_gram373
private theorem box36647_11_gram371_checked : box36647_11_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram365_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram371_run box36647_11_gram371_left_eq box36647_11_gram371_right_eq box36647_11_gram372_checked box36647_11_gram373_checked

def box36647_11_gram365 : Tree 11 := .split 0 0x0 4 6 (-186899799350857) box36647_11_gram366 box36647_11_gram371
private theorem box36647_11_gram365_checked : box36647_11_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram364_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram365_run box36647_11_gram365_left_eq box36647_11_gram365_right_eq box36647_11_gram366_checked box36647_11_gram371_checked

private def box36647_11_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram364_right.bind (run row36647Orientation.signs 8 0x42969254429692544296925442969254429692544296925442969254429692a16194915495644251))).map Grid.toRows)
private def box36647_11_gram374_run0 : Option (Grid 11) := box36647_11_gram374_run0Rows.map Grid.ofRows
private theorem box36647_11_gram374_run0_eq : (box36647_11_gram364_right.bind (run row36647Orientation.signs 8 0x42969254429692544296925442969254429692544296925442969254429692a16194915495644251)) = box36647_11_gram374_run0 := by decide +kernel

private def box36647_11_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram374_run0.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692544296925442969254))).map Grid.toRows)
private def box36647_11_gram374_run8 : Option (Grid 11) := box36647_11_gram374_run8Rows.map Grid.ofRows
private theorem box36647_11_gram374_run8_eq : (box36647_11_gram374_run0.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692544296925442969254)) = box36647_11_gram374_run8 := by decide +kernel

private def box36647_11_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram374_run8.bind (run row36647Orientation.signs 4 0x4296925442969254))).map Grid.toRows)
private def box36647_11_gram374_run16 : Option (Grid 11) := box36647_11_gram374_run16Rows.map Grid.ofRows
private theorem box36647_11_gram374_run16_eq : (box36647_11_gram374_run8.bind (run row36647Orientation.signs 4 0x4296925442969254)) = box36647_11_gram374_run16 := by decide +kernel

private theorem box36647_11_gram374_run : box36647_11_gram364_right.bind (run row36647Orientation.signs 20 0x42969254429692544296925442969254429692544296925442969254429692a16194915495644251) = box36647_11_gram374_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x42969254429692544296925442969254429692544296925442969254429692a16194915495644251 box36647_11_gram374_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x429692544296925442969254429692544296925442969254 box36647_11_gram374_run8_eq (box36647_11_gram374_run16_eq))

private def box36647_11_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram374_run16 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram374_left : Option (Grid 11) := box36647_11_gram374_leftRows.map Grid.ofRows
private theorem box36647_11_gram374_left_eq : splitChild? row36647Orientation.signs box36647_11_gram374_run16 0 0 4 6 (-186899799350857) false = box36647_11_gram374_left := by decide +kernel

private def box36647_11_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram374_run16 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram374_right : Option (Grid 11) := box36647_11_gram374_rightRows.map Grid.ofRows
private theorem box36647_11_gram374_right_eq : splitChild? row36647Orientation.signs box36647_11_gram374_run16 0 0 4 6 (-186899799350857) true = box36647_11_gram374_right := by decide +kernel

private def box36647_11_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram374_left.bind (run row36647Orientation.signs 8 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296985492542154a961425121a9429692549154a96185a642969564865492546154))).map Grid.toRows)
private def box36647_11_gram375_run0 : Option (Grid 11) := box36647_11_gram375_run0Rows.map Grid.ofRows
private theorem box36647_11_gram375_run0_eq : (box36647_11_gram374_left.bind (run row36647Orientation.signs 8 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296985492542154a961425121a9429692549154a96185a642969564865492546154)) = box36647_11_gram375_run0 := by decide +kernel

private def box36647_11_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram375_run0.bind (run row36647Orientation.signs 8 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296985492542154a961425121a942969254))).map Grid.toRows)
private def box36647_11_gram375_run8 : Option (Grid 11) := box36647_11_gram375_run8Rows.map Grid.ofRows
private theorem box36647_11_gram375_run8_eq : (box36647_11_gram375_run0.bind (run row36647Orientation.signs 8 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296985492542154a961425121a942969254)) = box36647_11_gram375_run8 := by decide +kernel

private def box36647_11_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram375_run8.bind (run row36647Orientation.signs 8 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296))).map Grid.toRows)
private def box36647_11_gram375_run16 : Option (Grid 11) := box36647_11_gram375_run16Rows.map Grid.ofRows
private theorem box36647_11_gram375_run16_eq : (box36647_11_gram375_run8.bind (run row36647Orientation.signs 8 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296)) = box36647_11_gram375_run16 := by decide +kernel

private def box36647_11_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram375_run16.bind (run row36647Orientation.signs 8 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152))).map Grid.toRows)
private def box36647_11_gram375_run24 : Option (Grid 11) := box36647_11_gram375_run24Rows.map Grid.ofRows
private theorem box36647_11_gram375_run24_eq : (box36647_11_gram375_run16.bind (run row36647Orientation.signs 8 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152)) = box36647_11_gram375_run24 := by decide +kernel

private def box36647_11_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram375_run24.bind (run row36647Orientation.signs 8 0x50425041408550424085508480545042408140518041502185a98154))).map Grid.toRows)
private def box36647_11_gram375_run32 : Option (Grid 11) := box36647_11_gram375_run32Rows.map Grid.ofRows
private theorem box36647_11_gram375_run32_eq : (box36647_11_gram375_run24.bind (run row36647Orientation.signs 8 0x50425041408550424085508480545042408140518041502185a98154)) = box36647_11_gram375_run32 := by decide +kernel

private def box36647_11_gram375_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram375_run32.bind (run row36647Orientation.signs 6 0x504250414085504240855084))).map Grid.toRows)
private def box36647_11_gram375_run40 : Option (Grid 11) := box36647_11_gram375_run40Rows.map Grid.ofRows
private theorem box36647_11_gram375_run40_eq : (box36647_11_gram375_run32.bind (run row36647Orientation.signs 6 0x504250414085504240855084)) = box36647_11_gram375_run40 := by decide +kernel

private theorem box36647_11_gram375_run : box36647_11_gram374_left.bind (run row36647Orientation.signs 46 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296985492542154a961425121a9429692549154a96185a642969564865492546154) = box36647_11_gram375_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296985492542154a961425121a9429692549154a96185a642969564865492546154 box36647_11_gram375_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296985492542154a961425121a942969254 box36647_11_gram375_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296 box36647_11_gram375_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152 box36647_11_gram375_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x50425041408550424085508480545042408140518041502185a98154 box36647_11_gram375_run32_eq (box36647_11_gram375_run40_eq)))))

def box36647_11_gram375 : Tree 11 := .close 46 0x50425041408550424085508480545042408140518041502185a981542154a961405185a94296985492546152a961429692542154615285a981a94296985492542154a961425121a9429692549154a96185a642969564865492546154
private theorem box36647_11_gram375_checked : box36647_11_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram374_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram375_run (by decide +kernel)

private def box36647_11_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram374_right.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a9429692546152a961425121a94296619492549154a961429661949864956492546154))).map Grid.toRows)
private def box36647_11_gram376_run0 : Option (Grid 11) := box36647_11_gram376_run0Rows.map Grid.ofRows
private theorem box36647_11_gram376_run0_eq : (box36647_11_gram374_right.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a9429692546152a961425121a94296619492549154a961429661949864956492546154)) = box36647_11_gram376_run0 := by decide +kernel

private def box36647_11_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram376_run0.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a9429692546152a961425121a9429661949254))).map Grid.toRows)
private def box36647_11_gram376_run8 : Option (Grid 11) := box36647_11_gram376_run8Rows.map Grid.ofRows
private theorem box36647_11_gram376_run8_eq : (box36647_11_gram376_run0.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a9429692546152a961425121a9429661949254)) = box36647_11_gram376_run8 := by decide +kernel

private def box36647_11_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram376_run8.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a94296))).map Grid.toRows)
private def box36647_11_gram376_run16 : Option (Grid 11) := box36647_11_gram376_run16Rows.map Grid.ofRows
private theorem box36647_11_gram376_run16_eq : (box36647_11_gram376_run8.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a94296)) = box36647_11_gram376_run16 := by decide +kernel

private def box36647_11_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram376_run16.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a9))).map Grid.toRows)
private def box36647_11_gram376_run24 : Option (Grid 11) := box36647_11_gram376_run24Rows.map Grid.ofRows
private theorem box36647_11_gram376_run24_eq : (box36647_11_gram376_run16.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a9)) = box36647_11_gram376_run24 := by decide +kernel

private def box36647_11_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram376_run24.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a9429698549254))).map Grid.toRows)
private def box36647_11_gram376_run32 : Option (Grid 11) := box36647_11_gram376_run32Rows.map Grid.ofRows
private theorem box36647_11_gram376_run32_eq : (box36647_11_gram376_run24.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a9429698549254)) = box36647_11_gram376_run32 := by decide +kernel

private def box36647_11_gram376_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram376_run32.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a9429698549254))).map Grid.toRows)
private def box36647_11_gram376_run40 : Option (Grid 11) := box36647_11_gram376_run40Rows.map Grid.ofRows
private theorem box36647_11_gram376_run40_eq : (box36647_11_gram376_run32.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a9429698549254)) = box36647_11_gram376_run40 := by decide +kernel

private def box36647_11_gram376_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram376_run40.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452))).map Grid.toRows)
private def box36647_11_gram376_run48 : Option (Grid 11) := box36647_11_gram376_run48Rows.map Grid.ofRows
private theorem box36647_11_gram376_run48_eq : (box36647_11_gram376_run40.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452)) = box36647_11_gram376_run48 := by decide +kernel

private def box36647_11_gram376_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram376_run48.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052))).map Grid.toRows)
private def box36647_11_gram376_run56 : Option (Grid 11) := box36647_11_gram376_run56Rows.map Grid.ofRows
private theorem box36647_11_gram376_run56_eq : (box36647_11_gram376_run48.bind (run row36647Orientation.signs 8 0x541040a850a660a5a495a0655084a08360524052)) = box36647_11_gram376_run56 := by decide +kernel

private def box36647_11_gram376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram376_run56.bind (run row36647Orientation.signs 2 0x541040a8))).map Grid.toRows)
private def box36647_11_gram376_run64 : Option (Grid 11) := box36647_11_gram376_run64Rows.map Grid.ofRows
private theorem box36647_11_gram376_run64_eq : (box36647_11_gram376_run56.bind (run row36647Orientation.signs 2 0x541040a8)) = box36647_11_gram376_run64 := by decide +kernel

private theorem box36647_11_gram376_run : box36647_11_gram374_right.bind (run row36647Orientation.signs 66 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a9429692546152a961425121a94296619492549154a961429661949864956492546154) = box36647_11_gram376_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a9429692546152a961425121a94296619492549154a961429661949864956492546154 box36647_11_gram376_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a9429692546152a961425121a9429661949254 box36647_11_gram376_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a94296 box36647_11_gram376_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a9 box36647_11_gram376_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a9429698549254 box36647_11_gram376_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a9429698549254 box36647_11_gram376_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452 box36647_11_gram376_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x541040a850a660a5a495a0655084a08360524052 box36647_11_gram376_run56_eq (box36647_11_gram376_run64_eq))))))))

def box36647_11_gram376 : Tree 11 := .close 66 0x541040a850a660a5a495a0655084a08360524052a3425042a9615041438040855084a452615240818041502185a942969854925481542154a961405185a94296985492546152a961502185a921546152a96181a94296985492542154425185a921a9429692546152a961425121a94296619492549154a961429661949864956492546154
private theorem box36647_11_gram376_checked : box36647_11_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram374_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram376_run (by decide +kernel)

def box36647_11_gram374 : Tree 11 := .split 20 0x42969254429692544296925442969254429692544296925442969254429692a16194915495644251 4 6 (-186899799350857) box36647_11_gram375 box36647_11_gram376
private theorem box36647_11_gram374_checked : box36647_11_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram364_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram374_run box36647_11_gram374_left_eq box36647_11_gram374_right_eq box36647_11_gram375_checked box36647_11_gram376_checked

def box36647_11_gram364 : Tree 11 := .split 5 0xa96485a682a6a4968694 4 5 (37184014893587) box36647_11_gram365 box36647_11_gram374
private theorem box36647_11_gram364_checked : box36647_11_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram363_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram364_run box36647_11_gram364_left_eq box36647_11_gram364_right_eq box36647_11_gram365_checked box36647_11_gram374_checked

private theorem box36647_11_gram377_run : box36647_11_gram363_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram363_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram363_right

private def box36647_11_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram363_right 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram377_left : Option (Grid 11) := box36647_11_gram377_leftRows.map Grid.ofRows
private theorem box36647_11_gram377_left_eq : splitChild? row36647Orientation.signs box36647_11_gram363_right 0 0 4 5 (37184014893587) false = box36647_11_gram377_left := by decide +kernel

private def box36647_11_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram363_right 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram377_right : Option (Grid 11) := box36647_11_gram377_rightRows.map Grid.ofRows
private theorem box36647_11_gram377_right_eq : splitChild? row36647Orientation.signs box36647_11_gram363_right 0 0 4 5 (37184014893587) true = box36647_11_gram377_right := by decide +kernel

private def box36647_11_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram377_left.bind (run row36647Orientation.signs 3 0x615291549564))).map Grid.toRows)
private def box36647_11_gram378_run0 : Option (Grid 11) := box36647_11_gram378_run0Rows.map Grid.ofRows
private theorem box36647_11_gram378_run0_eq : (box36647_11_gram377_left.bind (run row36647Orientation.signs 3 0x615291549564)) = box36647_11_gram378_run0 := by decide +kernel

private theorem box36647_11_gram378_run : box36647_11_gram377_left.bind (run row36647Orientation.signs 3 0x615291549564) = box36647_11_gram378_run0 :=
  box36647_11_gram378_run0_eq

private def box36647_11_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram378_run0 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram378_left : Option (Grid 11) := box36647_11_gram378_leftRows.map Grid.ofRows
private theorem box36647_11_gram378_left_eq : splitChild? row36647Orientation.signs box36647_11_gram378_run0 0 0 4 6 (-161947168607979) false = box36647_11_gram378_left := by decide +kernel

private def box36647_11_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram378_run0 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram378_right : Option (Grid 11) := box36647_11_gram378_rightRows.map Grid.ofRows
private theorem box36647_11_gram378_right_eq : splitChild? row36647Orientation.signs box36647_11_gram378_run0 0 0 4 6 (-161947168607979) true = box36647_11_gram378_right := by decide +kernel

private def box36647_11_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram378_left.bind (run row36647Orientation.signs 8 0x42a621a661949154615282a621a6a4968694619498649564))).map Grid.toRows)
private def box36647_11_gram379_run0 : Option (Grid 11) := box36647_11_gram379_run0Rows.map Grid.ofRows
private theorem box36647_11_gram379_run0_eq : (box36647_11_gram378_left.bind (run row36647Orientation.signs 8 0x42a621a661949154615282a621a6a4968694619498649564)) = box36647_11_gram379_run0 := by decide +kernel

private def box36647_11_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram379_run0.bind (run row36647Orientation.signs 4 0x42a621a661949154))).map Grid.toRows)
private def box36647_11_gram379_run8 : Option (Grid 11) := box36647_11_gram379_run8Rows.map Grid.ofRows
private theorem box36647_11_gram379_run8_eq : (box36647_11_gram379_run0.bind (run row36647Orientation.signs 4 0x42a621a661949154)) = box36647_11_gram379_run8 := by decide +kernel

private theorem box36647_11_gram379_run : box36647_11_gram378_left.bind (run row36647Orientation.signs 12 0x42a621a661949154615282a621a6a4968694619498649564) = box36647_11_gram379_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x42a621a661949154615282a621a6a4968694619498649564 box36647_11_gram379_run0_eq (box36647_11_gram379_run8_eq)

private def box36647_11_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram379_run8 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram379_left : Option (Grid 11) := box36647_11_gram379_leftRows.map Grid.ofRows
private theorem box36647_11_gram379_left_eq : splitChild? row36647Orientation.signs box36647_11_gram379_run8 0 0 5 6 (161947168607978) false = box36647_11_gram379_left := by decide +kernel

private def box36647_11_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram379_run8 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram379_right : Option (Grid 11) := box36647_11_gram379_rightRows.map Grid.ofRows
private theorem box36647_11_gram379_right_eq : splitChild? row36647Orientation.signs box36647_11_gram379_run8 0 0 5 6 (161947168607978) true = box36647_11_gram379_right := by decide +kernel

private def box36647_11_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram379_left.bind (run row36647Orientation.signs 8 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a9649564916491542154a452645261526052425140515021a465a2654265216595646154a0626052))).map Grid.toRows)
private def box36647_11_gram380_run0 : Option (Grid 11) := box36647_11_gram380_run0Rows.map Grid.ofRows
private theorem box36647_11_gram380_run0_eq : (box36647_11_gram379_left.bind (run row36647Orientation.signs 8 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a9649564916491542154a452645261526052425140515021a465a2654265216595646154a0626052)) = box36647_11_gram380_run0 := by decide +kernel

private def box36647_11_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram380_run0.bind (run row36647Orientation.signs 8 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a9649564916491542154a452645261526052425140515021))).map Grid.toRows)
private def box36647_11_gram380_run8 : Option (Grid 11) := box36647_11_gram380_run8Rows.map Grid.ofRows
private theorem box36647_11_gram380_run8_eq : (box36647_11_gram380_run0.bind (run row36647Orientation.signs 8 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a9649564916491542154a452645261526052425140515021)) = box36647_11_gram380_run8 := by decide +kernel

private def box36647_11_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram380_run8.bind (run row36647Orientation.signs 8 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a964956491649154))).map Grid.toRows)
private def box36647_11_gram380_run16 : Option (Grid 11) := box36647_11_gram380_run16Rows.map Grid.ofRows
private theorem box36647_11_gram380_run16_eq : (box36647_11_gram380_run8.bind (run row36647Orientation.signs 8 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a964956491649154)) = box36647_11_gram380_run16 := by decide +kernel

private def box36647_11_gram380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram380_run16.bind (run row36647Orientation.signs 8 0xa0989854a083a342a9619061954190418041a021602185a9))).map Grid.toRows)
private def box36647_11_gram380_run24 : Option (Grid 11) := box36647_11_gram380_run24Rows.map Grid.ofRows
private theorem box36647_11_gram380_run24_eq : (box36647_11_gram380_run16.bind (run row36647Orientation.signs 8 0xa0989854a083a342a9619061954190418041a021602185a9)) = box36647_11_gram380_run24 := by decide +kernel

private def box36647_11_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram380_run24.bind (run row36647Orientation.signs 4 0xa0989854a083a342))).map Grid.toRows)
private def box36647_11_gram380_run32 : Option (Grid 11) := box36647_11_gram380_run32Rows.map Grid.ofRows
private theorem box36647_11_gram380_run32_eq : (box36647_11_gram380_run24.bind (run row36647Orientation.signs 4 0xa0989854a083a342)) = box36647_11_gram380_run32 := by decide +kernel

private theorem box36647_11_gram380_run : box36647_11_gram379_left.bind (run row36647Orientation.signs 36 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a9649564916491542154a452645261526052425140515021a465a2654265216595646154a0626052) = box36647_11_gram380_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a9649564916491542154a452645261526052425140515021a465a2654265216595646154a0626052 box36647_11_gram380_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a9649564916491542154a452645261526052425140515021 box36647_11_gram380_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a964956491649154 box36647_11_gram380_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa0989854a083a342a9619061954190418041a021602185a9 box36647_11_gram380_run24_eq (box36647_11_gram380_run32_eq))))

def box36647_11_gram380 : Tree 11 := .close 36 0xa0989854a083a342a9619061954190418041a021602185a943a885a681a6a165a9649564916491542154a452645261526052425140515021a465a2654265216595646154a0626052
private theorem box36647_11_gram380_checked : box36647_11_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram379_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram380_run (by decide +kernel)

private def box36647_11_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram379_right.bind (run row36647Orientation.signs 8 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a942966194a9649854925491542154a4526152a052425185a6a265426521659564))).map Grid.toRows)
private def box36647_11_gram381_run0 : Option (Grid 11) := box36647_11_gram381_run0Rows.map Grid.ofRows
private theorem box36647_11_gram381_run0_eq : (box36647_11_gram379_right.bind (run row36647Orientation.signs 8 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a942966194a9649854925491542154a4526152a052425185a6a265426521659564)) = box36647_11_gram381_run0 := by decide +kernel

private def box36647_11_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram381_run0.bind (run row36647Orientation.signs 8 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a942966194a9649854925491542154a452))).map Grid.toRows)
private def box36647_11_gram381_run8 : Option (Grid 11) := box36647_11_gram381_run8Rows.map Grid.ofRows
private theorem box36647_11_gram381_run8_eq : (box36647_11_gram381_run0.bind (run row36647Orientation.signs 8 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a942966194a9649854925491542154a452)) = box36647_11_gram381_run8 := by decide +kernel

private def box36647_11_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram381_run8.bind (run row36647Orientation.signs 8 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a9))).map Grid.toRows)
private def box36647_11_gram381_run16 : Option (Grid 11) := box36647_11_gram381_run16Rows.map Grid.ofRows
private theorem box36647_11_gram381_run16_eq : (box36647_11_gram381_run8.bind (run row36647Orientation.signs 8 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a9)) = box36647_11_gram381_run16 := by decide +kernel

private def box36647_11_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram381_run16.bind (run row36647Orientation.signs 8 0x81408120821082a940a8a961a0618041a02181a9a1659854))).map Grid.toRows)
private def box36647_11_gram381_run24 : Option (Grid 11) := box36647_11_gram381_run24Rows.map Grid.ofRows
private theorem box36647_11_gram381_run24_eq : (box36647_11_gram381_run16.bind (run row36647Orientation.signs 8 0x81408120821082a940a8a961a0618041a02181a9a1659854)) = box36647_11_gram381_run24 := by decide +kernel

private def box36647_11_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram381_run24.bind (run row36647Orientation.signs 4 0x81408120821082a9))).map Grid.toRows)
private def box36647_11_gram381_run32 : Option (Grid 11) := box36647_11_gram381_run32Rows.map Grid.ofRows
private theorem box36647_11_gram381_run32_eq : (box36647_11_gram381_run24.bind (run row36647Orientation.signs 4 0x81408120821082a9)) = box36647_11_gram381_run32 := by decide +kernel

private theorem box36647_11_gram381_run : box36647_11_gram379_right.bind (run row36647Orientation.signs 36 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a942966194a9649854925491542154a4526152a052425185a6a265426521659564) = box36647_11_gram381_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a942966194a9649854925491542154a4526152a052425185a6a265426521659564 box36647_11_gram381_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a942966194a9649854925491542154a452 box36647_11_gram381_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a9 box36647_11_gram381_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x81408120821082a940a8a961a0618041a02181a9a1659854 box36647_11_gram381_run24_eq (box36647_11_gram381_run32_eq))))

def box36647_11_gram381 : Tree 11 := .close 36 0x81408120821082a940a8a961a0618041a02181a9a165985461542154a4526152a9614051502185a942966194a9649854925491542154a4526152a052425185a6a265426521659564
private theorem box36647_11_gram381_checked : box36647_11_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram379_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram381_run (by decide +kernel)

def box36647_11_gram379 : Tree 11 := .split 12 0x42a621a661949154615282a621a6a4968694619498649564 5 6 (161947168607978) box36647_11_gram380 box36647_11_gram381
private theorem box36647_11_gram379_checked : box36647_11_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram378_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram379_run box36647_11_gram379_left_eq box36647_11_gram379_right_eq box36647_11_gram380_checked box36647_11_gram381_checked

private def box36647_11_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram378_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142652165619491546542425142a621a6a46561949564))).map Grid.toRows)
private def box36647_11_gram382_run0 : Option (Grid 11) := box36647_11_gram382_run0Rows.map Grid.ofRows
private theorem box36647_11_gram382_run0_eq : (box36647_11_gram378_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142652165619491546542425142a621a6a46561949564)) = box36647_11_gram382_run0 := by decide +kernel

private def box36647_11_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram382_run0.bind (run row36647Orientation.signs 8 0x61545462615265424251426521656194))).map Grid.toRows)
private def box36647_11_gram382_run8 : Option (Grid 11) := box36647_11_gram382_run8Rows.map Grid.ofRows
private theorem box36647_11_gram382_run8_eq : (box36647_11_gram382_run0.bind (run row36647Orientation.signs 8 0x61545462615265424251426521656194)) = box36647_11_gram382_run8 := by decide +kernel

private theorem box36647_11_gram382_run : box36647_11_gram378_right.bind (run row36647Orientation.signs 16 0x6154546261526542425142652165619491546542425142a621a6a46561949564) = box36647_11_gram382_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6154546261526542425142652165619491546542425142a621a6a46561949564 box36647_11_gram382_run0_eq (box36647_11_gram382_run8_eq)

def box36647_11_gram382 : Tree 11 := .close 16 0x6154546261526542425142652165619491546542425142a621a6a46561949564
private theorem box36647_11_gram382_checked : box36647_11_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram378_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram382_run (by decide +kernel)

def box36647_11_gram378 : Tree 11 := .split 3 0x615291549564 4 6 (-161947168607979) box36647_11_gram379 box36647_11_gram382
private theorem box36647_11_gram378_checked : box36647_11_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram377_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram378_run box36647_11_gram378_left_eq box36647_11_gram378_right_eq box36647_11_gram379_checked box36647_11_gram382_checked

private def box36647_11_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram377_right.bind (run row36647Orientation.signs 3 0x615291549564))).map Grid.toRows)
private def box36647_11_gram383_run0 : Option (Grid 11) := box36647_11_gram383_run0Rows.map Grid.ofRows
private theorem box36647_11_gram383_run0_eq : (box36647_11_gram377_right.bind (run row36647Orientation.signs 3 0x615291549564)) = box36647_11_gram383_run0 := by decide +kernel

private theorem box36647_11_gram383_run : box36647_11_gram377_right.bind (run row36647Orientation.signs 3 0x615291549564) = box36647_11_gram383_run0 :=
  box36647_11_gram383_run0_eq

private def box36647_11_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram383_run0 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram383_left : Option (Grid 11) := box36647_11_gram383_leftRows.map Grid.ofRows
private theorem box36647_11_gram383_left_eq : splitChild? row36647Orientation.signs box36647_11_gram383_run0 0 0 4 6 (-161947168607979) false = box36647_11_gram383_left := by decide +kernel

private def box36647_11_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram383_run0 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram383_right : Option (Grid 11) := box36647_11_gram383_rightRows.map Grid.ofRows
private theorem box36647_11_gram383_right_eq : splitChild? row36647Orientation.signs box36647_11_gram383_run0 0 0 4 6 (-161947168607979) true = box36647_11_gram383_right := by decide +kernel

private def box36647_11_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram383_left.bind (run row36647Orientation.signs 8 0x508480544051502185a9985421549562a96185a94296926461524296925421548542a961425182a921a94296615292a1a96121a66194a9649864915482a695648654))).map Grid.toRows)
private def box36647_11_gram384_run0 : Option (Grid 11) := box36647_11_gram384_run0Rows.map Grid.ofRows
private theorem box36647_11_gram384_run0_eq : (box36647_11_gram383_left.bind (run row36647Orientation.signs 8 0x508480544051502185a9985421549562a96185a94296926461524296925421548542a961425182a921a94296615292a1a96121a66194a9649864915482a695648654)) = box36647_11_gram384_run0 := by decide +kernel

private def box36647_11_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram384_run0.bind (run row36647Orientation.signs 8 0x508480544051502185a9985421549562a96185a94296926461524296925421548542a961425182a921a94296615292a1a961))).map Grid.toRows)
private def box36647_11_gram384_run8 : Option (Grid 11) := box36647_11_gram384_run8Rows.map Grid.ofRows
private theorem box36647_11_gram384_run8_eq : (box36647_11_gram384_run0.bind (run row36647Orientation.signs 8 0x508480544051502185a9985421549562a96185a94296926461524296925421548542a961425182a921a94296615292a1a961)) = box36647_11_gram384_run8 := by decide +kernel

private def box36647_11_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram384_run8.bind (run row36647Orientation.signs 8 0x508480544051502185a9985421549562a96185a94296926461524296925421548542))).map Grid.toRows)
private def box36647_11_gram384_run16 : Option (Grid 11) := box36647_11_gram384_run16Rows.map Grid.ofRows
private theorem box36647_11_gram384_run16_eq : (box36647_11_gram384_run8.bind (run row36647Orientation.signs 8 0x508480544051502185a9985421549562a96185a94296926461524296925421548542)) = box36647_11_gram384_run16 := by decide +kernel

private def box36647_11_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram384_run16.bind (run row36647Orientation.signs 8 0x508480544051502185a9985421549562a961))).map Grid.toRows)
private def box36647_11_gram384_run24 : Option (Grid 11) := box36647_11_gram384_run24Rows.map Grid.ofRows
private theorem box36647_11_gram384_run24_eq : (box36647_11_gram384_run16.bind (run row36647Orientation.signs 8 0x508480544051502185a9985421549562a961)) = box36647_11_gram384_run24 := by decide +kernel

private def box36647_11_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram384_run24.bind (run row36647Orientation.signs 1 0x5084))).map Grid.toRows)
private def box36647_11_gram384_run32 : Option (Grid 11) := box36647_11_gram384_run32Rows.map Grid.ofRows
private theorem box36647_11_gram384_run32_eq : (box36647_11_gram384_run24.bind (run row36647Orientation.signs 1 0x5084)) = box36647_11_gram384_run32 := by decide +kernel

private theorem box36647_11_gram384_run : box36647_11_gram383_left.bind (run row36647Orientation.signs 33 0x508480544051502185a9985421549562a96185a94296926461524296925421548542a961425182a921a94296615292a1a96121a66194a9649864915482a695648654) = box36647_11_gram384_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x508480544051502185a9985421549562a96185a94296926461524296925421548542a961425182a921a94296615292a1a96121a66194a9649864915482a695648654 box36647_11_gram384_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x508480544051502185a9985421549562a96185a94296926461524296925421548542a961425182a921a94296615292a1a961 box36647_11_gram384_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x508480544051502185a9985421549562a96185a94296926461524296925421548542 box36647_11_gram384_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x508480544051502185a9985421549562a961 box36647_11_gram384_run24_eq (box36647_11_gram384_run32_eq))))

def box36647_11_gram384 : Tree 11 := .close 33 0x508480544051502185a9985421549562a96185a94296926461524296925421548542a961425182a921a94296615292a1a96121a66194a9649864915482a695648654
private theorem box36647_11_gram384_checked : box36647_11_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram383_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram384_run (by decide +kernel)

private def box36647_11_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram383_right.bind (run row36647Orientation.signs 8 0x6254546265424251429621656194925491546152425142a621a6a46561949564))).map Grid.toRows)
private def box36647_11_gram385_run0 : Option (Grid 11) := box36647_11_gram385_run0Rows.map Grid.ofRows
private theorem box36647_11_gram385_run0_eq : (box36647_11_gram383_right.bind (run row36647Orientation.signs 8 0x6254546265424251429621656194925491546152425142a621a6a46561949564)) = box36647_11_gram385_run0 := by decide +kernel

private def box36647_11_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram385_run0.bind (run row36647Orientation.signs 8 0x62545462654242514296216561949254))).map Grid.toRows)
private def box36647_11_gram385_run8 : Option (Grid 11) := box36647_11_gram385_run8Rows.map Grid.ofRows
private theorem box36647_11_gram385_run8_eq : (box36647_11_gram385_run0.bind (run row36647Orientation.signs 8 0x62545462654242514296216561949254)) = box36647_11_gram385_run8 := by decide +kernel

private theorem box36647_11_gram385_run : box36647_11_gram383_right.bind (run row36647Orientation.signs 16 0x6254546265424251429621656194925491546152425142a621a6a46561949564) = box36647_11_gram385_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6254546265424251429621656194925491546152425142a621a6a46561949564 box36647_11_gram385_run0_eq (box36647_11_gram385_run8_eq)

def box36647_11_gram385 : Tree 11 := .close 16 0x6254546265424251429621656194925491546152425142a621a6a46561949564
private theorem box36647_11_gram385_checked : box36647_11_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram383_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram385_run (by decide +kernel)

def box36647_11_gram383 : Tree 11 := .split 3 0x615291549564 4 6 (-161947168607979) box36647_11_gram384 box36647_11_gram385
private theorem box36647_11_gram383_checked : box36647_11_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram377_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram383_run box36647_11_gram383_left_eq box36647_11_gram383_right_eq box36647_11_gram384_checked box36647_11_gram385_checked

def box36647_11_gram377 : Tree 11 := .split 0 0x0 4 5 (37184014893587) box36647_11_gram378 box36647_11_gram383
private theorem box36647_11_gram377_checked : box36647_11_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram363_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram377_run box36647_11_gram377_left_eq box36647_11_gram377_right_eq box36647_11_gram378_checked box36647_11_gram383_checked

def box36647_11_gram363 : Tree 11 := .split 0 0x0 4 6 (-174423483979418) box36647_11_gram364 box36647_11_gram377
theorem box36647_11_gram363_checked : box36647_11_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram323_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram363_run box36647_11_gram363_left_eq box36647_11_gram363_right_eq box36647_11_gram364_checked box36647_11_gram377_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
