module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds

/-! # Gram checks for row 22839 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram13_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_12_gram14_run0 : Option (Grid 12) := box22839_12_gram14_run0Rows.map Grid.ofRows
private theorem box22839_12_gram14_run0_eq : (box22839_12_gram13_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_12_gram14_run0 := by decide +kernel

private theorem box22839_12_gram14_run : box22839_12_gram13_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_12_gram14_run0 :=
  box22839_12_gram14_run0_eq

private def box22839_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram14_run0 0 0 0 5 (191504010354591) false).map Grid.toRows)
private def box22839_12_gram14_left : Option (Grid 12) := box22839_12_gram14_leftRows.map Grid.ofRows
private theorem box22839_12_gram14_left_eq : splitChild? row22839Orientation.signs box22839_12_gram14_run0 0 0 0 5 (191504010354591) false = box22839_12_gram14_left := by decide +kernel

private def box22839_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram14_run0 0 0 0 5 (191504010354591) true).map Grid.toRows)
private def box22839_12_gram14_right : Option (Grid 12) := box22839_12_gram14_rightRows.map Grid.ofRows
private theorem box22839_12_gram14_right_eq : splitChild? row22839Orientation.signs box22839_12_gram14_run0 0 0 0 5 (191504010354591) true = box22839_12_gram14_right := by decide +kernel

private def box22839_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram14_left.bind (run row22839Orientation.signs 27 0xa57475326490b4603210b065b0546052b460654021303210b054b0626052654021303210b26564906540605273514051215065405310))).map Grid.toRows)
private def box22839_12_gram15_run0 : Option (Grid 12) := box22839_12_gram15_run0Rows.map Grid.ofRows
private theorem box22839_12_gram15_run0_eq : (box22839_12_gram14_left.bind (run row22839Orientation.signs 27 0xa57475326490b4603210b065b0546052b460654021303210b054b0626052654021303210b26564906540605273514051215065405310)) = box22839_12_gram15_run0 := by decide +kernel

private theorem box22839_12_gram15_run : box22839_12_gram14_left.bind (run row22839Orientation.signs 27 0xa57475326490b4603210b065b0546052b460654021303210b054b0626052654021303210b26564906540605273514051215065405310) = box22839_12_gram15_run0 :=
  box22839_12_gram15_run0_eq

private def box22839_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram15_run0 0 0 4 5 (83044480957339) false).map Grid.toRows)
private def box22839_12_gram15_left : Option (Grid 12) := box22839_12_gram15_leftRows.map Grid.ofRows
private theorem box22839_12_gram15_left_eq : splitChild? row22839Orientation.signs box22839_12_gram15_run0 0 0 4 5 (83044480957339) false = box22839_12_gram15_left := by decide +kernel

private def box22839_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram15_run0 0 0 4 5 (83044480957339) true).map Grid.toRows)
private def box22839_12_gram15_right : Option (Grid 12) := box22839_12_gram15_rightRows.map Grid.ofRows
private theorem box22839_12_gram15_right_eq : splitChild? row22839Orientation.signs box22839_12_gram15_run0 0 0 4 5 (83044480957339) true = box22839_12_gram15_right := by decide +kernel

private def box22839_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram15_left.bind (run row22839Orientation.signs 4 0x54baa574b460b054))).map Grid.toRows)
private def box22839_12_gram16_run0 : Option (Grid 12) := box22839_12_gram16_run0Rows.map Grid.ofRows
private theorem box22839_12_gram16_run0_eq : (box22839_12_gram15_left.bind (run row22839Orientation.signs 4 0x54baa574b460b054)) = box22839_12_gram16_run0 := by decide +kernel

private theorem box22839_12_gram16_run : box22839_12_gram15_left.bind (run row22839Orientation.signs 4 0x54baa574b460b054) = box22839_12_gram16_run0 :=
  box22839_12_gram16_run0_eq

def box22839_12_gram16 : Tree 12 := .close 4 0x54baa574b460b054
private theorem box22839_12_gram16_checked : box22839_12_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram16_run (by decide +kernel)

private def box22839_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram15_right.bind (run row22839Orientation.signs 11 0x54baa5b6a6b5b460a6406540a574b054a054a0434051))).map Grid.toRows)
private def box22839_12_gram17_run0 : Option (Grid 12) := box22839_12_gram17_run0Rows.map Grid.ofRows
private theorem box22839_12_gram17_run0_eq : (box22839_12_gram15_right.bind (run row22839Orientation.signs 11 0x54baa5b6a6b5b460a6406540a574b054a054a0434051)) = box22839_12_gram17_run0 := by decide +kernel

private theorem box22839_12_gram17_run : box22839_12_gram15_right.bind (run row22839Orientation.signs 11 0x54baa5b6a6b5b460a6406540a574b054a054a0434051) = box22839_12_gram17_run0 :=
  box22839_12_gram17_run0_eq

def box22839_12_gram17 : Tree 12 := .close 11 0x54baa5b6a6b5b460a6406540a574b054a054a0434051
private theorem box22839_12_gram17_checked : box22839_12_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram17_run (by decide +kernel)

def box22839_12_gram15 : Tree 12 := .split 27 0xa57475326490b4603210b065b0546052b460654021303210b054b0626052654021303210b26564906540605273514051215065405310 4 5 (83044480957339) box22839_12_gram16 box22839_12_gram17
private theorem box22839_12_gram15_checked : box22839_12_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram15_run box22839_12_gram15_left_eq box22839_12_gram15_right_eq box22839_12_gram16_checked box22839_12_gram17_checked

private def box22839_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram14_right.bind (run row22839Orientation.signs 9 0x753232102153649032102153405121505310))).map Grid.toRows)
private def box22839_12_gram18_run0 : Option (Grid 12) := box22839_12_gram18_run0Rows.map Grid.ofRows
private theorem box22839_12_gram18_run0_eq : (box22839_12_gram14_right.bind (run row22839Orientation.signs 9 0x753232102153649032102153405121505310)) = box22839_12_gram18_run0 := by decide +kernel

private theorem box22839_12_gram18_run : box22839_12_gram14_right.bind (run row22839Orientation.signs 9 0x753232102153649032102153405121505310) = box22839_12_gram18_run0 :=
  box22839_12_gram18_run0_eq

private def box22839_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram18_run0 0 0 4 5 (83044480957339) false).map Grid.toRows)
private def box22839_12_gram18_left : Option (Grid 12) := box22839_12_gram18_leftRows.map Grid.ofRows
private theorem box22839_12_gram18_left_eq : splitChild? row22839Orientation.signs box22839_12_gram18_run0 0 0 4 5 (83044480957339) false = box22839_12_gram18_left := by decide +kernel

private def box22839_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram18_run0 0 0 4 5 (83044480957339) true).map Grid.toRows)
private def box22839_12_gram18_right : Option (Grid 12) := box22839_12_gram18_rightRows.map Grid.ofRows
private theorem box22839_12_gram18_right_eq : splitChild? row22839Orientation.signs box22839_12_gram18_run0 0 0 4 5 (83044480957339) true = box22839_12_gram18_right := by decide +kernel

private def box22839_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram18_left.bind (run row22839Orientation.signs 32 0x54baa5b6a6b5b460b054b460a5b6a6b5b4a5b054b0626540a5b6a6b5b4a5b265a5746490a6406540a0546052753264906540a5747354a0436052435140516540))).map Grid.toRows)
private def box22839_12_gram19_run0 : Option (Grid 12) := box22839_12_gram19_run0Rows.map Grid.ofRows
private theorem box22839_12_gram19_run0_eq : (box22839_12_gram18_left.bind (run row22839Orientation.signs 32 0x54baa5b6a6b5b460b054b460a5b6a6b5b4a5b054b0626540a5b6a6b5b4a5b265a5746490a6406540a0546052753264906540a5747354a0436052435140516540)) = box22839_12_gram19_run0 := by decide +kernel

private theorem box22839_12_gram19_run : box22839_12_gram18_left.bind (run row22839Orientation.signs 32 0x54baa5b6a6b5b460b054b460a5b6a6b5b4a5b054b0626540a5b6a6b5b4a5b265a5746490a6406540a0546052753264906540a5747354a0436052435140516540) = box22839_12_gram19_run0 :=
  box22839_12_gram19_run0_eq

def box22839_12_gram19 : Tree 12 := .close 32 0x54baa5b6a6b5b460b054b460a5b6a6b5b4a5b054b0626540a5b6a6b5b4a5b265a5746490a6406540a0546052753264906540a5747354a0436052435140516540
private theorem box22839_12_gram19_checked : box22839_12_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram19_run (by decide +kernel)

private def box22839_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram18_right.bind (run row22839Orientation.signs 5 0x649060526540a5744051))).map Grid.toRows)
private def box22839_12_gram20_run0 : Option (Grid 12) := box22839_12_gram20_run0Rows.map Grid.ofRows
private theorem box22839_12_gram20_run0_eq : (box22839_12_gram18_right.bind (run row22839Orientation.signs 5 0x649060526540a5744051)) = box22839_12_gram20_run0 := by decide +kernel

private theorem box22839_12_gram20_run : box22839_12_gram18_right.bind (run row22839Orientation.signs 5 0x649060526540a5744051) = box22839_12_gram20_run0 :=
  box22839_12_gram20_run0_eq

private def box22839_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram20_run0 0 0 0 5 (200047280141615) false).map Grid.toRows)
private def box22839_12_gram20_left : Option (Grid 12) := box22839_12_gram20_leftRows.map Grid.ofRows
private theorem box22839_12_gram20_left_eq : splitChild? row22839Orientation.signs box22839_12_gram20_run0 0 0 0 5 (200047280141615) false = box22839_12_gram20_left := by decide +kernel

private def box22839_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram20_run0 0 0 0 5 (200047280141615) true).map Grid.toRows)
private def box22839_12_gram20_right : Option (Grid 12) := box22839_12_gram20_rightRows.map Grid.ofRows
private theorem box22839_12_gram20_right_eq : splitChild? row22839Orientation.signs box22839_12_gram20_run0 0 0 0 5 (200047280141615) true = box22839_12_gram20_right := by decide +kernel

private def box22839_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram20_left.bind (run row22839Orientation.signs 15 0x54bab460b054b0626490b4a5b265a5746052753273514051325065405310))).map Grid.toRows)
private def box22839_12_gram21_run0 : Option (Grid 12) := box22839_12_gram21_run0Rows.map Grid.ofRows
private theorem box22839_12_gram21_run0_eq : (box22839_12_gram20_left.bind (run row22839Orientation.signs 15 0x54bab460b054b0626490b4a5b265a5746052753273514051325065405310)) = box22839_12_gram21_run0 := by decide +kernel

private theorem box22839_12_gram21_run : box22839_12_gram20_left.bind (run row22839Orientation.signs 15 0x54bab460b054b0626490b4a5b265a5746052753273514051325065405310) = box22839_12_gram21_run0 :=
  box22839_12_gram21_run0_eq

def box22839_12_gram21 : Tree 12 := .close 15 0x54bab460b054b0626490b4a5b265a5746052753273514051325065405310
private theorem box22839_12_gram21_checked : box22839_12_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram21_run (by decide +kernel)

private def box22839_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram20_right.bind (run row22839Orientation.signs 32 0x4365639464936352645065baa5b6a6b56052a640654065baa5b6a6b5a574a054605275326490a64065403210a5b6a6b5a574a0542153605275326490a64065403210a574a0542153a04360527532435140513250215065405310))).map Grid.toRows)
private def box22839_12_gram22_run0 : Option (Grid 12) := box22839_12_gram22_run0Rows.map Grid.ofRows
private theorem box22839_12_gram22_run0_eq : (box22839_12_gram20_right.bind (run row22839Orientation.signs 32 0x4365639464936352645065baa5b6a6b56052a640654065baa5b6a6b5a574a054605275326490a64065403210a5b6a6b5a574a0542153605275326490a64065403210a574a0542153a04360527532435140513250215065405310)) = box22839_12_gram22_run0 := by decide +kernel

private def box22839_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram22_run0.bind (run row22839Orientation.signs 13 0x4365639464936352645065baa5b6a6b56052a640654065baa5b6))).map Grid.toRows)
private def box22839_12_gram22_run32 : Option (Grid 12) := box22839_12_gram22_run32Rows.map Grid.ofRows
private theorem box22839_12_gram22_run32_eq : (box22839_12_gram22_run0.bind (run row22839Orientation.signs 13 0x4365639464936352645065baa5b6a6b56052a640654065baa5b6)) = box22839_12_gram22_run32 := by decide +kernel

private theorem box22839_12_gram22_run : box22839_12_gram20_right.bind (run row22839Orientation.signs 45 0x4365639464936352645065baa5b6a6b56052a640654065baa5b6a6b5a574a054605275326490a64065403210a5b6a6b5a574a0542153605275326490a64065403210a574a0542153a04360527532435140513250215065405310) = box22839_12_gram22_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x4365639464936352645065baa5b6a6b56052a640654065baa5b6a6b5a574a054605275326490a64065403210a5b6a6b5a574a0542153605275326490a64065403210a574a0542153a04360527532435140513250215065405310 box22839_12_gram22_run0_eq (box22839_12_gram22_run32_eq)

def box22839_12_gram22 : Tree 12 := .close 45 0x4365639464936352645065baa5b6a6b56052a640654065baa5b6a6b5a574a054605275326490a64065403210a5b6a6b5a574a0542153605275326490a64065403210a574a0542153a04360527532435140513250215065405310
private theorem box22839_12_gram22_checked : box22839_12_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram22_run (by decide +kernel)

def box22839_12_gram20 : Tree 12 := .split 5 0x649060526540a5744051 0 5 (200047280141615) box22839_12_gram21 box22839_12_gram22
private theorem box22839_12_gram20_checked : box22839_12_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram20_run box22839_12_gram20_left_eq box22839_12_gram20_right_eq box22839_12_gram21_checked box22839_12_gram22_checked

def box22839_12_gram18 : Tree 12 := .split 9 0x753232102153649032102153405121505310 4 5 (83044480957339) box22839_12_gram19 box22839_12_gram20
private theorem box22839_12_gram18_checked : box22839_12_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram18_run box22839_12_gram18_left_eq box22839_12_gram18_right_eq box22839_12_gram19_checked box22839_12_gram20_checked

def box22839_12_gram14 : Tree 12 := .split 2 0xa7434351 0 5 (191504010354591) box22839_12_gram15 box22839_12_gram18
theorem box22839_12_gram14_checked : box22839_12_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram14_run box22839_12_gram14_left_eq box22839_12_gram14_right_eq box22839_12_gram15_checked box22839_12_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
