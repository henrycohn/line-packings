module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15.Bounds

/-! # Gram checks for row 21932 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram16_left.bind (run row21932Orientation.signs 1 0x4372))).map Grid.toRows)
private def box21932_15_gram17_run0 : Option (Grid 12) := box21932_15_gram17_run0Rows.map Grid.ofRows
private theorem box21932_15_gram17_run0_eq : (box21932_15_gram16_left.bind (run row21932Orientation.signs 1 0x4372)) = box21932_15_gram17_run0 := by decide +kernel

private theorem box21932_15_gram17_run : box21932_15_gram16_left.bind (run row21932Orientation.signs 1 0x4372) = box21932_15_gram17_run0 :=
  box21932_15_gram17_run0_eq

private def box21932_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram17_run0 0 0 1 2 (73438564056865) false).map Grid.toRows)
private def box21932_15_gram17_left : Option (Grid 12) := box21932_15_gram17_leftRows.map Grid.ofRows
private theorem box21932_15_gram17_left_eq : splitChild? row21932Orientation.signs box21932_15_gram17_run0 0 0 1 2 (73438564056865) false = box21932_15_gram17_left := by decide +kernel

private def box21932_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram17_run0 0 0 1 2 (73438564056865) true).map Grid.toRows)
private def box21932_15_gram17_right : Option (Grid 12) := box21932_15_gram17_rightRows.map Grid.ofRows
private theorem box21932_15_gram17_right_eq : splitChild? row21932Orientation.signs box21932_15_gram17_run0 0 0 1 2 (73438564056865) true = box21932_15_gram17_right := by decide +kernel

private def box21932_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram17_left.bind (run row21932Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21932_15_gram18_run0 : Option (Grid 12) := box21932_15_gram18_run0Rows.map Grid.ofRows
private theorem box21932_15_gram18_run0_eq : (box21932_15_gram17_left.bind (run row21932Orientation.signs 2 0x10323251)) = box21932_15_gram18_run0 := by decide +kernel

private theorem box21932_15_gram18_run : box21932_15_gram17_left.bind (run row21932Orientation.signs 2 0x10323251) = box21932_15_gram18_run0 :=
  box21932_15_gram18_run0_eq

def box21932_15_gram18 : Tree 12 := .close 2 0x10323251
private theorem box21932_15_gram18_checked : box21932_15_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram18_run (by decide +kernel)

private def box21932_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram17_right.bind (run row21932Orientation.signs 3 0x543143213210))).map Grid.toRows)
private def box21932_15_gram19_run0 : Option (Grid 12) := box21932_15_gram19_run0Rows.map Grid.ofRows
private theorem box21932_15_gram19_run0_eq : (box21932_15_gram17_right.bind (run row21932Orientation.signs 3 0x543143213210)) = box21932_15_gram19_run0 := by decide +kernel

private theorem box21932_15_gram19_run : box21932_15_gram17_right.bind (run row21932Orientation.signs 3 0x543143213210) = box21932_15_gram19_run0 :=
  box21932_15_gram19_run0_eq

private def box21932_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram19_run0 0 0 2 4 (-96306991688262) false).map Grid.toRows)
private def box21932_15_gram19_left : Option (Grid 12) := box21932_15_gram19_leftRows.map Grid.ofRows
private theorem box21932_15_gram19_left_eq : splitChild? row21932Orientation.signs box21932_15_gram19_run0 0 0 2 4 (-96306991688262) false = box21932_15_gram19_left := by decide +kernel

private def box21932_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram19_run0 0 0 2 4 (-96306991688262) true).map Grid.toRows)
private def box21932_15_gram19_right : Option (Grid 12) := box21932_15_gram19_rightRows.map Grid.ofRows
private theorem box21932_15_gram19_right_eq : splitChild? row21932Orientation.signs box21932_15_gram19_run0 0 0 2 4 (-96306991688262) true = box21932_15_gram19_right := by decide +kernel

private def box21932_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram19_left.bind (run row21932Orientation.signs 6 0xa274a7436172764271424321))).map Grid.toRows)
private def box21932_15_gram20_run0 : Option (Grid 12) := box21932_15_gram20_run0Rows.map Grid.ofRows
private theorem box21932_15_gram20_run0_eq : (box21932_15_gram19_left.bind (run row21932Orientation.signs 6 0xa274a7436172764271424321)) = box21932_15_gram20_run0 := by decide +kernel

private theorem box21932_15_gram20_run : box21932_15_gram19_left.bind (run row21932Orientation.signs 6 0xa274a7436172764271424321) = box21932_15_gram20_run0 :=
  box21932_15_gram20_run0_eq

private def box21932_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram20_run0 0 0 1 2 (81032679906177) false).map Grid.toRows)
private def box21932_15_gram20_left : Option (Grid 12) := box21932_15_gram20_leftRows.map Grid.ofRows
private theorem box21932_15_gram20_left_eq : splitChild? row21932Orientation.signs box21932_15_gram20_run0 0 0 1 2 (81032679906177) false = box21932_15_gram20_left := by decide +kernel

private def box21932_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram20_run0 0 0 1 2 (81032679906177) true).map Grid.toRows)
private def box21932_15_gram20_right : Option (Grid 12) := box21932_15_gram20_rightRows.map Grid.ofRows
private theorem box21932_15_gram20_right_eq : splitChild? row21932Orientation.signs box21932_15_gram20_run0 0 0 1 2 (81032679906177) true = box21932_15_gram20_right := by decide +kernel

private def box21932_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram20_left.bind (run row21932Orientation.signs 13 0x8132827181328271946060727142704273215321502140213210))).map Grid.toRows)
private def box21932_15_gram21_run0 : Option (Grid 12) := box21932_15_gram21_run0Rows.map Grid.ofRows
private theorem box21932_15_gram21_run0_eq : (box21932_15_gram20_left.bind (run row21932Orientation.signs 13 0x8132827181328271946060727142704273215321502140213210)) = box21932_15_gram21_run0 := by decide +kernel

private theorem box21932_15_gram21_run : box21932_15_gram20_left.bind (run row21932Orientation.signs 13 0x8132827181328271946060727142704273215321502140213210) = box21932_15_gram21_run0 :=
  box21932_15_gram21_run0_eq

private def box21932_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram21_run0 0 0 2 4 (-101052035955023) false).map Grid.toRows)
private def box21932_15_gram21_left : Option (Grid 12) := box21932_15_gram21_leftRows.map Grid.ofRows
private theorem box21932_15_gram21_left_eq : splitChild? row21932Orientation.signs box21932_15_gram21_run0 0 0 2 4 (-101052035955023) false = box21932_15_gram21_left := by decide +kernel

private def box21932_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram21_run0 0 0 2 4 (-101052035955023) true).map Grid.toRows)
private def box21932_15_gram21_right : Option (Grid 12) := box21932_15_gram21_rightRows.map Grid.ofRows
private theorem box21932_15_gram21_right_eq : splitChild? row21932Orientation.signs box21932_15_gram21_run0 0 0 2 4 (-101052035955023) true = box21932_15_gram21_right := by decide +kernel

private def box21932_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram21_left.bind (run row21932Orientation.signs 31 0x945395baa5b9a9b5a53295baa5b9a9b595739543a342a5327532a96097609460a674a2749764a243a043904360727642a3427342a0427042542143214021))).map Grid.toRows)
private def box21932_15_gram22_run0 : Option (Grid 12) := box21932_15_gram22_run0Rows.map Grid.ofRows
private theorem box21932_15_gram22_run0_eq : (box21932_15_gram21_left.bind (run row21932Orientation.signs 31 0x945395baa5b9a9b5a53295baa5b9a9b595739543a342a5327532a96097609460a674a2749764a243a043904360727642a3427342a0427042542143214021)) = box21932_15_gram22_run0 := by decide +kernel

private theorem box21932_15_gram22_run : box21932_15_gram21_left.bind (run row21932Orientation.signs 31 0x945395baa5b9a9b5a53295baa5b9a9b595739543a342a5327532a96097609460a674a2749764a243a043904360727642a3427342a0427042542143214021) = box21932_15_gram22_run0 :=
  box21932_15_gram22_run0_eq

def box21932_15_gram22 : Tree 12 := .close 31 0x945395baa5b9a9b5a53295baa5b9a9b595739543a342a5327532a96097609460a674a2749764a243a043904360727642a3427342a0427042542143214021
private theorem box21932_15_gram22_checked : box21932_15_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram22_run (by decide +kernel)

private def box21932_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram21_right.bind (run row21932Orientation.signs 32 0xa096a9b595b4a054a532b4a0b490a24095baa5b9a0b9b0a9a9b5b054a532b4a0b490a96095baa5b9a086a9b5b05495438672a342a042a532803286718271b490a96094609540a674a2747164b054a243b043a0439043867260727642a3426142a0427042542143214021))).map Grid.toRows)
private def box21932_15_gram23_run0 : Option (Grid 12) := box21932_15_gram23_run0Rows.map Grid.ofRows
private theorem box21932_15_gram23_run0_eq : (box21932_15_gram21_right.bind (run row21932Orientation.signs 32 0xa096a9b595b4a054a532b4a0b490a24095baa5b9a0b9b0a9a9b5b054a532b4a0b490a96095baa5b9a086a9b5b05495438672a342a042a532803286718271b490a96094609540a674a2747164b054a243b043a0439043867260727642a3426142a0427042542143214021)) = box21932_15_gram23_run0 := by decide +kernel

private def box21932_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram23_run0.bind (run row21932Orientation.signs 21 0xa096a9b595b4a054a532b4a0b490a24095baa5b9a0b9b0a9a9b5b054a532b4a0b490a96095baa5b9a086))).map Grid.toRows)
private def box21932_15_gram23_run32 : Option (Grid 12) := box21932_15_gram23_run32Rows.map Grid.ofRows
private theorem box21932_15_gram23_run32_eq : (box21932_15_gram23_run0.bind (run row21932Orientation.signs 21 0xa096a9b595b4a054a532b4a0b490a24095baa5b9a0b9b0a9a9b5b054a532b4a0b490a96095baa5b9a086)) = box21932_15_gram23_run32 := by decide +kernel

private theorem box21932_15_gram23_run : box21932_15_gram21_right.bind (run row21932Orientation.signs 53 0xa096a9b595b4a054a532b4a0b490a24095baa5b9a0b9b0a9a9b5b054a532b4a0b490a96095baa5b9a086a9b5b05495438672a342a042a532803286718271b490a96094609540a674a2747164b054a243b043a0439043867260727642a3426142a0427042542143214021) = box21932_15_gram23_run32 :=
  run_from_eq row21932Orientation.signs 32 21 0xa096a9b595b4a054a532b4a0b490a24095baa5b9a0b9b0a9a9b5b054a532b4a0b490a96095baa5b9a086a9b5b05495438672a342a042a532803286718271b490a96094609540a674a2747164b054a243b043a0439043867260727642a3426142a0427042542143214021 box21932_15_gram23_run0_eq (box21932_15_gram23_run32_eq)

def box21932_15_gram23 : Tree 12 := .close 53 0xa096a9b595b4a054a532b4a0b490a24095baa5b9a0b9b0a9a9b5b054a532b4a0b490a96095baa5b9a086a9b5b05495438672a342a042a532803286718271b490a96094609540a674a2747164b054a243b043a0439043867260727642a3426142a0427042542143214021
private theorem box21932_15_gram23_checked : box21932_15_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram23_run (by decide +kernel)

def box21932_15_gram21 : Tree 12 := .split 13 0x8132827181328271946060727142704273215321502140213210 2 4 (-101052035955023) box21932_15_gram22 box21932_15_gram23
private theorem box21932_15_gram21_checked : box21932_15_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram21_run box21932_15_gram21_left_eq box21932_15_gram21_right_eq box21932_15_gram22_checked box21932_15_gram23_checked

private def box21932_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram20_right.bind (run row21932Orientation.signs 4 0x7532732153213210))).map Grid.toRows)
private def box21932_15_gram24_run0 : Option (Grid 12) := box21932_15_gram24_run0Rows.map Grid.ofRows
private theorem box21932_15_gram24_run0_eq : (box21932_15_gram20_right.bind (run row21932Orientation.signs 4 0x7532732153213210)) = box21932_15_gram24_run0 := by decide +kernel

private theorem box21932_15_gram24_run : box21932_15_gram20_right.bind (run row21932Orientation.signs 4 0x7532732153213210) = box21932_15_gram24_run0 :=
  box21932_15_gram24_run0_eq

private def box21932_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram24_run0 0 0 2 4 (-101052035955023) false).map Grid.toRows)
private def box21932_15_gram24_left : Option (Grid 12) := box21932_15_gram24_leftRows.map Grid.ofRows
private theorem box21932_15_gram24_left_eq : splitChild? row21932Orientation.signs box21932_15_gram24_run0 0 0 2 4 (-101052035955023) false = box21932_15_gram24_left := by decide +kernel

private def box21932_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram24_run0 0 0 2 4 (-101052035955023) true).map Grid.toRows)
private def box21932_15_gram24_right : Option (Grid 12) := box21932_15_gram24_rightRows.map Grid.ofRows
private theorem box21932_15_gram24_right_eq : splitChild? row21932Orientation.signs box21932_15_gram24_run0 0 0 2 4 (-101052035955023) true = box21932_15_gram24_right := by decide +kernel

private def box21932_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram24_left.bind (run row21932Orientation.signs 25 0x9453946095baa5b9a9b59573a5329761a960a674a2749163a243a043637260727642a34271426142a0427042403154214321))).map Grid.toRows)
private def box21932_15_gram25_run0 : Option (Grid 12) := box21932_15_gram25_run0Rows.map Grid.ofRows
private theorem box21932_15_gram25_run0_eq : (box21932_15_gram24_left.bind (run row21932Orientation.signs 25 0x9453946095baa5b9a9b59573a5329761a960a674a2749163a243a043637260727642a34271426142a0427042403154214321)) = box21932_15_gram25_run0 := by decide +kernel

private theorem box21932_15_gram25_run : box21932_15_gram24_left.bind (run row21932Orientation.signs 25 0x9453946095baa5b9a9b59573a5329761a960a674a2749163a243a043637260727642a34271426142a0427042403154214321) = box21932_15_gram25_run0 :=
  box21932_15_gram25_run0_eq

def box21932_15_gram25 : Tree 12 := .close 25 0x9453946095baa5b9a9b59573a5329761a960a674a2749163a243a043637260727642a34271426142a0427042403154214321
private theorem box21932_15_gram25_checked : box21932_15_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram25_run (by decide +kernel)

private def box21932_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram24_right.bind (run row21932Orientation.signs 30 0xa396a9b595baa5b9a9b5a53295baa5b9a9b59573a342a5329761a960a674a2749163a243a043637260727642a342734271426142a042704240314321))).map Grid.toRows)
private def box21932_15_gram26_run0 : Option (Grid 12) := box21932_15_gram26_run0Rows.map Grid.ofRows
private theorem box21932_15_gram26_run0_eq : (box21932_15_gram24_right.bind (run row21932Orientation.signs 30 0xa396a9b595baa5b9a9b5a53295baa5b9a9b59573a342a5329761a960a674a2749163a243a043637260727642a342734271426142a042704240314321)) = box21932_15_gram26_run0 := by decide +kernel

private theorem box21932_15_gram26_run : box21932_15_gram24_right.bind (run row21932Orientation.signs 30 0xa396a9b595baa5b9a9b5a53295baa5b9a9b59573a342a5329761a960a674a2749163a243a043637260727642a342734271426142a042704240314321) = box21932_15_gram26_run0 :=
  box21932_15_gram26_run0_eq

def box21932_15_gram26 : Tree 12 := .close 30 0xa396a9b595baa5b9a9b5a53295baa5b9a9b59573a342a5329761a960a674a2749163a243a043637260727642a342734271426142a042704240314321
private theorem box21932_15_gram26_checked : box21932_15_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram26_run (by decide +kernel)

def box21932_15_gram24 : Tree 12 := .split 4 0x7532732153213210 2 4 (-101052035955023) box21932_15_gram25 box21932_15_gram26
private theorem box21932_15_gram24_checked : box21932_15_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram24_run box21932_15_gram24_left_eq box21932_15_gram24_right_eq box21932_15_gram25_checked box21932_15_gram26_checked

def box21932_15_gram20 : Tree 12 := .split 6 0xa274a7436172764271424321 1 2 (81032679906177) box21932_15_gram21 box21932_15_gram24
private theorem box21932_15_gram20_checked : box21932_15_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram20_run box21932_15_gram20_left_eq box21932_15_gram20_right_eq box21932_15_gram21_checked box21932_15_gram24_checked

private def box21932_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram19_right.bind (run row21932Orientation.signs 2 0x61727642))).map Grid.toRows)
private def box21932_15_gram27_run0 : Option (Grid 12) := box21932_15_gram27_run0Rows.map Grid.ofRows
private theorem box21932_15_gram27_run0_eq : (box21932_15_gram19_right.bind (run row21932Orientation.signs 2 0x61727642)) = box21932_15_gram27_run0 := by decide +kernel

private theorem box21932_15_gram27_run : box21932_15_gram19_right.bind (run row21932Orientation.signs 2 0x61727642) = box21932_15_gram27_run0 :=
  box21932_15_gram27_run0_eq

private def box21932_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram27_run0 0 0 1 2 (81032679906177) false).map Grid.toRows)
private def box21932_15_gram27_left : Option (Grid 12) := box21932_15_gram27_leftRows.map Grid.ofRows
private theorem box21932_15_gram27_left_eq : splitChild? row21932Orientation.signs box21932_15_gram27_run0 0 0 1 2 (81032679906177) false = box21932_15_gram27_left := by decide +kernel

private def box21932_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram27_run0 0 0 1 2 (81032679906177) true).map Grid.toRows)
private def box21932_15_gram27_right : Option (Grid 12) := box21932_15_gram27_rightRows.map Grid.ofRows
private theorem box21932_15_gram27_right_eq : splitChild? row21932Orientation.signs box21932_15_gram27_run0 0 0 1 2 (81032679906177) true = box21932_15_gram27_right := by decide +kernel

private def box21932_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram27_left.bind (run row21932Orientation.signs 20 0x8271b490946090439460a274b054a743b043a0436072734270425421732153214321502140213210))).map Grid.toRows)
private def box21932_15_gram28_run0 : Option (Grid 12) := box21932_15_gram28_run0Rows.map Grid.ofRows
private theorem box21932_15_gram28_run0_eq : (box21932_15_gram27_left.bind (run row21932Orientation.signs 20 0x8271b490946090439460a274b054a743b043a0436072734270425421732153214321502140213210)) = box21932_15_gram28_run0 := by decide +kernel

private theorem box21932_15_gram28_run : box21932_15_gram27_left.bind (run row21932Orientation.signs 20 0x8271b490946090439460a274b054a743b043a0436072734270425421732153214321502140213210) = box21932_15_gram28_run0 :=
  box21932_15_gram28_run0_eq

private def box21932_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram28_run0 0 0 2 4 (-91561947421501) false).map Grid.toRows)
private def box21932_15_gram28_left : Option (Grid 12) := box21932_15_gram28_leftRows.map Grid.ofRows
private theorem box21932_15_gram28_left_eq : splitChild? row21932Orientation.signs box21932_15_gram28_run0 0 0 2 4 (-91561947421501) false = box21932_15_gram28_left := by decide +kernel

private def box21932_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram28_run0 0 0 2 4 (-91561947421501) true).map Grid.toRows)
private def box21932_15_gram28_right : Option (Grid 12) := box21932_15_gram28_rightRows.map Grid.ofRows
private theorem box21932_15_gram28_right_eq : splitChild? row21932Orientation.signs box21932_15_gram28_run0 0 0 2 4 (-91561947421501) true = box21932_15_gram28_right := by decide +kernel

private def box21932_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram28_left.bind (run row21932Orientation.signs 32 0xb460b450b0a6b065b6a0b4a0b690a0b9a086b065a042803286718271b690a9606520b695a674a2747164b0549543b043a043904386726072764265426142a0427042542143214021))).map Grid.toRows)
private def box21932_15_gram29_run0 : Option (Grid 12) := box21932_15_gram29_run0Rows.map Grid.ofRows
private theorem box21932_15_gram29_run0_eq : (box21932_15_gram28_left.bind (run row21932Orientation.signs 32 0xb460b450b0a6b065b6a0b4a0b690a0b9a086b065a042803286718271b690a9606520b695a674a2747164b0549543b043a043904386726072764265426142a0427042542143214021)) = box21932_15_gram29_run0 := by decide +kernel

private def box21932_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram29_run0.bind (run row21932Orientation.signs 4 0xb460b450b0a6b065))).map Grid.toRows)
private def box21932_15_gram29_run32 : Option (Grid 12) := box21932_15_gram29_run32Rows.map Grid.ofRows
private theorem box21932_15_gram29_run32_eq : (box21932_15_gram29_run0.bind (run row21932Orientation.signs 4 0xb460b450b0a6b065)) = box21932_15_gram29_run32 := by decide +kernel

private theorem box21932_15_gram29_run : box21932_15_gram28_left.bind (run row21932Orientation.signs 36 0xb460b450b0a6b065b6a0b4a0b690a0b9a086b065a042803286718271b690a9606520b695a674a2747164b0549543b043a043904386726072764265426142a0427042542143214021) = box21932_15_gram29_run32 :=
  run_from_eq row21932Orientation.signs 32 4 0xb460b450b0a6b065b6a0b4a0b690a0b9a086b065a042803286718271b690a9606520b695a674a2747164b0549543b043a043904386726072764265426142a0427042542143214021 box21932_15_gram29_run0_eq (box21932_15_gram29_run32_eq)

def box21932_15_gram29 : Tree 12 := .close 36 0xb460b450b0a6b065b6a0b4a0b690a0b9a086b065a042803286718271b690a9606520b695a674a2747164b0549543b043a043904386726072764265426142a0427042542143214021
private theorem box21932_15_gram29_checked : box21932_15_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram29_run (by decide +kernel)

private def box21932_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram28_right.bind (run row21932Orientation.signs 32 0xa6b0b6a0b690a0b6b0a6b065b6a0b690a0b9a086b06590436572a0427532803286718271b690a9609460b695a674a274b0549543b04390438672607276426542734271426142a0427042542143214021))).map Grid.toRows)
private def box21932_15_gram30_run0 : Option (Grid 12) := box21932_15_gram30_run0Rows.map Grid.ofRows
private theorem box21932_15_gram30_run0_eq : (box21932_15_gram28_right.bind (run row21932Orientation.signs 32 0xa6b0b6a0b690a0b6b0a6b065b6a0b690a0b9a086b06590436572a0427532803286718271b690a9609460b695a674a274b0549543b04390438672607276426542734271426142a0427042542143214021)) = box21932_15_gram30_run0 := by decide +kernel

private def box21932_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram30_run0.bind (run row21932Orientation.signs 8 0xa6b0b6a0b690a0b6b0a6b065b6a0b690))).map Grid.toRows)
private def box21932_15_gram30_run32 : Option (Grid 12) := box21932_15_gram30_run32Rows.map Grid.ofRows
private theorem box21932_15_gram30_run32_eq : (box21932_15_gram30_run0.bind (run row21932Orientation.signs 8 0xa6b0b6a0b690a0b6b0a6b065b6a0b690)) = box21932_15_gram30_run32 := by decide +kernel

private theorem box21932_15_gram30_run : box21932_15_gram28_right.bind (run row21932Orientation.signs 40 0xa6b0b6a0b690a0b6b0a6b065b6a0b690a0b9a086b06590436572a0427532803286718271b690a9609460b695a674a274b0549543b04390438672607276426542734271426142a0427042542143214021) = box21932_15_gram30_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0xa6b0b6a0b690a0b6b0a6b065b6a0b690a0b9a086b06590436572a0427532803286718271b690a9609460b695a674a274b0549543b04390438672607276426542734271426142a0427042542143214021 box21932_15_gram30_run0_eq (box21932_15_gram30_run32_eq)

def box21932_15_gram30 : Tree 12 := .close 40 0xa6b0b6a0b690a0b6b0a6b065b6a0b690a0b9a086b06590436572a0427532803286718271b690a9609460b695a674a274b0549543b04390438672607276426542734271426142a0427042542143214021
private theorem box21932_15_gram30_checked : box21932_15_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram30_run (by decide +kernel)

def box21932_15_gram28 : Tree 12 := .split 20 0x8271b490946090439460a274b054a743b043a0436072734270425421732153214321502140213210 2 4 (-91561947421501) box21932_15_gram29 box21932_15_gram30
private theorem box21932_15_gram28_checked : box21932_15_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram28_run box21932_15_gram28_left_eq box21932_15_gram28_right_eq box21932_15_gram29_checked box21932_15_gram30_checked

private def box21932_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram27_right.bind (run row21932Orientation.signs 20 0x8132827181328271813282719460a274a74360727042813282718231403173215321432150213210))).map Grid.toRows)
private def box21932_15_gram31_run0 : Option (Grid 12) := box21932_15_gram31_run0Rows.map Grid.ofRows
private theorem box21932_15_gram31_run0_eq : (box21932_15_gram27_right.bind (run row21932Orientation.signs 20 0x8132827181328271813282719460a274a74360727042813282718231403173215321432150213210)) = box21932_15_gram31_run0 := by decide +kernel

private theorem box21932_15_gram31_run : box21932_15_gram27_right.bind (run row21932Orientation.signs 20 0x8132827181328271813282719460a274a74360727042813282718231403173215321432150213210) = box21932_15_gram31_run0 :=
  box21932_15_gram31_run0_eq

private def box21932_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram31_run0 0 0 2 4 (-91561947421501) false).map Grid.toRows)
private def box21932_15_gram31_left : Option (Grid 12) := box21932_15_gram31_leftRows.map Grid.ofRows
private theorem box21932_15_gram31_left_eq : splitChild? row21932Orientation.signs box21932_15_gram31_run0 0 0 2 4 (-91561947421501) false = box21932_15_gram31_left := by decide +kernel

private def box21932_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram31_run0 0 0 2 4 (-91561947421501) true).map Grid.toRows)
private def box21932_15_gram31_right : Option (Grid 12) := box21932_15_gram31_rightRows.map Grid.ofRows
private theorem box21932_15_gram31_right_eq : splitChild? row21932Orientation.signs box21932_15_gram31_run0 0 0 2 4 (-91561947421501) true = box21932_15_gram31_right := by decide +kernel

private def box21932_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram31_left.bind (run row21932Orientation.signs 32 0x954353a2436294b0b4a095baa5b963a9b0a6a396b096a096a9b5b054a054a532b6a0b4a0b690b490a960a24095baa5b9b0a9a9b5b054a054b4a095baa5b9a9b5b054a96095baa5b9a086a9b5b4a5a532803286718271a960a5b9a086a9b595739543a342a042a53275328132803286718271a96097609460a086a674a2749764a243b04390438672637260727642a342734271426142a042704280328271403154214321))).map Grid.toRows)
private def box21932_15_gram32_run0 : Option (Grid 12) := box21932_15_gram32_run0Rows.map Grid.ofRows
private theorem box21932_15_gram32_run0_eq : (box21932_15_gram31_left.bind (run row21932Orientation.signs 32 0x954353a2436294b0b4a095baa5b963a9b0a6a396b096a096a9b5b054a054a532b6a0b4a0b690b490a960a24095baa5b9b0a9a9b5b054a054b4a095baa5b9a9b5b054a96095baa5b9a086a9b5b4a5a532803286718271a960a5b9a086a9b595739543a342a042a53275328132803286718271a96097609460a086a674a2749764a243b04390438672637260727642a342734271426142a042704280328271403154214321)) = box21932_15_gram32_run0 := by decide +kernel

private def box21932_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram32_run0.bind (run row21932Orientation.signs 32 0x954353a2436294b0b4a095baa5b963a9b0a6a396b096a096a9b5b054a054a532b6a0b4a0b690b490a960a24095baa5b9b0a9a9b5b054a054b4a095baa5b9a9b5b054a96095baa5b9a086a9b5b4a5a532803286718271a960a5b9a086a9b595739543a342))).map Grid.toRows)
private def box21932_15_gram32_run32 : Option (Grid 12) := box21932_15_gram32_run32Rows.map Grid.ofRows
private theorem box21932_15_gram32_run32_eq : (box21932_15_gram32_run0.bind (run row21932Orientation.signs 32 0x954353a2436294b0b4a095baa5b963a9b0a6a396b096a096a9b5b054a054a532b6a0b4a0b690b490a960a24095baa5b9b0a9a9b5b054a054b4a095baa5b9a9b5b054a96095baa5b9a086a9b5b4a5a532803286718271a960a5b9a086a9b595739543a342)) = box21932_15_gram32_run32 := by decide +kernel

private def box21932_15_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram32_run32.bind (run row21932Orientation.signs 18 0x954353a2436294b0b4a095baa5b963a9b0a6a396b096a096a9b5b054a054a532b6a0b4a0))).map Grid.toRows)
private def box21932_15_gram32_run64 : Option (Grid 12) := box21932_15_gram32_run64Rows.map Grid.ofRows
private theorem box21932_15_gram32_run64_eq : (box21932_15_gram32_run32.bind (run row21932Orientation.signs 18 0x954353a2436294b0b4a095baa5b963a9b0a6a396b096a096a9b5b054a054a532b6a0b4a0)) = box21932_15_gram32_run64 := by decide +kernel

private theorem box21932_15_gram32_run : box21932_15_gram31_left.bind (run row21932Orientation.signs 82 0x954353a2436294b0b4a095baa5b963a9b0a6a396b096a096a9b5b054a054a532b6a0b4a0b690b490a960a24095baa5b9b0a9a9b5b054a054b4a095baa5b9a9b5b054a96095baa5b9a086a9b5b4a5a532803286718271a960a5b9a086a9b595739543a342a042a53275328132803286718271a96097609460a086a674a2749764a243b04390438672637260727642a342734271426142a042704280328271403154214321) = box21932_15_gram32_run64 :=
  run_from_eq row21932Orientation.signs 32 50 0x954353a2436294b0b4a095baa5b963a9b0a6a396b096a096a9b5b054a054a532b6a0b4a0b690b490a960a24095baa5b9b0a9a9b5b054a054b4a095baa5b9a9b5b054a96095baa5b9a086a9b5b4a5a532803286718271a960a5b9a086a9b595739543a342a042a53275328132803286718271a96097609460a086a674a2749764a243b04390438672637260727642a342734271426142a042704280328271403154214321 box21932_15_gram32_run0_eq (run_from_eq row21932Orientation.signs 32 18 0x954353a2436294b0b4a095baa5b963a9b0a6a396b096a096a9b5b054a054a532b6a0b4a0b690b490a960a24095baa5b9b0a9a9b5b054a054b4a095baa5b9a9b5b054a96095baa5b9a086a9b5b4a5a532803286718271a960a5b9a086a9b595739543a342 box21932_15_gram32_run32_eq (box21932_15_gram32_run64_eq))

def box21932_15_gram32 : Tree 12 := .close 82 0x954353a2436294b0b4a095baa5b963a9b0a6a396b096a096a9b5b054a054a532b6a0b4a0b690b490a960a24095baa5b9b0a9a9b5b054a054b4a095baa5b9a9b5b054a96095baa5b9a086a9b5b4a5a532803286718271a960a5b9a086a9b595739543a342a042a53275328132803286718271a96097609460a086a674a2749764a243b04390438672637260727642a342734271426142a042704280328271403154214321
private theorem box21932_15_gram32_checked : box21932_15_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram32_run (by decide +kernel)

private def box21932_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram31_right.bind (run row21932Orientation.signs 32 0x63b9b375b765b7a4b6a0b4a0b690b490a0b9b065b6a0b690b065b690b640b054b4a5a5b9a9b5a5b9a9b5a960a5b9a08695739543a53280328271a96097609460a940a08665729762a342a042753280328671a674a274a2439243b0439043867263726072764265427342714261427042542143214021))).map Grid.toRows)
private def box21932_15_gram33_run0 : Option (Grid 12) := box21932_15_gram33_run0Rows.map Grid.ofRows
private theorem box21932_15_gram33_run0_eq : (box21932_15_gram31_right.bind (run row21932Orientation.signs 32 0x63b9b375b765b7a4b6a0b4a0b690b490a0b9b065b6a0b690b065b690b640b054b4a5a5b9a9b5a5b9a9b5a960a5b9a08695739543a53280328271a96097609460a940a08665729762a342a042753280328671a674a274a2439243b0439043867263726072764265427342714261427042542143214021)) = box21932_15_gram33_run0 := by decide +kernel

private def box21932_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram33_run0.bind (run row21932Orientation.signs 27 0x63b9b375b765b7a4b6a0b4a0b690b490a0b9b065b6a0b690b065b690b640b054b4a5a5b9a9b5a5b9a9b5a960a5b9a08695739543a532))).map Grid.toRows)
private def box21932_15_gram33_run32 : Option (Grid 12) := box21932_15_gram33_run32Rows.map Grid.ofRows
private theorem box21932_15_gram33_run32_eq : (box21932_15_gram33_run0.bind (run row21932Orientation.signs 27 0x63b9b375b765b7a4b6a0b4a0b690b490a0b9b065b6a0b690b065b690b640b054b4a5a5b9a9b5a5b9a9b5a960a5b9a08695739543a532)) = box21932_15_gram33_run32 := by decide +kernel

private theorem box21932_15_gram33_run : box21932_15_gram31_right.bind (run row21932Orientation.signs 59 0x63b9b375b765b7a4b6a0b4a0b690b490a0b9b065b6a0b690b065b690b640b054b4a5a5b9a9b5a5b9a9b5a960a5b9a08695739543a53280328271a96097609460a940a08665729762a342a042753280328671a674a274a2439243b0439043867263726072764265427342714261427042542143214021) = box21932_15_gram33_run32 :=
  run_from_eq row21932Orientation.signs 32 27 0x63b9b375b765b7a4b6a0b4a0b690b490a0b9b065b6a0b690b065b690b640b054b4a5a5b9a9b5a5b9a9b5a960a5b9a08695739543a53280328271a96097609460a940a08665729762a342a042753280328671a674a274a2439243b0439043867263726072764265427342714261427042542143214021 box21932_15_gram33_run0_eq (box21932_15_gram33_run32_eq)

def box21932_15_gram33 : Tree 12 := .close 59 0x63b9b375b765b7a4b6a0b4a0b690b490a0b9b065b6a0b690b065b690b640b054b4a5a5b9a9b5a5b9a9b5a960a5b9a08695739543a53280328271a96097609460a940a08665729762a342a042753280328671a674a274a2439243b0439043867263726072764265427342714261427042542143214021
private theorem box21932_15_gram33_checked : box21932_15_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram33_run (by decide +kernel)

def box21932_15_gram31 : Tree 12 := .split 20 0x8132827181328271813282719460a274a74360727042813282718231403173215321432150213210 2 4 (-91561947421501) box21932_15_gram32 box21932_15_gram33
private theorem box21932_15_gram31_checked : box21932_15_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram31_run box21932_15_gram31_left_eq box21932_15_gram31_right_eq box21932_15_gram32_checked box21932_15_gram33_checked

def box21932_15_gram27 : Tree 12 := .split 2 0x61727642 1 2 (81032679906177) box21932_15_gram28 box21932_15_gram31
private theorem box21932_15_gram27_checked : box21932_15_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram27_run box21932_15_gram27_left_eq box21932_15_gram27_right_eq box21932_15_gram28_checked box21932_15_gram31_checked

def box21932_15_gram19 : Tree 12 := .split 3 0x543143213210 2 4 (-96306991688262) box21932_15_gram20 box21932_15_gram27
private theorem box21932_15_gram19_checked : box21932_15_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram19_run box21932_15_gram19_left_eq box21932_15_gram19_right_eq box21932_15_gram20_checked box21932_15_gram27_checked

def box21932_15_gram17 : Tree 12 := .split 1 0x4372 1 2 (73438564056865) box21932_15_gram18 box21932_15_gram19
theorem box21932_15_gram17_checked : box21932_15_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram17_run box21932_15_gram17_left_eq box21932_15_gram17_right_eq box21932_15_gram18_checked box21932_15_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
