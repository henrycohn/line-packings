module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.Bounds

/-! # Gram checks for row 21932 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21932_14_gram17_run : box21932_14_gram16_left.bind (run row21932Orientation.signs 0 0x0) = box21932_14_gram16_left :=
  run_from_zero row21932Orientation.signs 0 box21932_14_gram16_left

private def box21932_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram16_left 0 0 1 2 (72571688768672) false).map Grid.toRows)
private def box21932_14_gram17_left : Option (Grid 12) := box21932_14_gram17_leftRows.map Grid.ofRows
private theorem box21932_14_gram17_left_eq : splitChild? row21932Orientation.signs box21932_14_gram16_left 0 0 1 2 (72571688768672) false = box21932_14_gram17_left := by decide +kernel

private def box21932_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram16_left 0 0 1 2 (72571688768672) true).map Grid.toRows)
private def box21932_14_gram17_right : Option (Grid 12) := box21932_14_gram17_rightRows.map Grid.ofRows
private theorem box21932_14_gram17_right_eq : splitChild? row21932Orientation.signs box21932_14_gram16_left 0 0 1 2 (72571688768672) true = box21932_14_gram17_right := by decide +kernel

private def box21932_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram17_left.bind (run row21932Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21932_14_gram18_run0 : Option (Grid 12) := box21932_14_gram18_run0Rows.map Grid.ofRows
private theorem box21932_14_gram18_run0_eq : (box21932_14_gram17_left.bind (run row21932Orientation.signs 2 0x10323251)) = box21932_14_gram18_run0 := by decide +kernel

private theorem box21932_14_gram18_run : box21932_14_gram17_left.bind (run row21932Orientation.signs 2 0x10323251) = box21932_14_gram18_run0 :=
  box21932_14_gram18_run0_eq

def box21932_14_gram18 : Tree 12 := .close 2 0x10323251
private theorem box21932_14_gram18_checked : box21932_14_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram18_run (by decide +kernel)

private def box21932_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram17_right.bind (run row21932Orientation.signs 6 0xa274a7435431732143213210))).map Grid.toRows)
private def box21932_14_gram19_run0 : Option (Grid 12) := box21932_14_gram19_run0Rows.map Grid.ofRows
private theorem box21932_14_gram19_run0_eq : (box21932_14_gram17_right.bind (run row21932Orientation.signs 6 0xa274a7435431732143213210)) = box21932_14_gram19_run0 := by decide +kernel

private theorem box21932_14_gram19_run : box21932_14_gram17_right.bind (run row21932Orientation.signs 6 0xa274a7435431732143213210) = box21932_14_gram19_run0 :=
  box21932_14_gram19_run0_eq

private def box21932_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram19_run0 0 0 2 4 (-96442667832407) false).map Grid.toRows)
private def box21932_14_gram19_left : Option (Grid 12) := box21932_14_gram19_leftRows.map Grid.ofRows
private theorem box21932_14_gram19_left_eq : splitChild? row21932Orientation.signs box21932_14_gram19_run0 0 0 2 4 (-96442667832407) false = box21932_14_gram19_left := by decide +kernel

private def box21932_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram19_run0 0 0 2 4 (-96442667832407) true).map Grid.toRows)
private def box21932_14_gram19_right : Option (Grid 12) := box21932_14_gram19_rightRows.map Grid.ofRows
private theorem box21932_14_gram19_right_eq : splitChild? row21932Orientation.signs box21932_14_gram19_run0 0 0 2 4 (-96442667832407) true = box21932_14_gram19_right := by decide +kernel

private def box21932_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram19_left.bind (run row21932Orientation.signs 15 0xa674a2749764a7329460a243617260727642a3427142a042704240314321))).map Grid.toRows)
private def box21932_14_gram20_run0 : Option (Grid 12) := box21932_14_gram20_run0Rows.map Grid.ofRows
private theorem box21932_14_gram20_run0_eq : (box21932_14_gram19_left.bind (run row21932Orientation.signs 15 0xa674a2749764a7329460a243617260727642a3427142a042704240314321)) = box21932_14_gram20_run0 := by decide +kernel

private theorem box21932_14_gram20_run : box21932_14_gram19_left.bind (run row21932Orientation.signs 15 0xa674a2749764a7329460a243617260727642a3427142a042704240314321) = box21932_14_gram20_run0 :=
  box21932_14_gram20_run0_eq

private def box21932_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram20_run0 0 0 1 2 (80171199045677) false).map Grid.toRows)
private def box21932_14_gram20_left : Option (Grid 12) := box21932_14_gram20_leftRows.map Grid.ofRows
private theorem box21932_14_gram20_left_eq : splitChild? row21932Orientation.signs box21932_14_gram20_run0 0 0 1 2 (80171199045677) false = box21932_14_gram20_left := by decide +kernel

private def box21932_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram20_run0 0 0 1 2 (80171199045677) true).map Grid.toRows)
private def box21932_14_gram20_right : Option (Grid 12) := box21932_14_gram20_rightRows.map Grid.ofRows
private theorem box21932_14_gram20_right_eq : splitChild? row21932Orientation.signs box21932_14_gram20_run0 0 0 1 2 (80171199045677) true = box21932_14_gram20_right := by decide +kernel

private def box21932_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram20_left.bind (run row21932Orientation.signs 27 0xa960a08680328671827186728132827181328271a5328132827194607164a24390436072a34261427042732153214321502140213210))).map Grid.toRows)
private def box21932_14_gram21_run0 : Option (Grid 12) := box21932_14_gram21_run0Rows.map Grid.ofRows
private theorem box21932_14_gram21_run0_eq : (box21932_14_gram20_left.bind (run row21932Orientation.signs 27 0xa960a08680328671827186728132827181328271a5328132827194607164a24390436072a34261427042732153214321502140213210)) = box21932_14_gram21_run0 := by decide +kernel

private theorem box21932_14_gram21_run : box21932_14_gram20_left.bind (run row21932Orientation.signs 27 0xa960a08680328671827186728132827181328271a5328132827194607164a24390436072a34261427042732153214321502140213210) = box21932_14_gram21_run0 :=
  box21932_14_gram21_run0_eq

private def box21932_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram21_run0 0 0 2 4 (-101275832516243) false).map Grid.toRows)
private def box21932_14_gram21_left : Option (Grid 12) := box21932_14_gram21_leftRows.map Grid.ofRows
private theorem box21932_14_gram21_left_eq : splitChild? row21932Orientation.signs box21932_14_gram21_run0 0 0 2 4 (-101275832516243) false = box21932_14_gram21_left := by decide +kernel

private def box21932_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram21_run0 0 0 2 4 (-101275832516243) true).map Grid.toRows)
private def box21932_14_gram21_right : Option (Grid 12) := box21932_14_gram21_rightRows.map Grid.ofRows
private theorem box21932_14_gram21_right_eq : splitChild? row21932Orientation.signs box21932_14_gram21_run0 0 0 2 4 (-101275832516243) true = box21932_14_gram21_right := by decide +kernel

private def box21932_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram21_left.bind (run row21932Orientation.signs 29 0xa096a9b5a05495baa5b9a9b595739543a5327532a96097609460a5b9a9b5a674a2749543a243a043904360727642a34273427042542143214021))).map Grid.toRows)
private def box21932_14_gram22_run0 : Option (Grid 12) := box21932_14_gram22_run0Rows.map Grid.ofRows
private theorem box21932_14_gram22_run0_eq : (box21932_14_gram21_left.bind (run row21932Orientation.signs 29 0xa096a9b5a05495baa5b9a9b595739543a5327532a96097609460a5b9a9b5a674a2749543a243a043904360727642a34273427042542143214021)) = box21932_14_gram22_run0 := by decide +kernel

private theorem box21932_14_gram22_run : box21932_14_gram21_left.bind (run row21932Orientation.signs 29 0xa096a9b5a05495baa5b9a9b595739543a5327532a96097609460a5b9a9b5a674a2749543a243a043904360727642a34273427042542143214021) = box21932_14_gram22_run0 :=
  box21932_14_gram22_run0_eq

def box21932_14_gram22 : Tree 12 := .close 29 0xa096a9b5a05495baa5b9a9b595739543a5327532a96097609460a5b9a9b5a674a2749543a243a043904360727642a34273427042542143214021
private theorem box21932_14_gram22_checked : box21932_14_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram22_run (by decide +kernel)

private def box21932_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram21_right.bind (run row21932Orientation.signs 29 0xa096a9b5a054a53295baa5b9a9b59543a342a532a96094609540a5b9a086a9b5a674a2749543a2439043867260727642a3427042542143214021))).map Grid.toRows)
private def box21932_14_gram23_run0 : Option (Grid 12) := box21932_14_gram23_run0Rows.map Grid.ofRows
private theorem box21932_14_gram23_run0_eq : (box21932_14_gram21_right.bind (run row21932Orientation.signs 29 0xa096a9b5a054a53295baa5b9a9b59543a342a532a96094609540a5b9a086a9b5a674a2749543a2439043867260727642a3427042542143214021)) = box21932_14_gram23_run0 := by decide +kernel

private theorem box21932_14_gram23_run : box21932_14_gram21_right.bind (run row21932Orientation.signs 29 0xa096a9b5a054a53295baa5b9a9b59543a342a532a96094609540a5b9a086a9b5a674a2749543a2439043867260727642a3427042542143214021) = box21932_14_gram23_run0 :=
  box21932_14_gram23_run0_eq

def box21932_14_gram23 : Tree 12 := .close 29 0xa096a9b5a054a53295baa5b9a9b59543a342a532a96094609540a5b9a086a9b5a674a2749543a2439043867260727642a3427042542143214021
private theorem box21932_14_gram23_checked : box21932_14_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram23_run (by decide +kernel)

def box21932_14_gram21 : Tree 12 := .split 27 0xa960a08680328671827186728132827181328271a5328132827194607164a24390436072a34261427042732153214321502140213210 2 4 (-101275832516243) box21932_14_gram22 box21932_14_gram23
private theorem box21932_14_gram21_checked : box21932_14_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram21_run box21932_14_gram21_left_eq box21932_14_gram21_right_eq box21932_14_gram22_checked box21932_14_gram23_checked

private def box21932_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram20_right.bind (run row21932Orientation.signs 26 0xa0868672803282718132827181328271a5328132827197609460a2436072a3427042753281328271823140317321532143213210))).map Grid.toRows)
private def box21932_14_gram24_run0 : Option (Grid 12) := box21932_14_gram24_run0Rows.map Grid.ofRows
private theorem box21932_14_gram24_run0_eq : (box21932_14_gram20_right.bind (run row21932Orientation.signs 26 0xa0868672803282718132827181328271a5328132827197609460a2436072a3427042753281328271823140317321532143213210)) = box21932_14_gram24_run0 := by decide +kernel

private theorem box21932_14_gram24_run : box21932_14_gram20_right.bind (run row21932Orientation.signs 26 0xa0868672803282718132827181328271a5328132827197609460a2436072a3427042753281328271823140317321532143213210) = box21932_14_gram24_run0 :=
  box21932_14_gram24_run0_eq

private def box21932_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram24_run0 0 0 2 4 (-101275832516243) false).map Grid.toRows)
private def box21932_14_gram24_left : Option (Grid 12) := box21932_14_gram24_leftRows.map Grid.ofRows
private theorem box21932_14_gram24_left_eq : splitChild? row21932Orientation.signs box21932_14_gram24_run0 0 0 2 4 (-101275832516243) false = box21932_14_gram24_left := by decide +kernel

private def box21932_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram24_run0 0 0 2 4 (-101275832516243) true).map Grid.toRows)
private def box21932_14_gram24_right : Option (Grid 12) := box21932_14_gram24_rightRows.map Grid.ofRows
private theorem box21932_14_gram24_right_eq : splitChild? row21932Orientation.signs box21932_14_gram24_run0 0 0 2 4 (-101275832516243) true = box21932_14_gram24_right := by decide +kernel

private def box21932_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram24_left.bind (run row21932Orientation.signs 23 0x945395baa5b9a9b59573a5329761a960a674a2749163a243a043637260727642a34271426142a042704254214321))).map Grid.toRows)
private def box21932_14_gram25_run0 : Option (Grid 12) := box21932_14_gram25_run0Rows.map Grid.ofRows
private theorem box21932_14_gram25_run0_eq : (box21932_14_gram24_left.bind (run row21932Orientation.signs 23 0x945395baa5b9a9b59573a5329761a960a674a2749163a243a043637260727642a34271426142a042704254214321)) = box21932_14_gram25_run0 := by decide +kernel

private theorem box21932_14_gram25_run : box21932_14_gram24_left.bind (run row21932Orientation.signs 23 0x945395baa5b9a9b59573a5329761a960a674a2749163a243a043637260727642a34271426142a042704254214321) = box21932_14_gram25_run0 :=
  box21932_14_gram25_run0_eq

def box21932_14_gram25 : Tree 12 := .close 23 0x945395baa5b9a9b59573a5329761a960a674a2749163a243a043637260727642a34271426142a042704254214321
private theorem box21932_14_gram25_checked : box21932_14_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram25_run (by decide +kernel)

private def box21932_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram24_right.bind (run row21932Orientation.signs 32 0x63a9a9b5a532a96095baa5b9a086a9b59573a342a532753286719761a960a5b9a086a9b5a674a2747164957391639543a2438672637260727642a34273426142a042704254214321a960))).map Grid.toRows)
private def box21932_14_gram26_run0 : Option (Grid 12) := box21932_14_gram26_run0Rows.map Grid.ofRows
private theorem box21932_14_gram26_run0_eq : (box21932_14_gram24_right.bind (run row21932Orientation.signs 32 0x63a9a9b5a532a96095baa5b9a086a9b59573a342a532753286719761a960a5b9a086a9b5a674a2747164957391639543a2438672637260727642a34273426142a042704254214321a960)) = box21932_14_gram26_run0 := by decide +kernel

private def box21932_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram26_run0.bind (run row21932Orientation.signs 5 0x63a9a9b5a532a96095ba))).map Grid.toRows)
private def box21932_14_gram26_run32 : Option (Grid 12) := box21932_14_gram26_run32Rows.map Grid.ofRows
private theorem box21932_14_gram26_run32_eq : (box21932_14_gram26_run0.bind (run row21932Orientation.signs 5 0x63a9a9b5a532a96095ba)) = box21932_14_gram26_run32 := by decide +kernel

private theorem box21932_14_gram26_run : box21932_14_gram24_right.bind (run row21932Orientation.signs 37 0x63a9a9b5a532a96095baa5b9a086a9b59573a342a532753286719761a960a5b9a086a9b5a674a2747164957391639543a2438672637260727642a34273426142a042704254214321a960) = box21932_14_gram26_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0x63a9a9b5a532a96095baa5b9a086a9b59573a342a532753286719761a960a5b9a086a9b5a674a2747164957391639543a2438672637260727642a34273426142a042704254214321a960 box21932_14_gram26_run0_eq (box21932_14_gram26_run32_eq)

def box21932_14_gram26 : Tree 12 := .close 37 0x63a9a9b5a532a96095baa5b9a086a9b59573a342a532753286719761a960a5b9a086a9b5a674a2747164957391639543a2438672637260727642a34273426142a042704254214321a960
private theorem box21932_14_gram26_checked : box21932_14_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram26_run (by decide +kernel)

def box21932_14_gram24 : Tree 12 := .split 26 0xa0868672803282718132827181328271a5328132827197609460a2436072a3427042753281328271823140317321532143213210 2 4 (-101275832516243) box21932_14_gram25 box21932_14_gram26
private theorem box21932_14_gram24_checked : box21932_14_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram24_run box21932_14_gram24_left_eq box21932_14_gram24_right_eq box21932_14_gram25_checked box21932_14_gram26_checked

def box21932_14_gram20 : Tree 12 := .split 15 0xa674a2749764a7329460a243617260727642a3427142a042704240314321 1 2 (80171199045677) box21932_14_gram21 box21932_14_gram24
private theorem box21932_14_gram20_checked : box21932_14_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram20_run box21932_14_gram20_left_eq box21932_14_gram20_right_eq box21932_14_gram21_checked box21932_14_gram24_checked

private def box21932_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram19_right.bind (run row21932Orientation.signs 8 0x97629243946061726072764270424321))).map Grid.toRows)
private def box21932_14_gram27_run0 : Option (Grid 12) := box21932_14_gram27_run0Rows.map Grid.ofRows
private theorem box21932_14_gram27_run0_eq : (box21932_14_gram19_right.bind (run row21932Orientation.signs 8 0x97629243946061726072764270424321)) = box21932_14_gram27_run0 := by decide +kernel

private theorem box21932_14_gram27_run : box21932_14_gram19_right.bind (run row21932Orientation.signs 8 0x97629243946061726072764270424321) = box21932_14_gram27_run0 :=
  box21932_14_gram27_run0_eq

private def box21932_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram27_run0 0 0 1 2 (80171199045677) false).map Grid.toRows)
private def box21932_14_gram27_left : Option (Grid 12) := box21932_14_gram27_leftRows.map Grid.ofRows
private theorem box21932_14_gram27_left_eq : splitChild? row21932Orientation.signs box21932_14_gram27_run0 0 0 1 2 (80171199045677) false = box21932_14_gram27_left := by decide +kernel

private def box21932_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram27_run0 0 0 1 2 (80171199045677) true).map Grid.toRows)
private def box21932_14_gram27_right : Option (Grid 12) := box21932_14_gram27_rightRows.map Grid.ofRows
private theorem box21932_14_gram27_right_eq : splitChild? row21932Orientation.signs box21932_14_gram27_run0 0 0 1 2 (80171199045677) true = box21932_14_gram27_right := by decide +kernel

private def box21932_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram27_left.bind (run row21932Orientation.signs 32 0xa960a940a0868032867182718672a04281328271b490a674a274813282719460a784b0548493904375328432813298718271b490976094607164b0549143b043904360727342614270425421732153214321502140213210))).map Grid.toRows)
private def box21932_14_gram28_run0 : Option (Grid 12) := box21932_14_gram28_run0Rows.map Grid.ofRows
private theorem box21932_14_gram28_run0_eq : (box21932_14_gram27_left.bind (run row21932Orientation.signs 32 0xa960a940a0868032867182718672a04281328271b490a674a274813282719460a784b0548493904375328432813298718271b490976094607164b0549143b043904360727342614270425421732153214321502140213210)) = box21932_14_gram28_run0 := by decide +kernel

private def box21932_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram28_run0.bind (run row21932Orientation.signs 12 0xa960a940a0868032867182718672a04281328271b490a674))).map Grid.toRows)
private def box21932_14_gram28_run32 : Option (Grid 12) := box21932_14_gram28_run32Rows.map Grid.ofRows
private theorem box21932_14_gram28_run32_eq : (box21932_14_gram28_run0.bind (run row21932Orientation.signs 12 0xa960a940a0868032867182718672a04281328271b490a674)) = box21932_14_gram28_run32 := by decide +kernel

private theorem box21932_14_gram28_run : box21932_14_gram27_left.bind (run row21932Orientation.signs 44 0xa960a940a0868032867182718672a04281328271b490a674a274813282719460a784b0548493904375328432813298718271b490976094607164b0549143b043904360727342614270425421732153214321502140213210) = box21932_14_gram28_run32 :=
  run_from_eq row21932Orientation.signs 32 12 0xa960a940a0868032867182718672a04281328271b490a674a274813282719460a784b0548493904375328432813298718271b490976094607164b0549143b043904360727342614270425421732153214321502140213210 box21932_14_gram28_run0_eq (box21932_14_gram28_run32_eq)

private def box21932_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram28_run32 0 0 2 4 (-91609503148572) false).map Grid.toRows)
private def box21932_14_gram28_left : Option (Grid 12) := box21932_14_gram28_leftRows.map Grid.ofRows
private theorem box21932_14_gram28_left_eq : splitChild? row21932Orientation.signs box21932_14_gram28_run32 0 0 2 4 (-91609503148572) false = box21932_14_gram28_left := by decide +kernel

private def box21932_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram28_run32 0 0 2 4 (-91609503148572) true).map Grid.toRows)
private def box21932_14_gram28_right : Option (Grid 12) := box21932_14_gram28_rightRows.map Grid.ofRows
private theorem box21932_14_gram28_right_eq : splitChild? row21932Orientation.signs box21932_14_gram28_run32 0 0 2 4 (-91609503148572) true = box21932_14_gram28_right := by decide +kernel

private def box21932_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram28_left.bind (run row21932Orientation.signs 32 0xa0969076a9b597b5b76595b4a0b4b7a4b6a0b4a0b49095baa5b9a0b9a9b5b065b79495436572a042a532b690a96097609460a5b9a086b695a674a274b0549543a243b0439043607276426542a3427042542143214021))).map Grid.toRows)
private def box21932_14_gram29_run0 : Option (Grid 12) := box21932_14_gram29_run0Rows.map Grid.ofRows
private theorem box21932_14_gram29_run0_eq : (box21932_14_gram28_left.bind (run row21932Orientation.signs 32 0xa0969076a9b597b5b76595b4a0b4b7a4b6a0b4a0b49095baa5b9a0b9a9b5b065b79495436572a042a532b690a96097609460a5b9a086b695a674a274b0549543a243b0439043607276426542a3427042542143214021)) = box21932_14_gram29_run0 := by decide +kernel

private def box21932_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram29_run0.bind (run row21932Orientation.signs 11 0xa0969076a9b597b5b76595b4a0b4b7a4b6a0b4a0b490))).map Grid.toRows)
private def box21932_14_gram29_run32 : Option (Grid 12) := box21932_14_gram29_run32Rows.map Grid.ofRows
private theorem box21932_14_gram29_run32_eq : (box21932_14_gram29_run0.bind (run row21932Orientation.signs 11 0xa0969076a9b597b5b76595b4a0b4b7a4b6a0b4a0b490)) = box21932_14_gram29_run32 := by decide +kernel

private theorem box21932_14_gram29_run : box21932_14_gram28_left.bind (run row21932Orientation.signs 43 0xa0969076a9b597b5b76595b4a0b4b7a4b6a0b4a0b49095baa5b9a0b9a9b5b065b79495436572a042a532b690a96097609460a5b9a086b695a674a274b0549543a243b0439043607276426542a3427042542143214021) = box21932_14_gram29_run32 :=
  run_from_eq row21932Orientation.signs 32 11 0xa0969076a9b597b5b76595b4a0b4b7a4b6a0b4a0b49095baa5b9a0b9a9b5b065b79495436572a042a532b690a96097609460a5b9a086b695a674a274b0549543a243b0439043607276426542a3427042542143214021 box21932_14_gram29_run0_eq (box21932_14_gram29_run32_eq)

def box21932_14_gram29 : Tree 12 := .close 43 0xa0969076a9b597b5b76595b4a0b4b7a4b6a0b4a0b49095baa5b9a0b9a9b5b065b79495436572a042a532b690a96097609460a5b9a086b695a674a274b0549543a243b0439043607276426542a3427042542143214021
private theorem box21932_14_gram29_checked : box21932_14_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram29_run (by decide +kernel)

private def box21932_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram28_right.bind (run row21932Orientation.signs 32 0x439595b494b0b4a0b490b0a9a9b5b065a054b6a0b6909460a9409510a5b9a587a9b5b065a0549543914390436572a042a532853275328271a96094609510a5b9a086b695a674a27471649543a243914390436572607276426542a342734261427042542143214021))).map Grid.toRows)
private def box21932_14_gram30_run0 : Option (Grid 12) := box21932_14_gram30_run0Rows.map Grid.ofRows
private theorem box21932_14_gram30_run0_eq : (box21932_14_gram28_right.bind (run row21932Orientation.signs 32 0x439595b494b0b4a0b490b0a9a9b5b065a054b6a0b6909460a9409510a5b9a587a9b5b065a0549543914390436572a042a532853275328271a96094609510a5b9a086b695a674a27471649543a243914390436572607276426542a342734261427042542143214021)) = box21932_14_gram30_run0 := by decide +kernel

private def box21932_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram30_run0.bind (run row21932Orientation.signs 20 0x439595b494b0b4a0b490b0a9a9b5b065a054b6a0b6909460a9409510a5b9a587a9b5b065a0549543))).map Grid.toRows)
private def box21932_14_gram30_run32 : Option (Grid 12) := box21932_14_gram30_run32Rows.map Grid.ofRows
private theorem box21932_14_gram30_run32_eq : (box21932_14_gram30_run0.bind (run row21932Orientation.signs 20 0x439595b494b0b4a0b490b0a9a9b5b065a054b6a0b6909460a9409510a5b9a587a9b5b065a0549543)) = box21932_14_gram30_run32 := by decide +kernel

private theorem box21932_14_gram30_run : box21932_14_gram28_right.bind (run row21932Orientation.signs 52 0x439595b494b0b4a0b490b0a9a9b5b065a054b6a0b6909460a9409510a5b9a587a9b5b065a0549543914390436572a042a532853275328271a96094609510a5b9a086b695a674a27471649543a243914390436572607276426542a342734261427042542143214021) = box21932_14_gram30_run32 :=
  run_from_eq row21932Orientation.signs 32 20 0x439595b494b0b4a0b490b0a9a9b5b065a054b6a0b6909460a9409510a5b9a587a9b5b065a0549543914390436572a042a532853275328271a96094609510a5b9a086b695a674a27471649543a243914390436572607276426542a342734261427042542143214021 box21932_14_gram30_run0_eq (box21932_14_gram30_run32_eq)

def box21932_14_gram30 : Tree 12 := .close 52 0x439595b494b0b4a0b490b0a9a9b5b065a054b6a0b6909460a9409510a5b9a587a9b5b065a0549543914390436572a042a532853275328271a96094609510a5b9a086b695a674a27471649543a243914390436572607276426542a342734261427042542143214021
private theorem box21932_14_gram30_checked : box21932_14_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram30_run (by decide +kernel)

def box21932_14_gram28 : Tree 12 := .split 44 0xa960a940a0868032867182718672a04281328271b490a674a274813282719460a784b0548493904375328432813298718271b490976094607164b0549143b043904360727342614270425421732153214321502140213210 2 4 (-91609503148572) box21932_14_gram29 box21932_14_gram30
private theorem box21932_14_gram28_checked : box21932_14_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram28_run box21932_14_gram28_left_eq box21932_14_gram28_right_eq box21932_14_gram29_checked box21932_14_gram30_checked

private def box21932_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram27_right.bind (run row21932Orientation.signs 20 0x81328032827181328271813282719460a274a7437142813282718231732153214321502140213210))).map Grid.toRows)
private def box21932_14_gram31_run0 : Option (Grid 12) := box21932_14_gram31_run0Rows.map Grid.ofRows
private theorem box21932_14_gram31_run0_eq : (box21932_14_gram27_right.bind (run row21932Orientation.signs 20 0x81328032827181328271813282719460a274a7437142813282718231732153214321502140213210)) = box21932_14_gram31_run0 := by decide +kernel

private theorem box21932_14_gram31_run : box21932_14_gram27_right.bind (run row21932Orientation.signs 20 0x81328032827181328271813282719460a274a7437142813282718231732153214321502140213210) = box21932_14_gram31_run0 :=
  box21932_14_gram31_run0_eq

private def box21932_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram31_run0 0 0 2 4 (-91609503148572) false).map Grid.toRows)
private def box21932_14_gram31_left : Option (Grid 12) := box21932_14_gram31_leftRows.map Grid.ofRows
private theorem box21932_14_gram31_left_eq : splitChild? row21932Orientation.signs box21932_14_gram31_run0 0 0 2 4 (-91609503148572) false = box21932_14_gram31_left := by decide +kernel

private def box21932_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram31_run0 0 0 2 4 (-91609503148572) true).map Grid.toRows)
private def box21932_14_gram31_right : Option (Grid 12) := box21932_14_gram31_rightRows.map Grid.ofRows
private theorem box21932_14_gram31_right_eq : splitChild? row21932Orientation.signs box21932_14_gram31_run0 0 0 2 4 (-91609503148572) true = box21932_14_gram31_right := by decide +kernel

private def box21932_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram31_left.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a05495baa5b9a9b5a532a96095baa5b9a086a9b595739543a342a5327532803286718271a96097609460a086a674a274a2439043867260727642a342734271426142a0427042542143214021))).map Grid.toRows)
private def box21932_14_gram32_run0 : Option (Grid 12) := box21932_14_gram32_run0Rows.map Grid.ofRows
private theorem box21932_14_gram32_run0_eq : (box21932_14_gram31_left.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a05495baa5b9a9b5a532a96095baa5b9a086a9b595739543a342a5327532803286718271a96097609460a086a674a274a2439043867260727642a342734271426142a0427042542143214021)) = box21932_14_gram32_run0 := by decide +kernel

private def box21932_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram32_run0.bind (run row21932Orientation.signs 10 0x40a990a6a096a9b5a05495baa5b9a9b5a532a960))).map Grid.toRows)
private def box21932_14_gram32_run32 : Option (Grid 12) := box21932_14_gram32_run32Rows.map Grid.ofRows
private theorem box21932_14_gram32_run32_eq : (box21932_14_gram32_run0.bind (run row21932Orientation.signs 10 0x40a990a6a096a9b5a05495baa5b9a9b5a532a960)) = box21932_14_gram32_run32 := by decide +kernel

private theorem box21932_14_gram32_run : box21932_14_gram31_left.bind (run row21932Orientation.signs 42 0x40a990a6a096a9b5a05495baa5b9a9b5a532a96095baa5b9a086a9b595739543a342a5327532803286718271a96097609460a086a674a274a2439043867260727642a342734271426142a0427042542143214021) = box21932_14_gram32_run32 :=
  run_from_eq row21932Orientation.signs 32 10 0x40a990a6a096a9b5a05495baa5b9a9b5a532a96095baa5b9a086a9b595739543a342a5327532803286718271a96097609460a086a674a274a2439043867260727642a342734271426142a0427042542143214021 box21932_14_gram32_run0_eq (box21932_14_gram32_run32_eq)

def box21932_14_gram32 : Tree 12 := .close 42 0x40a990a6a096a9b5a05495baa5b9a9b5a532a96095baa5b9a086a9b595739543a342a5327532803286718271a96097609460a086a674a274a2439043867260727642a342734271426142a0427042542143214021
private theorem box21932_14_gram32_checked : box21932_14_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram32_run (by decide +kernel)

private def box21932_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram31_right.bind (run row21932Orientation.signs 32 0x945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b595739543a342a042a53275328671a96097609460a086a674a274a2439043867260727642a342734271426142a0427042542143214021))).map Grid.toRows)
private def box21932_14_gram33_run0 : Option (Grid 12) := box21932_14_gram33_run0Rows.map Grid.ofRows
private theorem box21932_14_gram33_run0_eq : (box21932_14_gram31_right.bind (run row21932Orientation.signs 32 0x945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b595739543a342a042a53275328671a96097609460a086a674a274a2439043867260727642a342734271426142a0427042542143214021)) = box21932_14_gram33_run0 := by decide +kernel

private def box21932_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram33_run0.bind (run row21932Orientation.signs 16 0x945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054))).map Grid.toRows)
private def box21932_14_gram33_run32 : Option (Grid 12) := box21932_14_gram33_run32Rows.map Grid.ofRows
private theorem box21932_14_gram33_run32_eq : (box21932_14_gram33_run0.bind (run row21932Orientation.signs 16 0x945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054)) = box21932_14_gram33_run32 := by decide +kernel

private theorem box21932_14_gram33_run : box21932_14_gram31_right.bind (run row21932Orientation.signs 48 0x945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b595739543a342a042a53275328671a96097609460a086a674a274a2439043867260727642a342734271426142a0427042542143214021) = box21932_14_gram33_run32 :=
  run_from_eq row21932Orientation.signs 32 16 0x945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b595739543a342a042a53275328671a96097609460a086a674a274a2439043867260727642a342734271426142a0427042542143214021 box21932_14_gram33_run0_eq (box21932_14_gram33_run32_eq)

def box21932_14_gram33 : Tree 12 := .close 48 0x945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b595739543a342a042a53275328671a96097609460a086a674a274a2439043867260727642a342734271426142a0427042542143214021
private theorem box21932_14_gram33_checked : box21932_14_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram33_run (by decide +kernel)

def box21932_14_gram31 : Tree 12 := .split 20 0x81328032827181328271813282719460a274a7437142813282718231732153214321502140213210 2 4 (-91609503148572) box21932_14_gram32 box21932_14_gram33
private theorem box21932_14_gram31_checked : box21932_14_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram31_run box21932_14_gram31_left_eq box21932_14_gram31_right_eq box21932_14_gram32_checked box21932_14_gram33_checked

def box21932_14_gram27 : Tree 12 := .split 8 0x97629243946061726072764270424321 1 2 (80171199045677) box21932_14_gram28 box21932_14_gram31
private theorem box21932_14_gram27_checked : box21932_14_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram27_run box21932_14_gram27_left_eq box21932_14_gram27_right_eq box21932_14_gram28_checked box21932_14_gram31_checked

def box21932_14_gram19 : Tree 12 := .split 6 0xa274a7435431732143213210 2 4 (-96442667832407) box21932_14_gram20 box21932_14_gram27
private theorem box21932_14_gram19_checked : box21932_14_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram19_run box21932_14_gram19_left_eq box21932_14_gram19_right_eq box21932_14_gram20_checked box21932_14_gram27_checked

def box21932_14_gram17 : Tree 12 := .split 0 0x0 1 2 (72571688768672) box21932_14_gram18 box21932_14_gram19
theorem box21932_14_gram17_checked : box21932_14_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram17_run box21932_14_gram17_left_eq box21932_14_gram17_right_eq box21932_14_gram18_checked box21932_14_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
