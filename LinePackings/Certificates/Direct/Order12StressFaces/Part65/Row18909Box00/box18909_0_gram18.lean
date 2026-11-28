module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram17_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_0_gram18_run0 : Option (Grid 12) := box18909_0_gram18_run0Rows.map Grid.ofRows
private theorem box18909_0_gram18_run0_eq : (box18909_0_gram17_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_0_gram18_run0 := by decide +kernel

private theorem box18909_0_gram18_run : box18909_0_gram17_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_0_gram18_run0 :=
  box18909_0_gram18_run0_eq

private def box18909_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram18_run0 0 0 5 9 (-5161650078566) false).map Grid.toRows)
private def box18909_0_gram18_left : Option (Grid 12) := box18909_0_gram18_leftRows.map Grid.ofRows
private theorem box18909_0_gram18_left_eq : splitChild? row18909Orientation.signs box18909_0_gram18_run0 0 0 5 9 (-5161650078566) false = box18909_0_gram18_left := by decide +kernel

private def box18909_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram18_run0 0 0 5 9 (-5161650078566) true).map Grid.toRows)
private def box18909_0_gram18_right : Option (Grid 12) := box18909_0_gram18_rightRows.map Grid.ofRows
private theorem box18909_0_gram18_right_eq : splitChild? row18909Orientation.signs box18909_0_gram18_run0 0 0 5 9 (-5161650078566) true = box18909_0_gram18_right := by decide +kernel

private def box18909_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram18_left.bind (run row18909Orientation.signs 3 0x9051b2969253))).map Grid.toRows)
private def box18909_0_gram19_run0 : Option (Grid 12) := box18909_0_gram19_run0Rows.map Grid.ofRows
private theorem box18909_0_gram19_run0_eq : (box18909_0_gram18_left.bind (run row18909Orientation.signs 3 0x9051b2969253)) = box18909_0_gram19_run0 := by decide +kernel

private theorem box18909_0_gram19_run : box18909_0_gram18_left.bind (run row18909Orientation.signs 3 0x9051b2969253) = box18909_0_gram19_run0 :=
  box18909_0_gram19_run0_eq

private def box18909_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram19_run0 0 0 3 9 (-55775755377473) false).map Grid.toRows)
private def box18909_0_gram19_left : Option (Grid 12) := box18909_0_gram19_leftRows.map Grid.ofRows
private theorem box18909_0_gram19_left_eq : splitChild? row18909Orientation.signs box18909_0_gram19_run0 0 0 3 9 (-55775755377473) false = box18909_0_gram19_left := by decide +kernel

private def box18909_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram19_run0 0 0 3 9 (-55775755377473) true).map Grid.toRows)
private def box18909_0_gram19_right : Option (Grid 12) := box18909_0_gram19_rightRows.map Grid.ofRows
private theorem box18909_0_gram19_right_eq : splitChild? row18909Orientation.signs box18909_0_gram19_run0 0 0 3 9 (-55775755377473) true = box18909_0_gram19_right := by decide +kernel

private def box18909_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram19_left.bind (run row18909Orientation.signs 7 0x6120609292539532639753919031))).map Grid.toRows)
private def box18909_0_gram20_run0 : Option (Grid 12) := box18909_0_gram20_run0Rows.map Grid.ofRows
private theorem box18909_0_gram20_run0_eq : (box18909_0_gram19_left.bind (run row18909Orientation.signs 7 0x6120609292539532639753919031)) = box18909_0_gram20_run0 := by decide +kernel

private theorem box18909_0_gram20_run : box18909_0_gram19_left.bind (run row18909Orientation.signs 7 0x6120609292539532639753919031) = box18909_0_gram20_run0 :=
  box18909_0_gram20_run0_eq

private def box18909_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram20_run0 0 0 1 9 (45967291342151) false).map Grid.toRows)
private def box18909_0_gram20_left : Option (Grid 12) := box18909_0_gram20_leftRows.map Grid.ofRows
private theorem box18909_0_gram20_left_eq : splitChild? row18909Orientation.signs box18909_0_gram20_run0 0 0 1 9 (45967291342151) false = box18909_0_gram20_left := by decide +kernel

private def box18909_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram20_run0 0 0 1 9 (45967291342151) true).map Grid.toRows)
private def box18909_0_gram20_right : Option (Grid 12) := box18909_0_gram20_rightRows.map Grid.ofRows
private theorem box18909_0_gram20_right_eq : splitChild? row18909Orientation.signs box18909_0_gram20_run0 0 0 1 9 (45967291342151) true = box18909_0_gram20_right := by decide +kernel

private def box18909_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram20_left.bind (run row18909Orientation.signs 32 0x5421428082302130321082b6b29642962196b97664956195b765b26591658673b5639253b56263529532653276916591645140515021876021303210549621966395619564536352605295326532769165917021502121303210729621966372617295327691213032107296619472937093215375915491539143917291))).map Grid.toRows)
private def box18909_0_gram21_run0 : Option (Grid 12) := box18909_0_gram21_run0Rows.map Grid.ofRows
private theorem box18909_0_gram21_run0_eq : (box18909_0_gram20_left.bind (run row18909Orientation.signs 32 0x5421428082302130321082b6b29642962196b97664956195b765b26591658673b5639253b56263529532653276916591645140515021876021303210549621966395619564536352605295326532769165917021502121303210729621966372617295327691213032107296619472937093215375915491539143917291)) = box18909_0_gram21_run0 := by decide +kernel

private def box18909_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram21_run0.bind (run row18909Orientation.signs 31 0x5421428082302130321082b6b29642962196b97664956195b765b26591658673b5639253b562635295326532769165916451405150218760213032105496))).map Grid.toRows)
private def box18909_0_gram21_run32 : Option (Grid 12) := box18909_0_gram21_run32Rows.map Grid.ofRows
private theorem box18909_0_gram21_run32_eq : (box18909_0_gram21_run0.bind (run row18909Orientation.signs 31 0x5421428082302130321082b6b29642962196b97664956195b765b26591658673b5639253b562635295326532769165916451405150218760213032105496)) = box18909_0_gram21_run32 := by decide +kernel

private theorem box18909_0_gram21_run : box18909_0_gram20_left.bind (run row18909Orientation.signs 63 0x5421428082302130321082b6b29642962196b97664956195b765b26591658673b5639253b56263529532653276916591645140515021876021303210549621966395619564536352605295326532769165917021502121303210729621966372617295327691213032107296619472937093215375915491539143917291) = box18909_0_gram21_run32 :=
  run_from_eq row18909Orientation.signs 32 31 0x5421428082302130321082b6b29642962196b97664956195b765b26591658673b5639253b56263529532653276916591645140515021876021303210549621966395619564536352605295326532769165917021502121303210729621966372617295327691213032107296619472937093215375915491539143917291 box18909_0_gram21_run0_eq (box18909_0_gram21_run32_eq)

def box18909_0_gram21 : Tree 12 := .close 63 0x5421428082302130321082b6b29642962196b97664956195b765b26591658673b5639253b56263529532653276916591645140515021876021303210549621966395619564536352605295326532769165917021502121303210729621966372617295327691213032107296619472937093215375915491539143917291
private theorem box18909_0_gram21_checked : box18909_0_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram21_run (by decide +kernel)

private def box18909_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram20_right.bind (run row18909Orientation.signs 22 0x7631762163212130321072962196619464936193725363924351639032109253215354915391935195319031))).map Grid.toRows)
private def box18909_0_gram22_run0 : Option (Grid 12) := box18909_0_gram22_run0Rows.map Grid.ofRows
private theorem box18909_0_gram22_run0_eq : (box18909_0_gram20_right.bind (run row18909Orientation.signs 22 0x7631762163212130321072962196619464936193725363924351639032109253215354915391935195319031)) = box18909_0_gram22_run0 := by decide +kernel

private theorem box18909_0_gram22_run : box18909_0_gram20_right.bind (run row18909Orientation.signs 22 0x7631762163212130321072962196619464936193725363924351639032109253215354915391935195319031) = box18909_0_gram22_run0 :=
  box18909_0_gram22_run0_eq

def box18909_0_gram22 : Tree 12 := .close 22 0x7631762163212130321072962196619464936193725363924351639032109253215354915391935195319031
private theorem box18909_0_gram22_checked : box18909_0_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram22_run (by decide +kernel)

def box18909_0_gram20 : Tree 12 := .split 7 0x6120609292539532639753919031 1 9 (45967291342151) box18909_0_gram21 box18909_0_gram22
private theorem box18909_0_gram20_checked : box18909_0_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram20_run box18909_0_gram20_left_eq box18909_0_gram20_right_eq box18909_0_gram21_checked box18909_0_gram22_checked

private def box18909_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram19_right.bind (run row18909Orientation.signs 12 0x617276917296769364936392639061206092925395329031))).map Grid.toRows)
private def box18909_0_gram23_run0 : Option (Grid 12) := box18909_0_gram23_run0Rows.map Grid.ofRows
private theorem box18909_0_gram23_run0_eq : (box18909_0_gram19_right.bind (run row18909Orientation.signs 12 0x617276917296769364936392639061206092925395329031)) = box18909_0_gram23_run0 := by decide +kernel

private theorem box18909_0_gram23_run : box18909_0_gram19_right.bind (run row18909Orientation.signs 12 0x617276917296769364936392639061206092925395329031) = box18909_0_gram23_run0 :=
  box18909_0_gram23_run0_eq

private def box18909_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram23_run0 0 0 1 9 (45967291342151) false).map Grid.toRows)
private def box18909_0_gram23_left : Option (Grid 12) := box18909_0_gram23_leftRows.map Grid.ofRows
private theorem box18909_0_gram23_left_eq : splitChild? row18909Orientation.signs box18909_0_gram23_run0 0 0 1 9 (45967291342151) false = box18909_0_gram23_left := by decide +kernel

private def box18909_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram23_run0 0 0 1 9 (45967291342151) true).map Grid.toRows)
private def box18909_0_gram23_right : Option (Grid 12) := box18909_0_gram23_rightRows.map Grid.ofRows
private theorem box18909_0_gram23_right_eq : splitChild? row18909Orientation.signs box18909_0_gram23_run0 0 0 1 9 (45967291342151) true = box18909_0_gram23_right := by decide +kernel

private def box18909_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram23_left.bind (run row18909Orientation.signs 32 0x618381438631432163b8429686949831649581436472b362953254326591749163915391729174614251543143212130321042962196617295327132649121303210219661727291423121303210729621964395925361729532769172912130321072962196619461727691549143917291))).map Grid.toRows)
private def box18909_0_gram24_run0 : Option (Grid 12) := box18909_0_gram24_run0Rows.map Grid.ofRows
private theorem box18909_0_gram24_run0_eq : (box18909_0_gram23_left.bind (run row18909Orientation.signs 32 0x618381438631432163b8429686949831649581436472b362953254326591749163915391729174614251543143212130321042962196617295327132649121303210219661727291423121303210729621964395925361729532769172912130321072962196619461727691549143917291)) = box18909_0_gram24_run0 := by decide +kernel

private def box18909_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram24_run0.bind (run row18909Orientation.signs 25 0x618381438631432163b8429686949831649581436472b3629532543265917491639153917291746142515431432121303210))).map Grid.toRows)
private def box18909_0_gram24_run32 : Option (Grid 12) := box18909_0_gram24_run32Rows.map Grid.ofRows
private theorem box18909_0_gram24_run32_eq : (box18909_0_gram24_run0.bind (run row18909Orientation.signs 25 0x618381438631432163b8429686949831649581436472b3629532543265917491639153917291746142515431432121303210)) = box18909_0_gram24_run32 := by decide +kernel

private theorem box18909_0_gram24_run : box18909_0_gram23_left.bind (run row18909Orientation.signs 57 0x618381438631432163b8429686949831649581436472b362953254326591749163915391729174614251543143212130321042962196617295327132649121303210219661727291423121303210729621964395925361729532769172912130321072962196619461727691549143917291) = box18909_0_gram24_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x618381438631432163b8429686949831649581436472b362953254326591749163915391729174614251543143212130321042962196617295327132649121303210219661727291423121303210729621964395925361729532769172912130321072962196619461727691549143917291 box18909_0_gram24_run0_eq (box18909_0_gram24_run32_eq)

def box18909_0_gram24 : Tree 12 := .close 57 0x618381438631432163b8429686949831649581436472b362953254326591749163915391729174614251543143212130321042962196617295327132649121303210219661727291423121303210729621964395925361729532769172912130321072962196619461727691549143917291
private theorem box18909_0_gram24_checked : box18909_0_gram24.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram24_run (by decide +kernel)

private def box18909_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram23_right.bind (run row18909Orientation.signs 13 0x3120219661946493619363526591321021964395937561945491))).map Grid.toRows)
private def box18909_0_gram25_run0 : Option (Grid 12) := box18909_0_gram25_run0Rows.map Grid.ofRows
private theorem box18909_0_gram25_run0_eq : (box18909_0_gram23_right.bind (run row18909Orientation.signs 13 0x3120219661946493619363526591321021964395937561945491)) = box18909_0_gram25_run0 := by decide +kernel

private theorem box18909_0_gram25_run : box18909_0_gram23_right.bind (run row18909Orientation.signs 13 0x3120219661946493619363526591321021964395937561945491) = box18909_0_gram25_run0 :=
  box18909_0_gram25_run0_eq

def box18909_0_gram25 : Tree 12 := .close 13 0x3120219661946493619363526591321021964395937561945491
private theorem box18909_0_gram25_checked : box18909_0_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram25_run (by decide +kernel)

def box18909_0_gram23 : Tree 12 := .split 12 0x617276917296769364936392639061206092925395329031 1 9 (45967291342151) box18909_0_gram24 box18909_0_gram25
private theorem box18909_0_gram23_checked : box18909_0_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram23_run box18909_0_gram23_left_eq box18909_0_gram23_right_eq box18909_0_gram24_checked box18909_0_gram25_checked

def box18909_0_gram19 : Tree 12 := .split 3 0x9051b2969253 3 9 (-55775755377473) box18909_0_gram20 box18909_0_gram23
private theorem box18909_0_gram19_checked : box18909_0_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram19_run box18909_0_gram19_left_eq box18909_0_gram19_right_eq box18909_0_gram20_checked box18909_0_gram23_checked

private def box18909_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram18_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_0_gram26_run0 : Option (Grid 12) := box18909_0_gram26_run0Rows.map Grid.ofRows
private theorem box18909_0_gram26_run0_eq : (box18909_0_gram18_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_0_gram26_run0 := by decide +kernel

private theorem box18909_0_gram26_run : box18909_0_gram18_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_0_gram26_run0 :=
  box18909_0_gram26_run0_eq

private def box18909_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram26_run0 0 0 3 9 (-54457000363568) false).map Grid.toRows)
private def box18909_0_gram26_left : Option (Grid 12) := box18909_0_gram26_leftRows.map Grid.ofRows
private theorem box18909_0_gram26_left_eq : splitChild? row18909Orientation.signs box18909_0_gram26_run0 0 0 3 9 (-54457000363568) false = box18909_0_gram26_left := by decide +kernel

private def box18909_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram26_run0 0 0 3 9 (-54457000363568) true).map Grid.toRows)
private def box18909_0_gram26_right : Option (Grid 12) := box18909_0_gram26_rightRows.map Grid.ofRows
private theorem box18909_0_gram26_right_eq : splitChild? row18909Orientation.signs box18909_0_gram26_run0 0 0 3 9 (-54457000363568) true = box18909_0_gram26_right := by decide +kernel

private def box18909_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram26_left.bind (run row18909Orientation.signs 4 0x7253639775939253))).map Grid.toRows)
private def box18909_0_gram27_run0 : Option (Grid 12) := box18909_0_gram27_run0Rows.map Grid.ofRows
private theorem box18909_0_gram27_run0_eq : (box18909_0_gram26_left.bind (run row18909Orientation.signs 4 0x7253639775939253)) = box18909_0_gram27_run0 := by decide +kernel

private theorem box18909_0_gram27_run : box18909_0_gram26_left.bind (run row18909Orientation.signs 4 0x7253639775939253) = box18909_0_gram27_run0 :=
  box18909_0_gram27_run0_eq

private def box18909_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram27_run0 0 0 1 9 (45967291342151) false).map Grid.toRows)
private def box18909_0_gram27_left : Option (Grid 12) := box18909_0_gram27_leftRows.map Grid.ofRows
private theorem box18909_0_gram27_left_eq : splitChild? row18909Orientation.signs box18909_0_gram27_run0 0 0 1 9 (45967291342151) false = box18909_0_gram27_left := by decide +kernel

private def box18909_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram27_run0 0 0 1 9 (45967291342151) true).map Grid.toRows)
private def box18909_0_gram27_right : Option (Grid 12) := box18909_0_gram27_rightRows.map Grid.ofRows
private theorem box18909_0_gram27_right_eq : splitChild? row18909Orientation.signs box18909_0_gram27_run0 0 0 1 9 (45967291342151) true = box18909_0_gram27_right := by decide +kernel

private def box18909_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram27_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971a195a971a195a971a1756194759143917291))).map Grid.toRows)
private def box18909_0_gram28_run0 : Option (Grid 12) := box18909_0_gram28_run0Rows.map Grid.ofRows
private theorem box18909_0_gram28_run0_eq : (box18909_0_gram27_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971a195a971a195a971a1756194759143917291)) = box18909_0_gram28_run0 := by decide +kernel

private theorem box18909_0_gram28_run : box18909_0_gram27_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971a195a971a195a971a1756194759143917291) = box18909_0_gram28_run0 :=
  box18909_0_gram28_run0_eq

private def box18909_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram28_run0 0 0 5 9 (20813727491842) false).map Grid.toRows)
private def box18909_0_gram28_left : Option (Grid 12) := box18909_0_gram28_leftRows.map Grid.ofRows
private theorem box18909_0_gram28_left_eq : splitChild? row18909Orientation.signs box18909_0_gram28_run0 0 0 5 9 (20813727491842) false = box18909_0_gram28_left := by decide +kernel

private def box18909_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram28_run0 0 0 5 9 (20813727491842) true).map Grid.toRows)
private def box18909_0_gram28_right : Option (Grid 12) := box18909_0_gram28_rightRows.map Grid.ofRows
private theorem box18909_0_gram28_right_eq : splitChild? row18909Orientation.signs box18909_0_gram28_run0 0 0 5 9 (20813727491842) true = box18909_0_gram28_right := by decide +kernel

private def box18909_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram28_left.bind (run row18909Orientation.signs 8 0x6120a1956092854192535491a9719051))).map Grid.toRows)
private def box18909_0_gram29_run0 : Option (Grid 12) := box18909_0_gram29_run0Rows.map Grid.ofRows
private theorem box18909_0_gram29_run0_eq : (box18909_0_gram28_left.bind (run row18909Orientation.signs 8 0x6120a1956092854192535491a9719051)) = box18909_0_gram29_run0 := by decide +kernel

private theorem box18909_0_gram29_run : box18909_0_gram28_left.bind (run row18909Orientation.signs 8 0x6120a1956092854192535491a9719051) = box18909_0_gram29_run0 :=
  box18909_0_gram29_run0_eq

private def box18909_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram29_run0 0 0 3 9 (-74880561508397) false).map Grid.toRows)
private def box18909_0_gram29_left : Option (Grid 12) := box18909_0_gram29_leftRows.map Grid.ofRows
private theorem box18909_0_gram29_left_eq : splitChild? row18909Orientation.signs box18909_0_gram29_run0 0 0 3 9 (-74880561508397) false = box18909_0_gram29_left := by decide +kernel

private def box18909_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram29_run0 0 0 3 9 (-74880561508397) true).map Grid.toRows)
private def box18909_0_gram29_right : Option (Grid 12) := box18909_0_gram29_rightRows.map Grid.ofRows
private theorem box18909_0_gram29_right_eq : splitChild? row18909Orientation.signs box18909_0_gram29_run0 0 0 3 9 (-74880561508397) true = box18909_0_gram29_right := by decide +kernel

private def box18909_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram29_left.bind (run row18909Orientation.signs 32 0x9642926142515421213032105496429621966495619592636453925365322130321021969263637261727691612032102153609276a1a691a97163977296a19572937193925353914391a971))).map Grid.toRows)
private def box18909_0_gram30_run0 : Option (Grid 12) := box18909_0_gram30_run0Rows.map Grid.ofRows
private theorem box18909_0_gram30_run0_eq : (box18909_0_gram29_left.bind (run row18909Orientation.signs 32 0x9642926142515421213032105496429621966495619592636453925365322130321021969263637261727691612032102153609276a1a691a97163977296a19572937193925353914391a971)) = box18909_0_gram30_run0 := by decide +kernel

private def box18909_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram30_run0.bind (run row18909Orientation.signs 6 0x964292614251542121303210))).map Grid.toRows)
private def box18909_0_gram30_run32 : Option (Grid 12) := box18909_0_gram30_run32Rows.map Grid.ofRows
private theorem box18909_0_gram30_run32_eq : (box18909_0_gram30_run0.bind (run row18909Orientation.signs 6 0x964292614251542121303210)) = box18909_0_gram30_run32 := by decide +kernel

private theorem box18909_0_gram30_run : box18909_0_gram29_left.bind (run row18909Orientation.signs 38 0x9642926142515421213032105496429621966495619592636453925365322130321021969263637261727691612032102153609276a1a691a97163977296a19572937193925353914391a971) = box18909_0_gram30_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x9642926142515421213032105496429621966495619592636453925365322130321021969263637261727691612032102153609276a1a691a97163977296a19572937193925353914391a971 box18909_0_gram30_run0_eq (box18909_0_gram30_run32_eq)

def box18909_0_gram30 : Tree 12 := .close 38 0x9642926142515421213032105496429621966495619592636453925365322130321021969263637261727691612032102153609276a1a691a97163977296a19572937193925353914391a971
private theorem box18909_0_gram30_checked : box18909_0_gram30.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram30_run (by decide +kernel)

private def box18909_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram29_right.bind (run row18909Orientation.signs 32 0x8163814361324321865085402130321065ba54964296219664956395b5639253617265326431603150212130321054967296219663957293645392536372617260526532a69176916591502121303210219663726172769121306120321072932153609276a1a691a971321072964395a195925321535391a971))).map Grid.toRows)
private def box18909_0_gram31_run0 : Option (Grid 12) := box18909_0_gram31_run0Rows.map Grid.ofRows
private theorem box18909_0_gram31_run0_eq : (box18909_0_gram29_right.bind (run row18909Orientation.signs 32 0x8163814361324321865085402130321065ba54964296219664956395b5639253617265326431603150212130321054967296219663957293645392536372617260526532a69176916591502121303210219663726172769121306120321072932153609276a1a691a971321072964395a195925321535391a971)) = box18909_0_gram31_run0 := by decide +kernel

private def box18909_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram31_run0.bind (run row18909Orientation.signs 29 0x8163814361324321865085402130321065ba54964296219664956395b56392536172653264316031502121303210549672962196639572936453))).map Grid.toRows)
private def box18909_0_gram31_run32 : Option (Grid 12) := box18909_0_gram31_run32Rows.map Grid.ofRows
private theorem box18909_0_gram31_run32_eq : (box18909_0_gram31_run0.bind (run row18909Orientation.signs 29 0x8163814361324321865085402130321065ba54964296219664956395b56392536172653264316031502121303210549672962196639572936453)) = box18909_0_gram31_run32 := by decide +kernel

private theorem box18909_0_gram31_run : box18909_0_gram29_right.bind (run row18909Orientation.signs 61 0x8163814361324321865085402130321065ba54964296219664956395b5639253617265326431603150212130321054967296219663957293645392536372617260526532a69176916591502121303210219663726172769121306120321072932153609276a1a691a971321072964395a195925321535391a971) = box18909_0_gram31_run32 :=
  run_from_eq row18909Orientation.signs 32 29 0x8163814361324321865085402130321065ba54964296219664956395b5639253617265326431603150212130321054967296219663957293645392536372617260526532a69176916591502121303210219663726172769121306120321072932153609276a1a691a971321072964395a195925321535391a971 box18909_0_gram31_run0_eq (box18909_0_gram31_run32_eq)

def box18909_0_gram31 : Tree 12 := .close 61 0x8163814361324321865085402130321065ba54964296219664956395b5639253617265326431603150212130321054967296219663957293645392536372617260526532a69176916591502121303210219663726172769121306120321072932153609276a1a691a971321072964395a195925321535391a971
private theorem box18909_0_gram31_checked : box18909_0_gram31.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram31_run (by decide +kernel)

def box18909_0_gram29 : Tree 12 := .split 8 0x6120a1956092854192535491a9719051 3 9 (-74880561508397) box18909_0_gram30 box18909_0_gram31
private theorem box18909_0_gram29_checked : box18909_0_gram29.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram29_run box18909_0_gram29_left_eq box18909_0_gram29_right_eq box18909_0_gram30_checked box18909_0_gram31_checked

private def box18909_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram28_right.bind (run row18909Orientation.signs 32 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a84021303210549672964296219692a5a495639592536172a05265327691a49164917291a251a02150214380213032107296219692a5925363726172769165917291a971a251a051405150212130321021966172769172916120729692a5a1956052a971a251502121303210a19592532153a97121303210a195215376a1a691a971a19554915391a971))).map Grid.toRows)
private def box18909_0_gram32_run0 : Option (Grid 12) := box18909_0_gram32_run0Rows.map Grid.ofRows
private theorem box18909_0_gram32_run0_eq : (box18909_0_gram28_right.bind (run row18909Orientation.signs 32 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a84021303210549672964296219692a5a495639592536172a05265327691a49164917291a251a02150214380213032107296219692a5925363726172769165917291a971a251a051405150212130321021966172769172916120729692a5a1956052a971a251502121303210a19592532153a97121303210a195215376a1a691a971a19554915391a971)) = box18909_0_gram32_run0 := by decide +kernel

private def box18909_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram32_run0.bind (run row18909Orientation.signs 32 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a84021303210549672964296219692a5a495639592536172a05265327691a49164917291a251a02150214380213032107296219692a5925363726172769165917291a971a251a0514051))).map Grid.toRows)
private def box18909_0_gram32_run32 : Option (Grid 12) := box18909_0_gram32_run32Rows.map Grid.ofRows
private theorem box18909_0_gram32_run32_eq : (box18909_0_gram32_run0.bind (run row18909Orientation.signs 32 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a84021303210549672964296219692a5a495639592536172a05265327691a49164917291a251a02150214380213032107296219692a5925363726172769165917291a971a251a0514051)) = box18909_0_gram32_run32 := by decide +kernel

private def box18909_0_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram32_run32.bind (run row18909Orientation.signs 32 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a8402130321054967296))).map Grid.toRows)
private def box18909_0_gram32_run64 : Option (Grid 12) := box18909_0_gram32_run64Rows.map Grid.ofRows
private theorem box18909_0_gram32_run64_eq : (box18909_0_gram32_run32.bind (run row18909Orientation.signs 32 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a8402130321054967296)) = box18909_0_gram32_run64 := by decide +kernel

private def box18909_0_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram32_run64.bind (run row18909Orientation.signs 11 0x21656583618361726532769172918541863121303210))).map Grid.toRows)
private def box18909_0_gram32_run96 : Option (Grid 12) := box18909_0_gram32_run96Rows.map Grid.ofRows
private theorem box18909_0_gram32_run96_eq : (box18909_0_gram32_run64.bind (run row18909Orientation.signs 11 0x21656583618361726532769172918541863121303210)) = box18909_0_gram32_run96 := by decide +kernel

private theorem box18909_0_gram32_run : box18909_0_gram28_right.bind (run row18909Orientation.signs 107 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a84021303210549672964296219692a5a495639592536172a05265327691a49164917291a251a02150214380213032107296219692a5925363726172769165917291a971a251a051405150212130321021966172769172916120729692a5a1956052a971a251502121303210a19592532153a97121303210a195215376a1a691a971a19554915391a971) = box18909_0_gram32_run96 :=
  run_from_eq row18909Orientation.signs 32 75 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a84021303210549672964296219692a5a495639592536172a05265327691a49164917291a251a02150214380213032107296219692a5925363726172769165917291a971a251a051405150212130321021966172769172916120729692a5a1956052a971a251502121303210a19592532153a97121303210a195215376a1a691a971a19554915391a971 box18909_0_gram32_run0_eq (run_from_eq row18909Orientation.signs 32 43 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a84021303210549672964296219692a5a495639592536172a05265327691a49164917291a251a02150214380213032107296219692a5925363726172769165917291a971a251a0514051 box18909_0_gram32_run32_eq (run_from_eq row18909Orientation.signs 32 11 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a8402130321054967296 box18909_0_gram32_run64_eq (box18909_0_gram32_run96_eq)))

def box18909_0_gram32 : Tree 12 := .close 107 0x2165658361836172653276917291854186312130321086ba219692a5814361725432a69176917291a971a671a25143214296219692a564956395a19561726532643276917291a25142514321a84021303210549672964296219692a5a495639592536172a05265327691a49164917291a251a02150214380213032107296219692a5925363726172769165917291a971a251a051405150212130321021966172769172916120729692a5a1956052a971a251502121303210a19592532153a97121303210a195215376a1a691a971a19554915391a971
private theorem box18909_0_gram32_checked : box18909_0_gram32.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram32_run (by decide +kernel)

def box18909_0_gram28 : Tree 12 := .split 15 0xa195a971a195a971a195a971a195a971a195a971a1756194759143917291 5 9 (20813727491842) box18909_0_gram29 box18909_0_gram32
private theorem box18909_0_gram28_checked : box18909_0_gram28.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram28_run box18909_0_gram28_left_eq box18909_0_gram28_right_eq box18909_0_gram29_checked box18909_0_gram32_checked

private def box18909_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram27_right.bind (run row18909Orientation.signs 2 0x43515491))).map Grid.toRows)
private def box18909_0_gram33_run0 : Option (Grid 12) := box18909_0_gram33_run0Rows.map Grid.ofRows
private theorem box18909_0_gram33_run0_eq : (box18909_0_gram27_right.bind (run row18909Orientation.signs 2 0x43515491)) = box18909_0_gram33_run0 := by decide +kernel

private theorem box18909_0_gram33_run : box18909_0_gram27_right.bind (run row18909Orientation.signs 2 0x43515491) = box18909_0_gram33_run0 :=
  box18909_0_gram33_run0_eq

private def box18909_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram33_run0 0 0 5 9 (20813727491842) false).map Grid.toRows)
private def box18909_0_gram33_left : Option (Grid 12) := box18909_0_gram33_leftRows.map Grid.ofRows
private theorem box18909_0_gram33_left_eq : splitChild? row18909Orientation.signs box18909_0_gram33_run0 0 0 5 9 (20813727491842) false = box18909_0_gram33_left := by decide +kernel

private def box18909_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram33_run0 0 0 5 9 (20813727491842) true).map Grid.toRows)
private def box18909_0_gram33_right : Option (Grid 12) := box18909_0_gram33_rightRows.map Grid.ofRows
private theorem box18909_0_gram33_right_eq : splitChild? row18909Orientation.signs box18909_0_gram33_run0 0 0 5 9 (20813727491842) true = box18909_0_gram33_right := by decide +kernel

private def box18909_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram33_left.bind (run row18909Orientation.signs 22 0x3120219661946493619363526591659461946493619363926390609243959253905150313210215354915391))).map Grid.toRows)
private def box18909_0_gram34_run0 : Option (Grid 12) := box18909_0_gram34_run0Rows.map Grid.ofRows
private theorem box18909_0_gram34_run0_eq : (box18909_0_gram33_left.bind (run row18909Orientation.signs 22 0x3120219661946493619363526591659461946493619363926390609243959253905150313210215354915391)) = box18909_0_gram34_run0 := by decide +kernel

private theorem box18909_0_gram34_run : box18909_0_gram33_left.bind (run row18909Orientation.signs 22 0x3120219661946493619363526591659461946493619363926390609243959253905150313210215354915391) = box18909_0_gram34_run0 :=
  box18909_0_gram34_run0_eq

def box18909_0_gram34 : Tree 12 := .close 22 0x3120219661946493619363526591659461946493619363926390609243959253905150313210215354915391
private theorem box18909_0_gram34_checked : box18909_0_gram34.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram34_run (by decide +kernel)

private def box18909_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram33_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_0_gram35_run0 : Option (Grid 12) := box18909_0_gram35_run0Rows.map Grid.ofRows
private theorem box18909_0_gram35_run0_eq : (box18909_0_gram33_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_0_gram35_run0 := by decide +kernel

private theorem box18909_0_gram35_run : box18909_0_gram33_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_0_gram35_run0 :=
  box18909_0_gram35_run0_eq

private def box18909_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram35_run0 0 0 3 9 (-74880561508397) false).map Grid.toRows)
private def box18909_0_gram35_left : Option (Grid 12) := box18909_0_gram35_leftRows.map Grid.ofRows
private theorem box18909_0_gram35_left_eq : splitChild? row18909Orientation.signs box18909_0_gram35_run0 0 0 3 9 (-74880561508397) false = box18909_0_gram35_left := by decide +kernel

private def box18909_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram35_run0 0 0 3 9 (-74880561508397) true).map Grid.toRows)
private def box18909_0_gram35_right : Option (Grid 12) := box18909_0_gram35_rightRows.map Grid.ofRows
private theorem box18909_0_gram35_right_eq : splitChild? row18909Orientation.signs box18909_0_gram35_run0 0 0 3 9 (-74880561508397) true = box18909_0_gram35_right := by decide +kernel

private def box18909_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram35_left.bind (run row18909Orientation.signs 12 0x916561946453615265323210639765932153539143916390))).map Grid.toRows)
private def box18909_0_gram36_run0 : Option (Grid 12) := box18909_0_gram36_run0Rows.map Grid.ofRows
private theorem box18909_0_gram36_run0_eq : (box18909_0_gram35_left.bind (run row18909Orientation.signs 12 0x916561946453615265323210639765932153539143916390)) = box18909_0_gram36_run0 := by decide +kernel

private theorem box18909_0_gram36_run : box18909_0_gram35_left.bind (run row18909Orientation.signs 12 0x916561946453615265323210639765932153539143916390) = box18909_0_gram36_run0 :=
  box18909_0_gram36_run0_eq

def box18909_0_gram36 : Tree 12 := .close 12 0x916561946453615265323210639765932153539143916390
private theorem box18909_0_gram36_checked : box18909_0_gram36.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram36_run (by decide +kernel)

private def box18909_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram35_right.bind (run row18909Orientation.signs 14 0x91656194645361526532639161946593649363926390609292534391))).map Grid.toRows)
private def box18909_0_gram37_run0 : Option (Grid 12) := box18909_0_gram37_run0Rows.map Grid.ofRows
private theorem box18909_0_gram37_run0_eq : (box18909_0_gram35_right.bind (run row18909Orientation.signs 14 0x91656194645361526532639161946593649363926390609292534391)) = box18909_0_gram37_run0 := by decide +kernel

private theorem box18909_0_gram37_run : box18909_0_gram35_right.bind (run row18909Orientation.signs 14 0x91656194645361526532639161946593649363926390609292534391) = box18909_0_gram37_run0 :=
  box18909_0_gram37_run0_eq

def box18909_0_gram37 : Tree 12 := .close 14 0x91656194645361526532639161946593649363926390609292534391
private theorem box18909_0_gram37_checked : box18909_0_gram37.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram37_run (by decide +kernel)

def box18909_0_gram35 : Tree 12 := .split 1 0x9051 3 9 (-74880561508397) box18909_0_gram36 box18909_0_gram37
private theorem box18909_0_gram35_checked : box18909_0_gram35.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram33_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram35_run box18909_0_gram35_left_eq box18909_0_gram35_right_eq box18909_0_gram36_checked box18909_0_gram37_checked

def box18909_0_gram33 : Tree 12 := .split 2 0x43515491 5 9 (20813727491842) box18909_0_gram34 box18909_0_gram35
private theorem box18909_0_gram33_checked : box18909_0_gram33.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram33_run box18909_0_gram33_left_eq box18909_0_gram33_right_eq box18909_0_gram34_checked box18909_0_gram35_checked

def box18909_0_gram27 : Tree 12 := .split 4 0x7253639775939253 1 9 (45967291342151) box18909_0_gram28 box18909_0_gram33
private theorem box18909_0_gram27_checked : box18909_0_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram27_run box18909_0_gram27_left_eq box18909_0_gram27_right_eq box18909_0_gram28_checked box18909_0_gram33_checked

private def box18909_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram26_right.bind (run row18909Orientation.signs 2 0xb2969253))).map Grid.toRows)
private def box18909_0_gram38_run0 : Option (Grid 12) := box18909_0_gram38_run0Rows.map Grid.ofRows
private theorem box18909_0_gram38_run0_eq : (box18909_0_gram26_right.bind (run row18909Orientation.signs 2 0xb2969253)) = box18909_0_gram38_run0 := by decide +kernel

private theorem box18909_0_gram38_run : box18909_0_gram26_right.bind (run row18909Orientation.signs 2 0xb2969253) = box18909_0_gram38_run0 :=
  box18909_0_gram38_run0_eq

private def box18909_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram38_run0 0 0 1 9 (45967291342151) false).map Grid.toRows)
private def box18909_0_gram38_left : Option (Grid 12) := box18909_0_gram38_leftRows.map Grid.ofRows
private theorem box18909_0_gram38_left_eq : splitChild? row18909Orientation.signs box18909_0_gram38_run0 0 0 1 9 (45967291342151) false = box18909_0_gram38_left := by decide +kernel

private def box18909_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram38_run0 0 0 1 9 (45967291342151) true).map Grid.toRows)
private def box18909_0_gram38_right : Option (Grid 12) := box18909_0_gram38_rightRows.map Grid.ofRows
private theorem box18909_0_gram38_right_eq : splitChild? row18909Orientation.signs box18909_0_gram38_run0 0 0 1 9 (45967291342151) true = box18909_0_gram38_right := by decide +kernel

private def box18909_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram38_left.bind (run row18909Orientation.signs 32 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093617295326032769163917291a9712130321072962196a19561727291a9719051923185302130321072962196a1956172953276917291a97192312130321072962196a1956392617276917291a97192312130612032107296a1956092a9719051923150315021639021303210a175619475932153609275915391439192319031))).map Grid.toRows)
private def box18909_0_gram39_run0 : Option (Grid 12) := box18909_0_gram39_run0Rows.map Grid.ofRows
private theorem box18909_0_gram39_run0_eq : (box18909_0_gram38_left.bind (run row18909Orientation.signs 32 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093617295326032769163917291a9712130321072962196a19561727291a9719051923185302130321072962196a1956172953276917291a97192312130321072962196a1956392617276917291a97192312130612032107296a1956092a9719051923150315021639021303210a175619475932153609275915391439192319031)) = box18909_0_gram39_run0 := by decide +kernel

private def box18909_0_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram39_run0.bind (run row18909Orientation.signs 32 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093617295326032769163917291a9712130321072962196a19561727291a9719051923185302130321072962196a1956172953276917291a9719231213032107296))).map Grid.toRows)
private def box18909_0_gram39_run32 : Option (Grid 12) := box18909_0_gram39_run32Rows.map Grid.ofRows
private theorem box18909_0_gram39_run32_eq : (box18909_0_gram39_run0.bind (run row18909Orientation.signs 32 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093617295326032769163917291a9712130321072962196a19561727291a9719051923185302130321072962196a1956172953276917291a9719231213032107296)) = box18909_0_gram39_run32 := by decide +kernel

private def box18909_0_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram39_run32.bind (run row18909Orientation.signs 32 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093))).map Grid.toRows)
private def box18909_0_gram39_run64 : Option (Grid 12) := box18909_0_gram39_run64Rows.map Grid.ofRows
private theorem box18909_0_gram39_run64_eq : (box18909_0_gram39_run32.bind (run row18909Orientation.signs 32 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093)) = box18909_0_gram39_run64 := by decide +kernel

private def box18909_0_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram39_run64.bind (run row18909Orientation.signs 24 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba))).map Grid.toRows)
private def box18909_0_gram39_run96 : Option (Grid 12) := box18909_0_gram39_run96Rows.map Grid.ofRows
private theorem box18909_0_gram39_run96_eq : (box18909_0_gram39_run64.bind (run row18909Orientation.signs 24 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba)) = box18909_0_gram39_run96 := by decide +kernel

private theorem box18909_0_gram39_run : box18909_0_gram38_left.bind (run row18909Orientation.signs 120 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093617295326032769163917291a9712130321072962196a19561727291a9719051923185302130321072962196a1956172953276917291a97192312130321072962196a1956392617276917291a97192312130612032107296a1956092a9719051923150315021639021303210a175619475932153609275915391439192319031) = box18909_0_gram39_run96 :=
  run_from_eq row18909Orientation.signs 32 88 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093617295326032769163917291a9712130321072962196a19561727291a9719051923185302130321072962196a1956172953276917291a97192312130321072962196a1956392617276917291a97192312130612032107296a1956092a9719051923150315021639021303210a175619475932153609275915391439192319031 box18909_0_gram39_run0_eq (run_from_eq row18909Orientation.signs 32 56 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093617295326032769163917291a9712130321072962196a19561727291a9719051923185302130321072962196a1956172953276917291a9719231213032107296 box18909_0_gram39_run32_eq (run_from_eq row18909Orientation.signs 32 24 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093 box18909_0_gram39_run64_eq (box18909_0_gram39_run96_eq)))

def box18909_0_gram39 : Tree 12 := .close 120 0x86318650854086ba63bab3a8a395a87381436172b362a35295325432a2514051543153214321502187602130321086ba729642962196a395a1957093a8736172a35295326032a691769165916491549163917291a971a671a25190519231423187602130321072962196a395a1957093617295326032769163917291a9712130321072962196a19561727291a9719051923185302130321072962196a1956172953276917291a97192312130321072962196a1956392617276917291a97192312130612032107296a1956092a9719051923150315021639021303210a175619475932153609275915391439192319031
private theorem box18909_0_gram39_checked : box18909_0_gram39.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram39_run (by decide +kernel)

private def box18909_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram38_right.bind (run row18909Orientation.signs 4 0x4391439554919031))).map Grid.toRows)
private def box18909_0_gram40_run0 : Option (Grid 12) := box18909_0_gram40_run0Rows.map Grid.ofRows
private theorem box18909_0_gram40_run0_eq : (box18909_0_gram38_right.bind (run row18909Orientation.signs 4 0x4391439554919031)) = box18909_0_gram40_run0 := by decide +kernel

private theorem box18909_0_gram40_run : box18909_0_gram38_right.bind (run row18909Orientation.signs 4 0x4391439554919031) = box18909_0_gram40_run0 :=
  box18909_0_gram40_run0_eq

private def box18909_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram40_run0 0 0 5 9 (20813727491842) false).map Grid.toRows)
private def box18909_0_gram40_left : Option (Grid 12) := box18909_0_gram40_leftRows.map Grid.ofRows
private theorem box18909_0_gram40_left_eq : splitChild? row18909Orientation.signs box18909_0_gram40_run0 0 0 5 9 (20813727491842) false = box18909_0_gram40_left := by decide +kernel

private def box18909_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram40_run0 0 0 5 9 (20813727491842) true).map Grid.toRows)
private def box18909_0_gram40_right : Option (Grid 12) := box18909_0_gram40_rightRows.map Grid.ofRows
private theorem box18909_0_gram40_right_eq : splitChild? row18909Orientation.signs box18909_0_gram40_run0 0 0 5 9 (20813727491842) true = box18909_0_gram40_right := by decide +kernel

private def box18909_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram40_left.bind (run row18909Orientation.signs 20 0x65326591639161203210219661946593649361936352605265916194649363926390612060929253))).map Grid.toRows)
private def box18909_0_gram41_run0 : Option (Grid 12) := box18909_0_gram41_run0Rows.map Grid.ofRows
private theorem box18909_0_gram41_run0_eq : (box18909_0_gram40_left.bind (run row18909Orientation.signs 20 0x65326591639161203210219661946593649361936352605265916194649363926390612060929253)) = box18909_0_gram41_run0 := by decide +kernel

private theorem box18909_0_gram41_run : box18909_0_gram40_left.bind (run row18909Orientation.signs 20 0x65326591639161203210219661946593649361936352605265916194649363926390612060929253) = box18909_0_gram41_run0 :=
  box18909_0_gram41_run0_eq

def box18909_0_gram41 : Tree 12 := .close 20 0x65326591639161203210219661946593649361936352605265916194649363926390612060929253
private theorem box18909_0_gram41_checked : box18909_0_gram41.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram40_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram41_run (by decide +kernel)

private def box18909_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram40_right.bind (run row18909Orientation.signs 32 0x1032327172617631723163212130612032107296219661946493619363526052659161206194649363526052659161206052659161946493639263906120609292539051))).map Grid.toRows)
private def box18909_0_gram42_run0 : Option (Grid 12) := box18909_0_gram42_run0Rows.map Grid.ofRows
private theorem box18909_0_gram42_run0_eq : (box18909_0_gram40_right.bind (run row18909Orientation.signs 32 0x1032327172617631723163212130612032107296219661946493619363526052659161206194649363526052659161206052659161946493639263906120609292539051)) = box18909_0_gram42_run0 := by decide +kernel

private def box18909_0_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram42_run0.bind (run row18909Orientation.signs 2 0x10323271))).map Grid.toRows)
private def box18909_0_gram42_run32 : Option (Grid 12) := box18909_0_gram42_run32Rows.map Grid.ofRows
private theorem box18909_0_gram42_run32_eq : (box18909_0_gram42_run0.bind (run row18909Orientation.signs 2 0x10323271)) = box18909_0_gram42_run32 := by decide +kernel

private theorem box18909_0_gram42_run : box18909_0_gram40_right.bind (run row18909Orientation.signs 34 0x1032327172617631723163212130612032107296219661946493619363526052659161206194649363526052659161206052659161946493639263906120609292539051) = box18909_0_gram42_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x1032327172617631723163212130612032107296219661946493619363526052659161206194649363526052659161206052659161946493639263906120609292539051 box18909_0_gram42_run0_eq (box18909_0_gram42_run32_eq)

def box18909_0_gram42 : Tree 12 := .close 34 0x1032327172617631723163212130612032107296219661946493619363526052659161206194649363526052659161206052659161946493639263906120609292539051
private theorem box18909_0_gram42_checked : box18909_0_gram42.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram40_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram42_run (by decide +kernel)

def box18909_0_gram40 : Tree 12 := .split 4 0x4391439554919031 5 9 (20813727491842) box18909_0_gram41 box18909_0_gram42
private theorem box18909_0_gram40_checked : box18909_0_gram40.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram38_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram40_run box18909_0_gram40_left_eq box18909_0_gram40_right_eq box18909_0_gram41_checked box18909_0_gram42_checked

def box18909_0_gram38 : Tree 12 := .split 2 0xb2969253 1 9 (45967291342151) box18909_0_gram39 box18909_0_gram40
private theorem box18909_0_gram38_checked : box18909_0_gram38.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram38_run box18909_0_gram38_left_eq box18909_0_gram38_right_eq box18909_0_gram39_checked box18909_0_gram40_checked

def box18909_0_gram26 : Tree 12 := .split 1 0x9051 3 9 (-54457000363568) box18909_0_gram27 box18909_0_gram38
private theorem box18909_0_gram26_checked : box18909_0_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram26_run box18909_0_gram26_left_eq box18909_0_gram26_right_eq box18909_0_gram27_checked box18909_0_gram38_checked

def box18909_0_gram18 : Tree 12 := .split 1 0x6194 5 9 (-5161650078566) box18909_0_gram19 box18909_0_gram26
theorem box18909_0_gram18_checked : box18909_0_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram18_run box18909_0_gram18_left_eq box18909_0_gram18_right_eq box18909_0_gram19_checked box18909_0_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
