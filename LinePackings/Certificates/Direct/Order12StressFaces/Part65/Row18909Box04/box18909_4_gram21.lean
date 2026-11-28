module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram20_left.bind (run row18909Orientation.signs 1 0x9375))).map Grid.toRows)
private def box18909_4_gram21_run0 : Option (Grid 12) := box18909_4_gram21_run0Rows.map Grid.ofRows
private theorem box18909_4_gram21_run0_eq : (box18909_4_gram20_left.bind (run row18909Orientation.signs 1 0x9375)) = box18909_4_gram21_run0 := by decide +kernel

private theorem box18909_4_gram21_run : box18909_4_gram20_left.bind (run row18909Orientation.signs 1 0x9375) = box18909_4_gram21_run0 :=
  box18909_4_gram21_run0_eq

private def box18909_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram21_run0 0 0 3 9 (-59739261097076) false).map Grid.toRows)
private def box18909_4_gram21_left : Option (Grid 12) := box18909_4_gram21_leftRows.map Grid.ofRows
private theorem box18909_4_gram21_left_eq : splitChild? row18909Orientation.signs box18909_4_gram21_run0 0 0 3 9 (-59739261097076) false = box18909_4_gram21_left := by decide +kernel

private def box18909_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram21_run0 0 0 3 9 (-59739261097076) true).map Grid.toRows)
private def box18909_4_gram21_right : Option (Grid 12) := box18909_4_gram21_rightRows.map Grid.ofRows
private theorem box18909_4_gram21_right_eq : splitChild? row18909Orientation.signs box18909_4_gram21_run0 0 0 3 9 (-59739261097076) true = box18909_4_gram21_right := by decide +kernel

private def box18909_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram21_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_4_gram22_run0 : Option (Grid 12) := box18909_4_gram22_run0Rows.map Grid.ofRows
private theorem box18909_4_gram22_run0_eq : (box18909_4_gram21_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_4_gram22_run0 := by decide +kernel

private theorem box18909_4_gram22_run : box18909_4_gram21_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_4_gram22_run0 :=
  box18909_4_gram22_run0_eq

private def box18909_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram22_run0 0 0 1 9 (49267977706223) false).map Grid.toRows)
private def box18909_4_gram22_left : Option (Grid 12) := box18909_4_gram22_leftRows.map Grid.ofRows
private theorem box18909_4_gram22_left_eq : splitChild? row18909Orientation.signs box18909_4_gram22_run0 0 0 1 9 (49267977706223) false = box18909_4_gram22_left := by decide +kernel

private def box18909_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram22_run0 0 0 1 9 (49267977706223) true).map Grid.toRows)
private def box18909_4_gram22_right : Option (Grid 12) := box18909_4_gram22_rightRows.map Grid.ofRows
private theorem box18909_4_gram22_right_eq : splitChild? row18909Orientation.signs box18909_4_gram22_run0 0 0 1 9 (49267977706223) true = box18909_4_gram22_right := by decide +kernel

private def box18909_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram22_left.bind (run row18909Orientation.signs 6 0x953250316194925353914391))).map Grid.toRows)
private def box18909_4_gram23_run0 : Option (Grid 12) := box18909_4_gram23_run0Rows.map Grid.ofRows
private theorem box18909_4_gram23_run0_eq : (box18909_4_gram22_left.bind (run row18909Orientation.signs 6 0x953250316194925353914391)) = box18909_4_gram23_run0 := by decide +kernel

private theorem box18909_4_gram23_run : box18909_4_gram22_left.bind (run row18909Orientation.signs 6 0x953250316194925353914391) = box18909_4_gram23_run0 :=
  box18909_4_gram23_run0_eq

private def box18909_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram23_run0 0 0 5 9 (-32778515883410) false).map Grid.toRows)
private def box18909_4_gram23_left : Option (Grid 12) := box18909_4_gram23_leftRows.map Grid.ofRows
private theorem box18909_4_gram23_left_eq : splitChild? row18909Orientation.signs box18909_4_gram23_run0 0 0 5 9 (-32778515883410) false = box18909_4_gram23_left := by decide +kernel

private def box18909_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram23_run0 0 0 5 9 (-32778515883410) true).map Grid.toRows)
private def box18909_4_gram23_right : Option (Grid 12) := box18909_4_gram23_rightRows.map Grid.ofRows
private theorem box18909_4_gram23_right_eq : splitChild? row18909Orientation.signs box18909_4_gram23_run0 0 0 5 9 (-32778515883410) true = box18909_4_gram23_right := by decide +kernel

private def box18909_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram23_left.bind (run row18909Orientation.signs 32 0x86508640854054966495546364539562635260526532659132102196639263726172953276914031853061203210729621957293925376926092953243519051503121303210729692532153549153917291))).map Grid.toRows)
private def box18909_4_gram24_run0 : Option (Grid 12) := box18909_4_gram24_run0Rows.map Grid.ofRows
private theorem box18909_4_gram24_run0_eq : (box18909_4_gram23_left.bind (run row18909Orientation.signs 32 0x86508640854054966495546364539562635260526532659132102196639263726172953276914031853061203210729621957293925376926092953243519051503121303210729692532153549153917291)) = box18909_4_gram24_run0 := by decide +kernel

private def box18909_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram24_run0.bind (run row18909Orientation.signs 9 0x865086408540549664955463645395626352))).map Grid.toRows)
private def box18909_4_gram24_run32 : Option (Grid 12) := box18909_4_gram24_run32Rows.map Grid.ofRows
private theorem box18909_4_gram24_run32_eq : (box18909_4_gram24_run0.bind (run row18909Orientation.signs 9 0x865086408540549664955463645395626352)) = box18909_4_gram24_run32 := by decide +kernel

private theorem box18909_4_gram24_run : box18909_4_gram23_left.bind (run row18909Orientation.signs 41 0x86508640854054966495546364539562635260526532659132102196639263726172953276914031853061203210729621957293925376926092953243519051503121303210729692532153549153917291) = box18909_4_gram24_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x86508640854054966495546364539562635260526532659132102196639263726172953276914031853061203210729621957293925376926092953243519051503121303210729692532153549153917291 box18909_4_gram24_run0_eq (box18909_4_gram24_run32_eq)

def box18909_4_gram24 : Tree 12 := .close 41 0x86508640854054966495546364539562635260526532659132102196639263726172953276914031853061203210729621957293925376926092953243519051503121303210729692532153549153917291
private theorem box18909_4_gram24_checked : box18909_4_gram24.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram24_run (by decide +kernel)

private def box18909_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram23_right.bind (run row18909Orientation.signs 5 0x60929253549172919051))).map Grid.toRows)
private def box18909_4_gram25_run0 : Option (Grid 12) := box18909_4_gram25_run0Rows.map Grid.ofRows
private theorem box18909_4_gram25_run0_eq : (box18909_4_gram23_right.bind (run row18909Orientation.signs 5 0x60929253549172919051)) = box18909_4_gram25_run0 := by decide +kernel

private theorem box18909_4_gram25_run : box18909_4_gram23_right.bind (run row18909Orientation.signs 5 0x60929253549172919051) = box18909_4_gram25_run0 :=
  box18909_4_gram25_run0_eq

private def box18909_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram25_run0 0 0 3 9 (-78535796569387) false).map Grid.toRows)
private def box18909_4_gram25_left : Option (Grid 12) := box18909_4_gram25_leftRows.map Grid.ofRows
private theorem box18909_4_gram25_left_eq : splitChild? row18909Orientation.signs box18909_4_gram25_run0 0 0 3 9 (-78535796569387) false = box18909_4_gram25_left := by decide +kernel

private def box18909_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram25_run0 0 0 3 9 (-78535796569387) true).map Grid.toRows)
private def box18909_4_gram25_right : Option (Grid 12) := box18909_4_gram25_rightRows.map Grid.ofRows
private theorem box18909_4_gram25_right_eq : splitChild? row18909Orientation.signs box18909_4_gram25_run0 0 0 3 9 (-78535796569387) true = box18909_4_gram25_right := by decide +kernel

private def box18909_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram25_left.bind (run row18909Orientation.signs 32 0x9865869485949854659395638563546398536453536263526532543143212130321042962196926364726172635276918540213032107296429674958594769365936493729361939263639274918541543163902130321063977593719398539253425321538143539143919031))).map Grid.toRows)
private def box18909_4_gram26_run0 : Option (Grid 12) := box18909_4_gram26_run0Rows.map Grid.ofRows
private theorem box18909_4_gram26_run0_eq : (box18909_4_gram25_left.bind (run row18909Orientation.signs 32 0x9865869485949854659395638563546398536453536263526532543143212130321042962196926364726172635276918540213032107296429674958594769365936493729361939263639274918541543163902130321063977593719398539253425321538143539143919031)) = box18909_4_gram26_run0 := by decide +kernel

private def box18909_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram26_run0.bind (run row18909Orientation.signs 23 0x98658694859498546593956385635463985364535362635265325431432121303210429621969263647261726352))).map Grid.toRows)
private def box18909_4_gram26_run32 : Option (Grid 12) := box18909_4_gram26_run32Rows.map Grid.ofRows
private theorem box18909_4_gram26_run32_eq : (box18909_4_gram26_run0.bind (run row18909Orientation.signs 23 0x98658694859498546593956385635463985364535362635265325431432121303210429621969263647261726352)) = box18909_4_gram26_run32 := by decide +kernel

private theorem box18909_4_gram26_run : box18909_4_gram25_left.bind (run row18909Orientation.signs 55 0x9865869485949854659395638563546398536453536263526532543143212130321042962196926364726172635276918540213032107296429674958594769365936493729361939263639274918541543163902130321063977593719398539253425321538143539143919031) = box18909_4_gram26_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0x9865869485949854659395638563546398536453536263526532543143212130321042962196926364726172635276918540213032107296429674958594769365936493729361939263639274918541543163902130321063977593719398539253425321538143539143919031 box18909_4_gram26_run0_eq (box18909_4_gram26_run32_eq)

def box18909_4_gram26 : Tree 12 := .close 55 0x9865869485949854659395638563546398536453536263526532543143212130321042962196926364726172635276918540213032107296429674958594769365936493729361939263639274918541543163902130321063977593719398539253425321538143539143919031
private theorem box18909_4_gram26_checked : box18909_4_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram26_run (by decide +kernel)

private def box18909_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram25_right.bind (run row18909Orientation.signs 32 0x81638143432121303210429621966495639561956453653243512130321021966195653265916391213032102196617276917296729361937653925363926390))).map Grid.toRows)
private def box18909_4_gram27_run0 : Option (Grid 12) := box18909_4_gram27_run0Rows.map Grid.ofRows
private theorem box18909_4_gram27_run0_eq : (box18909_4_gram25_right.bind (run row18909Orientation.signs 32 0x81638143432121303210429621966495639561956453653243512130321021966195653265916391213032102196617276917296729361937653925363926390)) = box18909_4_gram27_run0 := by decide +kernel

private theorem box18909_4_gram27_run : box18909_4_gram25_right.bind (run row18909Orientation.signs 32 0x81638143432121303210429621966495639561956453653243512130321021966195653265916391213032102196617276917296729361937653925363926390) = box18909_4_gram27_run0 :=
  box18909_4_gram27_run0_eq

def box18909_4_gram27 : Tree 12 := .close 32 0x81638143432121303210429621966495639561956453653243512130321021966195653265916391213032102196617276917296729361937653925363926390
private theorem box18909_4_gram27_checked : box18909_4_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram27_run (by decide +kernel)

def box18909_4_gram25 : Tree 12 := .split 5 0x60929253549172919051 3 9 (-78535796569387) box18909_4_gram26 box18909_4_gram27
private theorem box18909_4_gram25_checked : box18909_4_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram25_run box18909_4_gram25_left_eq box18909_4_gram25_right_eq box18909_4_gram26_checked box18909_4_gram27_checked

def box18909_4_gram23 : Tree 12 := .split 6 0x953250316194925353914391 5 9 (-32778515883410) box18909_4_gram24 box18909_4_gram25
private theorem box18909_4_gram23_checked : box18909_4_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram23_run box18909_4_gram23_left_eq box18909_4_gram23_right_eq box18909_4_gram24_checked box18909_4_gram25_checked

private def box18909_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram22_right.bind (run row18909Orientation.signs 25 0x7621213032107296219661947693649372937193619363924351639032109253725391532153905354915391935190519531))).map Grid.toRows)
private def box18909_4_gram28_run0 : Option (Grid 12) := box18909_4_gram28_run0Rows.map Grid.ofRows
private theorem box18909_4_gram28_run0_eq : (box18909_4_gram22_right.bind (run row18909Orientation.signs 25 0x7621213032107296219661947693649372937193619363924351639032109253725391532153905354915391935190519531)) = box18909_4_gram28_run0 := by decide +kernel

private theorem box18909_4_gram28_run : box18909_4_gram22_right.bind (run row18909Orientation.signs 25 0x7621213032107296219661947693649372937193619363924351639032109253725391532153905354915391935190519531) = box18909_4_gram28_run0 :=
  box18909_4_gram28_run0_eq

def box18909_4_gram28 : Tree 12 := .close 25 0x7621213032107296219661947693649372937193619363924351639032109253725391532153905354915391935190519531
private theorem box18909_4_gram28_checked : box18909_4_gram28.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram28_run (by decide +kernel)

def box18909_4_gram22 : Tree 12 := .split 1 0x6397 1 9 (49267977706223) box18909_4_gram23 box18909_4_gram28
private theorem box18909_4_gram22_checked : box18909_4_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram22_run box18909_4_gram22_left_eq box18909_4_gram22_right_eq box18909_4_gram23_checked box18909_4_gram28_checked

private def box18909_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram21_right.bind (run row18909Orientation.signs 2 0x92539532))).map Grid.toRows)
private def box18909_4_gram29_run0 : Option (Grid 12) := box18909_4_gram29_run0Rows.map Grid.ofRows
private theorem box18909_4_gram29_run0_eq : (box18909_4_gram21_right.bind (run row18909Orientation.signs 2 0x92539532)) = box18909_4_gram29_run0 := by decide +kernel

private theorem box18909_4_gram29_run : box18909_4_gram21_right.bind (run row18909Orientation.signs 2 0x92539532) = box18909_4_gram29_run0 :=
  box18909_4_gram29_run0_eq

private def box18909_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram29_run0 0 0 1 9 (49267977706223) false).map Grid.toRows)
private def box18909_4_gram29_left : Option (Grid 12) := box18909_4_gram29_leftRows.map Grid.ofRows
private theorem box18909_4_gram29_left_eq : splitChild? row18909Orientation.signs box18909_4_gram29_run0 0 0 1 9 (49267977706223) false = box18909_4_gram29_left := by decide +kernel

private def box18909_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram29_run0 0 0 1 9 (49267977706223) true).map Grid.toRows)
private def box18909_4_gram29_right : Option (Grid 12) := box18909_4_gram29_rightRows.map Grid.ofRows
private theorem box18909_4_gram29_right_eq : splitChild? row18909Orientation.signs box18909_4_gram29_run0 0 0 1 9 (49267977706223) true = box18909_4_gram29_right := by decide +kernel

private def box18909_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram29_left.bind (run row18909Orientation.signs 32 0x7296219692536172729121303210729621969253617295327691729121303210729621969253617272912130321072962196925361729532769172912130321072962196925361727691729121303210729621937653925363926390213061203210937561942193609253919031))).map Grid.toRows)
private def box18909_4_gram30_run0 : Option (Grid 12) := box18909_4_gram30_run0Rows.map Grid.ofRows
private theorem box18909_4_gram30_run0_eq : (box18909_4_gram29_left.bind (run row18909Orientation.signs 32 0x7296219692536172729121303210729621969253617295327691729121303210729621969253617272912130321072962196925361729532769172912130321072962196925361727691729121303210729621937653925363926390213061203210937561942193609253919031)) = box18909_4_gram30_run0 := by decide +kernel

private def box18909_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram30_run0.bind (run row18909Orientation.signs 23 0x72962196925361727291213032107296219692536172953276917291213032107296219692536172729121303210))).map Grid.toRows)
private def box18909_4_gram30_run32 : Option (Grid 12) := box18909_4_gram30_run32Rows.map Grid.ofRows
private theorem box18909_4_gram30_run32_eq : (box18909_4_gram30_run0.bind (run row18909Orientation.signs 23 0x72962196925361727291213032107296219692536172953276917291213032107296219692536172729121303210)) = box18909_4_gram30_run32 := by decide +kernel

private theorem box18909_4_gram30_run : box18909_4_gram29_left.bind (run row18909Orientation.signs 55 0x7296219692536172729121303210729621969253617295327691729121303210729621969253617272912130321072962196925361729532769172912130321072962196925361727691729121303210729621937653925363926390213061203210937561942193609253919031) = box18909_4_gram30_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0x7296219692536172729121303210729621969253617295327691729121303210729621969253617272912130321072962196925361729532769172912130321072962196925361727691729121303210729621937653925363926390213061203210937561942193609253919031 box18909_4_gram30_run0_eq (box18909_4_gram30_run32_eq)

private def box18909_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram30_run32 0 0 3 9 (-41084440934845) false).map Grid.toRows)
private def box18909_4_gram30_left : Option (Grid 12) := box18909_4_gram30_leftRows.map Grid.ofRows
private theorem box18909_4_gram30_left_eq : splitChild? row18909Orientation.signs box18909_4_gram30_run32 0 0 3 9 (-41084440934845) false = box18909_4_gram30_left := by decide +kernel

private def box18909_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram30_run32 0 0 3 9 (-41084440934845) true).map Grid.toRows)
private def box18909_4_gram30_right : Option (Grid 12) := box18909_4_gram30_rightRows.map Grid.ofRows
private theorem box18909_4_gram30_right_eq : splitChild? row18909Orientation.signs box18909_4_gram30_run32 0 0 3 9 (-41084440934845) true = box18909_4_gram30_right := by decide +kernel

private def box18909_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram30_left.bind (run row18909Orientation.signs 32 0x54967296219664757293925361729532213032105496729621967495647572939253617295326532769121303210549672962196647572939253617295326532769165912130321072962196749572939253617221303210549672962196647572936172953265327691659121303210729621967293925361729532769121303210729621967293925361727691749154912130321063977593729371935391))).map Grid.toRows)
private def box18909_4_gram31_run0 : Option (Grid 12) := box18909_4_gram31_run0Rows.map Grid.ofRows
private theorem box18909_4_gram31_run0_eq : (box18909_4_gram30_left.bind (run row18909Orientation.signs 32 0x54967296219664757293925361729532213032105496729621967495647572939253617295326532769121303210549672962196647572939253617295326532769165912130321072962196749572939253617221303210549672962196647572936172953265327691659121303210729621967293925361729532769121303210729621967293925361727691749154912130321063977593729371935391)) = box18909_4_gram31_run0 := by decide +kernel

private def box18909_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram31_run0.bind (run row18909Orientation.signs 32 0x549672962196647572939253617295322130321054967296219674956475729392536172953265327691213032105496729621966475729392536172953265327691659121303210729621967495729392536172213032105496729621966475))).map Grid.toRows)
private def box18909_4_gram31_run32 : Option (Grid 12) := box18909_4_gram31_run32Rows.map Grid.ofRows
private theorem box18909_4_gram31_run32_eq : (box18909_4_gram31_run0.bind (run row18909Orientation.signs 32 0x549672962196647572939253617295322130321054967296219674956475729392536172953265327691213032105496729621966475729392536172953265327691659121303210729621967495729392536172213032105496729621966475)) = box18909_4_gram31_run32 := by decide +kernel

private def box18909_4_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram31_run32.bind (run row18909Orientation.signs 16 0x5496729621966475729392536172953221303210549672962196749564757293))).map Grid.toRows)
private def box18909_4_gram31_run64 : Option (Grid 12) := box18909_4_gram31_run64Rows.map Grid.ofRows
private theorem box18909_4_gram31_run64_eq : (box18909_4_gram31_run32.bind (run row18909Orientation.signs 16 0x5496729621966475729392536172953221303210549672962196749564757293)) = box18909_4_gram31_run64 := by decide +kernel

private theorem box18909_4_gram31_run : box18909_4_gram30_left.bind (run row18909Orientation.signs 80 0x54967296219664757293925361729532213032105496729621967495647572939253617295326532769121303210549672962196647572939253617295326532769165912130321072962196749572939253617221303210549672962196647572936172953265327691659121303210729621967293925361729532769121303210729621967293925361727691749154912130321063977593729371935391) = box18909_4_gram31_run64 :=
  run_from_eq row18909Orientation.signs 32 48 0x54967296219664757293925361729532213032105496729621967495647572939253617295326532769121303210549672962196647572939253617295326532769165912130321072962196749572939253617221303210549672962196647572936172953265327691659121303210729621967293925361729532769121303210729621967293925361727691749154912130321063977593729371935391 box18909_4_gram31_run0_eq (run_from_eq row18909Orientation.signs 32 16 0x549672962196647572939253617295322130321054967296219674956475729392536172953265327691213032105496729621966475729392536172953265327691659121303210729621967495729392536172213032105496729621966475 box18909_4_gram31_run32_eq (box18909_4_gram31_run64_eq))

private def box18909_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram31_run64 0 0 5 9 (-22177234976260) false).map Grid.toRows)
private def box18909_4_gram31_left : Option (Grid 12) := box18909_4_gram31_leftRows.map Grid.ofRows
private theorem box18909_4_gram31_left_eq : splitChild? row18909Orientation.signs box18909_4_gram31_run64 0 0 5 9 (-22177234976260) false = box18909_4_gram31_left := by decide +kernel

private def box18909_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram31_run64 0 0 5 9 (-22177234976260) true).map Grid.toRows)
private def box18909_4_gram31_right : Option (Grid 12) := box18909_4_gram31_rightRows.map Grid.ofRows
private theorem box18909_4_gram31_right_eq : splitChild? row18909Orientation.signs box18909_4_gram31_run64 0 0 5 9 (-22177234976260) true = box18909_4_gram31_right := by decide +kernel

private def box18909_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram31_left.bind (run row18909Orientation.signs 27 0x916561838143863163954395869498548143617265325432432185403210549672964296649543956475925365326591549153918541))).map Grid.toRows)
private def box18909_4_gram32_run0 : Option (Grid 12) := box18909_4_gram32_run0Rows.map Grid.ofRows
private theorem box18909_4_gram32_run0_eq : (box18909_4_gram31_left.bind (run row18909Orientation.signs 27 0x916561838143863163954395869498548143617265325432432185403210549672964296649543956475925365326591549153918541)) = box18909_4_gram32_run0 := by decide +kernel

private theorem box18909_4_gram32_run : box18909_4_gram31_left.bind (run row18909Orientation.signs 27 0x916561838143863163954395869498548143617265325432432185403210549672964296649543956475925365326591549153918541) = box18909_4_gram32_run0 :=
  box18909_4_gram32_run0_eq

def box18909_4_gram32 : Tree 12 := .close 27 0x916561838143863163954395869498548143617265325432432185403210549672964296649543956475925365326591549153918541
private theorem box18909_4_gram32_checked : box18909_4_gram32.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram32_run (by decide +kernel)

private def box18909_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram31_right.bind (run row18909Orientation.signs 32 0x504242514031542143215021428021303210829621964395869498648693617254327691425198318231403143212130321042962196649563954395729381436172653254324321213032107296429621966495439564757593729392536172653276916591539121303210))).map Grid.toRows)
private def box18909_4_gram33_run0 : Option (Grid 12) := box18909_4_gram33_run0Rows.map Grid.ofRows
private theorem box18909_4_gram33_run0_eq : (box18909_4_gram31_right.bind (run row18909Orientation.signs 32 0x504242514031542143215021428021303210829621964395869498648693617254327691425198318231403143212130321042962196649563954395729381436172653254324321213032107296429621966495439564757593729392536172653276916591539121303210)) = box18909_4_gram33_run0 := by decide +kernel

private def box18909_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram33_run0.bind (run row18909Orientation.signs 22 0x5042425140315421432150214280213032108296219643958694986486936172543276914251983182314031))).map Grid.toRows)
private def box18909_4_gram33_run32 : Option (Grid 12) := box18909_4_gram33_run32Rows.map Grid.ofRows
private theorem box18909_4_gram33_run32_eq : (box18909_4_gram33_run0.bind (run row18909Orientation.signs 22 0x5042425140315421432150214280213032108296219643958694986486936172543276914251983182314031)) = box18909_4_gram33_run32 := by decide +kernel

private theorem box18909_4_gram33_run : box18909_4_gram31_right.bind (run row18909Orientation.signs 54 0x504242514031542143215021428021303210829621964395869498648693617254327691425198318231403143212130321042962196649563954395729381436172653254324321213032107296429621966495439564757593729392536172653276916591539121303210) = box18909_4_gram33_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x504242514031542143215021428021303210829621964395869498648693617254327691425198318231403143212130321042962196649563954395729381436172653254324321213032107296429621966495439564757593729392536172653276916591539121303210 box18909_4_gram33_run0_eq (box18909_4_gram33_run32_eq)

def box18909_4_gram33 : Tree 12 := .close 54 0x504242514031542143215021428021303210829621964395869498648693617254327691425198318231403143212130321042962196649563954395729381436172653254324321213032107296429621966495439564757593729392536172653276916591539121303210
private theorem box18909_4_gram33_checked : box18909_4_gram33.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram33_run (by decide +kernel)

def box18909_4_gram31 : Tree 12 := .split 80 0x54967296219664757293925361729532213032105496729621967495647572939253617295326532769121303210549672962196647572939253617295326532769165912130321072962196749572939253617221303210549672962196647572936172953265327691659121303210729621967293925361729532769121303210729621967293925361727691749154912130321063977593729371935391 5 9 (-22177234976260) box18909_4_gram32 box18909_4_gram33
private theorem box18909_4_gram31_checked : box18909_4_gram31.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram31_run box18909_4_gram31_left_eq box18909_4_gram31_right_eq box18909_4_gram32_checked box18909_4_gram33_checked

private def box18909_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram30_right.bind (run row18909Orientation.signs 9 0x312021966194917361726491729121303210))).map Grid.toRows)
private def box18909_4_gram34_run0 : Option (Grid 12) := box18909_4_gram34_run0Rows.map Grid.ofRows
private theorem box18909_4_gram34_run0_eq : (box18909_4_gram30_right.bind (run row18909Orientation.signs 9 0x312021966194917361726491729121303210)) = box18909_4_gram34_run0 := by decide +kernel

private theorem box18909_4_gram34_run : box18909_4_gram30_right.bind (run row18909Orientation.signs 9 0x312021966194917361726491729121303210) = box18909_4_gram34_run0 :=
  box18909_4_gram34_run0_eq

def box18909_4_gram34 : Tree 12 := .close 9 0x312021966194917361726491729121303210
private theorem box18909_4_gram34_checked : box18909_4_gram34.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram34_run (by decide +kernel)

def box18909_4_gram30 : Tree 12 := .split 55 0x7296219692536172729121303210729621969253617295327691729121303210729621969253617272912130321072962196925361729532769172912130321072962196925361727691729121303210729621937653925363926390213061203210937561942193609253919031 3 9 (-41084440934845) box18909_4_gram31 box18909_4_gram34
private theorem box18909_4_gram30_checked : box18909_4_gram30.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram30_run box18909_4_gram30_left_eq box18909_4_gram30_right_eq box18909_4_gram31_checked box18909_4_gram34_checked

private def box18909_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram29_right.bind (run row18909Orientation.signs 32 0x7621613021303210729621966194769364936193725363526052659163916120321093756594619464932153639260929532539143916390213032104395937592532153549153919031))).map Grid.toRows)
private def box18909_4_gram35_run0 : Option (Grid 12) := box18909_4_gram35_run0Rows.map Grid.ofRows
private theorem box18909_4_gram35_run0_eq : (box18909_4_gram29_right.bind (run row18909Orientation.signs 32 0x7621613021303210729621966194769364936193725363526052659163916120321093756594619464932153639260929532539143916390213032104395937592532153549153919031)) = box18909_4_gram35_run0 := by decide +kernel

private def box18909_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram35_run0.bind (run row18909Orientation.signs 5 0x76216130213032107296))).map Grid.toRows)
private def box18909_4_gram35_run32 : Option (Grid 12) := box18909_4_gram35_run32Rows.map Grid.ofRows
private theorem box18909_4_gram35_run32_eq : (box18909_4_gram35_run0.bind (run row18909Orientation.signs 5 0x76216130213032107296)) = box18909_4_gram35_run32 := by decide +kernel

private theorem box18909_4_gram35_run : box18909_4_gram29_right.bind (run row18909Orientation.signs 37 0x7621613021303210729621966194769364936193725363526052659163916120321093756594619464932153639260929532539143916390213032104395937592532153549153919031) = box18909_4_gram35_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x7621613021303210729621966194769364936193725363526052659163916120321093756594619464932153639260929532539143916390213032104395937592532153549153919031 box18909_4_gram35_run0_eq (box18909_4_gram35_run32_eq)

def box18909_4_gram35 : Tree 12 := .close 37 0x7621613021303210729621966194769364936193725363526052659163916120321093756594619464932153639260929532539143916390213032104395937592532153549153919031
private theorem box18909_4_gram35_checked : box18909_4_gram35.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram35_run (by decide +kernel)

def box18909_4_gram29 : Tree 12 := .split 2 0x92539532 1 9 (49267977706223) box18909_4_gram30 box18909_4_gram35
private theorem box18909_4_gram29_checked : box18909_4_gram29.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram29_run box18909_4_gram29_left_eq box18909_4_gram29_right_eq box18909_4_gram30_checked box18909_4_gram35_checked

def box18909_4_gram21 : Tree 12 := .split 1 0x9375 3 9 (-59739261097076) box18909_4_gram22 box18909_4_gram29
theorem box18909_4_gram21_checked : box18909_4_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram21_run box18909_4_gram21_left_eq box18909_4_gram21_right_eq box18909_4_gram22_checked box18909_4_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
