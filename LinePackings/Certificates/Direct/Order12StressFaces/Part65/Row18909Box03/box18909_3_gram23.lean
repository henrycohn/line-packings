module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_3_gram23_run : box18909_3_gram22_left.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram22_left :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram22_left

private def box18909_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram22_left 0 0 3 9 (-58721675357277) false).map Grid.toRows)
private def box18909_3_gram23_left : Option (Grid 12) := box18909_3_gram23_leftRows.map Grid.ofRows
private theorem box18909_3_gram23_left_eq : splitChild? row18909Orientation.signs box18909_3_gram22_left 0 0 3 9 (-58721675357277) false = box18909_3_gram23_left := by decide +kernel

private def box18909_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram22_left 0 0 3 9 (-58721675357277) true).map Grid.toRows)
private def box18909_3_gram23_right : Option (Grid 12) := box18909_3_gram23_rightRows.map Grid.ofRows
private theorem box18909_3_gram23_right_eq : splitChild? row18909Orientation.signs box18909_3_gram22_left 0 0 3 9 (-58721675357277) true = box18909_3_gram23_right := by decide +kernel

private def box18909_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram23_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_3_gram24_run0 : Option (Grid 12) := box18909_3_gram24_run0Rows.map Grid.ofRows
private theorem box18909_3_gram24_run0_eq : (box18909_3_gram23_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_3_gram24_run0 := by decide +kernel

private theorem box18909_3_gram24_run : box18909_3_gram23_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_3_gram24_run0 :=
  box18909_3_gram24_run0_eq

private def box18909_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram24_run0 0 0 1 9 (48443721985747) false).map Grid.toRows)
private def box18909_3_gram24_left : Option (Grid 12) := box18909_3_gram24_leftRows.map Grid.ofRows
private theorem box18909_3_gram24_left_eq : splitChild? row18909Orientation.signs box18909_3_gram24_run0 0 0 1 9 (48443721985747) false = box18909_3_gram24_left := by decide +kernel

private def box18909_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram24_run0 0 0 1 9 (48443721985747) true).map Grid.toRows)
private def box18909_3_gram24_right : Option (Grid 12) := box18909_3_gram24_rightRows.map Grid.ofRows
private theorem box18909_3_gram24_right_eq : splitChild? row18909Orientation.signs box18909_3_gram24_run0 0 0 1 9 (48443721985747) true = box18909_3_gram24_right := by decide +kernel

private def box18909_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram24_left.bind (run row18909Orientation.signs 9 0x925321539532503161949253539143919031))).map Grid.toRows)
private def box18909_3_gram25_run0 : Option (Grid 12) := box18909_3_gram25_run0Rows.map Grid.ofRows
private theorem box18909_3_gram25_run0_eq : (box18909_3_gram24_left.bind (run row18909Orientation.signs 9 0x925321539532503161949253539143919031)) = box18909_3_gram25_run0 := by decide +kernel

private theorem box18909_3_gram25_run : box18909_3_gram24_left.bind (run row18909Orientation.signs 9 0x925321539532503161949253539143919031) = box18909_3_gram25_run0 :=
  box18909_3_gram25_run0_eq

private def box18909_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram25_run0 0 0 5 9 (-32192624186186) false).map Grid.toRows)
private def box18909_3_gram25_left : Option (Grid 12) := box18909_3_gram25_leftRows.map Grid.ofRows
private theorem box18909_3_gram25_left_eq : splitChild? row18909Orientation.signs box18909_3_gram25_run0 0 0 5 9 (-32192624186186) false = box18909_3_gram25_left := by decide +kernel

private def box18909_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram25_run0 0 0 5 9 (-32192624186186) true).map Grid.toRows)
private def box18909_3_gram25_right : Option (Grid 12) := box18909_3_gram25_rightRows.map Grid.ofRows
private theorem box18909_3_gram25_right_eq : splitChild? row18909Orientation.signs box18909_3_gram25_run0 0 0 5 9 (-32192624186186) true = box18909_3_gram25_right := by decide +kernel

private def box18909_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram25_left.bind (run row18909Orientation.signs 18 0x965265326591321021966172769176926392729163906120321072962195925360925391))).map Grid.toRows)
private def box18909_3_gram26_run0 : Option (Grid 12) := box18909_3_gram26_run0Rows.map Grid.ofRows
private theorem box18909_3_gram26_run0_eq : (box18909_3_gram25_left.bind (run row18909Orientation.signs 18 0x965265326591321021966172769176926392729163906120321072962195925360925391)) = box18909_3_gram26_run0 := by decide +kernel

private theorem box18909_3_gram26_run : box18909_3_gram25_left.bind (run row18909Orientation.signs 18 0x965265326591321021966172769176926392729163906120321072962195925360925391) = box18909_3_gram26_run0 :=
  box18909_3_gram26_run0_eq

def box18909_3_gram26 : Tree 12 := .close 18 0x965265326591321021966172769176926392729163906120321072962195925360925391
private theorem box18909_3_gram26_checked : box18909_3_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram26_run (by decide +kernel)

private def box18909_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram25_right.bind (run row18909Orientation.signs 32 0x6183814386314321865085408140213032105496429621966495639561956052653264324361425140516031213032105496429621966195645363526532659121303210219663726172769161206052659161206092729185412130321072969253215354913210))).map Grid.toRows)
private def box18909_3_gram27_run0 : Option (Grid 12) := box18909_3_gram27_run0Rows.map Grid.ofRows
private theorem box18909_3_gram27_run0_eq : (box18909_3_gram25_right.bind (run row18909Orientation.signs 32 0x6183814386314321865085408140213032105496429621966495639561956052653264324361425140516031213032105496429621966195645363526532659121303210219663726172769161206052659161206092729185412130321072969253215354913210)) = box18909_3_gram27_run0 := by decide +kernel

private def box18909_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram27_run0.bind (run row18909Orientation.signs 20 0x61838143863143218650854081402130321054964296219664956395619560526532643243614251))).map Grid.toRows)
private def box18909_3_gram27_run32 : Option (Grid 12) := box18909_3_gram27_run32Rows.map Grid.ofRows
private theorem box18909_3_gram27_run32_eq : (box18909_3_gram27_run0.bind (run row18909Orientation.signs 20 0x61838143863143218650854081402130321054964296219664956395619560526532643243614251)) = box18909_3_gram27_run32 := by decide +kernel

private theorem box18909_3_gram27_run : box18909_3_gram25_right.bind (run row18909Orientation.signs 52 0x6183814386314321865085408140213032105496429621966495639561956052653264324361425140516031213032105496429621966195645363526532659121303210219663726172769161206052659161206092729185412130321072969253215354913210) = box18909_3_gram27_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0x6183814386314321865085408140213032105496429621966495639561956052653264324361425140516031213032105496429621966195645363526532659121303210219663726172769161206052659161206092729185412130321072969253215354913210 box18909_3_gram27_run0_eq (box18909_3_gram27_run32_eq)

def box18909_3_gram27 : Tree 12 := .close 52 0x6183814386314321865085408140213032105496429621966495639561956052653264324361425140516031213032105496429621966195645363526532659121303210219663726172769161206052659161206092729185412130321072969253215354913210
private theorem box18909_3_gram27_checked : box18909_3_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram27_run (by decide +kernel)

def box18909_3_gram25 : Tree 12 := .split 9 0x925321539532503161949253539143919031 5 9 (-32192624186186) box18909_3_gram26 box18909_3_gram27
private theorem box18909_3_gram25_checked : box18909_3_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram25_run box18909_3_gram25_left_eq box18909_3_gram25_right_eq box18909_3_gram26_checked box18909_3_gram27_checked

private def box18909_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram24_right.bind (run row18909Orientation.signs 21 0x763176216321213032107296219661946493619363924351639092537253905354915391935195319031))).map Grid.toRows)
private def box18909_3_gram28_run0 : Option (Grid 12) := box18909_3_gram28_run0Rows.map Grid.ofRows
private theorem box18909_3_gram28_run0_eq : (box18909_3_gram24_right.bind (run row18909Orientation.signs 21 0x763176216321213032107296219661946493619363924351639092537253905354915391935195319031)) = box18909_3_gram28_run0 := by decide +kernel

private theorem box18909_3_gram28_run : box18909_3_gram24_right.bind (run row18909Orientation.signs 21 0x763176216321213032107296219661946493619363924351639092537253905354915391935195319031) = box18909_3_gram28_run0 :=
  box18909_3_gram28_run0_eq

def box18909_3_gram28 : Tree 12 := .close 21 0x763176216321213032107296219661946493619363924351639092537253905354915391935195319031
private theorem box18909_3_gram28_checked : box18909_3_gram28.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram28_run (by decide +kernel)

def box18909_3_gram24 : Tree 12 := .split 1 0x6397 1 9 (48443721985747) box18909_3_gram25 box18909_3_gram28
private theorem box18909_3_gram24_checked : box18909_3_gram24.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram24_run box18909_3_gram24_left_eq box18909_3_gram24_right_eq box18909_3_gram25_checked box18909_3_gram28_checked

private def box18909_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram23_right.bind (run row18909Orientation.signs 2 0x92539532))).map Grid.toRows)
private def box18909_3_gram29_run0 : Option (Grid 12) := box18909_3_gram29_run0Rows.map Grid.ofRows
private theorem box18909_3_gram29_run0_eq : (box18909_3_gram23_right.bind (run row18909Orientation.signs 2 0x92539532)) = box18909_3_gram29_run0 := by decide +kernel

private theorem box18909_3_gram29_run : box18909_3_gram23_right.bind (run row18909Orientation.signs 2 0x92539532) = box18909_3_gram29_run0 :=
  box18909_3_gram29_run0_eq

private def box18909_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram29_run0 0 0 1 9 (48443721985747) false).map Grid.toRows)
private def box18909_3_gram29_left : Option (Grid 12) := box18909_3_gram29_leftRows.map Grid.ofRows
private theorem box18909_3_gram29_left_eq : splitChild? row18909Orientation.signs box18909_3_gram29_run0 0 0 1 9 (48443721985747) false = box18909_3_gram29_left := by decide +kernel

private def box18909_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram29_run0 0 0 1 9 (48443721985747) true).map Grid.toRows)
private def box18909_3_gram29_right : Option (Grid 12) := box18909_3_gram29_rightRows.map Grid.ofRows
private theorem box18909_3_gram29_right_eq : splitChild? row18909Orientation.signs box18909_3_gram29_run0 0 0 1 9 (48443721985747) true = box18909_3_gram29_right := by decide +kernel

private def box18909_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram29_left.bind (run row18909Orientation.signs 24 0x213032102196617276912130321072962196617276917653925363927291639021306120321072966194219360929031))).map Grid.toRows)
private def box18909_3_gram30_run0 : Option (Grid 12) := box18909_3_gram30_run0Rows.map Grid.ofRows
private theorem box18909_3_gram30_run0_eq : (box18909_3_gram29_left.bind (run row18909Orientation.signs 24 0x213032102196617276912130321072962196617276917653925363927291639021306120321072966194219360929031)) = box18909_3_gram30_run0 := by decide +kernel

private theorem box18909_3_gram30_run : box18909_3_gram29_left.bind (run row18909Orientation.signs 24 0x213032102196617276912130321072962196617276917653925363927291639021306120321072966194219360929031) = box18909_3_gram30_run0 :=
  box18909_3_gram30_run0_eq

private def box18909_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram30_run0 0 0 3 9 (-39764650661937) false).map Grid.toRows)
private def box18909_3_gram30_left : Option (Grid 12) := box18909_3_gram30_leftRows.map Grid.ofRows
private theorem box18909_3_gram30_left_eq : splitChild? row18909Orientation.signs box18909_3_gram30_run0 0 0 3 9 (-39764650661937) false = box18909_3_gram30_left := by decide +kernel

private def box18909_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram30_run0 0 0 3 9 (-39764650661937) true).map Grid.toRows)
private def box18909_3_gram30_right : Option (Grid 12) := box18909_3_gram30_rightRows.map Grid.ofRows
private theorem box18909_3_gram30_right_eq : splitChild? row18909Orientation.signs box18909_3_gram30_run0 0 0 3 9 (-39764650661937) true = box18909_3_gram30_right := by decide +kernel

private def box18909_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram30_left.bind (run row18909Orientation.signs 32 0x5496729621966475729392536172953265327691659121303210219674957293617232105496729621966475729392536172953221303210729621967495729361726532769121303210729621967293925361729532213032102196729361727691659174918541213032106397729621967593729371939253617295327691549153917291))).map Grid.toRows)
private def box18909_3_gram31_run0 : Option (Grid 12) := box18909_3_gram31_run0Rows.map Grid.ofRows
private theorem box18909_3_gram31_run0_eq : (box18909_3_gram30_left.bind (run row18909Orientation.signs 32 0x5496729621966475729392536172953265327691659121303210219674957293617232105496729621966475729392536172953221303210729621967495729361726532769121303210729621967293925361729532213032102196729361727691659174918541213032106397729621967593729371939253617295327691549153917291)) = box18909_3_gram31_run0 := by decide +kernel

private def box18909_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram31_run0.bind (run row18909Orientation.signs 32 0x54967296219664757293925361729532653276916591213032102196749572936172321054967296219664757293925361729532213032107296219674957293617265327691))).map Grid.toRows)
private def box18909_3_gram31_run32 : Option (Grid 12) := box18909_3_gram31_run32Rows.map Grid.ofRows
private theorem box18909_3_gram31_run32_eq : (box18909_3_gram31_run0.bind (run row18909Orientation.signs 32 0x54967296219664757293925361729532653276916591213032102196749572936172321054967296219664757293925361729532213032107296219674957293617265327691)) = box18909_3_gram31_run32 := by decide +kernel

private def box18909_3_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram31_run32.bind (run row18909Orientation.signs 3 0x549672962196))).map Grid.toRows)
private def box18909_3_gram31_run64 : Option (Grid 12) := box18909_3_gram31_run64Rows.map Grid.ofRows
private theorem box18909_3_gram31_run64_eq : (box18909_3_gram31_run32.bind (run row18909Orientation.signs 3 0x549672962196)) = box18909_3_gram31_run64 := by decide +kernel

private theorem box18909_3_gram31_run : box18909_3_gram30_left.bind (run row18909Orientation.signs 67 0x5496729621966475729392536172953265327691659121303210219674957293617232105496729621966475729392536172953221303210729621967495729361726532769121303210729621967293925361729532213032102196729361727691659174918541213032106397729621967593729371939253617295327691549153917291) = box18909_3_gram31_run64 :=
  run_from_eq row18909Orientation.signs 32 35 0x5496729621966475729392536172953265327691659121303210219674957293617232105496729621966475729392536172953221303210729621967495729361726532769121303210729621967293925361729532213032102196729361727691659174918541213032106397729621967593729371939253617295327691549153917291 box18909_3_gram31_run0_eq (run_from_eq row18909Orientation.signs 32 3 0x54967296219664757293925361729532653276916591213032102196749572936172321054967296219664757293925361729532213032107296219674957293617265327691 box18909_3_gram31_run32_eq (box18909_3_gram31_run64_eq))

private def box18909_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram31_run64 0 0 5 9 (-21329107088449) false).map Grid.toRows)
private def box18909_3_gram31_left : Option (Grid 12) := box18909_3_gram31_leftRows.map Grid.ofRows
private theorem box18909_3_gram31_left_eq : splitChild? row18909Orientation.signs box18909_3_gram31_run64 0 0 5 9 (-21329107088449) false = box18909_3_gram31_left := by decide +kernel

private def box18909_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram31_run64 0 0 5 9 (-21329107088449) true).map Grid.toRows)
private def box18909_3_gram31_right : Option (Grid 12) := box18909_3_gram31_rightRows.map Grid.ofRows
private theorem box18909_3_gram31_right_eq : splitChild? row18909Orientation.signs box18909_3_gram31_run64 0 0 5 9 (-21329107088449) true = box18909_3_gram31_right := by decide +kernel

private def box18909_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram31_left.bind (run row18909Orientation.signs 13 0x2196916561838143659243214296649563959253653254915391))).map Grid.toRows)
private def box18909_3_gram32_run0 : Option (Grid 12) := box18909_3_gram32_run0Rows.map Grid.ofRows
private theorem box18909_3_gram32_run0_eq : (box18909_3_gram31_left.bind (run row18909Orientation.signs 13 0x2196916561838143659243214296649563959253653254915391)) = box18909_3_gram32_run0 := by decide +kernel

private theorem box18909_3_gram32_run : box18909_3_gram31_left.bind (run row18909Orientation.signs 13 0x2196916561838143659243214296649563959253653254915391) = box18909_3_gram32_run0 :=
  box18909_3_gram32_run0_eq

def box18909_3_gram32 : Tree 12 := .close 13 0x2196916561838143659243214296649563959253653254915391
private theorem box18909_3_gram32_checked : box18909_3_gram32.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram32_run (by decide +kernel)

private def box18909_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram31_right.bind (run row18909Orientation.signs 25 0x6480864064958694985385436532543260324031432121303210429621966495639543956172653276916591539121303210))).map Grid.toRows)
private def box18909_3_gram33_run0 : Option (Grid 12) := box18909_3_gram33_run0Rows.map Grid.ofRows
private theorem box18909_3_gram33_run0_eq : (box18909_3_gram31_right.bind (run row18909Orientation.signs 25 0x6480864064958694985385436532543260324031432121303210429621966495639543956172653276916591539121303210)) = box18909_3_gram33_run0 := by decide +kernel

private theorem box18909_3_gram33_run : box18909_3_gram31_right.bind (run row18909Orientation.signs 25 0x6480864064958694985385436532543260324031432121303210429621966495639543956172653276916591539121303210) = box18909_3_gram33_run0 :=
  box18909_3_gram33_run0_eq

def box18909_3_gram33 : Tree 12 := .close 25 0x6480864064958694985385436532543260324031432121303210429621966495639543956172653276916591539121303210
private theorem box18909_3_gram33_checked : box18909_3_gram33.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram33_run (by decide +kernel)

def box18909_3_gram31 : Tree 12 := .split 67 0x5496729621966475729392536172953265327691659121303210219674957293617232105496729621966475729392536172953221303210729621967495729361726532769121303210729621967293925361729532213032102196729361727691659174918541213032106397729621967593729371939253617295327691549153917291 5 9 (-21329107088449) box18909_3_gram32 box18909_3_gram33
private theorem box18909_3_gram31_checked : box18909_3_gram31.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram31_run box18909_3_gram31_left_eq box18909_3_gram31_right_eq box18909_3_gram32_checked box18909_3_gram33_checked

private def box18909_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram30_right.bind (run row18909Orientation.signs 9 0x219661949173617276916491729121303210))).map Grid.toRows)
private def box18909_3_gram34_run0 : Option (Grid 12) := box18909_3_gram34_run0Rows.map Grid.ofRows
private theorem box18909_3_gram34_run0_eq : (box18909_3_gram30_right.bind (run row18909Orientation.signs 9 0x219661949173617276916491729121303210)) = box18909_3_gram34_run0 := by decide +kernel

private theorem box18909_3_gram34_run : box18909_3_gram30_right.bind (run row18909Orientation.signs 9 0x219661949173617276916491729121303210) = box18909_3_gram34_run0 :=
  box18909_3_gram34_run0_eq

def box18909_3_gram34 : Tree 12 := .close 9 0x219661949173617276916491729121303210
private theorem box18909_3_gram34_checked : box18909_3_gram34.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram34_run (by decide +kernel)

def box18909_3_gram30 : Tree 12 := .split 24 0x213032102196617276912130321072962196617276917653925363927291639021306120321072966194219360929031 3 9 (-39764650661937) box18909_3_gram31 box18909_3_gram34
private theorem box18909_3_gram30_checked : box18909_3_gram30.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram30_run box18909_3_gram30_left_eq box18909_3_gram30_right_eq box18909_3_gram31_checked box18909_3_gram34_checked

private def box18909_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram29_right.bind (run row18909Orientation.signs 32 0x632161302130631032102196619464936193635260526591639161203210937565946194649321536392609295325391439143519031639093759253549153919031))).map Grid.toRows)
private def box18909_3_gram35_run0 : Option (Grid 12) := box18909_3_gram35_run0Rows.map Grid.ofRows
private theorem box18909_3_gram35_run0_eq : (box18909_3_gram29_right.bind (run row18909Orientation.signs 32 0x632161302130631032102196619464936193635260526591639161203210937565946194649321536392609295325391439143519031639093759253549153919031)) = box18909_3_gram35_run0 := by decide +kernel

private def box18909_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram35_run0.bind (run row18909Orientation.signs 1 0x6321))).map Grid.toRows)
private def box18909_3_gram35_run32 : Option (Grid 12) := box18909_3_gram35_run32Rows.map Grid.ofRows
private theorem box18909_3_gram35_run32_eq : (box18909_3_gram35_run0.bind (run row18909Orientation.signs 1 0x6321)) = box18909_3_gram35_run32 := by decide +kernel

private theorem box18909_3_gram35_run : box18909_3_gram29_right.bind (run row18909Orientation.signs 33 0x632161302130631032102196619464936193635260526591639161203210937565946194649321536392609295325391439143519031639093759253549153919031) = box18909_3_gram35_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x632161302130631032102196619464936193635260526591639161203210937565946194649321536392609295325391439143519031639093759253549153919031 box18909_3_gram35_run0_eq (box18909_3_gram35_run32_eq)

def box18909_3_gram35 : Tree 12 := .close 33 0x632161302130631032102196619464936193635260526591639161203210937565946194649321536392609295325391439143519031639093759253549153919031
private theorem box18909_3_gram35_checked : box18909_3_gram35.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram35_run (by decide +kernel)

def box18909_3_gram29 : Tree 12 := .split 2 0x92539532 1 9 (48443721985747) box18909_3_gram30 box18909_3_gram35
private theorem box18909_3_gram29_checked : box18909_3_gram29.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram29_run box18909_3_gram29_left_eq box18909_3_gram29_right_eq box18909_3_gram30_checked box18909_3_gram35_checked

def box18909_3_gram23 : Tree 12 := .split 0 0x0 3 9 (-58721675357277) box18909_3_gram24 box18909_3_gram29
theorem box18909_3_gram23_checked : box18909_3_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram23_run box18909_3_gram23_left_eq box18909_3_gram23_right_eq box18909_3_gram24_checked box18909_3_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
