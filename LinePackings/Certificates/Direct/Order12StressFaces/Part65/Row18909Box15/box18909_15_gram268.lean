module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_15_gram268_run : box18909_15_gram208_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram208_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram208_right

private def box18909_15_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram208_right 0 0 5 9 (102962482818825) false).map Grid.toRows)
private def box18909_15_gram268_left : Option (Grid 12) := box18909_15_gram268_leftRows.map Grid.ofRows
private theorem box18909_15_gram268_left_eq : splitChild? row18909Orientation.signs box18909_15_gram208_right 0 0 5 9 (102962482818825) false = box18909_15_gram268_left := by decide +kernel

private def box18909_15_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram208_right 0 0 5 9 (102962482818825) true).map Grid.toRows)
private def box18909_15_gram268_right : Option (Grid 12) := box18909_15_gram268_rightRows.map Grid.ofRows
private theorem box18909_15_gram268_right_eq : splitChild? row18909Orientation.signs box18909_15_gram208_right 0 0 5 9 (102962482818825) true = box18909_15_gram268_right := by decide +kernel

private def box18909_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram268_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_15_gram269_run0 : Option (Grid 12) := box18909_15_gram269_run0Rows.map Grid.ofRows
private theorem box18909_15_gram269_run0_eq : (box18909_15_gram268_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_15_gram269_run0 := by decide +kernel

private theorem box18909_15_gram269_run : box18909_15_gram268_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_15_gram269_run0 :=
  box18909_15_gram269_run0_eq

private def box18909_15_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram269_run0 0 0 1 9 (58270804257926) false).map Grid.toRows)
private def box18909_15_gram269_left : Option (Grid 12) := box18909_15_gram269_leftRows.map Grid.ofRows
private theorem box18909_15_gram269_left_eq : splitChild? row18909Orientation.signs box18909_15_gram269_run0 0 0 1 9 (58270804257926) false = box18909_15_gram269_left := by decide +kernel

private def box18909_15_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram269_run0 0 0 1 9 (58270804257926) true).map Grid.toRows)
private def box18909_15_gram269_right : Option (Grid 12) := box18909_15_gram269_rightRows.map Grid.ofRows
private theorem box18909_15_gram269_right_eq : splitChild? row18909Orientation.signs box18909_15_gram269_run0 0 0 1 9 (58270804257926) true = box18909_15_gram269_right := by decide +kernel

private def box18909_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram269_left.bind (run row18909Orientation.signs 23 0x21966194649363926192615291329251923193214380213032102195923163902130321021936592925192319031))).map Grid.toRows)
private def box18909_15_gram270_run0 : Option (Grid 12) := box18909_15_gram270_run0Rows.map Grid.ofRows
private theorem box18909_15_gram270_run0_eq : (box18909_15_gram269_left.bind (run row18909Orientation.signs 23 0x21966194649363926192615291329251923193214380213032102195923163902130321021936592925192319031)) = box18909_15_gram270_run0 := by decide +kernel

private theorem box18909_15_gram270_run : box18909_15_gram269_left.bind (run row18909Orientation.signs 23 0x21966194649363926192615291329251923193214380213032102195923163902130321021936592925192319031) = box18909_15_gram270_run0 :=
  box18909_15_gram270_run0_eq

def box18909_15_gram270 : Tree 12 := .close 23 0x21966194649363926192615291329251923193214380213032102195923163902130321021936592925192319031
private theorem box18909_15_gram270_checked : box18909_15_gram270.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram269_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram270_run (by decide +kernel)

private def box18909_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram269_right.bind (run row18909Orientation.signs 2 0x42515491))).map Grid.toRows)
private def box18909_15_gram271_run0 : Option (Grid 12) := box18909_15_gram271_run0Rows.map Grid.ofRows
private theorem box18909_15_gram271_run0_eq : (box18909_15_gram269_right.bind (run row18909Orientation.signs 2 0x42515491)) = box18909_15_gram271_run0 := by decide +kernel

private theorem box18909_15_gram271_run : box18909_15_gram269_right.bind (run row18909Orientation.signs 2 0x42515491) = box18909_15_gram271_run0 :=
  box18909_15_gram271_run0_eq

private def box18909_15_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram271_run0 0 0 3 9 (-52354182665582) false).map Grid.toRows)
private def box18909_15_gram271_left : Option (Grid 12) := box18909_15_gram271_leftRows.map Grid.ofRows
private theorem box18909_15_gram271_left_eq : splitChild? row18909Orientation.signs box18909_15_gram271_run0 0 0 3 9 (-52354182665582) false = box18909_15_gram271_left := by decide +kernel

private def box18909_15_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram271_run0 0 0 3 9 (-52354182665582) true).map Grid.toRows)
private def box18909_15_gram271_right : Option (Grid 12) := box18909_15_gram271_rightRows.map Grid.ofRows
private theorem box18909_15_gram271_right_eq : splitChild? row18909Orientation.signs box18909_15_gram271_run0 0 0 3 9 (-52354182665582) true = box18909_15_gram271_right := by decide +kernel

private def box18909_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram271_left.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_15_gram272_run0 : Option (Grid 12) := box18909_15_gram272_run0Rows.map Grid.ofRows
private theorem box18909_15_gram272_run0_eq : (box18909_15_gram271_left.bind (run row18909Orientation.signs 1 0x6390)) = box18909_15_gram272_run0 := by decide +kernel

private theorem box18909_15_gram272_run : box18909_15_gram271_left.bind (run row18909Orientation.signs 1 0x6390) = box18909_15_gram272_run0 :=
  box18909_15_gram272_run0_eq

private def box18909_15_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram272_run0 0 0 5 9 (87823570639374) false).map Grid.toRows)
private def box18909_15_gram272_left : Option (Grid 12) := box18909_15_gram272_leftRows.map Grid.ofRows
private theorem box18909_15_gram272_left_eq : splitChild? row18909Orientation.signs box18909_15_gram272_run0 0 0 5 9 (87823570639374) false = box18909_15_gram272_left := by decide +kernel

private def box18909_15_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram272_run0 0 0 5 9 (87823570639374) true).map Grid.toRows)
private def box18909_15_gram272_right : Option (Grid 12) := box18909_15_gram272_rightRows.map Grid.ofRows
private theorem box18909_15_gram272_right_eq : splitChild? row18909Orientation.signs box18909_15_gram272_run0 0 0 5 9 (87823570639374) true = box18909_15_gram272_right := by decide +kernel

private def box18909_15_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram272_left.bind (run row18909Orientation.signs 1 0x4395))).map Grid.toRows)
private def box18909_15_gram273_run0 : Option (Grid 12) := box18909_15_gram273_run0Rows.map Grid.ofRows
private theorem box18909_15_gram273_run0_eq : (box18909_15_gram272_left.bind (run row18909Orientation.signs 1 0x4395)) = box18909_15_gram273_run0 := by decide +kernel

private theorem box18909_15_gram273_run : box18909_15_gram272_left.bind (run row18909Orientation.signs 1 0x4395) = box18909_15_gram273_run0 :=
  box18909_15_gram273_run0_eq

private def box18909_15_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram273_run0 0 0 1 9 (72468020410088) false).map Grid.toRows)
private def box18909_15_gram273_left : Option (Grid 12) := box18909_15_gram273_leftRows.map Grid.ofRows
private theorem box18909_15_gram273_left_eq : splitChild? row18909Orientation.signs box18909_15_gram273_run0 0 0 1 9 (72468020410088) false = box18909_15_gram273_left := by decide +kernel

private def box18909_15_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram273_run0 0 0 1 9 (72468020410088) true).map Grid.toRows)
private def box18909_15_gram273_right : Option (Grid 12) := box18909_15_gram273_rightRows.map Grid.ofRows
private theorem box18909_15_gram273_right_eq : splitChild? row18909Orientation.signs box18909_15_gram273_run0 0 0 1 9 (72468020410088) true = box18909_15_gram273_right := by decide +kernel

private def box18909_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram273_left.bind (run row18909Orientation.signs 25 0x3120219661956194925361526532643263913210429661946493215363929251423163902130321092532153539143919031))).map Grid.toRows)
private def box18909_15_gram274_run0 : Option (Grid 12) := box18909_15_gram274_run0Rows.map Grid.ofRows
private theorem box18909_15_gram274_run0_eq : (box18909_15_gram273_left.bind (run row18909Orientation.signs 25 0x3120219661956194925361526532643263913210429661946493215363929251423163902130321092532153539143919031)) = box18909_15_gram274_run0 := by decide +kernel

private theorem box18909_15_gram274_run : box18909_15_gram273_left.bind (run row18909Orientation.signs 25 0x3120219661956194925361526532643263913210429661946493215363929251423163902130321092532153539143919031) = box18909_15_gram274_run0 :=
  box18909_15_gram274_run0_eq

def box18909_15_gram274 : Tree 12 := .close 25 0x3120219661956194925361526532643263913210429661946493215363929251423163902130321092532153539143919031
private theorem box18909_15_gram274_checked : box18909_15_gram274.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram273_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram274_run (by decide +kernel)

private def box18909_15_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram273_right.bind (run row18909Orientation.signs 11 0x65936052905150212130321092532153549153919031))).map Grid.toRows)
private def box18909_15_gram275_run0 : Option (Grid 12) := box18909_15_gram275_run0Rows.map Grid.ofRows
private theorem box18909_15_gram275_run0_eq : (box18909_15_gram273_right.bind (run row18909Orientation.signs 11 0x65936052905150212130321092532153549153919031)) = box18909_15_gram275_run0 := by decide +kernel

private theorem box18909_15_gram275_run : box18909_15_gram273_right.bind (run row18909Orientation.signs 11 0x65936052905150212130321092532153549153919031) = box18909_15_gram275_run0 :=
  box18909_15_gram275_run0_eq

private def box18909_15_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram275_run0 0 0 3 9 (-63593088021572) false).map Grid.toRows)
private def box18909_15_gram275_left : Option (Grid 12) := box18909_15_gram275_leftRows.map Grid.ofRows
private theorem box18909_15_gram275_left_eq : splitChild? row18909Orientation.signs box18909_15_gram275_run0 0 0 3 9 (-63593088021572) false = box18909_15_gram275_left := by decide +kernel

private def box18909_15_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram275_run0 0 0 3 9 (-63593088021572) true).map Grid.toRows)
private def box18909_15_gram275_right : Option (Grid 12) := box18909_15_gram275_rightRows.map Grid.ofRows
private theorem box18909_15_gram275_right_eq : splitChild? row18909Orientation.signs box18909_15_gram275_run0 0 0 3 9 (-63593088021572) true = box18909_15_gram275_right := by decide +kernel

private def box18909_15_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram275_left.bind (run row18909Orientation.signs 25 0x9541542121303210429621966195619464539253615265326391423163903290213061946493925353914391903163903290))).map Grid.toRows)
private def box18909_15_gram276_run0 : Option (Grid 12) := box18909_15_gram276_run0Rows.map Grid.ofRows
private theorem box18909_15_gram276_run0_eq : (box18909_15_gram275_left.bind (run row18909Orientation.signs 25 0x9541542121303210429621966195619464539253615265326391423163903290213061946493925353914391903163903290)) = box18909_15_gram276_run0 := by decide +kernel

private theorem box18909_15_gram276_run : box18909_15_gram275_left.bind (run row18909Orientation.signs 25 0x9541542121303210429621966195619464539253615265326391423163903290213061946493925353914391903163903290) = box18909_15_gram276_run0 :=
  box18909_15_gram276_run0_eq

def box18909_15_gram276 : Tree 12 := .close 25 0x9541542121303210429621966195619464539253615265326391423163903290213061946493925353914391903163903290
private theorem box18909_15_gram276_checked : box18909_15_gram276.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram275_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram276_run (by decide +kernel)

private def box18909_15_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram275_right.bind (run row18909Orientation.signs 20 0x31202196619561946453925363926152653263916390321061946493925321535391439190316390))).map Grid.toRows)
private def box18909_15_gram277_run0 : Option (Grid 12) := box18909_15_gram277_run0Rows.map Grid.ofRows
private theorem box18909_15_gram277_run0_eq : (box18909_15_gram275_right.bind (run row18909Orientation.signs 20 0x31202196619561946453925363926152653263916390321061946493925321535391439190316390)) = box18909_15_gram277_run0 := by decide +kernel

private theorem box18909_15_gram277_run : box18909_15_gram275_right.bind (run row18909Orientation.signs 20 0x31202196619561946453925363926152653263916390321061946493925321535391439190316390) = box18909_15_gram277_run0 :=
  box18909_15_gram277_run0_eq

def box18909_15_gram277 : Tree 12 := .close 20 0x31202196619561946453925363926152653263916390321061946493925321535391439190316390
private theorem box18909_15_gram277_checked : box18909_15_gram277.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram275_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram277_run (by decide +kernel)

def box18909_15_gram275 : Tree 12 := .split 11 0x65936052905150212130321092532153549153919031 3 9 (-63593088021572) box18909_15_gram276 box18909_15_gram277
private theorem box18909_15_gram275_checked : box18909_15_gram275.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram273_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram275_run box18909_15_gram275_left_eq box18909_15_gram275_right_eq box18909_15_gram276_checked box18909_15_gram277_checked

def box18909_15_gram273 : Tree 12 := .split 1 0x4395 1 9 (72468020410088) box18909_15_gram274 box18909_15_gram275
private theorem box18909_15_gram273_checked : box18909_15_gram273.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram272_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram273_run box18909_15_gram273_left_eq box18909_15_gram273_right_eq box18909_15_gram274_checked box18909_15_gram275_checked

private def box18909_15_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram272_right.bind (run row18909Orientation.signs 20 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a97163954395a1956593))).map Grid.toRows)
private def box18909_15_gram278_run0 : Option (Grid 12) := box18909_15_gram278_run0Rows.map Grid.ofRows
private theorem box18909_15_gram278_run0_eq : (box18909_15_gram272_right.bind (run row18909Orientation.signs 20 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a97163954395a1956593)) = box18909_15_gram278_run0 := by decide +kernel

private theorem box18909_15_gram278_run : box18909_15_gram272_right.bind (run row18909Orientation.signs 20 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a97163954395a1956593) = box18909_15_gram278_run0 :=
  box18909_15_gram278_run0_eq

private def box18909_15_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram278_run0 0 0 1 9 (72468020410088) false).map Grid.toRows)
private def box18909_15_gram278_left : Option (Grid 12) := box18909_15_gram278_leftRows.map Grid.ofRows
private theorem box18909_15_gram278_left_eq : splitChild? row18909Orientation.signs box18909_15_gram278_run0 0 0 1 9 (72468020410088) false = box18909_15_gram278_left := by decide +kernel

private def box18909_15_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram278_run0 0 0 1 9 (72468020410088) true).map Grid.toRows)
private def box18909_15_gram278_right : Option (Grid 12) := box18909_15_gram278_rightRows.map Grid.ofRows
private theorem box18909_15_gram278_right_eq : splitChild? row18909Orientation.signs box18909_15_gram278_run0 0 0 1 9 (72468020410088) true = box18909_15_gram278_right := by decide +kernel

private def box18909_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram278_left.bind (run row18909Orientation.signs 25 0x9432329192619231423143212130321042962196619464936392619261526532925192316390213032102153539143919031))).map Grid.toRows)
private def box18909_15_gram279_run0 : Option (Grid 12) := box18909_15_gram279_run0Rows.map Grid.ofRows
private theorem box18909_15_gram279_run0_eq : (box18909_15_gram278_left.bind (run row18909Orientation.signs 25 0x9432329192619231423143212130321042962196619464936392619261526532925192316390213032102153539143919031)) = box18909_15_gram279_run0 := by decide +kernel

private theorem box18909_15_gram279_run : box18909_15_gram278_left.bind (run row18909Orientation.signs 25 0x9432329192619231423143212130321042962196619464936392619261526532925192316390213032102153539143919031) = box18909_15_gram279_run0 :=
  box18909_15_gram279_run0_eq

def box18909_15_gram279 : Tree 12 := .close 25 0x9432329192619231423143212130321042962196619464936392619261526532925192316390213032102153539143919031
private theorem box18909_15_gram279_checked : box18909_15_gram279.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram278_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram279_run (by decide +kernel)

private def box18909_15_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram278_right.bind (run row18909Orientation.signs 32 0x4321213032104296219661956194925365326391926164515341432121303210429621966395619561949253653263919261645121303210219661949253615265326391647192516194615265327691639164712130321061946453215361526532769163916390213032106194215361526052653264a1a691a4916391a97121303210a1956194645321536152653276a1a97190515021639021303210a495a1952153615260526532a971905150216390213032106395a19521537491a971a471534121303210a19571932153549153914391a9719031))).map Grid.toRows)
private def box18909_15_gram280_run0 : Option (Grid 12) := box18909_15_gram280_run0Rows.map Grid.ofRows
private theorem box18909_15_gram280_run0_eq : (box18909_15_gram278_right.bind (run row18909Orientation.signs 32 0x4321213032104296219661956194925365326391926164515341432121303210429621966395619561949253653263919261645121303210219661949253615265326391647192516194615265327691639164712130321061946453215361526532769163916390213032106194215361526052653264a1a691a4916391a97121303210a1956194645321536152653276a1a97190515021639021303210a495a1952153615260526532a971905150216390213032106395a19521537491a971a471534121303210a19571932153549153914391a9719031)) = box18909_15_gram280_run0 := by decide +kernel

private def box18909_15_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram280_run0.bind (run row18909Orientation.signs 32 0x4321213032104296219661956194925365326391926164515341432121303210429621966395619561949253653263919261645121303210219661949253615265326391647192516194615265327691639164712130321061946453215361526532769163916390213032106194215361526052653264a1a691a4916391a97121303210a1956194645321536152653276a1a97190515021))).map Grid.toRows)
private def box18909_15_gram280_run32 : Option (Grid 12) := box18909_15_gram280_run32Rows.map Grid.ofRows
private theorem box18909_15_gram280_run32_eq : (box18909_15_gram280_run0.bind (run row18909Orientation.signs 32 0x4321213032104296219661956194925365326391926164515341432121303210429621966395619561949253653263919261645121303210219661949253615265326391647192516194615265327691639164712130321061946453215361526532769163916390213032106194215361526052653264a1a691a4916391a97121303210a1956194645321536152653276a1a97190515021)) = box18909_15_gram280_run32 := by decide +kernel

private def box18909_15_gram280_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram280_run32.bind (run row18909Orientation.signs 32 0x43212130321042962196619561949253653263919261645153414321213032104296219663956195619492536532639192616451213032102196619492536152653263916471925161946152653276916391647121303210))).map Grid.toRows)
private def box18909_15_gram280_run64 : Option (Grid 12) := box18909_15_gram280_run64Rows.map Grid.ofRows
private theorem box18909_15_gram280_run64_eq : (box18909_15_gram280_run32.bind (run row18909Orientation.signs 32 0x43212130321042962196619561949253653263919261645153414321213032104296219663956195619492536532639192616451213032102196619492536152653263916471925161946152653276916391647121303210)) = box18909_15_gram280_run64 := by decide +kernel

private def box18909_15_gram280_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram280_run64.bind (run row18909Orientation.signs 12 0x432121303210429621966195619492536532639192616451))).map Grid.toRows)
private def box18909_15_gram280_run96 : Option (Grid 12) := box18909_15_gram280_run96Rows.map Grid.ofRows
private theorem box18909_15_gram280_run96_eq : (box18909_15_gram280_run64.bind (run row18909Orientation.signs 12 0x432121303210429621966195619492536532639192616451)) = box18909_15_gram280_run96 := by decide +kernel

private theorem box18909_15_gram280_run : box18909_15_gram278_right.bind (run row18909Orientation.signs 108 0x4321213032104296219661956194925365326391926164515341432121303210429621966395619561949253653263919261645121303210219661949253615265326391647192516194615265327691639164712130321061946453215361526532769163916390213032106194215361526052653264a1a691a4916391a97121303210a1956194645321536152653276a1a97190515021639021303210a495a1952153615260526532a971905150216390213032106395a19521537491a971a471534121303210a19571932153549153914391a9719031) = box18909_15_gram280_run96 :=
  run_from_eq row18909Orientation.signs 32 76 0x4321213032104296219661956194925365326391926164515341432121303210429621966395619561949253653263919261645121303210219661949253615265326391647192516194615265327691639164712130321061946453215361526532769163916390213032106194215361526052653264a1a691a4916391a97121303210a1956194645321536152653276a1a97190515021639021303210a495a1952153615260526532a971905150216390213032106395a19521537491a971a471534121303210a19571932153549153914391a9719031 box18909_15_gram280_run0_eq (run_from_eq row18909Orientation.signs 32 44 0x4321213032104296219661956194925365326391926164515341432121303210429621966395619561949253653263919261645121303210219661949253615265326391647192516194615265327691639164712130321061946453215361526532769163916390213032106194215361526052653264a1a691a4916391a97121303210a1956194645321536152653276a1a97190515021 box18909_15_gram280_run32_eq (run_from_eq row18909Orientation.signs 32 12 0x43212130321042962196619561949253653263919261645153414321213032104296219663956195619492536532639192616451213032102196619492536152653263916471925161946152653276916391647121303210 box18909_15_gram280_run64_eq (box18909_15_gram280_run96_eq)))

def box18909_15_gram280 : Tree 12 := .close 108 0x4321213032104296219661956194925365326391926164515341432121303210429621966395619561949253653263919261645121303210219661949253615265326391647192516194615265327691639164712130321061946453215361526532769163916390213032106194215361526052653264a1a691a4916391a97121303210a1956194645321536152653276a1a97190515021639021303210a495a1952153615260526532a971905150216390213032106395a19521537491a971a471534121303210a19571932153549153914391a9719031
private theorem box18909_15_gram280_checked : box18909_15_gram280.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram278_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram280_run (by decide +kernel)

def box18909_15_gram278 : Tree 12 := .split 20 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a97163954395a1956593 1 9 (72468020410088) box18909_15_gram279 box18909_15_gram280
private theorem box18909_15_gram278_checked : box18909_15_gram278.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram272_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram278_run box18909_15_gram278_left_eq box18909_15_gram278_right_eq box18909_15_gram279_checked box18909_15_gram280_checked

def box18909_15_gram272 : Tree 12 := .split 1 0x6390 5 9 (87823570639374) box18909_15_gram273 box18909_15_gram278
private theorem box18909_15_gram272_checked : box18909_15_gram272.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram271_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram272_run box18909_15_gram272_left_eq box18909_15_gram272_right_eq box18909_15_gram273_checked box18909_15_gram278_checked

private def box18909_15_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram271_right.bind (run row18909Orientation.signs 32 0x94329241423143212130321042962196619461526532643263914321321042966194649321939253639292314231213032102193925363902130321065932193925360524391502163902130321043952193925353919031))).map Grid.toRows)
private def box18909_15_gram281_run0 : Option (Grid 12) := box18909_15_gram281_run0Rows.map Grid.ofRows
private theorem box18909_15_gram281_run0_eq : (box18909_15_gram271_right.bind (run row18909Orientation.signs 32 0x94329241423143212130321042962196619461526532643263914321321042966194649321939253639292314231213032102193925363902130321065932193925360524391502163902130321043952193925353919031)) = box18909_15_gram281_run0 := by decide +kernel

private def box18909_15_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram281_run0.bind (run row18909Orientation.signs 12 0x943292414231432121303210429621966194615265326432))).map Grid.toRows)
private def box18909_15_gram281_run32 : Option (Grid 12) := box18909_15_gram281_run32Rows.map Grid.ofRows
private theorem box18909_15_gram281_run32_eq : (box18909_15_gram281_run0.bind (run row18909Orientation.signs 12 0x943292414231432121303210429621966194615265326432)) = box18909_15_gram281_run32 := by decide +kernel

private theorem box18909_15_gram281_run : box18909_15_gram271_right.bind (run row18909Orientation.signs 44 0x94329241423143212130321042962196619461526532643263914321321042966194649321939253639292314231213032102193925363902130321065932193925360524391502163902130321043952193925353919031) = box18909_15_gram281_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x94329241423143212130321042962196619461526532643263914321321042966194649321939253639292314231213032102193925363902130321065932193925360524391502163902130321043952193925353919031 box18909_15_gram281_run0_eq (box18909_15_gram281_run32_eq)

def box18909_15_gram281 : Tree 12 := .close 44 0x94329241423143212130321042962196619461526532643263914321321042966194649321939253639292314231213032102193925363902130321065932193925360524391502163902130321043952193925353919031
private theorem box18909_15_gram281_checked : box18909_15_gram281.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram271_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram281_run (by decide +kernel)

def box18909_15_gram271 : Tree 12 := .split 2 0x42515491 3 9 (-52354182665582) box18909_15_gram272 box18909_15_gram281
private theorem box18909_15_gram271_checked : box18909_15_gram271.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram269_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram271_run box18909_15_gram271_left_eq box18909_15_gram271_right_eq box18909_15_gram272_checked box18909_15_gram281_checked

def box18909_15_gram269 : Tree 12 := .split 1 0x9051 1 9 (58270804257926) box18909_15_gram270 box18909_15_gram271
private theorem box18909_15_gram269_checked : box18909_15_gram269.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram268_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram269_run box18909_15_gram269_left_eq box18909_15_gram269_right_eq box18909_15_gram270_checked box18909_15_gram271_checked

private theorem box18909_15_gram282_run : box18909_15_gram268_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram268_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram268_right

private def box18909_15_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram268_right 0 0 1 9 (58270804257926) false).map Grid.toRows)
private def box18909_15_gram282_left : Option (Grid 12) := box18909_15_gram282_leftRows.map Grid.ofRows
private theorem box18909_15_gram282_left_eq : splitChild? row18909Orientation.signs box18909_15_gram268_right 0 0 1 9 (58270804257926) false = box18909_15_gram282_left := by decide +kernel

private def box18909_15_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram268_right 0 0 1 9 (58270804257926) true).map Grid.toRows)
private def box18909_15_gram282_right : Option (Grid 12) := box18909_15_gram282_rightRows.map Grid.ofRows
private theorem box18909_15_gram282_right_eq : splitChild? row18909Orientation.signs box18909_15_gram268_right 0 0 1 9 (58270804257926) true = box18909_15_gram282_right := by decide +kernel

private def box18909_15_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram282_left.bind (run row18909Orientation.signs 5 0x21959532329192519231))).map Grid.toRows)
private def box18909_15_gram283_run0 : Option (Grid 12) := box18909_15_gram283_run0Rows.map Grid.ofRows
private theorem box18909_15_gram283_run0_eq : (box18909_15_gram282_left.bind (run row18909Orientation.signs 5 0x21959532329192519231)) = box18909_15_gram283_run0 := by decide +kernel

private theorem box18909_15_gram283_run : box18909_15_gram282_left.bind (run row18909Orientation.signs 5 0x21959532329192519231) = box18909_15_gram283_run0 :=
  box18909_15_gram283_run0_eq

def box18909_15_gram283 : Tree 12 := .close 5 0x21959532329192519231
private theorem box18909_15_gram283_checked : box18909_15_gram283.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram282_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram283_run (by decide +kernel)

private def box18909_15_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram282_right.bind (run row18909Orientation.signs 3 0x219392519051))).map Grid.toRows)
private def box18909_15_gram284_run0 : Option (Grid 12) := box18909_15_gram284_run0Rows.map Grid.ofRows
private theorem box18909_15_gram284_run0_eq : (box18909_15_gram282_right.bind (run row18909Orientation.signs 3 0x219392519051)) = box18909_15_gram284_run0 := by decide +kernel

private theorem box18909_15_gram284_run : box18909_15_gram282_right.bind (run row18909Orientation.signs 3 0x219392519051) = box18909_15_gram284_run0 :=
  box18909_15_gram284_run0_eq

private def box18909_15_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram284_run0 0 0 3 9 (-52354182665582) false).map Grid.toRows)
private def box18909_15_gram284_left : Option (Grid 12) := box18909_15_gram284_leftRows.map Grid.ofRows
private theorem box18909_15_gram284_left_eq : splitChild? row18909Orientation.signs box18909_15_gram284_run0 0 0 3 9 (-52354182665582) false = box18909_15_gram284_left := by decide +kernel

private def box18909_15_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram284_run0 0 0 3 9 (-52354182665582) true).map Grid.toRows)
private def box18909_15_gram284_right : Option (Grid 12) := box18909_15_gram284_rightRows.map Grid.ofRows
private theorem box18909_15_gram284_right_eq : splitChild? row18909Orientation.signs box18909_15_gram284_run0 0 0 3 9 (-52354182665582) true = box18909_15_gram284_right := by decide +kernel

private def box18909_15_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram284_left.bind (run row18909Orientation.signs 32 0x21939251905192312130321021936052925150212130321021939251213032102193925121303210219392519230213032106395659321939251903121303210))).map Grid.toRows)
private def box18909_15_gram285_run0 : Option (Grid 12) := box18909_15_gram285_run0Rows.map Grid.ofRows
private theorem box18909_15_gram285_run0_eq : (box18909_15_gram284_left.bind (run row18909Orientation.signs 32 0x21939251905192312130321021936052925150212130321021939251213032102193925121303210219392519230213032106395659321939251903121303210)) = box18909_15_gram285_run0 := by decide +kernel

private theorem box18909_15_gram285_run : box18909_15_gram284_left.bind (run row18909Orientation.signs 32 0x21939251905192312130321021936052925150212130321021939251213032102193925121303210219392519230213032106395659321939251903121303210) = box18909_15_gram285_run0 :=
  box18909_15_gram285_run0_eq

private def box18909_15_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram285_run0 0 0 5 9 (118101394998275) false).map Grid.toRows)
private def box18909_15_gram285_left : Option (Grid 12) := box18909_15_gram285_leftRows.map Grid.ofRows
private theorem box18909_15_gram285_left_eq : splitChild? row18909Orientation.signs box18909_15_gram285_run0 0 0 5 9 (118101394998275) false = box18909_15_gram285_left := by decide +kernel

private def box18909_15_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram285_run0 0 0 5 9 (118101394998275) true).map Grid.toRows)
private def box18909_15_gram285_right : Option (Grid 12) := box18909_15_gram285_rightRows.map Grid.ofRows
private theorem box18909_15_gram285_right_eq : splitChild? row18909Orientation.signs box18909_15_gram285_run0 0 0 5 9 (118101394998275) true = box18909_15_gram285_right := by decide +kernel

private def box18909_15_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram285_left.bind (run row18909Orientation.signs 12 0x213032106395439521939253609254915391925121303210))).map Grid.toRows)
private def box18909_15_gram286_run0 : Option (Grid 12) := box18909_15_gram286_run0Rows.map Grid.ofRows
private theorem box18909_15_gram286_run0_eq : (box18909_15_gram285_left.bind (run row18909Orientation.signs 12 0x213032106395439521939253609254915391925121303210)) = box18909_15_gram286_run0 := by decide +kernel

private theorem box18909_15_gram286_run : box18909_15_gram285_left.bind (run row18909Orientation.signs 12 0x213032106395439521939253609254915391925121303210) = box18909_15_gram286_run0 :=
  box18909_15_gram286_run0_eq

private def box18909_15_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram286_run0 0 0 1 9 (72468020410088) false).map Grid.toRows)
private def box18909_15_gram286_left : Option (Grid 12) := box18909_15_gram286_leftRows.map Grid.ofRows
private theorem box18909_15_gram286_left_eq : splitChild? row18909Orientation.signs box18909_15_gram286_run0 0 0 1 9 (72468020410088) false = box18909_15_gram286_left := by decide +kernel

private def box18909_15_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram286_run0 0 0 1 9 (72468020410088) true).map Grid.toRows)
private def box18909_15_gram286_right : Option (Grid 12) := box18909_15_gram286_rightRows.map Grid.ofRows
private theorem box18909_15_gram286_right_eq : splitChild? row18909Orientation.signs box18909_15_gram286_run0 0 0 1 9 (72468020410088) true = box18909_15_gram286_right := by decide +kernel

private def box18909_15_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram286_left.bind (run row18909Orientation.signs 23 0x94323291926192314231432121303210429621966194649363926192615265324391329192519231639021303210))).map Grid.toRows)
private def box18909_15_gram287_run0 : Option (Grid 12) := box18909_15_gram287_run0Rows.map Grid.ofRows
private theorem box18909_15_gram287_run0_eq : (box18909_15_gram286_left.bind (run row18909Orientation.signs 23 0x94323291926192314231432121303210429621966194649363926192615265324391329192519231639021303210)) = box18909_15_gram287_run0 := by decide +kernel

private theorem box18909_15_gram287_run : box18909_15_gram286_left.bind (run row18909Orientation.signs 23 0x94323291926192314231432121303210429621966194649363926192615265324391329192519231639021303210) = box18909_15_gram287_run0 :=
  box18909_15_gram287_run0_eq

def box18909_15_gram287 : Tree 12 := .close 23 0x94323291926192314231432121303210429621966194649363926192615265324391329192519231639021303210
private theorem box18909_15_gram287_checked : box18909_15_gram287.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram286_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram287_run (by decide +kernel)

private def box18909_15_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram286_right.bind (run row18909Orientation.signs 32 0x9432926193413241923142314321213032104296649521939263639261526532639192619231632121303210219392536152653263919261213032106194219392536152653263916451925121303210619421936152653263916451925163902130321061942193645392536152653254915391439192519051639021303210))).map Grid.toRows)
private def box18909_15_gram288_run0 : Option (Grid 12) := box18909_15_gram288_run0Rows.map Grid.ofRows
private theorem box18909_15_gram288_run0_eq : (box18909_15_gram286_right.bind (run row18909Orientation.signs 32 0x9432926193413241923142314321213032104296649521939263639261526532639192619231632121303210219392536152653263919261213032106194219392536152653263916451925121303210619421936152653263916451925163902130321061942193645392536152653254915391439192519051639021303210)) = box18909_15_gram288_run0 := by decide +kernel

private def box18909_15_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram288_run0.bind (run row18909Orientation.signs 32 0x94329261934132419231423143212130321042966495219392636392615265326391926192316321213032102193925361526532639192612130321061942193))).map Grid.toRows)
private def box18909_15_gram288_run32 : Option (Grid 12) := box18909_15_gram288_run32Rows.map Grid.ofRows
private theorem box18909_15_gram288_run32_eq : (box18909_15_gram288_run0.bind (run row18909Orientation.signs 32 0x94329261934132419231423143212130321042966495219392636392615265326391926192316321213032102193925361526532639192612130321061942193)) = box18909_15_gram288_run32 := by decide +kernel

private theorem box18909_15_gram288_run : box18909_15_gram286_right.bind (run row18909Orientation.signs 64 0x9432926193413241923142314321213032104296649521939263639261526532639192619231632121303210219392536152653263919261213032106194219392536152653263916451925121303210619421936152653263916451925163902130321061942193645392536152653254915391439192519051639021303210) = box18909_15_gram288_run32 :=
  run_from_eq row18909Orientation.signs 32 32 0x9432926193413241923142314321213032104296649521939263639261526532639192619231632121303210219392536152653263919261213032106194219392536152653263916451925121303210619421936152653263916451925163902130321061942193645392536152653254915391439192519051639021303210 box18909_15_gram288_run0_eq (box18909_15_gram288_run32_eq)

def box18909_15_gram288 : Tree 12 := .close 64 0x9432926193413241923142314321213032104296649521939263639261526532639192619231632121303210219392536152653263919261213032106194219392536152653263916451925121303210619421936152653263916451925163902130321061942193645392536152653254915391439192519051639021303210
private theorem box18909_15_gram288_checked : box18909_15_gram288.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram286_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram288_run (by decide +kernel)

def box18909_15_gram286 : Tree 12 := .split 12 0x213032106395439521939253609254915391925121303210 1 9 (72468020410088) box18909_15_gram287 box18909_15_gram288
private theorem box18909_15_gram286_checked : box18909_15_gram286.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram285_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram286_run box18909_15_gram286_left_eq box18909_15_gram286_right_eq box18909_15_gram287_checked box18909_15_gram288_checked

private def box18909_15_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram285_right.bind (run row18909Orientation.signs 32 0x93429231423143212130321042962193926363924392925164319231423163212130321042966194219363924392913242916451925192312130321042962193615265326451925142519231639021303210639561952193609261526052653254915391925190515021639021303210))).map Grid.toRows)
private def box18909_15_gram289_run0 : Option (Grid 12) := box18909_15_gram289_run0Rows.map Grid.ofRows
private theorem box18909_15_gram289_run0_eq : (box18909_15_gram285_right.bind (run row18909Orientation.signs 32 0x93429231423143212130321042962193926363924392925164319231423163212130321042966194219363924392913242916451925192312130321042962193615265326451925142519231639021303210639561952193609261526052653254915391925190515021639021303210)) = box18909_15_gram289_run0 := by decide +kernel

private def box18909_15_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram289_run0.bind (run row18909Orientation.signs 24 0x934292314231432121303210429621939263639243929251643192314231632121303210429661942193639243929132))).map Grid.toRows)
private def box18909_15_gram289_run32 : Option (Grid 12) := box18909_15_gram289_run32Rows.map Grid.ofRows
private theorem box18909_15_gram289_run32_eq : (box18909_15_gram289_run0.bind (run row18909Orientation.signs 24 0x934292314231432121303210429621939263639243929251643192314231632121303210429661942193639243929132)) = box18909_15_gram289_run32 := by decide +kernel

private theorem box18909_15_gram289_run : box18909_15_gram285_right.bind (run row18909Orientation.signs 56 0x93429231423143212130321042962193926363924392925164319231423163212130321042966194219363924392913242916451925192312130321042962193615265326451925142519231639021303210639561952193609261526052653254915391925190515021639021303210) = box18909_15_gram289_run32 :=
  run_from_eq row18909Orientation.signs 32 24 0x93429231423143212130321042962193926363924392925164319231423163212130321042966194219363924392913242916451925192312130321042962193615265326451925142519231639021303210639561952193609261526052653254915391925190515021639021303210 box18909_15_gram289_run0_eq (box18909_15_gram289_run32_eq)

def box18909_15_gram289 : Tree 12 := .close 56 0x93429231423143212130321042962193926363924392925164319231423163212130321042966194219363924392913242916451925192312130321042962193615265326451925142519231639021303210639561952193609261526052653254915391925190515021639021303210
private theorem box18909_15_gram289_checked : box18909_15_gram289.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram285_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram289_run (by decide +kernel)

def box18909_15_gram285 : Tree 12 := .split 32 0x21939251905192312130321021936052925150212130321021939251213032102193925121303210219392519230213032106395659321939251903121303210 5 9 (118101394998275) box18909_15_gram286 box18909_15_gram289
private theorem box18909_15_gram285_checked : box18909_15_gram285.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram284_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram285_run box18909_15_gram285_left_eq box18909_15_gram285_right_eq box18909_15_gram286_checked box18909_15_gram289_checked

private def box18909_15_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram284_right.bind (run row18909Orientation.signs 11 0x91529251923121303210219392535391329121303210))).map Grid.toRows)
private def box18909_15_gram290_run0 : Option (Grid 12) := box18909_15_gram290_run0Rows.map Grid.ofRows
private theorem box18909_15_gram290_run0_eq : (box18909_15_gram284_right.bind (run row18909Orientation.signs 11 0x91529251923121303210219392535391329121303210)) = box18909_15_gram290_run0 := by decide +kernel

private theorem box18909_15_gram290_run : box18909_15_gram284_right.bind (run row18909Orientation.signs 11 0x91529251923121303210219392535391329121303210) = box18909_15_gram290_run0 :=
  box18909_15_gram290_run0_eq

def box18909_15_gram290 : Tree 12 := .close 11 0x91529251923121303210219392535391329121303210
private theorem box18909_15_gram290_checked : box18909_15_gram290.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram284_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram290_run (by decide +kernel)

def box18909_15_gram284 : Tree 12 := .split 3 0x219392519051 3 9 (-52354182665582) box18909_15_gram285 box18909_15_gram290
private theorem box18909_15_gram284_checked : box18909_15_gram284.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram282_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram284_run box18909_15_gram284_left_eq box18909_15_gram284_right_eq box18909_15_gram285_checked box18909_15_gram290_checked

def box18909_15_gram282 : Tree 12 := .split 0 0x0 1 9 (58270804257926) box18909_15_gram283 box18909_15_gram284
private theorem box18909_15_gram282_checked : box18909_15_gram282.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram268_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram282_run box18909_15_gram282_left_eq box18909_15_gram282_right_eq box18909_15_gram283_checked box18909_15_gram284_checked

def box18909_15_gram268 : Tree 12 := .split 0 0x0 5 9 (102962482818825) box18909_15_gram269 box18909_15_gram282
theorem box18909_15_gram268_checked : box18909_15_gram268.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram208_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram268_run box18909_15_gram268_left_eq box18909_15_gram268_right_eq box18909_15_gram269_checked box18909_15_gram282_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
