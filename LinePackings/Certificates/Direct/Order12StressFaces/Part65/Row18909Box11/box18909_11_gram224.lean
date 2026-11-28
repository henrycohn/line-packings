module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_11_gram224_run : box18909_11_gram178_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram178_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram178_right

private def box18909_11_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram178_right 0 0 5 9 (99410840429724) false).map Grid.toRows)
private def box18909_11_gram224_left : Option (Grid 12) := box18909_11_gram224_leftRows.map Grid.ofRows
private theorem box18909_11_gram224_left_eq : splitChild? row18909Orientation.signs box18909_11_gram178_right 0 0 5 9 (99410840429724) false = box18909_11_gram224_left := by decide +kernel

private def box18909_11_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram178_right 0 0 5 9 (99410840429724) true).map Grid.toRows)
private def box18909_11_gram224_right : Option (Grid 12) := box18909_11_gram224_rightRows.map Grid.ofRows
private theorem box18909_11_gram224_right_eq : splitChild? row18909Orientation.signs box18909_11_gram178_right 0 0 5 9 (99410840429724) true = box18909_11_gram224_right := by decide +kernel

private def box18909_11_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram224_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_11_gram225_run0 : Option (Grid 12) := box18909_11_gram225_run0Rows.map Grid.ofRows
private theorem box18909_11_gram225_run0_eq : (box18909_11_gram224_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_11_gram225_run0 := by decide +kernel

private theorem box18909_11_gram225_run : box18909_11_gram224_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_11_gram225_run0 :=
  box18909_11_gram225_run0_eq

private def box18909_11_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram225_run0 0 0 1 9 (55013483816505) false).map Grid.toRows)
private def box18909_11_gram225_left : Option (Grid 12) := box18909_11_gram225_leftRows.map Grid.ofRows
private theorem box18909_11_gram225_left_eq : splitChild? row18909Orientation.signs box18909_11_gram225_run0 0 0 1 9 (55013483816505) false = box18909_11_gram225_left := by decide +kernel

private def box18909_11_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram225_run0 0 0 1 9 (55013483816505) true).map Grid.toRows)
private def box18909_11_gram225_right : Option (Grid 12) := box18909_11_gram225_rightRows.map Grid.ofRows
private theorem box18909_11_gram225_right_eq : splitChild? row18909Orientation.signs box18909_11_gram225_run0 0 0 1 9 (55013483816505) true = box18909_11_gram225_right := by decide +kernel

private def box18909_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram225_left.bind (run row18909Orientation.signs 18 0x219661946493639261926152913292519231213063203210219365926092329192519231))).map Grid.toRows)
private def box18909_11_gram226_run0 : Option (Grid 12) := box18909_11_gram226_run0Rows.map Grid.ofRows
private theorem box18909_11_gram226_run0_eq : (box18909_11_gram225_left.bind (run row18909Orientation.signs 18 0x219661946493639261926152913292519231213063203210219365926092329192519231)) = box18909_11_gram226_run0 := by decide +kernel

private theorem box18909_11_gram226_run : box18909_11_gram225_left.bind (run row18909Orientation.signs 18 0x219661946493639261926152913292519231213063203210219365926092329192519231) = box18909_11_gram226_run0 :=
  box18909_11_gram226_run0_eq

def box18909_11_gram226 : Tree 12 := .close 18 0x219661946493639261926152913292519231213063203210219365926092329192519231
private theorem box18909_11_gram226_checked : box18909_11_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram225_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram226_run (by decide +kernel)

private def box18909_11_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram225_right.bind (run row18909Orientation.signs 1 0x5491))).map Grid.toRows)
private def box18909_11_gram227_run0 : Option (Grid 12) := box18909_11_gram227_run0Rows.map Grid.ofRows
private theorem box18909_11_gram227_run0_eq : (box18909_11_gram225_right.bind (run row18909Orientation.signs 1 0x5491)) = box18909_11_gram227_run0 := by decide +kernel

private theorem box18909_11_gram227_run : box18909_11_gram225_right.bind (run row18909Orientation.signs 1 0x5491) = box18909_11_gram227_run0 :=
  box18909_11_gram227_run0_eq

private def box18909_11_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram227_run0 0 0 3 9 (-48336613357175) false).map Grid.toRows)
private def box18909_11_gram227_left : Option (Grid 12) := box18909_11_gram227_leftRows.map Grid.ofRows
private theorem box18909_11_gram227_left_eq : splitChild? row18909Orientation.signs box18909_11_gram227_run0 0 0 3 9 (-48336613357175) false = box18909_11_gram227_left := by decide +kernel

private def box18909_11_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram227_run0 0 0 3 9 (-48336613357175) true).map Grid.toRows)
private def box18909_11_gram227_right : Option (Grid 12) := box18909_11_gram227_rightRows.map Grid.ofRows
private theorem box18909_11_gram227_right_eq : splitChild? row18909Orientation.signs box18909_11_gram227_run0 0 0 3 9 (-48336613357175) true = box18909_11_gram227_right := by decide +kernel

private def box18909_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram227_left.bind (run row18909Orientation.signs 2 0x63909031))).map Grid.toRows)
private def box18909_11_gram228_run0 : Option (Grid 12) := box18909_11_gram228_run0Rows.map Grid.ofRows
private theorem box18909_11_gram228_run0_eq : (box18909_11_gram227_left.bind (run row18909Orientation.signs 2 0x63909031)) = box18909_11_gram228_run0 := by decide +kernel

private theorem box18909_11_gram228_run : box18909_11_gram227_left.bind (run row18909Orientation.signs 2 0x63909031) = box18909_11_gram228_run0 :=
  box18909_11_gram228_run0_eq

private def box18909_11_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram228_run0 0 0 5 9 (83129491485115) false).map Grid.toRows)
private def box18909_11_gram228_left : Option (Grid 12) := box18909_11_gram228_leftRows.map Grid.ofRows
private theorem box18909_11_gram228_left_eq : splitChild? row18909Orientation.signs box18909_11_gram228_run0 0 0 5 9 (83129491485115) false = box18909_11_gram228_left := by decide +kernel

private def box18909_11_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram228_run0 0 0 5 9 (83129491485115) true).map Grid.toRows)
private def box18909_11_gram228_right : Option (Grid 12) := box18909_11_gram228_rightRows.map Grid.ofRows
private theorem box18909_11_gram228_right_eq : splitChild? row18909Orientation.signs box18909_11_gram228_run0 0 0 5 9 (83129491485115) true = box18909_11_gram228_right := by decide +kernel

private def box18909_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram228_left.bind (run row18909Orientation.signs 2 0x63954395))).map Grid.toRows)
private def box18909_11_gram229_run0 : Option (Grid 12) := box18909_11_gram229_run0Rows.map Grid.ofRows
private theorem box18909_11_gram229_run0_eq : (box18909_11_gram228_left.bind (run row18909Orientation.signs 2 0x63954395)) = box18909_11_gram229_run0 := by decide +kernel

private theorem box18909_11_gram229_run : box18909_11_gram228_left.bind (run row18909Orientation.signs 2 0x63954395) = box18909_11_gram229_run0 :=
  box18909_11_gram229_run0_eq

private def box18909_11_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram229_run0 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram229_left : Option (Grid 12) := box18909_11_gram229_leftRows.map Grid.ofRows
private theorem box18909_11_gram229_left_eq : splitChild? row18909Orientation.signs box18909_11_gram229_run0 0 0 1 9 (69772240522209) false = box18909_11_gram229_left := by decide +kernel

private def box18909_11_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram229_run0 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram229_right : Option (Grid 12) := box18909_11_gram229_rightRows.map Grid.ofRows
private theorem box18909_11_gram229_right_eq : splitChild? row18909Orientation.signs box18909_11_gram229_run0 0 0 1 9 (69772240522209) true = box18909_11_gram229_right := by decide +kernel

private def box18909_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram229_left.bind (run row18909Orientation.signs 18 0x312021966194649392536392615265329251923163902130321065932153539143919031))).map Grid.toRows)
private def box18909_11_gram230_run0 : Option (Grid 12) := box18909_11_gram230_run0Rows.map Grid.ofRows
private theorem box18909_11_gram230_run0_eq : (box18909_11_gram229_left.bind (run row18909Orientation.signs 18 0x312021966194649392536392615265329251923163902130321065932153539143919031)) = box18909_11_gram230_run0 := by decide +kernel

private theorem box18909_11_gram230_run : box18909_11_gram229_left.bind (run row18909Orientation.signs 18 0x312021966194649392536392615265329251923163902130321065932153539143919031) = box18909_11_gram230_run0 :=
  box18909_11_gram230_run0_eq

def box18909_11_gram230 : Tree 12 := .close 18 0x312021966194649392536392615265329251923163902130321065932153539143919031
private theorem box18909_11_gram230_checked : box18909_11_gram230.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram229_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram230_run (by decide +kernel)

private def box18909_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram229_right.bind (run row18909Orientation.signs 31 0x9162615265326591213032102196619464536392615265326391639032106194659364939253215360926390213032109253215354915391439190519031))).map Grid.toRows)
private def box18909_11_gram231_run0 : Option (Grid 12) := box18909_11_gram231_run0Rows.map Grid.ofRows
private theorem box18909_11_gram231_run0_eq : (box18909_11_gram229_right.bind (run row18909Orientation.signs 31 0x9162615265326591213032102196619464536392615265326391639032106194659364939253215360926390213032109253215354915391439190519031)) = box18909_11_gram231_run0 := by decide +kernel

private theorem box18909_11_gram231_run : box18909_11_gram229_right.bind (run row18909Orientation.signs 31 0x9162615265326591213032102196619464536392615265326391639032106194659364939253215360926390213032109253215354915391439190519031) = box18909_11_gram231_run0 :=
  box18909_11_gram231_run0_eq

def box18909_11_gram231 : Tree 12 := .close 31 0x9162615265326591213032102196619464536392615265326391639032106194659364939253215360926390213032109253215354915391439190519031
private theorem box18909_11_gram231_checked : box18909_11_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram229_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram231_run (by decide +kernel)

def box18909_11_gram229 : Tree 12 := .split 2 0x63954395 1 9 (69772240522209) box18909_11_gram230 box18909_11_gram231
private theorem box18909_11_gram229_checked : box18909_11_gram229.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram228_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram229_run box18909_11_gram229_left_eq box18909_11_gram229_right_eq box18909_11_gram230_checked box18909_11_gram231_checked

private def box18909_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram228_right.bind (run row18909Orientation.signs 16 0x6052905150212130321021532130321021532130321063954395659321535391))).map Grid.toRows)
private def box18909_11_gram232_run0 : Option (Grid 12) := box18909_11_gram232_run0Rows.map Grid.ofRows
private theorem box18909_11_gram232_run0_eq : (box18909_11_gram228_right.bind (run row18909Orientation.signs 16 0x6052905150212130321021532130321021532130321063954395659321535391)) = box18909_11_gram232_run0 := by decide +kernel

private theorem box18909_11_gram232_run : box18909_11_gram228_right.bind (run row18909Orientation.signs 16 0x6052905150212130321021532130321021532130321063954395659321535391) = box18909_11_gram232_run0 :=
  box18909_11_gram232_run0_eq

private def box18909_11_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram232_run0 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram232_left : Option (Grid 12) := box18909_11_gram232_leftRows.map Grid.ofRows
private theorem box18909_11_gram232_left_eq : splitChild? row18909Orientation.signs box18909_11_gram232_run0 0 0 1 9 (69772240522209) false = box18909_11_gram232_left := by decide +kernel

private def box18909_11_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram232_run0 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram232_right : Option (Grid 12) := box18909_11_gram232_rightRows.map Grid.ofRows
private theorem box18909_11_gram232_right_eq : splitChild? row18909Orientation.signs box18909_11_gram232_run0 0 0 1 9 (69772240522209) true = box18909_11_gram232_right := by decide +kernel

private def box18909_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram232_left.bind (run row18909Orientation.signs 26 0x96426432639193419241324192314231432121303210429621966194649363926152653253914391329192519231639021303210))).map Grid.toRows)
private def box18909_11_gram233_run0 : Option (Grid 12) := box18909_11_gram233_run0Rows.map Grid.ofRows
private theorem box18909_11_gram233_run0_eq : (box18909_11_gram232_left.bind (run row18909Orientation.signs 26 0x96426432639193419241324192314231432121303210429621966194649363926152653253914391329192519231639021303210)) = box18909_11_gram233_run0 := by decide +kernel

private theorem box18909_11_gram233_run : box18909_11_gram232_left.bind (run row18909Orientation.signs 26 0x96426432639193419241324192314231432121303210429621966194649363926152653253914391329192519231639021303210) = box18909_11_gram233_run0 :=
  box18909_11_gram233_run0_eq

def box18909_11_gram233 : Tree 12 := .close 26 0x96426432639193419241324192314231432121303210429621966194649363926152653253914391329192519231639021303210
private theorem box18909_11_gram233_checked : box18909_11_gram233.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram232_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram233_run (by decide +kernel)

private def box18909_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram232_right.bind (run row18909Orientation.signs 32 0x43212130321042962196619561946453925363926152653263913210619464539253215365326391639021303210619464932153549153914391905190316390))).map Grid.toRows)
private def box18909_11_gram234_run0 : Option (Grid 12) := box18909_11_gram234_run0Rows.map Grid.ofRows
private theorem box18909_11_gram234_run0_eq : (box18909_11_gram232_right.bind (run row18909Orientation.signs 32 0x43212130321042962196619561946453925363926152653263913210619464539253215365326391639021303210619464932153549153914391905190316390)) = box18909_11_gram234_run0 := by decide +kernel

private theorem box18909_11_gram234_run : box18909_11_gram232_right.bind (run row18909Orientation.signs 32 0x43212130321042962196619561946453925363926152653263913210619464539253215365326391639021303210619464932153549153914391905190316390) = box18909_11_gram234_run0 :=
  box18909_11_gram234_run0_eq

def box18909_11_gram234 : Tree 12 := .close 32 0x43212130321042962196619561946453925363926152653263913210619464539253215365326391639021303210619464932153549153914391905190316390
private theorem box18909_11_gram234_checked : box18909_11_gram234.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram232_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram234_run (by decide +kernel)

def box18909_11_gram232 : Tree 12 := .split 16 0x6052905150212130321021532130321021532130321063954395659321535391 1 9 (69772240522209) box18909_11_gram233 box18909_11_gram234
private theorem box18909_11_gram232_checked : box18909_11_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram228_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram232_run box18909_11_gram232_left_eq box18909_11_gram232_right_eq box18909_11_gram233_checked box18909_11_gram234_checked

def box18909_11_gram228 : Tree 12 := .split 2 0x63909031 5 9 (83129491485115) box18909_11_gram229 box18909_11_gram232
private theorem box18909_11_gram228_checked : box18909_11_gram228.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram227_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram228_run box18909_11_gram228_left_eq box18909_11_gram228_right_eq box18909_11_gram229_checked box18909_11_gram232_checked

private def box18909_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram227_right.bind (run row18909Orientation.signs 21 0x423143212130321042962196619464936193925363924391923163902130321043952193925353919031))).map Grid.toRows)
private def box18909_11_gram235_run0 : Option (Grid 12) := box18909_11_gram235_run0Rows.map Grid.ofRows
private theorem box18909_11_gram235_run0_eq : (box18909_11_gram227_right.bind (run row18909Orientation.signs 21 0x423143212130321042962196619464936193925363924391923163902130321043952193925353919031)) = box18909_11_gram235_run0 := by decide +kernel

private theorem box18909_11_gram235_run : box18909_11_gram227_right.bind (run row18909Orientation.signs 21 0x423143212130321042962196619464936193925363924391923163902130321043952193925353919031) = box18909_11_gram235_run0 :=
  box18909_11_gram235_run0_eq

def box18909_11_gram235 : Tree 12 := .close 21 0x423143212130321042962196619464936193925363924391923163902130321043952193925353919031
private theorem box18909_11_gram235_checked : box18909_11_gram235.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram227_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram235_run (by decide +kernel)

def box18909_11_gram227 : Tree 12 := .split 1 0x5491 3 9 (-48336613357175) box18909_11_gram228 box18909_11_gram235
private theorem box18909_11_gram227_checked : box18909_11_gram227.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram225_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram227_run box18909_11_gram227_left_eq box18909_11_gram227_right_eq box18909_11_gram228_checked box18909_11_gram235_checked

def box18909_11_gram225 : Tree 12 := .split 1 0x9051 1 9 (55013483816505) box18909_11_gram226 box18909_11_gram227
private theorem box18909_11_gram225_checked : box18909_11_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram224_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram225_run box18909_11_gram225_left_eq box18909_11_gram225_right_eq box18909_11_gram226_checked box18909_11_gram227_checked

private def box18909_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram224_right.bind (run row18909Orientation.signs 22 0x2193913292512130321021939132925190519231213032102193925192312130321021932130321021939251))).map Grid.toRows)
private def box18909_11_gram236_run0 : Option (Grid 12) := box18909_11_gram236_run0Rows.map Grid.ofRows
private theorem box18909_11_gram236_run0_eq : (box18909_11_gram224_right.bind (run row18909Orientation.signs 22 0x2193913292512130321021939132925190519231213032102193925192312130321021932130321021939251)) = box18909_11_gram236_run0 := by decide +kernel

private theorem box18909_11_gram236_run : box18909_11_gram224_right.bind (run row18909Orientation.signs 22 0x2193913292512130321021939132925190519231213032102193925192312130321021932130321021939251) = box18909_11_gram236_run0 :=
  box18909_11_gram236_run0_eq

private def box18909_11_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram236_run0 0 0 1 9 (59572212694475) false).map Grid.toRows)
private def box18909_11_gram236_left : Option (Grid 12) := box18909_11_gram236_leftRows.map Grid.ofRows
private theorem box18909_11_gram236_left_eq : splitChild? row18909Orientation.signs box18909_11_gram236_run0 0 0 1 9 (59572212694475) false = box18909_11_gram236_left := by decide +kernel

private def box18909_11_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram236_run0 0 0 1 9 (59572212694475) true).map Grid.toRows)
private def box18909_11_gram236_right : Option (Grid 12) := box18909_11_gram236_rightRows.map Grid.ofRows
private theorem box18909_11_gram236_right_eq : splitChild? row18909Orientation.signs box18909_11_gram236_run0 0 0 1 9 (59572212694475) true = box18909_11_gram236_right := by decide +kernel

private def box18909_11_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram236_left.bind (run row18909Orientation.signs 7 0x9532329192519231932121303210))).map Grid.toRows)
private def box18909_11_gram237_run0 : Option (Grid 12) := box18909_11_gram237_run0Rows.map Grid.ofRows
private theorem box18909_11_gram237_run0_eq : (box18909_11_gram236_left.bind (run row18909Orientation.signs 7 0x9532329192519231932121303210)) = box18909_11_gram237_run0 := by decide +kernel

private theorem box18909_11_gram237_run : box18909_11_gram236_left.bind (run row18909Orientation.signs 7 0x9532329192519231932121303210) = box18909_11_gram237_run0 :=
  box18909_11_gram237_run0_eq

def box18909_11_gram237 : Tree 12 := .close 7 0x9532329192519231932121303210
private theorem box18909_11_gram237_checked : box18909_11_gram237.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram236_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram237_run (by decide +kernel)

private def box18909_11_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram236_right.bind (run row18909Orientation.signs 28 0x2193925121303210219392516390213032102193925190519231502121303210219360529251213032104395659321935491925190315021))).map Grid.toRows)
private def box18909_11_gram238_run0 : Option (Grid 12) := box18909_11_gram238_run0Rows.map Grid.ofRows
private theorem box18909_11_gram238_run0_eq : (box18909_11_gram236_right.bind (run row18909Orientation.signs 28 0x2193925121303210219392516390213032102193925190519231502121303210219360529251213032104395659321935491925190315021)) = box18909_11_gram238_run0 := by decide +kernel

private theorem box18909_11_gram238_run : box18909_11_gram236_right.bind (run row18909Orientation.signs 28 0x2193925121303210219392516390213032102193925190519231502121303210219360529251213032104395659321935491925190315021) = box18909_11_gram238_run0 :=
  box18909_11_gram238_run0_eq

private def box18909_11_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram238_run0 0 0 3 9 (-48636748629948) false).map Grid.toRows)
private def box18909_11_gram238_left : Option (Grid 12) := box18909_11_gram238_leftRows.map Grid.ofRows
private theorem box18909_11_gram238_left_eq : splitChild? row18909Orientation.signs box18909_11_gram238_run0 0 0 3 9 (-48636748629948) false = box18909_11_gram238_left := by decide +kernel

private def box18909_11_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram238_run0 0 0 3 9 (-48636748629948) true).map Grid.toRows)
private def box18909_11_gram238_right : Option (Grid 12) := box18909_11_gram238_rightRows.map Grid.ofRows
private theorem box18909_11_gram238_right_eq : splitChild? row18909Orientation.signs box18909_11_gram238_run0 0 0 3 9 (-48636748629948) true = box18909_11_gram238_right := by decide +kernel

private def box18909_11_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram238_left.bind (run row18909Orientation.signs 32 0x42312130321042962196619461926432639143914291645192519231432121303210429661946493219363924392615265324291925142519231213032104296639564932193639243919251923121303210))).map Grid.toRows)
private def box18909_11_gram239_run0 : Option (Grid 12) := box18909_11_gram239_run0Rows.map Grid.ofRows
private theorem box18909_11_gram239_run0_eq : (box18909_11_gram238_left.bind (run row18909Orientation.signs 32 0x42312130321042962196619461926432639143914291645192519231432121303210429661946493219363924392615265324291925142519231213032104296639564932193639243919251923121303210)) = box18909_11_gram239_run0 := by decide +kernel

private def box18909_11_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram239_run0.bind (run row18909Orientation.signs 9 0x423121303210429621966194619264326391))).map Grid.toRows)
private def box18909_11_gram239_run32 : Option (Grid 12) := box18909_11_gram239_run32Rows.map Grid.ofRows
private theorem box18909_11_gram239_run32_eq : (box18909_11_gram239_run0.bind (run row18909Orientation.signs 9 0x423121303210429621966194619264326391)) = box18909_11_gram239_run32 := by decide +kernel

private theorem box18909_11_gram239_run : box18909_11_gram238_left.bind (run row18909Orientation.signs 41 0x42312130321042962196619461926432639143914291645192519231432121303210429661946493219363924392615265324291925142519231213032104296639564932193639243919251923121303210) = box18909_11_gram239_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x42312130321042962196619461926432639143914291645192519231432121303210429661946493219363924392615265324291925142519231213032104296639564932193639243919251923121303210 box18909_11_gram239_run0_eq (box18909_11_gram239_run32_eq)

def box18909_11_gram239 : Tree 12 := .close 41 0x42312130321042962196619461926432639143914291645192519231432121303210429661946493219363924392615265324291925142519231213032104296639564932193639243919251923121303210
private theorem box18909_11_gram239_checked : box18909_11_gram239.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram238_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram239_run (by decide +kernel)

private def box18909_11_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram238_right.bind (run row18909Orientation.signs 4 0x9152923121303210))).map Grid.toRows)
private def box18909_11_gram240_run0 : Option (Grid 12) := box18909_11_gram240_run0Rows.map Grid.ofRows
private theorem box18909_11_gram240_run0_eq : (box18909_11_gram238_right.bind (run row18909Orientation.signs 4 0x9152923121303210)) = box18909_11_gram240_run0 := by decide +kernel

private theorem box18909_11_gram240_run : box18909_11_gram238_right.bind (run row18909Orientation.signs 4 0x9152923121303210) = box18909_11_gram240_run0 :=
  box18909_11_gram240_run0_eq

def box18909_11_gram240 : Tree 12 := .close 4 0x9152923121303210
private theorem box18909_11_gram240_checked : box18909_11_gram240.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram238_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram240_run (by decide +kernel)

def box18909_11_gram238 : Tree 12 := .split 28 0x2193925121303210219392516390213032102193925190519231502121303210219360529251213032104395659321935491925190315021 3 9 (-48636748629948) box18909_11_gram239 box18909_11_gram240
private theorem box18909_11_gram238_checked : box18909_11_gram238.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram236_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram238_run box18909_11_gram238_left_eq box18909_11_gram238_right_eq box18909_11_gram239_checked box18909_11_gram240_checked

def box18909_11_gram236 : Tree 12 := .split 22 0x2193913292512130321021939132925190519231213032102193925192312130321021932130321021939251 1 9 (59572212694475) box18909_11_gram237 box18909_11_gram238
private theorem box18909_11_gram236_checked : box18909_11_gram236.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram224_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram236_run box18909_11_gram236_left_eq box18909_11_gram236_right_eq box18909_11_gram237_checked box18909_11_gram238_checked

def box18909_11_gram224 : Tree 12 := .split 0 0x0 5 9 (99410840429724) box18909_11_gram225 box18909_11_gram236
theorem box18909_11_gram224_checked : box18909_11_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram178_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram224_run box18909_11_gram224_left_eq box18909_11_gram224_right_eq box18909_11_gram225_checked box18909_11_gram236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
