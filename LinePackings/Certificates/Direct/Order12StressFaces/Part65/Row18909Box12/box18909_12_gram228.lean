module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_12_gram228_run : box18909_12_gram182_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram182_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram182_right

private def box18909_12_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram182_right 0 0 5 9 (100258742898591) false).map Grid.toRows)
private def box18909_12_gram228_left : Option (Grid 12) := box18909_12_gram228_leftRows.map Grid.ofRows
private theorem box18909_12_gram228_left_eq : splitChild? row18909Orientation.signs box18909_12_gram182_right 0 0 5 9 (100258742898591) false = box18909_12_gram228_left := by decide +kernel

private def box18909_12_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram182_right 0 0 5 9 (100258742898591) true).map Grid.toRows)
private def box18909_12_gram228_right : Option (Grid 12) := box18909_12_gram228_rightRows.map Grid.ofRows
private theorem box18909_12_gram228_right_eq : splitChild? row18909Orientation.signs box18909_12_gram182_right 0 0 5 9 (100258742898591) true = box18909_12_gram228_right := by decide +kernel

private def box18909_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram228_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_12_gram229_run0 : Option (Grid 12) := box18909_12_gram229_run0Rows.map Grid.ofRows
private theorem box18909_12_gram229_run0_eq : (box18909_12_gram228_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_12_gram229_run0 := by decide +kernel

private theorem box18909_12_gram229_run : box18909_12_gram228_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_12_gram229_run0 :=
  box18909_12_gram229_run0_eq

private def box18909_12_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram229_run0 0 0 1 9 (55829898340168) false).map Grid.toRows)
private def box18909_12_gram229_left : Option (Grid 12) := box18909_12_gram229_leftRows.map Grid.ofRows
private theorem box18909_12_gram229_left_eq : splitChild? row18909Orientation.signs box18909_12_gram229_run0 0 0 1 9 (55829898340168) false = box18909_12_gram229_left := by decide +kernel

private def box18909_12_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram229_run0 0 0 1 9 (55829898340168) true).map Grid.toRows)
private def box18909_12_gram229_right : Option (Grid 12) := box18909_12_gram229_rightRows.map Grid.ofRows
private theorem box18909_12_gram229_right_eq : splitChild? row18909Orientation.signs box18909_12_gram229_run0 0 0 1 9 (55829898340168) true = box18909_12_gram229_right := by decide +kernel

private def box18909_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram229_left.bind (run row18909Orientation.signs 20 0x21966194649363926192615291323291925192319321639021303210219365923291925192319031))).map Grid.toRows)
private def box18909_12_gram230_run0 : Option (Grid 12) := box18909_12_gram230_run0Rows.map Grid.ofRows
private theorem box18909_12_gram230_run0_eq : (box18909_12_gram229_left.bind (run row18909Orientation.signs 20 0x21966194649363926192615291323291925192319321639021303210219365923291925192319031)) = box18909_12_gram230_run0 := by decide +kernel

private theorem box18909_12_gram230_run : box18909_12_gram229_left.bind (run row18909Orientation.signs 20 0x21966194649363926192615291323291925192319321639021303210219365923291925192319031) = box18909_12_gram230_run0 :=
  box18909_12_gram230_run0_eq

def box18909_12_gram230 : Tree 12 := .close 20 0x21966194649363926192615291323291925192319321639021303210219365923291925192319031
private theorem box18909_12_gram230_checked : box18909_12_gram230.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram229_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram230_run (by decide +kernel)

private def box18909_12_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram229_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_12_gram231_run0 : Option (Grid 12) := box18909_12_gram231_run0Rows.map Grid.ofRows
private theorem box18909_12_gram231_run0_eq : (box18909_12_gram229_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_12_gram231_run0 := by decide +kernel

private theorem box18909_12_gram231_run : box18909_12_gram229_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_12_gram231_run0 :=
  box18909_12_gram231_run0_eq

private def box18909_12_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram231_run0 0 0 3 9 (-49338460039981) false).map Grid.toRows)
private def box18909_12_gram231_left : Option (Grid 12) := box18909_12_gram231_leftRows.map Grid.ofRows
private theorem box18909_12_gram231_left_eq : splitChild? row18909Orientation.signs box18909_12_gram231_run0 0 0 3 9 (-49338460039981) false = box18909_12_gram231_left := by decide +kernel

private def box18909_12_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram231_run0 0 0 3 9 (-49338460039981) true).map Grid.toRows)
private def box18909_12_gram231_right : Option (Grid 12) := box18909_12_gram231_rightRows.map Grid.ofRows
private theorem box18909_12_gram231_right_eq : splitChild? row18909Orientation.signs box18909_12_gram231_run0 0 0 3 9 (-49338460039981) true = box18909_12_gram231_right := by decide +kernel

private theorem box18909_12_gram232_run : box18909_12_gram231_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram231_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram231_left

private def box18909_12_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram231_left 0 0 5 9 (84256902250227) false).map Grid.toRows)
private def box18909_12_gram232_left : Option (Grid 12) := box18909_12_gram232_leftRows.map Grid.ofRows
private theorem box18909_12_gram232_left_eq : splitChild? row18909Orientation.signs box18909_12_gram231_left 0 0 5 9 (84256902250227) false = box18909_12_gram232_left := by decide +kernel

private def box18909_12_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram231_left 0 0 5 9 (84256902250227) true).map Grid.toRows)
private def box18909_12_gram232_right : Option (Grid 12) := box18909_12_gram232_rightRows.map Grid.ofRows
private theorem box18909_12_gram232_right_eq : splitChild? row18909Orientation.signs box18909_12_gram231_left 0 0 5 9 (84256902250227) true = box18909_12_gram232_right := by decide +kernel

private def box18909_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram232_left.bind (run row18909Orientation.signs 3 0x639063954395))).map Grid.toRows)
private def box18909_12_gram233_run0 : Option (Grid 12) := box18909_12_gram233_run0Rows.map Grid.ofRows
private theorem box18909_12_gram233_run0_eq : (box18909_12_gram232_left.bind (run row18909Orientation.signs 3 0x639063954395)) = box18909_12_gram233_run0 := by decide +kernel

private theorem box18909_12_gram233_run : box18909_12_gram232_left.bind (run row18909Orientation.signs 3 0x639063954395) = box18909_12_gram233_run0 :=
  box18909_12_gram233_run0_eq

private def box18909_12_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram233_run0 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram233_left : Option (Grid 12) := box18909_12_gram233_leftRows.map Grid.ofRows
private theorem box18909_12_gram233_left_eq : splitChild? row18909Orientation.signs box18909_12_gram233_run0 0 0 1 9 (70450766768023) false = box18909_12_gram233_left := by decide +kernel

private def box18909_12_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram233_run0 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram233_right : Option (Grid 12) := box18909_12_gram233_rightRows.map Grid.ofRows
private theorem box18909_12_gram233_right_eq : splitChild? row18909Orientation.signs box18909_12_gram233_run0 0 0 1 9 (70450766768023) true = box18909_12_gram233_right := by decide +kernel

private def box18909_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram233_left.bind (run row18909Orientation.signs 21 0x432121303210429621966194649392536392615265329251923163902130321065932153539143919031))).map Grid.toRows)
private def box18909_12_gram234_run0 : Option (Grid 12) := box18909_12_gram234_run0Rows.map Grid.ofRows
private theorem box18909_12_gram234_run0_eq : (box18909_12_gram233_left.bind (run row18909Orientation.signs 21 0x432121303210429621966194649392536392615265329251923163902130321065932153539143919031)) = box18909_12_gram234_run0 := by decide +kernel

private theorem box18909_12_gram234_run : box18909_12_gram233_left.bind (run row18909Orientation.signs 21 0x432121303210429621966194649392536392615265329251923163902130321065932153539143919031) = box18909_12_gram234_run0 :=
  box18909_12_gram234_run0_eq

def box18909_12_gram234 : Tree 12 := .close 21 0x432121303210429621966194649392536392615265329251923163902130321065932153539143919031
private theorem box18909_12_gram234_checked : box18909_12_gram234.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram233_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram234_run (by decide +kernel)

private def box18909_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram233_right.bind (run row18909Orientation.signs 32 0x9165619464536532639132102196639561946453615265326391213032106194645392532153653263916390321061946593649360525021639021303210215354915391439190519031))).map Grid.toRows)
private def box18909_12_gram235_run0 : Option (Grid 12) := box18909_12_gram235_run0Rows.map Grid.ofRows
private theorem box18909_12_gram235_run0_eq : (box18909_12_gram233_right.bind (run row18909Orientation.signs 32 0x9165619464536532639132102196639561946453615265326391213032106194645392532153653263916390321061946593649360525021639021303210215354915391439190519031)) = box18909_12_gram235_run0 := by decide +kernel

private def box18909_12_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram235_run0.bind (run row18909Orientation.signs 5 0x91656194645365326391))).map Grid.toRows)
private def box18909_12_gram235_run32 : Option (Grid 12) := box18909_12_gram235_run32Rows.map Grid.ofRows
private theorem box18909_12_gram235_run32_eq : (box18909_12_gram235_run0.bind (run row18909Orientation.signs 5 0x91656194645365326391)) = box18909_12_gram235_run32 := by decide +kernel

private theorem box18909_12_gram235_run : box18909_12_gram233_right.bind (run row18909Orientation.signs 37 0x9165619464536532639132102196639561946453615265326391213032106194645392532153653263916390321061946593649360525021639021303210215354915391439190519031) = box18909_12_gram235_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x9165619464536532639132102196639561946453615265326391213032106194645392532153653263916390321061946593649360525021639021303210215354915391439190519031 box18909_12_gram235_run0_eq (box18909_12_gram235_run32_eq)

def box18909_12_gram235 : Tree 12 := .close 37 0x9165619464536532639132102196639561946453615265326391213032106194645392532153653263916390321061946593649360525021639021303210215354915391439190519031
private theorem box18909_12_gram235_checked : box18909_12_gram235.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram233_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram235_run (by decide +kernel)

def box18909_12_gram233 : Tree 12 := .split 3 0x639063954395 1 9 (70450766768023) box18909_12_gram234 box18909_12_gram235
private theorem box18909_12_gram233_checked : box18909_12_gram233.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram232_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram233_run box18909_12_gram233_left_eq box18909_12_gram233_right_eq box18909_12_gram234_checked box18909_12_gram235_checked

private def box18909_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram232_right.bind (run row18909Orientation.signs 12 0x213032102153213032102130321063954395659321535391))).map Grid.toRows)
private def box18909_12_gram236_run0 : Option (Grid 12) := box18909_12_gram236_run0Rows.map Grid.ofRows
private theorem box18909_12_gram236_run0_eq : (box18909_12_gram232_right.bind (run row18909Orientation.signs 12 0x213032102153213032102130321063954395659321535391)) = box18909_12_gram236_run0 := by decide +kernel

private theorem box18909_12_gram236_run : box18909_12_gram232_right.bind (run row18909Orientation.signs 12 0x213032102153213032102130321063954395659321535391) = box18909_12_gram236_run0 :=
  box18909_12_gram236_run0_eq

private def box18909_12_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram236_run0 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram236_left : Option (Grid 12) := box18909_12_gram236_leftRows.map Grid.ofRows
private theorem box18909_12_gram236_left_eq : splitChild? row18909Orientation.signs box18909_12_gram236_run0 0 0 1 9 (70450766768023) false = box18909_12_gram236_left := by decide +kernel

private def box18909_12_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram236_run0 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram236_right : Option (Grid 12) := box18909_12_gram236_rightRows.map Grid.ofRows
private theorem box18909_12_gram236_right_eq : splitChild? row18909Orientation.signs box18909_12_gram236_run0 0 0 1 9 (70450766768023) true = box18909_12_gram236_right := by decide +kernel

private def box18909_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram236_left.bind (run row18909Orientation.signs 14 0x21966194649363926192615265329251923163902130321021535391))).map Grid.toRows)
private def box18909_12_gram237_run0 : Option (Grid 12) := box18909_12_gram237_run0Rows.map Grid.ofRows
private theorem box18909_12_gram237_run0_eq : (box18909_12_gram236_left.bind (run row18909Orientation.signs 14 0x21966194649363926192615265329251923163902130321021535391)) = box18909_12_gram237_run0 := by decide +kernel

private theorem box18909_12_gram237_run : box18909_12_gram236_left.bind (run row18909Orientation.signs 14 0x21966194649363926192615265329251923163902130321021535391) = box18909_12_gram237_run0 :=
  box18909_12_gram237_run0_eq

def box18909_12_gram237 : Tree 12 := .close 14 0x21966194649363926192615265329251923163902130321021535391
private theorem box18909_12_gram237_checked : box18909_12_gram237.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram236_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram237_run (by decide +kernel)

private def box18909_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram236_right.bind (run row18909Orientation.signs 32 0x2196619461926152643292614231213032104296219661946453925363926152653263916390321061946493925321536052905150216390213032102153605254915391439190519031502121303210))).map Grid.toRows)
private def box18909_12_gram238_run0 : Option (Grid 12) := box18909_12_gram238_run0Rows.map Grid.ofRows
private theorem box18909_12_gram238_run0_eq : (box18909_12_gram236_right.bind (run row18909Orientation.signs 32 0x2196619461926152643292614231213032104296219661946453925363926152653263916390321061946493925321536052905150216390213032102153605254915391439190519031502121303210)) = box18909_12_gram238_run0 := by decide +kernel

private def box18909_12_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram238_run0.bind (run row18909Orientation.signs 8 0x21966194619261526432926142312130))).map Grid.toRows)
private def box18909_12_gram238_run32 : Option (Grid 12) := box18909_12_gram238_run32Rows.map Grid.ofRows
private theorem box18909_12_gram238_run32_eq : (box18909_12_gram238_run0.bind (run row18909Orientation.signs 8 0x21966194619261526432926142312130)) = box18909_12_gram238_run32 := by decide +kernel

private theorem box18909_12_gram238_run : box18909_12_gram236_right.bind (run row18909Orientation.signs 40 0x2196619461926152643292614231213032104296219661946453925363926152653263916390321061946493925321536052905150216390213032102153605254915391439190519031502121303210) = box18909_12_gram238_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x2196619461926152643292614231213032104296219661946453925363926152653263916390321061946493925321536052905150216390213032102153605254915391439190519031502121303210 box18909_12_gram238_run0_eq (box18909_12_gram238_run32_eq)

def box18909_12_gram238 : Tree 12 := .close 40 0x2196619461926152643292614231213032104296219661946453925363926152653263916390321061946493925321536052905150216390213032102153605254915391439190519031502121303210
private theorem box18909_12_gram238_checked : box18909_12_gram238.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram236_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram238_run (by decide +kernel)

def box18909_12_gram236 : Tree 12 := .split 12 0x213032102153213032102130321063954395659321535391 1 9 (70450766768023) box18909_12_gram237 box18909_12_gram238
private theorem box18909_12_gram236_checked : box18909_12_gram236.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram232_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram236_run box18909_12_gram236_left_eq box18909_12_gram236_right_eq box18909_12_gram237_checked box18909_12_gram238_checked

def box18909_12_gram232 : Tree 12 := .split 0 0x0 5 9 (84256902250227) box18909_12_gram233 box18909_12_gram236
private theorem box18909_12_gram232_checked : box18909_12_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram231_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram232_run box18909_12_gram232_left_eq box18909_12_gram232_right_eq box18909_12_gram233_checked box18909_12_gram236_checked

private def box18909_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram231_right.bind (run row18909Orientation.signs 27 0x914391626152653263919341324192314321213032104296619464932193925363924391923163902130321043952193925353919031))).map Grid.toRows)
private def box18909_12_gram239_run0 : Option (Grid 12) := box18909_12_gram239_run0Rows.map Grid.ofRows
private theorem box18909_12_gram239_run0_eq : (box18909_12_gram231_right.bind (run row18909Orientation.signs 27 0x914391626152653263919341324192314321213032104296619464932193925363924391923163902130321043952193925353919031)) = box18909_12_gram239_run0 := by decide +kernel

private theorem box18909_12_gram239_run : box18909_12_gram231_right.bind (run row18909Orientation.signs 27 0x914391626152653263919341324192314321213032104296619464932193925363924391923163902130321043952193925353919031) = box18909_12_gram239_run0 :=
  box18909_12_gram239_run0_eq

def box18909_12_gram239 : Tree 12 := .close 27 0x914391626152653263919341324192314321213032104296619464932193925363924391923163902130321043952193925353919031
private theorem box18909_12_gram239_checked : box18909_12_gram239.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram231_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram239_run (by decide +kernel)

def box18909_12_gram231 : Tree 12 := .split 2 0x54919051 3 9 (-49338460039981) box18909_12_gram232 box18909_12_gram239
private theorem box18909_12_gram231_checked : box18909_12_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram229_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram231_run box18909_12_gram231_left_eq box18909_12_gram231_right_eq box18909_12_gram232_checked box18909_12_gram239_checked

def box18909_12_gram229 : Tree 12 := .split 1 0x9051 1 9 (55829898340168) box18909_12_gram230 box18909_12_gram231
private theorem box18909_12_gram229_checked : box18909_12_gram229.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram228_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram229_run box18909_12_gram229_left_eq box18909_12_gram229_right_eq box18909_12_gram230_checked box18909_12_gram231_checked

private def box18909_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram228_right.bind (run row18909Orientation.signs 6 0x219392533210639521939253))).map Grid.toRows)
private def box18909_12_gram240_run0 : Option (Grid 12) := box18909_12_gram240_run0Rows.map Grid.ofRows
private theorem box18909_12_gram240_run0_eq : (box18909_12_gram228_right.bind (run row18909Orientation.signs 6 0x219392533210639521939253)) = box18909_12_gram240_run0 := by decide +kernel

private theorem box18909_12_gram240_run : box18909_12_gram228_right.bind (run row18909Orientation.signs 6 0x219392533210639521939253) = box18909_12_gram240_run0 :=
  box18909_12_gram240_run0_eq

private def box18909_12_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram240_run0 0 0 1 9 (56147782199701) false).map Grid.toRows)
private def box18909_12_gram240_left : Option (Grid 12) := box18909_12_gram240_leftRows.map Grid.ofRows
private theorem box18909_12_gram240_left_eq : splitChild? row18909Orientation.signs box18909_12_gram240_run0 0 0 1 9 (56147782199701) false = box18909_12_gram240_left := by decide +kernel

private def box18909_12_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram240_run0 0 0 1 9 (56147782199701) true).map Grid.toRows)
private def box18909_12_gram240_right : Option (Grid 12) := box18909_12_gram240_rightRows.map Grid.ofRows
private theorem box18909_12_gram240_right_eq : splitChild? row18909Orientation.signs box18909_12_gram240_run0 0 0 1 9 (56147782199701) true = box18909_12_gram240_right := by decide +kernel

private def box18909_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram240_left.bind (run row18909Orientation.signs 7 0x9532329192519231932121303210))).map Grid.toRows)
private def box18909_12_gram241_run0 : Option (Grid 12) := box18909_12_gram241_run0Rows.map Grid.ofRows
private theorem box18909_12_gram241_run0_eq : (box18909_12_gram240_left.bind (run row18909Orientation.signs 7 0x9532329192519231932121303210)) = box18909_12_gram241_run0 := by decide +kernel

private theorem box18909_12_gram241_run : box18909_12_gram240_left.bind (run row18909Orientation.signs 7 0x9532329192519231932121303210) = box18909_12_gram241_run0 :=
  box18909_12_gram241_run0_eq

def box18909_12_gram241 : Tree 12 := .close 7 0x9532329192519231932121303210
private theorem box18909_12_gram241_checked : box18909_12_gram241.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram240_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram241_run (by decide +kernel)

private def box18909_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram240_right.bind (run row18909Orientation.signs 32 0x2193605292512130321042962193925190519231502121303210219392512130321021939251923121303210219392512130321021939251213032106593219392516390213032102193549192519051923121303210))).map Grid.toRows)
private def box18909_12_gram242_run0 : Option (Grid 12) := box18909_12_gram242_run0Rows.map Grid.ofRows
private theorem box18909_12_gram242_run0_eq : (box18909_12_gram240_right.bind (run row18909Orientation.signs 32 0x2193605292512130321042962193925190519231502121303210219392512130321021939251923121303210219392512130321021939251213032106593219392516390213032102193549192519051923121303210)) = box18909_12_gram242_run0 := by decide +kernel

private def box18909_12_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram242_run0.bind (run row18909Orientation.signs 11 0x21936052925121303210429621939251905192315021))).map Grid.toRows)
private def box18909_12_gram242_run32 : Option (Grid 12) := box18909_12_gram242_run32Rows.map Grid.ofRows
private theorem box18909_12_gram242_run32_eq : (box18909_12_gram242_run0.bind (run row18909Orientation.signs 11 0x21936052925121303210429621939251905192315021)) = box18909_12_gram242_run32 := by decide +kernel

private theorem box18909_12_gram242_run : box18909_12_gram240_right.bind (run row18909Orientation.signs 43 0x2193605292512130321042962193925190519231502121303210219392512130321021939251923121303210219392512130321021939251213032106593219392516390213032102193549192519051923121303210) = box18909_12_gram242_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x2193605292512130321042962193925190519231502121303210219392512130321021939251923121303210219392512130321021939251213032106593219392516390213032102193549192519051923121303210 box18909_12_gram242_run0_eq (box18909_12_gram242_run32_eq)

private def box18909_12_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram242_run32 0 0 3 9 (-49338460039981) false).map Grid.toRows)
private def box18909_12_gram242_left : Option (Grid 12) := box18909_12_gram242_leftRows.map Grid.ofRows
private theorem box18909_12_gram242_left_eq : splitChild? row18909Orientation.signs box18909_12_gram242_run32 0 0 3 9 (-49338460039981) false = box18909_12_gram242_left := by decide +kernel

private def box18909_12_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram242_run32 0 0 3 9 (-49338460039981) true).map Grid.toRows)
private def box18909_12_gram242_right : Option (Grid 12) := box18909_12_gram242_rightRows.map Grid.ofRows
private theorem box18909_12_gram242_right_eq : splitChild? row18909Orientation.signs box18909_12_gram242_run32 0 0 3 9 (-49338460039981) true = box18909_12_gram242_right := by decide +kernel

private def box18909_12_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram242_left.bind (run row18909Orientation.signs 32 0x219392519231213032102193a9719251923121303210a1952193a971925121303210a1952193a9719251923121303210a1952193a9719251639021303210a19521934391a9719031))).map Grid.toRows)
private def box18909_12_gram243_run0 : Option (Grid 12) := box18909_12_gram243_run0Rows.map Grid.ofRows
private theorem box18909_12_gram243_run0_eq : (box18909_12_gram242_left.bind (run row18909Orientation.signs 32 0x219392519231213032102193a9719251923121303210a1952193a971925121303210a1952193a9719251923121303210a1952193a9719251639021303210a19521934391a9719031)) = box18909_12_gram243_run0 := by decide +kernel

private def box18909_12_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram243_run0.bind (run row18909Orientation.signs 4 0x2193925192312130))).map Grid.toRows)
private def box18909_12_gram243_run32 : Option (Grid 12) := box18909_12_gram243_run32Rows.map Grid.ofRows
private theorem box18909_12_gram243_run32_eq : (box18909_12_gram243_run0.bind (run row18909Orientation.signs 4 0x2193925192312130)) = box18909_12_gram243_run32 := by decide +kernel

private theorem box18909_12_gram243_run : box18909_12_gram242_left.bind (run row18909Orientation.signs 36 0x219392519231213032102193a9719251923121303210a1952193a971925121303210a1952193a9719251923121303210a1952193a9719251639021303210a19521934391a9719031) = box18909_12_gram243_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x219392519231213032102193a9719251923121303210a1952193a971925121303210a1952193a9719251923121303210a1952193a9719251639021303210a19521934391a9719031 box18909_12_gram243_run0_eq (box18909_12_gram243_run32_eq)

private def box18909_12_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram243_run32 0 0 5 9 (116260583546955) false).map Grid.toRows)
private def box18909_12_gram243_left : Option (Grid 12) := box18909_12_gram243_leftRows.map Grid.ofRows
private theorem box18909_12_gram243_left_eq : splitChild? row18909Orientation.signs box18909_12_gram243_run32 0 0 5 9 (116260583546955) false = box18909_12_gram243_left := by decide +kernel

private def box18909_12_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram243_run32 0 0 5 9 (116260583546955) true).map Grid.toRows)
private def box18909_12_gram243_right : Option (Grid 12) := box18909_12_gram243_rightRows.map Grid.ofRows
private theorem box18909_12_gram243_right_eq : splitChild? row18909Orientation.signs box18909_12_gram243_run32 0 0 5 9 (116260583546955) true = box18909_12_gram243_right := by decide +kernel

private def box18909_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram243_left.bind (run row18909Orientation.signs 32 0x4293924343929342926192314231432121303210429621966194439261526532643263919261923142314321213032104296619421936152653264519251923121303210619421936152653264a1a691a491a971a951925121303210a195619421936453639261526532a971a9519251923121303210a49563954395a19521936392549153919251923121303210))).map Grid.toRows)
private def box18909_12_gram244_run0 : Option (Grid 12) := box18909_12_gram244_run0Rows.map Grid.ofRows
private theorem box18909_12_gram244_run0_eq : (box18909_12_gram243_left.bind (run row18909Orientation.signs 32 0x4293924343929342926192314231432121303210429621966194439261526532643263919261923142314321213032104296619421936152653264519251923121303210619421936152653264a1a691a491a971a951925121303210a195619421936453639261526532a971a9519251923121303210a49563954395a19521936392549153919251923121303210)) = box18909_12_gram244_run0 := by decide +kernel

private def box18909_12_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram244_run0.bind (run row18909Orientation.signs 32 0x4293924343929342926192314231432121303210429621966194439261526532643263919261923142314321213032104296619421936152653264519251923121303210619421936152653264a1))).map Grid.toRows)
private def box18909_12_gram244_run32 : Option (Grid 12) := box18909_12_gram244_run32Rows.map Grid.ofRows
private theorem box18909_12_gram244_run32_eq : (box18909_12_gram244_run0.bind (run row18909Orientation.signs 32 0x4293924343929342926192314231432121303210429621966194439261526532643263919261923142314321213032104296619421936152653264519251923121303210619421936152653264a1)) = box18909_12_gram244_run32 := by decide +kernel

private def box18909_12_gram244_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram244_run32.bind (run row18909Orientation.signs 7 0x4293924343929342926192314231))).map Grid.toRows)
private def box18909_12_gram244_run64 : Option (Grid 12) := box18909_12_gram244_run64Rows.map Grid.ofRows
private theorem box18909_12_gram244_run64_eq : (box18909_12_gram244_run32.bind (run row18909Orientation.signs 7 0x4293924343929342926192314231)) = box18909_12_gram244_run64 := by decide +kernel

private theorem box18909_12_gram244_run : box18909_12_gram243_left.bind (run row18909Orientation.signs 71 0x4293924343929342926192314231432121303210429621966194439261526532643263919261923142314321213032104296619421936152653264519251923121303210619421936152653264a1a691a491a971a951925121303210a195619421936453639261526532a971a9519251923121303210a49563954395a19521936392549153919251923121303210) = box18909_12_gram244_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0x4293924343929342926192314231432121303210429621966194439261526532643263919261923142314321213032104296619421936152653264519251923121303210619421936152653264a1a691a491a971a951925121303210a195619421936453639261526532a971a9519251923121303210a49563954395a19521936392549153919251923121303210 box18909_12_gram244_run0_eq (run_from_eq row18909Orientation.signs 32 7 0x4293924343929342926192314231432121303210429621966194439261526532643263919261923142314321213032104296619421936152653264519251923121303210619421936152653264a1 box18909_12_gram244_run32_eq (box18909_12_gram244_run64_eq))

def box18909_12_gram244 : Tree 12 := .close 71 0x4293924343929342926192314231432121303210429621966194439261526532643263919261923142314321213032104296619421936152653264519251923121303210619421936152653264a1a691a491a971a951925121303210a195619421936453639261526532a971a9519251923121303210a49563954395a19521936392549153919251923121303210
private theorem box18909_12_gram244_checked : box18909_12_gram244.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram243_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram244_run (by decide +kernel)

private def box18909_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram243_right.bind (run row18909Orientation.signs 21 0x219661946192615265326432913292519231423143212130321042966395649321936392439292514251))).map Grid.toRows)
private def box18909_12_gram245_run0 : Option (Grid 12) := box18909_12_gram245_run0Rows.map Grid.ofRows
private theorem box18909_12_gram245_run0_eq : (box18909_12_gram243_right.bind (run row18909Orientation.signs 21 0x219661946192615265326432913292519231423143212130321042966395649321936392439292514251)) = box18909_12_gram245_run0 := by decide +kernel

private theorem box18909_12_gram245_run : box18909_12_gram243_right.bind (run row18909Orientation.signs 21 0x219661946192615265326432913292519231423143212130321042966395649321936392439292514251) = box18909_12_gram245_run0 :=
  box18909_12_gram245_run0_eq

def box18909_12_gram245 : Tree 12 := .close 21 0x219661946192615265326432913292519231423143212130321042966395649321936392439292514251
private theorem box18909_12_gram245_checked : box18909_12_gram245.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram243_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram245_run (by decide +kernel)

def box18909_12_gram243 : Tree 12 := .split 36 0x219392519231213032102193a9719251923121303210a1952193a971925121303210a1952193a9719251923121303210a1952193a9719251639021303210a19521934391a9719031 5 9 (116260583546955) box18909_12_gram244 box18909_12_gram245
private theorem box18909_12_gram243_checked : box18909_12_gram243.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram242_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram243_run box18909_12_gram243_left_eq box18909_12_gram243_right_eq box18909_12_gram244_checked box18909_12_gram245_checked

private def box18909_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram242_right.bind (run row18909Orientation.signs 18 0x219661946493925363924392619291526152653253913291925142519231639021303210))).map Grid.toRows)
private def box18909_12_gram246_run0 : Option (Grid 12) := box18909_12_gram246_run0Rows.map Grid.ofRows
private theorem box18909_12_gram246_run0_eq : (box18909_12_gram242_right.bind (run row18909Orientation.signs 18 0x219661946493925363924392619291526152653253913291925142519231639021303210)) = box18909_12_gram246_run0 := by decide +kernel

private theorem box18909_12_gram246_run : box18909_12_gram242_right.bind (run row18909Orientation.signs 18 0x219661946493925363924392619291526152653253913291925142519231639021303210) = box18909_12_gram246_run0 :=
  box18909_12_gram246_run0_eq

def box18909_12_gram246 : Tree 12 := .close 18 0x219661946493925363924392619291526152653253913291925142519231639021303210
private theorem box18909_12_gram246_checked : box18909_12_gram246.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram242_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram246_run (by decide +kernel)

def box18909_12_gram242 : Tree 12 := .split 43 0x2193605292512130321042962193925190519231502121303210219392512130321021939251923121303210219392512130321021939251213032106593219392516390213032102193549192519051923121303210 3 9 (-49338460039981) box18909_12_gram243 box18909_12_gram246
private theorem box18909_12_gram242_checked : box18909_12_gram242.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram240_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram242_run box18909_12_gram242_left_eq box18909_12_gram242_right_eq box18909_12_gram243_checked box18909_12_gram246_checked

def box18909_12_gram240 : Tree 12 := .split 6 0x219392533210639521939253 1 9 (56147782199701) box18909_12_gram241 box18909_12_gram242
private theorem box18909_12_gram240_checked : box18909_12_gram240.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram228_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram240_run box18909_12_gram240_left_eq box18909_12_gram240_right_eq box18909_12_gram241_checked box18909_12_gram242_checked

def box18909_12_gram228 : Tree 12 := .split 0 0x0 5 9 (100258742898591) box18909_12_gram229 box18909_12_gram240
theorem box18909_12_gram228_checked : box18909_12_gram228.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram182_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram228_run box18909_12_gram228_left_eq box18909_12_gram228_right_eq box18909_12_gram229_checked box18909_12_gram240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
