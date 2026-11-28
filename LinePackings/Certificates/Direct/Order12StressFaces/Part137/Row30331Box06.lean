module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30331 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30331_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30331Pattern row30331Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30331_6_start : Option (Grid 12) := box30331_6_startRows.map Grid.ofRows
private theorem box30331_6_start_eq : (some (angleStart row30331Pattern row30331Cuts (207851678114774, 208221114021707))) = box30331_6_start := by decide +kernel

private def box30331_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_6_start.bind (run row30331Orientation.signs 13 0x904164a8a894918492a6a9b481b481b9a9b8a1b4749387536372))).map Grid.toRows)
private def box30331_6_gram0_run0 : Option (Grid 12) := box30331_6_gram0_run0Rows.map Grid.ofRows
private theorem box30331_6_gram0_run0_eq : (box30331_6_start.bind (run row30331Orientation.signs 13 0x904164a8a894918492a6a9b481b481b9a9b8a1b4749387536372)) = box30331_6_gram0_run0 := by decide +kernel

private theorem box30331_6_gram0_run : box30331_6_start.bind (run row30331Orientation.signs 13 0x904164a8a894918492a6a9b481b481b9a9b8a1b4749387536372) = box30331_6_gram0_run0 :=
  box30331_6_gram0_run0_eq

private def box30331_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_6_gram0_run0 0 0 4 7 (-80868708554104) false).map Grid.toRows)
private def box30331_6_gram0_left : Option (Grid 12) := box30331_6_gram0_leftRows.map Grid.ofRows
private theorem box30331_6_gram0_left_eq : splitChild? row30331Orientation.signs box30331_6_gram0_run0 0 0 4 7 (-80868708554104) false = box30331_6_gram0_left := by decide +kernel

private def box30331_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_6_gram0_run0 0 0 4 7 (-80868708554104) true).map Grid.toRows)
private def box30331_6_gram0_right : Option (Grid 12) := box30331_6_gram0_rightRows.map Grid.ofRows
private theorem box30331_6_gram0_right_eq : splitChild? row30331Orientation.signs box30331_6_gram0_run0 0 0 4 7 (-80868708554104) true = box30331_6_gram0_right := by decide +kernel

private def box30331_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_6_gram0_left.bind (run row30331Orientation.signs 1 0x4397))).map Grid.toRows)
private def box30331_6_gram1_run0 : Option (Grid 12) := box30331_6_gram1_run0Rows.map Grid.ofRows
private theorem box30331_6_gram1_run0_eq : (box30331_6_gram0_left.bind (run row30331Orientation.signs 1 0x4397)) = box30331_6_gram1_run0 := by decide +kernel

private theorem box30331_6_gram1_run : box30331_6_gram0_left.bind (run row30331Orientation.signs 1 0x4397) = box30331_6_gram1_run0 :=
  box30331_6_gram1_run0_eq

private def box30331_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_6_gram1_run0 0 0 4 7 (-108555077628607) false).map Grid.toRows)
private def box30331_6_gram1_left : Option (Grid 12) := box30331_6_gram1_leftRows.map Grid.ofRows
private theorem box30331_6_gram1_left_eq : splitChild? row30331Orientation.signs box30331_6_gram1_run0 0 0 4 7 (-108555077628607) false = box30331_6_gram1_left := by decide +kernel

private def box30331_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_6_gram1_run0 0 0 4 7 (-108555077628607) true).map Grid.toRows)
private def box30331_6_gram1_right : Option (Grid 12) := box30331_6_gram1_rightRows.map Grid.ofRows
private theorem box30331_6_gram1_right_eq : splitChild? row30331Orientation.signs box30331_6_gram1_run0 0 0 4 7 (-108555077628607) true = box30331_6_gram1_right := by decide +kernel

private def box30331_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_6_gram1_left.bind (run row30331Orientation.signs 32 0xa9606097a08790877086907680767093a06390626052a05176a865a885b76397a5876087927687b4a39463947493709370835083875397439043804393b843b876a853b787b476a4b374))).map Grid.toRows)
private def box30331_6_gram2_run0 : Option (Grid 12) := box30331_6_gram2_run0Rows.map Grid.ofRows
private theorem box30331_6_gram2_run0_eq : (box30331_6_gram1_left.bind (run row30331Orientation.signs 32 0xa9606097a08790877086907680767093a06390626052a05176a865a885b76397a5876087927687b4a39463947493709370835083875397439043804393b843b876a853b787b476a4b374)) = box30331_6_gram2_run0 := by decide +kernel

private def box30331_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_6_gram2_run0.bind (run row30331Orientation.signs 5 0xa9606097a08790877086))).map Grid.toRows)
private def box30331_6_gram2_run32 : Option (Grid 12) := box30331_6_gram2_run32Rows.map Grid.ofRows
private theorem box30331_6_gram2_run32_eq : (box30331_6_gram2_run0.bind (run row30331Orientation.signs 5 0xa9606097a08790877086)) = box30331_6_gram2_run32 := by decide +kernel

private theorem box30331_6_gram2_run : box30331_6_gram1_left.bind (run row30331Orientation.signs 37 0xa9606097a08790877086907680767093a06390626052a05176a865a885b76397a5876087927687b4a39463947493709370835083875397439043804393b843b876a853b787b476a4b374) = box30331_6_gram2_run32 :=
  run_from_eq row30331Orientation.signs 32 5 0xa9606097a08790877086907680767093a06390626052a05176a865a885b76397a5876087927687b4a39463947493709370835083875397439043804393b843b876a853b787b476a4b374 box30331_6_gram2_run0_eq (box30331_6_gram2_run32_eq)

def box30331_6_gram2 : Tree 12 := .close 37 0xa9606097a08790877086907680767093a06390626052a05176a865a885b76397a5876087927687b4a39463947493709370835083875397439043804393b843b876a853b787b476a4b374
private theorem box30331_6_gram2_checked : box30331_6_gram2.checkToFrom row30331Orientation.signs (fun _ => false) box30331_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30331_6_gram2_run (by decide +kernel)

private def box30331_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_6_gram1_right.bind (run row30331Orientation.signs 32 0x217572a421747154719374a242515431312054b7329792a6a296a9b492a42184ba7474a242a78297a29682b4b2a492a442a7a29692a4a29692a4a2969274429742969274924342513270219742a6a2767154827364a943b876a854b73297b38792a6a9b497b487b476a4ba74))).map Grid.toRows)
private def box30331_6_gram3_run0 : Option (Grid 12) := box30331_6_gram3_run0Rows.map Grid.ofRows
private theorem box30331_6_gram3_run0_eq : (box30331_6_gram1_right.bind (run row30331Orientation.signs 32 0x217572a421747154719374a242515431312054b7329792a6a296a9b492a42184ba7474a242a78297a29682b4b2a492a442a7a29692a4a29692a4a2969274429742969274924342513270219742a6a2767154827364a943b876a854b73297b38792a6a9b497b487b476a4ba74)) = box30331_6_gram3_run0 := by decide +kernel

private def box30331_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_6_gram3_run0.bind (run row30331Orientation.signs 22 0x217572a421747154719374a242515431312054b7329792a6a296a9b492a42184ba7474a242a78297a29682b4))).map Grid.toRows)
private def box30331_6_gram3_run32 : Option (Grid 12) := box30331_6_gram3_run32Rows.map Grid.ofRows
private theorem box30331_6_gram3_run32_eq : (box30331_6_gram3_run0.bind (run row30331Orientation.signs 22 0x217572a421747154719374a242515431312054b7329792a6a296a9b492a42184ba7474a242a78297a29682b4)) = box30331_6_gram3_run32 := by decide +kernel

private theorem box30331_6_gram3_run : box30331_6_gram1_right.bind (run row30331Orientation.signs 54 0x217572a421747154719374a242515431312054b7329792a6a296a9b492a42184ba7474a242a78297a29682b4b2a492a442a7a29692a4a29692a4a2969274429742969274924342513270219742a6a2767154827364a943b876a854b73297b38792a6a9b497b487b476a4ba74) = box30331_6_gram3_run32 :=
  run_from_eq row30331Orientation.signs 32 22 0x217572a421747154719374a242515431312054b7329792a6a296a9b492a42184ba7474a242a78297a29682b4b2a492a442a7a29692a4a29692a4a2969274429742969274924342513270219742a6a2767154827364a943b876a854b73297b38792a6a9b497b487b476a4ba74 box30331_6_gram3_run0_eq (box30331_6_gram3_run32_eq)

def box30331_6_gram3 : Tree 12 := .close 54 0x217572a421747154719374a242515431312054b7329792a6a296a9b492a42184ba7474a242a78297a29682b4b2a492a442a7a29692a4a29692a4a2969274429742969274924342513270219742a6a2767154827364a943b876a854b73297b38792a6a9b497b487b476a4ba74
private theorem box30331_6_gram3_checked : box30331_6_gram3.checkToFrom row30331Orientation.signs (fun _ => false) box30331_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30331_6_gram3_run (by decide +kernel)

def box30331_6_gram1 : Tree 12 := .split 1 0x4397 4 7 (-108555077628607) box30331_6_gram2 box30331_6_gram3
private theorem box30331_6_gram1_checked : box30331_6_gram1.checkToFrom row30331Orientation.signs (fun _ => false) box30331_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30331_6_gram1_run box30331_6_gram1_left_eq box30331_6_gram1_right_eq box30331_6_gram2_checked box30331_6_gram3_checked

private def box30331_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_6_gram0_right.bind (run row30331Orientation.signs 7 0x4275312054b742a73297219771a4))).map Grid.toRows)
private def box30331_6_gram4_run0 : Option (Grid 12) := box30331_6_gram4_run0Rows.map Grid.ofRows
private theorem box30331_6_gram4_run0_eq : (box30331_6_gram0_right.bind (run row30331Orientation.signs 7 0x4275312054b742a73297219771a4)) = box30331_6_gram4_run0 := by decide +kernel

private theorem box30331_6_gram4_run : box30331_6_gram0_right.bind (run row30331Orientation.signs 7 0x4275312054b742a73297219771a4) = box30331_6_gram4_run0 :=
  box30331_6_gram4_run0_eq

private def box30331_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_6_gram4_run0 0 0 4 7 (-53182339479601) false).map Grid.toRows)
private def box30331_6_gram4_left : Option (Grid 12) := box30331_6_gram4_leftRows.map Grid.ofRows
private theorem box30331_6_gram4_left_eq : splitChild? row30331Orientation.signs box30331_6_gram4_run0 0 0 4 7 (-53182339479601) false = box30331_6_gram4_left := by decide +kernel

private def box30331_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_6_gram4_run0 0 0 4 7 (-53182339479601) true).map Grid.toRows)
private def box30331_6_gram4_right : Option (Grid 12) := box30331_6_gram4_rightRows.map Grid.ofRows
private theorem box30331_6_gram4_right_eq : splitChild? row30331Orientation.signs box30331_6_gram4_run0 0 0 4 7 (-53182339479601) true = box30331_6_gram4_right := by decide +kernel

private def box30331_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_6_gram4_left.bind (run row30331Orientation.signs 22 0x74327291329143514251543121303120321043b854b753b7329731972197b38792a6a9b497b487b471b4ba74))).map Grid.toRows)
private def box30331_6_gram5_run0 : Option (Grid 12) := box30331_6_gram5_run0Rows.map Grid.ofRows
private theorem box30331_6_gram5_run0_eq : (box30331_6_gram4_left.bind (run row30331Orientation.signs 22 0x74327291329143514251543121303120321043b854b753b7329731972197b38792a6a9b497b487b471b4ba74)) = box30331_6_gram5_run0 := by decide +kernel

private theorem box30331_6_gram5_run : box30331_6_gram4_left.bind (run row30331Orientation.signs 22 0x74327291329143514251543121303120321043b854b753b7329731972197b38792a6a9b497b487b471b4ba74) = box30331_6_gram5_run0 :=
  box30331_6_gram5_run0_eq

def box30331_6_gram5 : Tree 12 := .close 22 0x74327291329143514251543121303120321043b854b753b7329731972197b38792a6a9b497b487b471b4ba74
private theorem box30331_6_gram5_checked : box30331_6_gram5.checkToFrom row30331Orientation.signs (fun _ => false) box30331_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30331_6_gram5_run (by decide +kernel)

private def box30331_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_6_gram4_right.bind (run row30331Orientation.signs 8 0x213032973197219797b471b471a49274))).map Grid.toRows)
private def box30331_6_gram6_run0 : Option (Grid 12) := box30331_6_gram6_run0Rows.map Grid.ofRows
private theorem box30331_6_gram6_run0_eq : (box30331_6_gram4_right.bind (run row30331Orientation.signs 8 0x213032973197219797b471b471a49274)) = box30331_6_gram6_run0 := by decide +kernel

private theorem box30331_6_gram6_run : box30331_6_gram4_right.bind (run row30331Orientation.signs 8 0x213032973197219797b471b471a49274) = box30331_6_gram6_run0 :=
  box30331_6_gram6_run0_eq

def box30331_6_gram6 : Tree 12 := .close 8 0x213032973197219797b471b471a49274
private theorem box30331_6_gram6_checked : box30331_6_gram6.checkToFrom row30331Orientation.signs (fun _ => false) box30331_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30331_6_gram6_run (by decide +kernel)

def box30331_6_gram4 : Tree 12 := .split 7 0x4275312054b742a73297219771a4 4 7 (-53182339479601) box30331_6_gram5 box30331_6_gram6
private theorem box30331_6_gram4_checked : box30331_6_gram4.checkToFrom row30331Orientation.signs (fun _ => false) box30331_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30331_6_gram4_run box30331_6_gram4_left_eq box30331_6_gram4_right_eq box30331_6_gram5_checked box30331_6_gram6_checked

def box30331_6_gram0 : Tree 12 := .split 13 0x904164a8a894918492a6a9b481b481b9a9b8a1b4749387536372 4 7 (-80868708554104) box30331_6_gram1 box30331_6_gram4
private theorem box30331_6_gram0_checked : box30331_6_gram0.checkToFrom row30331Orientation.signs (fun _ => false) box30331_6_start = true :=
  Tree.checkToFrom_split_eq box30331_6_gram0_run box30331_6_gram0_left_eq box30331_6_gram0_right_eq box30331_6_gram1_checked box30331_6_gram4_checked

def box30331_6 : CoherenceTree 12 := .box box30331_6_gram0

theorem box30331_6_checked : box30331_6.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30331Pattern) (s := row30331Orientation.signs) (cuts := row30331Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30331_6_gram0)
    box30331_6_start_eq box30331_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
