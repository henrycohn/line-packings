module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30331 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30331_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30331Pattern row30331Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box30331_2_start : Option (Grid 12) := box30331_2_startRows.map Grid.ofRows
private theorem box30331_2_start_eq : (some (angleStart row30331Pattern row30331Cuts (206004498580110, 206743370393976))) = box30331_2_start := by decide +kernel

private def box30331_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_2_start.bind (run row30331Orientation.signs 19 0x90413270a89491847032408164a9329792a6a9b481b481b9a9b854984397a1b4749387533270))).map Grid.toRows)
private def box30331_2_gram0_run0 : Option (Grid 12) := box30331_2_gram0_run0Rows.map Grid.ofRows
private theorem box30331_2_gram0_run0_eq : (box30331_2_start.bind (run row30331Orientation.signs 19 0x90413270a89491847032408164a9329792a6a9b481b481b9a9b854984397a1b4749387533270)) = box30331_2_gram0_run0 := by decide +kernel

private theorem box30331_2_gram0_run : box30331_2_start.bind (run row30331Orientation.signs 19 0x90413270a89491847032408164a9329792a6a9b481b481b9a9b854984397a1b4749387533270) = box30331_2_gram0_run0 :=
  box30331_2_gram0_run0_eq

private def box30331_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_2_gram0_run0 0 0 4 7 (-81976388868699) false).map Grid.toRows)
private def box30331_2_gram0_left : Option (Grid 12) := box30331_2_gram0_leftRows.map Grid.ofRows
private theorem box30331_2_gram0_left_eq : splitChild? row30331Orientation.signs box30331_2_gram0_run0 0 0 4 7 (-81976388868699) false = box30331_2_gram0_left := by decide +kernel

private def box30331_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_2_gram0_run0 0 0 4 7 (-81976388868699) true).map Grid.toRows)
private def box30331_2_gram0_right : Option (Grid 12) := box30331_2_gram0_rightRows.map Grid.ofRows
private theorem box30331_2_gram0_right_eq : splitChild? row30331Orientation.signs box30331_2_gram0_run0 0 0 4 7 (-81976388868699) true = box30331_2_gram0_right := by decide +kernel

private def box30331_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_2_gram0_left.bind (run row30331Orientation.signs 2 0x43b8b374))).map Grid.toRows)
private def box30331_2_gram1_run0 : Option (Grid 12) := box30331_2_gram1_run0Rows.map Grid.ofRows
private theorem box30331_2_gram1_run0_eq : (box30331_2_gram0_left.bind (run row30331Orientation.signs 2 0x43b8b374)) = box30331_2_gram1_run0 := by decide +kernel

private theorem box30331_2_gram1_run : box30331_2_gram0_left.bind (run row30331Orientation.signs 2 0x43b8b374) = box30331_2_gram1_run0 :=
  box30331_2_gram1_run0_eq

private def box30331_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_2_gram1_run0 0 0 4 7 (-112932529260060) false).map Grid.toRows)
private def box30331_2_gram1_left : Option (Grid 12) := box30331_2_gram1_leftRows.map Grid.ofRows
private theorem box30331_2_gram1_left_eq : splitChild? row30331Orientation.signs box30331_2_gram1_run0 0 0 4 7 (-112932529260060) false = box30331_2_gram1_left := by decide +kernel

private def box30331_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_2_gram1_run0 0 0 4 7 (-112932529260060) true).map Grid.toRows)
private def box30331_2_gram1_right : Option (Grid 12) := box30331_2_gram1_rightRows.map Grid.ofRows
private theorem box30331_2_gram1_right_eq : splitChild? row30331Orientation.signs box30331_2_gram1_run0 0 0 4 7 (-112932529260060) true = box30331_2_gram1_right := by decide +kernel

private def box30331_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_2_gram1_left.bind (run row30331Orientation.signs 32 0x21b0b1902190b2702130b09870988097908792a6708690768076a285b17585b4b254325442937193219370934273906260525431327082304230312076a865a8b2a832972197a58760879276827687b431b4749371937093b0837083508354738273875397439043804393b843b876a853b787b471b431b476a4b374))).map Grid.toRows)
private def box30331_2_gram2_run0 : Option (Grid 12) := box30331_2_gram2_run0Rows.map Grid.ofRows
private theorem box30331_2_gram2_run0_eq : (box30331_2_gram1_left.bind (run row30331Orientation.signs 32 0x21b0b1902190b2702130b09870988097908792a6708690768076a285b17585b4b254325442937193219370934273906260525431327082304230312076a865a8b2a832972197a58760879276827687b431b4749371937093b0837083508354738273875397439043804393b843b876a853b787b471b431b476a4b374)) = box30331_2_gram2_run0 := by decide +kernel

private def box30331_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_2_gram2_run0.bind (run row30331Orientation.signs 30 0x21b0b1902190b2702130b09870988097908792a6708690768076a285b17585b4b2543254429371932193709342739062605254313270823042303120))).map Grid.toRows)
private def box30331_2_gram2_run32 : Option (Grid 12) := box30331_2_gram2_run32Rows.map Grid.ofRows
private theorem box30331_2_gram2_run32_eq : (box30331_2_gram2_run0.bind (run row30331Orientation.signs 30 0x21b0b1902190b2702130b09870988097908792a6708690768076a285b17585b4b2543254429371932193709342739062605254313270823042303120)) = box30331_2_gram2_run32 := by decide +kernel

private theorem box30331_2_gram2_run : box30331_2_gram1_left.bind (run row30331Orientation.signs 62 0x21b0b1902190b2702130b09870988097908792a6708690768076a285b17585b4b254325442937193219370934273906260525431327082304230312076a865a8b2a832972197a58760879276827687b431b4749371937093b0837083508354738273875397439043804393b843b876a853b787b471b431b476a4b374) = box30331_2_gram2_run32 :=
  run_from_eq row30331Orientation.signs 32 30 0x21b0b1902190b2702130b09870988097908792a6708690768076a285b17585b4b254325442937193219370934273906260525431327082304230312076a865a8b2a832972197a58760879276827687b431b4749371937093b0837083508354738273875397439043804393b843b876a853b787b471b431b476a4b374 box30331_2_gram2_run0_eq (box30331_2_gram2_run32_eq)

def box30331_2_gram2 : Tree 12 := .close 62 0x21b0b1902190b2702130b09870988097908792a6708690768076a285b17585b4b254325442937193219370934273906260525431327082304230312076a865a8b2a832972197a58760879276827687b431b4749371937093b0837083508354738273875397439043804393b843b876a853b787b471b431b476a4b374
private theorem box30331_2_gram2_checked : box30331_2_gram2.checkToFrom row30331Orientation.signs (fun _ => false) box30331_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30331_2_gram2_run (by decide +kernel)

private def box30331_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_2_gram1_right.bind (run row30331Orientation.signs 32 0x405350434052504243514251405153415431312042a7329731972197a29671b49274715450839243435142515341543180313120219742a6a286a276825471547193825342515431312064a954b73297219792a6a9b497b471a4ba74))).map Grid.toRows)
private def box30331_2_gram3_run0 : Option (Grid 12) := box30331_2_gram3_run0Rows.map Grid.ofRows
private theorem box30331_2_gram3_run0_eq : (box30331_2_gram1_right.bind (run row30331Orientation.signs 32 0x405350434052504243514251405153415431312042a7329731972197a29671b49274715450839243435142515341543180313120219742a6a286a276825471547193825342515431312064a954b73297219792a6a9b497b471a4ba74)) = box30331_2_gram3_run0 := by decide +kernel

private def box30331_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_2_gram3_run0.bind (run row30331Orientation.signs 14 0x405350434052504243514251405153415431312042a7329731972197))).map Grid.toRows)
private def box30331_2_gram3_run32 : Option (Grid 12) := box30331_2_gram3_run32Rows.map Grid.ofRows
private theorem box30331_2_gram3_run32_eq : (box30331_2_gram3_run0.bind (run row30331Orientation.signs 14 0x405350434052504243514251405153415431312042a7329731972197)) = box30331_2_gram3_run32 := by decide +kernel

private theorem box30331_2_gram3_run : box30331_2_gram1_right.bind (run row30331Orientation.signs 46 0x405350434052504243514251405153415431312042a7329731972197a29671b49274715450839243435142515341543180313120219742a6a286a276825471547193825342515431312064a954b73297219792a6a9b497b471a4ba74) = box30331_2_gram3_run32 :=
  run_from_eq row30331Orientation.signs 32 14 0x405350434052504243514251405153415431312042a7329731972197a29671b49274715450839243435142515341543180313120219742a6a286a276825471547193825342515431312064a954b73297219792a6a9b497b471a4ba74 box30331_2_gram3_run0_eq (box30331_2_gram3_run32_eq)

def box30331_2_gram3 : Tree 12 := .close 46 0x405350434052504243514251405153415431312042a7329731972197a29671b49274715450839243435142515341543180313120219742a6a286a276825471547193825342515431312064a954b73297219792a6a9b497b471a4ba74
private theorem box30331_2_gram3_checked : box30331_2_gram3.checkToFrom row30331Orientation.signs (fun _ => false) box30331_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box30331_2_gram3_run (by decide +kernel)

def box30331_2_gram1 : Tree 12 := .split 2 0x43b8b374 4 7 (-112932529260060) box30331_2_gram2 box30331_2_gram3
private theorem box30331_2_gram1_checked : box30331_2_gram1.checkToFrom row30331Orientation.signs (fun _ => false) box30331_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30331_2_gram1_run box30331_2_gram1_left_eq box30331_2_gram1_right_eq box30331_2_gram2_checked box30331_2_gram3_checked

private def box30331_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_2_gram0_right.bind (run row30331Orientation.signs 32 0x321032973197219771b4715474b154312130312093b843b854b753b7329731b4b3749274719374b1b3914251312043b854983297219792747193b391953131204297329721979274719342513120219742a6a29671939271312054b7219771a4))).map Grid.toRows)
private def box30331_2_gram4_run0 : Option (Grid 12) := box30331_2_gram4_run0Rows.map Grid.ofRows
private theorem box30331_2_gram4_run0_eq : (box30331_2_gram0_right.bind (run row30331Orientation.signs 32 0x321032973197219771b4715474b154312130312093b843b854b753b7329731b4b3749274719374b1b3914251312043b854983297219792747193b391953131204297329721979274719342513120219742a6a29671939271312054b7219771a4)) = box30331_2_gram4_run0 := by decide +kernel

private def box30331_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_2_gram4_run0.bind (run row30331Orientation.signs 16 0x321032973197219771b4715474b154312130312093b843b854b753b7329731b4))).map Grid.toRows)
private def box30331_2_gram4_run32 : Option (Grid 12) := box30331_2_gram4_run32Rows.map Grid.ofRows
private theorem box30331_2_gram4_run32_eq : (box30331_2_gram4_run0.bind (run row30331Orientation.signs 16 0x321032973197219771b4715474b154312130312093b843b854b753b7329731b4)) = box30331_2_gram4_run32 := by decide +kernel

private theorem box30331_2_gram4_run : box30331_2_gram0_right.bind (run row30331Orientation.signs 48 0x321032973197219771b4715474b154312130312093b843b854b753b7329731b4b3749274719374b1b3914251312043b854983297219792747193b391953131204297329721979274719342513120219742a6a29671939271312054b7219771a4) = box30331_2_gram4_run32 :=
  run_from_eq row30331Orientation.signs 32 16 0x321032973197219771b4715474b154312130312093b843b854b753b7329731b4b3749274719374b1b3914251312043b854983297219792747193b391953131204297329721979274719342513120219742a6a29671939271312054b7219771a4 box30331_2_gram4_run0_eq (box30331_2_gram4_run32_eq)

def box30331_2_gram4 : Tree 12 := .close 48 0x321032973197219771b4715474b154312130312093b843b854b753b7329731b4b3749274719374b1b3914251312043b854983297219792747193b391953131204297329721979274719342513120219742a6a29671939271312054b7219771a4
private theorem box30331_2_gram4_checked : box30331_2_gram4.checkToFrom row30331Orientation.signs (fun _ => false) box30331_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box30331_2_gram4_run (by decide +kernel)

def box30331_2_gram0 : Tree 12 := .split 19 0x90413270a89491847032408164a9329792a6a9b481b481b9a9b854984397a1b4749387533270 4 7 (-81976388868699) box30331_2_gram1 box30331_2_gram4
private theorem box30331_2_gram0_checked : box30331_2_gram0.checkToFrom row30331Orientation.signs (fun _ => false) box30331_2_start = true :=
  Tree.checkToFrom_split_eq box30331_2_gram0_run box30331_2_gram0_left_eq box30331_2_gram0_right_eq box30331_2_gram1_checked box30331_2_gram4_checked

def box30331_2 : CoherenceTree 12 := .box box30331_2_gram0

theorem box30331_2_checked : box30331_2.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30331Pattern) (s := row30331Orientation.signs) (cuts := row30331Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box30331_2_gram0)
    box30331_2_start_eq box30331_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
