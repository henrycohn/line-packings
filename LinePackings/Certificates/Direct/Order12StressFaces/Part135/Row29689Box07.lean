module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box29689_7_start : Option (Grid 12) := box29689_7_startRows.map Grid.ofRows
private theorem box29689_7_start_eq : (some (angleStart row29689Pattern row29689Cuts (207112806300908, 207482242207841))) = box29689_7_start := by decide +kernel

private def box29689_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_start.bind (run row29689Orientation.signs 11 0x321081942160a18661a4a470706260a2b2a760a7a862))).map Grid.toRows)
private def box29689_7_gram0_run0 : Option (Grid 12) := box29689_7_gram0_run0Rows.map Grid.ofRows
private theorem box29689_7_gram0_run0_eq : (box29689_7_start.bind (run row29689Orientation.signs 11 0x321081942160a18661a4a470706260a2b2a760a7a862)) = box29689_7_gram0_run0 := by decide +kernel

private theorem box29689_7_gram0_run : box29689_7_start.bind (run row29689Orientation.signs 11 0x321081942160a18661a4a470706260a2b2a760a7a862) = box29689_7_gram0_run0 :=
  box29689_7_gram0_run0_eq

private def box29689_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_7_gram0_run0 0 0 2 3 (86383570441962) false).map Grid.toRows)
private def box29689_7_gram0_left : Option (Grid 12) := box29689_7_gram0_leftRows.map Grid.ofRows
private theorem box29689_7_gram0_left_eq : splitChild? row29689Orientation.signs box29689_7_gram0_run0 0 0 2 3 (86383570441962) false = box29689_7_gram0_left := by decide +kernel

private def box29689_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_7_gram0_run0 0 0 2 3 (86383570441962) true).map Grid.toRows)
private def box29689_7_gram0_right : Option (Grid 12) := box29689_7_gram0_rightRows.map Grid.ofRows
private theorem box29689_7_gram0_right_eq : splitChild? row29689Orientation.signs box29689_7_gram0_run0 0 0 2 3 (86383570441962) true = box29689_7_gram0_right := by decide +kernel

private theorem box29689_7_gram1_run : box29689_7_gram0_left.bind (run row29689Orientation.signs 0 0x0) = box29689_7_gram0_left :=
  run_from_zero row29689Orientation.signs 0 box29689_7_gram0_left

private def box29689_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_7_gram0_left 0 0 2 3 (54850488651938) false).map Grid.toRows)
private def box29689_7_gram1_left : Option (Grid 12) := box29689_7_gram1_leftRows.map Grid.ofRows
private theorem box29689_7_gram1_left_eq : splitChild? row29689Orientation.signs box29689_7_gram0_left 0 0 2 3 (54850488651938) false = box29689_7_gram1_left := by decide +kernel

private def box29689_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_7_gram0_left 0 0 2 3 (54850488651938) true).map Grid.toRows)
private def box29689_7_gram1_right : Option (Grid 12) := box29689_7_gram1_rightRows.map Grid.ofRows
private theorem box29689_7_gram1_right_eq : splitChild? row29689Orientation.signs box29689_7_gram0_left 0 0 2 3 (54850488651938) true = box29689_7_gram1_right := by decide +kernel

private def box29689_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram1_left.bind (run row29689Orientation.signs 32 0x95b797a35263a931532175a6839652639653a532a132532121a095b775a65263a532a1329651532195b797a392a35263975361a2a9318321532121a0526373a263a273629532a13292302130))).map Grid.toRows)
private def box29689_7_gram2_run0 : Option (Grid 12) := box29689_7_gram2_run0Rows.map Grid.ofRows
private theorem box29689_7_gram2_run0_eq : (box29689_7_gram1_left.bind (run row29689Orientation.signs 32 0x95b797a35263a931532175a6839652639653a532a132532121a095b775a65263a532a1329651532195b797a392a35263975361a2a9318321532121a0526373a263a273629532a13292302130)) = box29689_7_gram2_run0 := by decide +kernel

private def box29689_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram2_run0.bind (run row29689Orientation.signs 6 0x95b797a35263a931532175a6))).map Grid.toRows)
private def box29689_7_gram2_run32 : Option (Grid 12) := box29689_7_gram2_run32Rows.map Grid.ofRows
private theorem box29689_7_gram2_run32_eq : (box29689_7_gram2_run0.bind (run row29689Orientation.signs 6 0x95b797a35263a931532175a6)) = box29689_7_gram2_run32 := by decide +kernel

private theorem box29689_7_gram2_run : box29689_7_gram1_left.bind (run row29689Orientation.signs 38 0x95b797a35263a931532175a6839652639653a532a132532121a095b775a65263a532a1329651532195b797a392a35263975361a2a9318321532121a0526373a263a273629532a13292302130) = box29689_7_gram2_run32 :=
  run_from_eq row29689Orientation.signs 32 6 0x95b797a35263a931532175a6839652639653a532a132532121a095b775a65263a532a1329651532195b797a392a35263975361a2a9318321532121a0526373a263a273629532a13292302130 box29689_7_gram2_run0_eq (box29689_7_gram2_run32_eq)

private def box29689_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_7_gram2_run32 0 0 2 3 (39083947756926) false).map Grid.toRows)
private def box29689_7_gram2_left : Option (Grid 12) := box29689_7_gram2_leftRows.map Grid.ofRows
private theorem box29689_7_gram2_left_eq : splitChild? row29689Orientation.signs box29689_7_gram2_run32 0 0 2 3 (39083947756926) false = box29689_7_gram2_left := by decide +kernel

private def box29689_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_7_gram2_run32 0 0 2 3 (39083947756926) true).map Grid.toRows)
private def box29689_7_gram2_right : Option (Grid 12) := box29689_7_gram2_rightRows.map Grid.ofRows
private theorem box29689_7_gram2_right_eq : splitChild? row29689Orientation.signs box29689_7_gram2_run32 0 0 2 3 (39083947756926) true = box29689_7_gram2_right := by decide +kernel

private def box29689_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram2_left.bind (run row29689Orientation.signs 15 0x80a9a9b5807487a2a932a832a532a0329032803252919521532192302130))).map Grid.toRows)
private def box29689_7_gram3_run0 : Option (Grid 12) := box29689_7_gram3_run0Rows.map Grid.ofRows
private theorem box29689_7_gram3_run0_eq : (box29689_7_gram2_left.bind (run row29689Orientation.signs 15 0x80a9a9b5807487a2a932a832a532a0329032803252919521532192302130)) = box29689_7_gram3_run0 := by decide +kernel

private theorem box29689_7_gram3_run : box29689_7_gram2_left.bind (run row29689Orientation.signs 15 0x80a9a9b5807487a2a932a832a532a0329032803252919521532192302130) = box29689_7_gram3_run0 :=
  box29689_7_gram3_run0_eq

def box29689_7_gram3 : Tree 12 := .close 15 0x80a9a9b5807487a2a932a832a532a0329032803252919521532192302130
private theorem box29689_7_gram3_checked : box29689_7_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box29689_7_gram3_run (by decide +kernel)

private def box29689_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram2_right.bind (run row29689Orientation.signs 32 0x70545093903254915031532195b7549775a6948697a352639753965396328632a5329251a931532195b775a6839697a35263965373a263a2a932a532a13253212130))).map Grid.toRows)
private def box29689_7_gram4_run0 : Option (Grid 12) := box29689_7_gram4_run0Rows.map Grid.ofRows
private theorem box29689_7_gram4_run0_eq : (box29689_7_gram2_right.bind (run row29689Orientation.signs 32 0x70545093903254915031532195b7549775a6948697a352639753965396328632a5329251a931532195b775a6839697a35263965373a263a2a932a532a13253212130)) = box29689_7_gram4_run0 := by decide +kernel

private def box29689_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram4_run0.bind (run row29689Orientation.signs 1 0x7054))).map Grid.toRows)
private def box29689_7_gram4_run32 : Option (Grid 12) := box29689_7_gram4_run32Rows.map Grid.ofRows
private theorem box29689_7_gram4_run32_eq : (box29689_7_gram4_run0.bind (run row29689Orientation.signs 1 0x7054)) = box29689_7_gram4_run32 := by decide +kernel

private theorem box29689_7_gram4_run : box29689_7_gram2_right.bind (run row29689Orientation.signs 33 0x70545093903254915031532195b7549775a6948697a352639753965396328632a5329251a931532195b775a6839697a35263965373a263a2a932a532a13253212130) = box29689_7_gram4_run32 :=
  run_from_eq row29689Orientation.signs 32 1 0x70545093903254915031532195b7549775a6948697a352639753965396328632a5329251a931532195b775a6839697a35263965373a263a2a932a532a13253212130 box29689_7_gram4_run0_eq (box29689_7_gram4_run32_eq)

def box29689_7_gram4 : Tree 12 := .close 33 0x70545093903254915031532195b7549775a6948697a352639753965396328632a5329251a931532195b775a6839697a35263965373a263a2a932a532a13253212130
private theorem box29689_7_gram4_checked : box29689_7_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box29689_7_gram4_run (by decide +kernel)

def box29689_7_gram2 : Tree 12 := .split 38 0x95b797a35263a931532175a6839652639653a532a132532121a095b775a65263a532a1329651532195b797a392a35263975361a2a9318321532121a0526373a263a273629532a13292302130 2 3 (39083947756926) box29689_7_gram3 box29689_7_gram4
private theorem box29689_7_gram2_checked : box29689_7_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box29689_7_gram2_run box29689_7_gram2_left_eq box29689_7_gram2_right_eq box29689_7_gram3_checked box29689_7_gram4_checked

private def box29689_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram1_right.bind (run row29689Orientation.signs 5 0x40a1a132a03295212130))).map Grid.toRows)
private def box29689_7_gram5_run0 : Option (Grid 12) := box29689_7_gram5_run0Rows.map Grid.ofRows
private theorem box29689_7_gram5_run0_eq : (box29689_7_gram1_right.bind (run row29689Orientation.signs 5 0x40a1a132a03295212130)) = box29689_7_gram5_run0 := by decide +kernel

private theorem box29689_7_gram5_run : box29689_7_gram1_right.bind (run row29689Orientation.signs 5 0x40a1a132a03295212130) = box29689_7_gram5_run0 :=
  box29689_7_gram5_run0_eq

private def box29689_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_7_gram5_run0 0 0 2 3 (70617029546950) false).map Grid.toRows)
private def box29689_7_gram5_left : Option (Grid 12) := box29689_7_gram5_leftRows.map Grid.ofRows
private theorem box29689_7_gram5_left_eq : splitChild? row29689Orientation.signs box29689_7_gram5_run0 0 0 2 3 (70617029546950) false = box29689_7_gram5_left := by decide +kernel

private def box29689_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_7_gram5_run0 0 0 2 3 (70617029546950) true).map Grid.toRows)
private def box29689_7_gram5_right : Option (Grid 12) := box29689_7_gram5_rightRows.map Grid.ofRows
private theorem box29689_7_gram5_right_eq : splitChild? row29689Orientation.signs box29689_7_gram5_run0 0 0 2 3 (70617029546950) true = box29689_7_gram5_right := by decide +kernel

private def box29689_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram5_left.bind (run row29689Orientation.signs 32 0x742042989284925394a142a140a15321a47095b775a6948697a3526396537062a93294a140a19621a5215321a47095b797a392a35263975373a263a260a27362a132a03240a1a921a4702130))).map Grid.toRows)
private def box29689_7_gram6_run0 : Option (Grid 12) := box29689_7_gram6_run0Rows.map Grid.ofRows
private theorem box29689_7_gram6_run0_eq : (box29689_7_gram5_left.bind (run row29689Orientation.signs 32 0x742042989284925394a142a140a15321a47095b775a6948697a3526396537062a93294a140a19621a5215321a47095b797a392a35263975373a263a260a27362a132a03240a1a921a4702130)) = box29689_7_gram6_run0 := by decide +kernel

private def box29689_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram6_run0.bind (run row29689Orientation.signs 6 0x742042989284925394a142a1))).map Grid.toRows)
private def box29689_7_gram6_run32 : Option (Grid 12) := box29689_7_gram6_run32Rows.map Grid.ofRows
private theorem box29689_7_gram6_run32_eq : (box29689_7_gram6_run0.bind (run row29689Orientation.signs 6 0x742042989284925394a142a1)) = box29689_7_gram6_run32 := by decide +kernel

private theorem box29689_7_gram6_run : box29689_7_gram5_left.bind (run row29689Orientation.signs 38 0x742042989284925394a142a140a15321a47095b775a6948697a3526396537062a93294a140a19621a5215321a47095b797a392a35263975373a263a260a27362a132a03240a1a921a4702130) = box29689_7_gram6_run32 :=
  run_from_eq row29689Orientation.signs 32 6 0x742042989284925394a142a140a15321a47095b775a6948697a3526396537062a93294a140a19621a5215321a47095b797a392a35263975373a263a260a27362a132a03240a1a921a4702130 box29689_7_gram6_run0_eq (box29689_7_gram6_run32_eq)

def box29689_7_gram6 : Tree 12 := .close 38 0x742042989284925394a142a140a15321a47095b775a6948697a3526396537062a93294a140a19621a5215321a47095b797a392a35263975373a263a260a27362a132a03240a1a921a4702130
private theorem box29689_7_gram6_checked : box29689_7_gram6.checkToFrom row29689Orientation.signs (fun _ => false) box29689_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box29689_7_gram6_run (by decide +kernel)

private def box29689_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram5_right.bind (run row29689Orientation.signs 32 0x9187879697b596b5817497a3b6938763756387a283928192a9329632953291329281a821962186218321532196ba95b7816497a392a35263b3a273a263a271a261a27362a932a13292a1a9212130))).map Grid.toRows)
private def box29689_7_gram7_run0 : Option (Grid 12) := box29689_7_gram7_run0Rows.map Grid.ofRows
private theorem box29689_7_gram7_run0_eq : (box29689_7_gram5_right.bind (run row29689Orientation.signs 32 0x9187879697b596b5817497a3b6938763756387a283928192a9329632953291329281a821962186218321532196ba95b7816497a392a35263b3a273a263a271a261a27362a932a13292a1a9212130)) = box29689_7_gram7_run0 := by decide +kernel

private def box29689_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram7_run0.bind (run row29689Orientation.signs 7 0x9187879697b596b5817497a3b693))).map Grid.toRows)
private def box29689_7_gram7_run32 : Option (Grid 12) := box29689_7_gram7_run32Rows.map Grid.ofRows
private theorem box29689_7_gram7_run32_eq : (box29689_7_gram7_run0.bind (run row29689Orientation.signs 7 0x9187879697b596b5817497a3b693)) = box29689_7_gram7_run32 := by decide +kernel

private theorem box29689_7_gram7_run : box29689_7_gram5_right.bind (run row29689Orientation.signs 39 0x9187879697b596b5817497a3b6938763756387a283928192a9329632953291329281a821962186218321532196ba95b7816497a392a35263b3a273a263a271a261a27362a932a13292a1a9212130) = box29689_7_gram7_run32 :=
  run_from_eq row29689Orientation.signs 32 7 0x9187879697b596b5817497a3b6938763756387a283928192a9329632953291329281a821962186218321532196ba95b7816497a392a35263b3a273a263a271a261a27362a932a13292a1a9212130 box29689_7_gram7_run0_eq (box29689_7_gram7_run32_eq)

def box29689_7_gram7 : Tree 12 := .close 39 0x9187879697b596b5817497a3b6938763756387a283928192a9329632953291329281a821962186218321532196ba95b7816497a392a35263b3a273a263a271a261a27362a932a13292a1a9212130
private theorem box29689_7_gram7_checked : box29689_7_gram7.checkToFrom row29689Orientation.signs (fun _ => false) box29689_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box29689_7_gram7_run (by decide +kernel)

def box29689_7_gram5 : Tree 12 := .split 5 0x40a1a132a03295212130 2 3 (70617029546950) box29689_7_gram6 box29689_7_gram7
private theorem box29689_7_gram5_checked : box29689_7_gram5.checkToFrom row29689Orientation.signs (fun _ => false) box29689_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box29689_7_gram5_run box29689_7_gram5_left_eq box29689_7_gram5_right_eq box29689_7_gram6_checked box29689_7_gram7_checked

def box29689_7_gram1 : Tree 12 := .split 0 0x0 2 3 (54850488651938) box29689_7_gram2 box29689_7_gram5
private theorem box29689_7_gram1_checked : box29689_7_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_7_gram1_run box29689_7_gram1_left_eq box29689_7_gram1_right_eq box29689_7_gram2_checked box29689_7_gram5_checked

private def box29689_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram0_right.bind (run row29689Orientation.signs 32 0x209892b790b7b297b097809797b5b07597a3b293756387a2b3a273a263a273627062a93295329032803292a190a1a98192815231a921a8218721952183215321213032108164526360a27162a1326132a032532150212130321052632130))).map Grid.toRows)
private def box29689_7_gram8_run0 : Option (Grid 12) := box29689_7_gram8_run0Rows.map Grid.ofRows
private theorem box29689_7_gram8_run0_eq : (box29689_7_gram0_right.bind (run row29689Orientation.signs 32 0x209892b790b7b297b097809797b5b07597a3b293756387a2b3a273a263a273627062a93295329032803292a190a1a98192815231a921a8218721952183215321213032108164526360a27162a1326132a032532150212130321052632130)) = box29689_7_gram8_run0 := by decide +kernel

private def box29689_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_7_gram8_run0.bind (run row29689Orientation.signs 15 0x209892b790b7b297b097809797b5b07597a3b293756387a2b3a273a263a2))).map Grid.toRows)
private def box29689_7_gram8_run32 : Option (Grid 12) := box29689_7_gram8_run32Rows.map Grid.ofRows
private theorem box29689_7_gram8_run32_eq : (box29689_7_gram8_run0.bind (run row29689Orientation.signs 15 0x209892b790b7b297b097809797b5b07597a3b293756387a2b3a273a263a2)) = box29689_7_gram8_run32 := by decide +kernel

private theorem box29689_7_gram8_run : box29689_7_gram0_right.bind (run row29689Orientation.signs 47 0x209892b790b7b297b097809797b5b07597a3b293756387a2b3a273a263a273627062a93295329032803292a190a1a98192815231a921a8218721952183215321213032108164526360a27162a1326132a032532150212130321052632130) = box29689_7_gram8_run32 :=
  run_from_eq row29689Orientation.signs 32 15 0x209892b790b7b297b097809797b5b07597a3b293756387a2b3a273a263a273627062a93295329032803292a190a1a98192815231a921a8218721952183215321213032108164526360a27162a1326132a032532150212130321052632130 box29689_7_gram8_run0_eq (box29689_7_gram8_run32_eq)

def box29689_7_gram8 : Tree 12 := .close 47 0x209892b790b7b297b097809797b5b07597a3b293756387a2b3a273a263a273627062a93295329032803292a190a1a98192815231a921a8218721952183215321213032108164526360a27162a1326132a032532150212130321052632130
private theorem box29689_7_gram8_checked : box29689_7_gram8.checkToFrom row29689Orientation.signs (fun _ => false) box29689_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_7_gram8_run (by decide +kernel)

def box29689_7_gram0 : Tree 12 := .split 11 0x321081942160a18661a4a470706260a2b2a760a7a862 2 3 (86383570441962) box29689_7_gram1 box29689_7_gram8
private theorem box29689_7_gram0_checked : box29689_7_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_7_start = true :=
  Tree.checkToFrom_split_eq box29689_7_gram0_run box29689_7_gram0_left_eq box29689_7_gram0_right_eq box29689_7_gram1_checked box29689_7_gram8_checked

def box29689_7 : CoherenceTree 12 := .box box29689_7_gram0

theorem box29689_7_checked : box29689_7.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box29689_7_gram0)
    box29689_7_start_eq box29689_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
