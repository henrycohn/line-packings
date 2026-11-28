module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1245_left.bind (run row17503Orientation.signs 8 0x64a954a1a941903191a451a453a891a851a8718387a1a981))).map Grid.toRows)
private def box17503_14_gram1246_run0 : Option (Grid 11) := box17503_14_gram1246_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1246_run0_eq : (box17503_14_gram1245_left.bind (run row17503Orientation.signs 8 0x64a954a1a941903191a451a453a891a851a8718387a1a981)) = box17503_14_gram1246_run0 := by decide +kernel

private def box17503_14_gram1246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1246_run0.bind (run row17503Orientation.signs 4 0x64a954a1a9419031))).map Grid.toRows)
private def box17503_14_gram1246_run8 : Option (Grid 11) := box17503_14_gram1246_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1246_run8_eq : (box17503_14_gram1246_run0.bind (run row17503Orientation.signs 4 0x64a954a1a9419031)) = box17503_14_gram1246_run8 := by decide +kernel

private theorem box17503_14_gram1246_run : box17503_14_gram1245_left.bind (run row17503Orientation.signs 12 0x64a954a1a941903191a451a453a891a851a8718387a1a981) = box17503_14_gram1246_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x64a954a1a941903191a451a453a891a851a8718387a1a981 box17503_14_gram1246_run0_eq (box17503_14_gram1246_run8_eq)

private def box17503_14_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1246_run8 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1246_left : Option (Grid 11) := box17503_14_gram1246_leftRows.map Grid.ofRows
private theorem box17503_14_gram1246_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1246_run8 0 0 1 8 (128795131357800) false = box17503_14_gram1246_left := by decide +kernel

private def box17503_14_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1246_run8 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1246_right : Option (Grid 11) := box17503_14_gram1246_rightRows.map Grid.ofRows
private theorem box17503_14_gram1246_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1246_run8 0 0 1 8 (128795131357800) true = box17503_14_gram1246_right := by decide +kernel

private def box17503_14_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1246_left.bind (run row17503Orientation.signs 8 0x86716194648086716194504343814081849084a1a08190818031))).map Grid.toRows)
private def box17503_14_gram1247_run0 : Option (Grid 11) := box17503_14_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1247_run0_eq : (box17503_14_gram1246_left.bind (run row17503Orientation.signs 8 0x86716194648086716194504343814081849084a1a08190818031)) = box17503_14_gram1247_run0 := by decide +kernel

private def box17503_14_gram1247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1247_run0.bind (run row17503Orientation.signs 5 0x86716194648086716194))).map Grid.toRows)
private def box17503_14_gram1247_run8 : Option (Grid 11) := box17503_14_gram1247_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1247_run8_eq : (box17503_14_gram1247_run0.bind (run row17503Orientation.signs 5 0x86716194648086716194)) = box17503_14_gram1247_run8 := by decide +kernel

private theorem box17503_14_gram1247_run : box17503_14_gram1246_left.bind (run row17503Orientation.signs 13 0x86716194648086716194504343814081849084a1a08190818031) = box17503_14_gram1247_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x86716194648086716194504343814081849084a1a08190818031 box17503_14_gram1247_run0_eq (box17503_14_gram1247_run8_eq)

private def box17503_14_gram1247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1247_run8 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram1247_left : Option (Grid 11) := box17503_14_gram1247_leftRows.map Grid.ofRows
private theorem box17503_14_gram1247_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1247_run8 0 0 1 10 (163680793849423) false = box17503_14_gram1247_left := by decide +kernel

private def box17503_14_gram1247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1247_run8 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram1247_right : Option (Grid 11) := box17503_14_gram1247_rightRows.map Grid.ofRows
private theorem box17503_14_gram1247_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1247_run8 0 0 1 10 (163680793849423) true = box17503_14_gram1247_right := by decide +kernel

private def box17503_14_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1247_left.bind (run row17503Orientation.signs 8 0x8671619464808671619440818490648091a490818671a94191a4619484a1a941a0316480))).map Grid.toRows)
private def box17503_14_gram1248_run0 : Option (Grid 11) := box17503_14_gram1248_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1248_run0_eq : (box17503_14_gram1247_left.bind (run row17503Orientation.signs 8 0x8671619464808671619440818490648091a490818671a94191a4619484a1a941a0316480)) = box17503_14_gram1248_run0 := by decide +kernel

private def box17503_14_gram1248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1248_run0.bind (run row17503Orientation.signs 8 0x8671619464808671619440818490648091a49081))).map Grid.toRows)
private def box17503_14_gram1248_run8 : Option (Grid 11) := box17503_14_gram1248_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1248_run8_eq : (box17503_14_gram1248_run0.bind (run row17503Orientation.signs 8 0x8671619464808671619440818490648091a49081)) = box17503_14_gram1248_run8 := by decide +kernel

private def box17503_14_gram1248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1248_run8.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_14_gram1248_run16 : Option (Grid 11) := box17503_14_gram1248_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1248_run16_eq : (box17503_14_gram1248_run8.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_14_gram1248_run16 := by decide +kernel

private theorem box17503_14_gram1248_run : box17503_14_gram1247_left.bind (run row17503Orientation.signs 18 0x8671619464808671619440818490648091a490818671a94191a4619484a1a941a0316480) = box17503_14_gram1248_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8671619464808671619440818490648091a490818671a94191a4619484a1a941a0316480 box17503_14_gram1248_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8671619464808671619440818490648091a49081 box17503_14_gram1248_run8_eq (box17503_14_gram1248_run16_eq))

private def box17503_14_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1248_run16 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram1248_left : Option (Grid 11) := box17503_14_gram1248_leftRows.map Grid.ofRows
private theorem box17503_14_gram1248_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1248_run16 0 0 8 10 (-139024183135517) false = box17503_14_gram1248_left := by decide +kernel

private def box17503_14_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1248_run16 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram1248_right : Option (Grid 11) := box17503_14_gram1248_rightRows.map Grid.ofRows
private theorem box17503_14_gram1248_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1248_run16 0 0 8 10 (-139024183135517) true = box17503_14_gram1248_right := by decide +kernel

private def box17503_14_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1248_left.bind (run row17503Orientation.signs 8 0x863086208610631061946084605240a1867165716371648061a975a891a851a850a8a09886a782a56194718387a184a1a981a0816480))).map Grid.toRows)
private def box17503_14_gram1249_run0 : Option (Grid 11) := box17503_14_gram1249_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1249_run0_eq : (box17503_14_gram1248_left.bind (run row17503Orientation.signs 8 0x863086208610631061946084605240a1867165716371648061a975a891a851a850a8a09886a782a56194718387a184a1a981a0816480)) = box17503_14_gram1249_run0 := by decide +kernel

private def box17503_14_gram1249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1249_run0.bind (run row17503Orientation.signs 8 0x863086208610631061946084605240a1867165716371648061a975a891a851a850a8a09886a7))).map Grid.toRows)
private def box17503_14_gram1249_run8 : Option (Grid 11) := box17503_14_gram1249_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1249_run8_eq : (box17503_14_gram1249_run0.bind (run row17503Orientation.signs 8 0x863086208610631061946084605240a1867165716371648061a975a891a851a850a8a09886a7)) = box17503_14_gram1249_run8 := by decide +kernel

private def box17503_14_gram1249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1249_run8.bind (run row17503Orientation.signs 8 0x863086208610631061946084605240a1867165716371))).map Grid.toRows)
private def box17503_14_gram1249_run16 : Option (Grid 11) := box17503_14_gram1249_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1249_run16_eq : (box17503_14_gram1249_run8.bind (run row17503Orientation.signs 8 0x863086208610631061946084605240a1867165716371)) = box17503_14_gram1249_run16 := by decide +kernel

private def box17503_14_gram1249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1249_run16.bind (run row17503Orientation.signs 3 0x863086208610))).map Grid.toRows)
private def box17503_14_gram1249_run24 : Option (Grid 11) := box17503_14_gram1249_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1249_run24_eq : (box17503_14_gram1249_run16.bind (run row17503Orientation.signs 3 0x863086208610)) = box17503_14_gram1249_run24 := by decide +kernel

private theorem box17503_14_gram1249_run : box17503_14_gram1248_left.bind (run row17503Orientation.signs 27 0x863086208610631061946084605240a1867165716371648061a975a891a851a850a8a09886a782a56194718387a184a1a981a0816480) = box17503_14_gram1249_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x863086208610631061946084605240a1867165716371648061a975a891a851a850a8a09886a782a56194718387a184a1a981a0816480 box17503_14_gram1249_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x863086208610631061946084605240a1867165716371648061a975a891a851a850a8a09886a7 box17503_14_gram1249_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x863086208610631061946084605240a1867165716371 box17503_14_gram1249_run16_eq (box17503_14_gram1249_run24_eq)))

def box17503_14_gram1249 : Tree 11 := .close 27 0x863086208610631061946084605240a1867165716371648061a975a891a851a850a8a09886a782a56194718387a184a1a981a0816480
private theorem box17503_14_gram1249_checked : box17503_14_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1248_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1249_run (by decide +kernel)

private def box17503_14_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1248_right.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946480605275a861a850a8))).map Grid.toRows)
private def box17503_14_gram1250_run0 : Option (Grid 11) := box17503_14_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1250_run0_eq : (box17503_14_gram1248_right.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946480605275a861a850a8)) = box17503_14_gram1250_run0 := by decide +kernel

private def box17503_14_gram1250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1250_run0.bind (run row17503Orientation.signs 5 0x86716194648086716194))).map Grid.toRows)
private def box17503_14_gram1250_run8 : Option (Grid 11) := box17503_14_gram1250_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1250_run8_eq : (box17503_14_gram1250_run0.bind (run row17503Orientation.signs 5 0x86716194648086716194)) = box17503_14_gram1250_run8 := by decide +kernel

private theorem box17503_14_gram1250_run : box17503_14_gram1248_right.bind (run row17503Orientation.signs 13 0x867161946480867161946480867161946480605275a861a850a8) = box17503_14_gram1250_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x867161946480867161946480867161946480605275a861a850a8 box17503_14_gram1250_run0_eq (box17503_14_gram1250_run8_eq)

private def box17503_14_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1250_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1250_left : Option (Grid 11) := box17503_14_gram1250_leftRows.map Grid.ofRows
private theorem box17503_14_gram1250_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1250_run8 0 0 1 8 (116816701597386) false = box17503_14_gram1250_left := by decide +kernel

private def box17503_14_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1250_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1250_right : Option (Grid 11) := box17503_14_gram1250_rightRows.map Grid.ofRows
private theorem box17503_14_gram1250_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1250_run8 0 0 1 8 (116816701597386) true = box17503_14_gram1250_right := by decide +kernel

private def box17503_14_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1250_left.bind (run row17503Orientation.signs 8 0x906260526081657192717261618061306194608460524081867184906480638051a850a8a0986194608484a19781a08190814081867180316480))).map Grid.toRows)
private def box17503_14_gram1251_run0 : Option (Grid 11) := box17503_14_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1251_run0_eq : (box17503_14_gram1250_left.bind (run row17503Orientation.signs 8 0x906260526081657192717261618061306194608460524081867184906480638051a850a8a0986194608484a19781a08190814081867180316480)) = box17503_14_gram1251_run0 := by decide +kernel

private def box17503_14_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1251_run0.bind (run row17503Orientation.signs 8 0x906260526081657192717261618061306194608460524081867184906480638051a850a8a09861946084))).map Grid.toRows)
private def box17503_14_gram1251_run8 : Option (Grid 11) := box17503_14_gram1251_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1251_run8_eq : (box17503_14_gram1251_run0.bind (run row17503Orientation.signs 8 0x906260526081657192717261618061306194608460524081867184906480638051a850a8a09861946084)) = box17503_14_gram1251_run8 := by decide +kernel

private def box17503_14_gram1251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1251_run8.bind (run row17503Orientation.signs 8 0x9062605260816571927172616180613061946084605240818671))).map Grid.toRows)
private def box17503_14_gram1251_run16 : Option (Grid 11) := box17503_14_gram1251_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1251_run16_eq : (box17503_14_gram1251_run8.bind (run row17503Orientation.signs 8 0x9062605260816571927172616180613061946084605240818671)) = box17503_14_gram1251_run16 := by decide +kernel

private def box17503_14_gram1251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1251_run16.bind (run row17503Orientation.signs 5 0x90626052608165719271))).map Grid.toRows)
private def box17503_14_gram1251_run24 : Option (Grid 11) := box17503_14_gram1251_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1251_run24_eq : (box17503_14_gram1251_run16.bind (run row17503Orientation.signs 5 0x90626052608165719271)) = box17503_14_gram1251_run24 := by decide +kernel

private theorem box17503_14_gram1251_run : box17503_14_gram1250_left.bind (run row17503Orientation.signs 29 0x906260526081657192717261618061306194608460524081867184906480638051a850a8a0986194608484a19781a08190814081867180316480) = box17503_14_gram1251_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x906260526081657192717261618061306194608460524081867184906480638051a850a8a0986194608484a19781a08190814081867180316480 box17503_14_gram1251_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x906260526081657192717261618061306194608460524081867184906480638051a850a8a09861946084 box17503_14_gram1251_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605260816571927172616180613061946084605240818671 box17503_14_gram1251_run16_eq (box17503_14_gram1251_run24_eq)))

def box17503_14_gram1251 : Tree 11 := .close 29 0x906260526081657192717261618061306194608460524081867184906480638051a850a8a0986194608484a19781a08190814081867180316480
private theorem box17503_14_gram1251_checked : box17503_14_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1250_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1251_run (by decide +kernel)

private def box17503_14_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1250_right.bind (run row17503Orientation.signs 8 0x93109062605292a19381608186716571a2512150652061a975a891a851a850a85198a09891a46194608495a3718387a1a981a3819381a081908180316480))).map Grid.toRows)
private def box17503_14_gram1252_run0 : Option (Grid 11) := box17503_14_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1252_run0_eq : (box17503_14_gram1250_right.bind (run row17503Orientation.signs 8 0x93109062605292a19381608186716571a2512150652061a975a891a851a850a85198a09891a46194608495a3718387a1a981a3819381a081908180316480)) = box17503_14_gram1252_run0 := by decide +kernel

private def box17503_14_gram1252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1252_run0.bind (run row17503Orientation.signs 8 0x93109062605292a19381608186716571a2512150652061a975a891a851a850a85198a09891a46194608495a37183))).map Grid.toRows)
private def box17503_14_gram1252_run8 : Option (Grid 11) := box17503_14_gram1252_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1252_run8_eq : (box17503_14_gram1252_run0.bind (run row17503Orientation.signs 8 0x93109062605292a19381608186716571a2512150652061a975a891a851a850a85198a09891a46194608495a37183)) = box17503_14_gram1252_run8 := by decide +kernel

private def box17503_14_gram1252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1252_run8.bind (run row17503Orientation.signs 8 0x93109062605292a19381608186716571a2512150652061a975a891a851a8))).map Grid.toRows)
private def box17503_14_gram1252_run16 : Option (Grid 11) := box17503_14_gram1252_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1252_run16_eq : (box17503_14_gram1252_run8.bind (run row17503Orientation.signs 8 0x93109062605292a19381608186716571a2512150652061a975a891a851a8)) = box17503_14_gram1252_run16 := by decide +kernel

private def box17503_14_gram1252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1252_run16.bind (run row17503Orientation.signs 7 0x93109062605292a1938160818671))).map Grid.toRows)
private def box17503_14_gram1252_run24 : Option (Grid 11) := box17503_14_gram1252_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1252_run24_eq : (box17503_14_gram1252_run16.bind (run row17503Orientation.signs 7 0x93109062605292a1938160818671)) = box17503_14_gram1252_run24 := by decide +kernel

private theorem box17503_14_gram1252_run : box17503_14_gram1250_right.bind (run row17503Orientation.signs 31 0x93109062605292a19381608186716571a2512150652061a975a891a851a850a85198a09891a46194608495a3718387a1a981a3819381a081908180316480) = box17503_14_gram1252_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x93109062605292a19381608186716571a2512150652061a975a891a851a850a85198a09891a46194608495a3718387a1a981a3819381a081908180316480 box17503_14_gram1252_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x93109062605292a19381608186716571a2512150652061a975a891a851a850a85198a09891a46194608495a37183 box17503_14_gram1252_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x93109062605292a19381608186716571a2512150652061a975a891a851a8 box17503_14_gram1252_run16_eq (box17503_14_gram1252_run24_eq)))

def box17503_14_gram1252 : Tree 11 := .close 31 0x93109062605292a19381608186716571a2512150652061a975a891a851a850a85198a09891a46194608495a3718387a1a981a3819381a081908180316480
private theorem box17503_14_gram1252_checked : box17503_14_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1250_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1252_run (by decide +kernel)

def box17503_14_gram1250 : Tree 11 := .split 13 0x867161946480867161946480867161946480605275a861a850a8 1 8 (116816701597386) box17503_14_gram1251 box17503_14_gram1252
private theorem box17503_14_gram1250_checked : box17503_14_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1248_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1250_run box17503_14_gram1250_left_eq box17503_14_gram1250_right_eq box17503_14_gram1251_checked box17503_14_gram1252_checked

def box17503_14_gram1248 : Tree 11 := .split 18 0x8671619464808671619440818490648091a490818671a94191a4619484a1a941a0316480 8 10 (-139024183135517) box17503_14_gram1249 box17503_14_gram1250
private theorem box17503_14_gram1248_checked : box17503_14_gram1248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1247_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1248_run box17503_14_gram1248_left_eq box17503_14_gram1248_right_eq box17503_14_gram1249_checked box17503_14_gram1250_checked

private def box17503_14_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1247_right.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371a941648061a975a891a886a791a46194718387a184a140a1a981a081a0316480))).map Grid.toRows)
private def box17503_14_gram1253_run0 : Option (Grid 11) := box17503_14_gram1253_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1253_run0_eq : (box17503_14_gram1247_right.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371a941648061a975a891a886a791a46194718387a184a140a1a981a081a0316480)) = box17503_14_gram1253_run0 := by decide +kernel

private def box17503_14_gram1253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1253_run0.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371a941648061a975a891a886a791a46194))).map Grid.toRows)
private def box17503_14_gram1253_run8 : Option (Grid 11) := box17503_14_gram1253_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1253_run8_eq : (box17503_14_gram1253_run0.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371a941648061a975a891a886a791a46194)) = box17503_14_gram1253_run8 := by decide +kernel

private def box17503_14_gram1253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1253_run8.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371))).map Grid.toRows)
private def box17503_14_gram1253_run16 : Option (Grid 11) := box17503_14_gram1253_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1253_run16_eq : (box17503_14_gram1253_run8.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371)) = box17503_14_gram1253_run16 := by decide +kernel

private def box17503_14_gram1253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1253_run16.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084))).map Grid.toRows)
private def box17503_14_gram1253_run24 : Option (Grid 11) := box17503_14_gram1253_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1253_run24_eq : (box17503_14_gram1253_run16.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084)) = box17503_14_gram1253_run24 := by decide +kernel

private def box17503_14_gram1253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1253_run24.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_14_gram1253_run32 : Option (Grid 11) := box17503_14_gram1253_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1253_run32_eq : (box17503_14_gram1253_run24.bind (run row17503Orientation.signs 1 0x6052)) = box17503_14_gram1253_run32 := by decide +kernel

private theorem box17503_14_gram1253_run : box17503_14_gram1247_right.bind (run row17503Orientation.signs 33 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371a941648061a975a891a886a791a46194718387a184a140a1a981a081a0316480) = box17503_14_gram1253_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371a941648061a975a891a886a791a46194718387a184a140a1a981a081a0316480 box17503_14_gram1253_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371a941648061a975a891a886a791a46194 box17503_14_gram1253_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371 box17503_14_gram1253_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x6052608186716571618061a9519861946084 box17503_14_gram1253_run24_eq (box17503_14_gram1253_run32_eq))))

def box17503_14_gram1253 : Tree 11 := .close 33 0x6052608186716571618061a9519861946084508495a354a38491938143818671a371a941648061a975a891a886a791a46194718387a184a140a1a981a081a0316480
private theorem box17503_14_gram1253_checked : box17503_14_gram1253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1247_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1253_run (by decide +kernel)

def box17503_14_gram1247 : Tree 11 := .split 13 0x86716194648086716194504343814081849084a1a08190818031 1 10 (163680793849423) box17503_14_gram1248 box17503_14_gram1253
private theorem box17503_14_gram1247_checked : box17503_14_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1246_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1247_run box17503_14_gram1247_left_eq box17503_14_gram1247_right_eq box17503_14_gram1248_checked box17503_14_gram1253_checked

private def box17503_14_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1246_right.bind (run row17503Orientation.signs 8 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a18491a39143919381a081a941803164a975a853a891a886a791a487a1a981a381))).map Grid.toRows)
private def box17503_14_gram1254_run0 : Option (Grid 11) := box17503_14_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1254_run0_eq : (box17503_14_gram1246_right.bind (run row17503Orientation.signs 8 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a18491a39143919381a081a941803164a975a853a891a886a791a487a1a981a381)) = box17503_14_gram1254_run0 := by decide +kernel

private def box17503_14_gram1254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1254_run0.bind (run row17503Orientation.signs 8 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a18491a39143919381a081a941803164a9))).map Grid.toRows)
private def box17503_14_gram1254_run8 : Option (Grid 11) := box17503_14_gram1254_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1254_run8_eq : (box17503_14_gram1254_run0.bind (run row17503Orientation.signs 8 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a18491a39143919381a081a941803164a9)) = box17503_14_gram1254_run8 := by decide +kernel

private def box17503_14_gram1254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1254_run8.bind (run row17503Orientation.signs 8 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a1))).map Grid.toRows)
private def box17503_14_gram1254_run16 : Option (Grid 11) := box17503_14_gram1254_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1254_run16_eq : (box17503_14_gram1254_run8.bind (run row17503Orientation.signs 8 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a1)) = box17503_14_gram1254_run16 := by decide +kernel

private def box17503_14_gram1254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1254_run16.bind (run row17503Orientation.signs 8 0x60526081867165718031652081a961a95198))).map Grid.toRows)
private def box17503_14_gram1254_run24 : Option (Grid 11) := box17503_14_gram1254_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1254_run24_eq : (box17503_14_gram1254_run16.bind (run row17503Orientation.signs 8 0x60526081867165718031652081a961a95198)) = box17503_14_gram1254_run24 := by decide +kernel

private def box17503_14_gram1254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1254_run24.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_14_gram1254_run32 : Option (Grid 11) := box17503_14_gram1254_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1254_run32_eq : (box17503_14_gram1254_run24.bind (run row17503Orientation.signs 1 0x6052)) = box17503_14_gram1254_run32 := by decide +kernel

private theorem box17503_14_gram1254_run : box17503_14_gram1246_right.bind (run row17503Orientation.signs 33 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a18491a39143919381a081a941803164a975a853a891a886a791a487a1a981a381) = box17503_14_gram1254_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a18491a39143919381a081a941803164a975a853a891a886a791a487a1a981a381 box17503_14_gram1254_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a18491a39143919381a081a941803164a9 box17503_14_gram1254_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a1 box17503_14_gram1254_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x60526081867165718031652081a961a95198 box17503_14_gram1254_run24_eq (box17503_14_gram1254_run32_eq))))

def box17503_14_gram1254 : Tree 11 := .close 33 0x60526081867165718031652081a961a9519891a461946084508495a354a3718340a18491a39143919381a081a941803164a975a853a891a886a791a487a1a981a381
private theorem box17503_14_gram1254_checked : box17503_14_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1246_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1254_run (by decide +kernel)

def box17503_14_gram1246 : Tree 11 := .split 12 0x64a954a1a941903191a451a453a891a851a8718387a1a981 1 8 (128795131357800) box17503_14_gram1247 box17503_14_gram1254
theorem box17503_14_gram1246_checked : box17503_14_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1245_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1246_run box17503_14_gram1246_left_eq box17503_14_gram1246_right_eq box17503_14_gram1247_checked box17503_14_gram1254_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
