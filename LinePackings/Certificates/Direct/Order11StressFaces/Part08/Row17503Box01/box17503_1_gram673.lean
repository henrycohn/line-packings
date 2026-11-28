module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram673_run : box17503_1_gram672_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram672_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram672_left

private def box17503_1_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram672_left 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram673_left : Option (Grid 11) := box17503_1_gram673_leftRows.map Grid.ofRows
private theorem box17503_1_gram673_left_eq : splitChild? row17503Orientation.signs box17503_1_gram672_left 0 0 1 8 (170019590148610) false = box17503_1_gram673_left := by decide +kernel

private def box17503_1_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram672_left 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram673_right : Option (Grid 11) := box17503_1_gram673_rightRows.map Grid.ofRows
private theorem box17503_1_gram673_right_eq : splitChild? row17503Orientation.signs box17503_1_gram672_left 0 0 1 8 (170019590148610) true = box17503_1_gram673_right := by decide +kernel

private def box17503_1_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram673_left.bind (run row17503Orientation.signs 6 0x938191839381918393818031))).map Grid.toRows)
private def box17503_1_gram674_run0 : Option (Grid 11) := box17503_1_gram674_run0Rows.map Grid.ofRows
private theorem box17503_1_gram674_run0_eq : (box17503_1_gram673_left.bind (run row17503Orientation.signs 6 0x938191839381918393818031)) = box17503_1_gram674_run0 := by decide +kernel

private theorem box17503_1_gram674_run : box17503_1_gram673_left.bind (run row17503Orientation.signs 6 0x938191839381918393818031) = box17503_1_gram674_run0 :=
  box17503_1_gram674_run0_eq

private def box17503_1_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram674_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram674_left : Option (Grid 11) := box17503_1_gram674_leftRows.map Grid.ofRows
private theorem box17503_1_gram674_left_eq : splitChild? row17503Orientation.signs box17503_1_gram674_run0 0 0 1 10 (130282393000512) false = box17503_1_gram674_left := by decide +kernel

private def box17503_1_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram674_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram674_right : Option (Grid 11) := box17503_1_gram674_rightRows.map Grid.ofRows
private theorem box17503_1_gram674_right_eq : splitChild? row17503Orientation.signs box17503_1_gram674_run0 0 0 1 10 (130282393000512) true = box17503_1_gram674_right := by decide +kernel

private def box17503_1_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram674_left.bind (run row17503Orientation.signs 5 0x54a1438151a884a1a371))).map Grid.toRows)
private def box17503_1_gram675_run0 : Option (Grid 11) := box17503_1_gram675_run0Rows.map Grid.ofRows
private theorem box17503_1_gram675_run0_eq : (box17503_1_gram674_left.bind (run row17503Orientation.signs 5 0x54a1438151a884a1a371)) = box17503_1_gram675_run0 := by decide +kernel

private theorem box17503_1_gram675_run : box17503_1_gram674_left.bind (run row17503Orientation.signs 5 0x54a1438151a884a1a371) = box17503_1_gram675_run0 :=
  box17503_1_gram675_run0_eq

private def box17503_1_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram675_run0 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram675_left : Option (Grid 11) := box17503_1_gram675_leftRows.map Grid.ofRows
private theorem box17503_1_gram675_left_eq : splitChild? row17503Orientation.signs box17503_1_gram675_run0 0 0 8 10 (-78446336151048) false = box17503_1_gram675_left := by decide +kernel

private def box17503_1_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram675_run0 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram675_right : Option (Grid 11) := box17503_1_gram675_rightRows.map Grid.ofRows
private theorem box17503_1_gram675_right_eq : splitChild? row17503Orientation.signs box17503_1_gram675_run0 0 0 8 10 (-78446336151048) true = box17503_1_gram675_right := by decide +kernel

private def box17503_1_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram675_left.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a98571a474539543504375a154a143814081a251a03175a853a851a884a1a381a081))).map Grid.toRows)
private def box17503_1_gram676_run0 : Option (Grid 11) := box17503_1_gram676_run0Rows.map Grid.ofRows
private theorem box17503_1_gram676_run0_eq : (box17503_1_gram675_left.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a98571a474539543504375a154a143814081a251a03175a853a851a884a1a381a081)) = box17503_1_gram676_run0 := by decide +kernel

private def box17503_1_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram676_run0.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a98571a474539543504375a154a143814081))).map Grid.toRows)
private def box17503_1_gram676_run8 : Option (Grid 11) := box17503_1_gram676_run8Rows.map Grid.ofRows
private theorem box17503_1_gram676_run8_eq : (box17503_1_gram676_run0.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a98571a474539543504375a154a143814081)) = box17503_1_gram676_run8 := by decide +kernel

private def box17503_1_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram676_run8.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a985))).map Grid.toRows)
private def box17503_1_gram676_run16 : Option (Grid 11) := box17503_1_gram676_run16Rows.map Grid.ofRows
private theorem box17503_1_gram676_run16_eq : (box17503_1_gram676_run8.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a985)) = box17503_1_gram676_run16 := by decide +kernel

private def box17503_1_gram676_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram676_run16.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a1))).map Grid.toRows)
private def box17503_1_gram676_run24 : Option (Grid 11) := box17503_1_gram676_run24Rows.map Grid.ofRows
private theorem box17503_1_gram676_run24_eq : (box17503_1_gram676_run16.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a1)) = box17503_1_gram676_run24 := by decide +kernel

private def box17503_1_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram676_run24.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371))).map Grid.toRows)
private def box17503_1_gram676_run32 : Option (Grid 11) := box17503_1_gram676_run32Rows.map Grid.ofRows
private theorem box17503_1_gram676_run32_eq : (box17503_1_gram676_run24.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371)) = box17503_1_gram676_run32 := by decide +kernel

private def box17503_1_gram676_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram676_run32.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a8))).map Grid.toRows)
private def box17503_1_gram676_run40 : Option (Grid 11) := box17503_1_gram676_run40Rows.map Grid.ofRows
private theorem box17503_1_gram676_run40_eq : (box17503_1_gram676_run32.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a8)) = box17503_1_gram676_run40 := by decide +kernel

private def box17503_1_gram676_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram676_run40.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543))).map Grid.toRows)
private def box17503_1_gram676_run48 : Option (Grid 11) := box17503_1_gram676_run48Rows.map Grid.ofRows
private theorem box17503_1_gram676_run48_eq : (box17503_1_gram676_run40.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543)) = box17503_1_gram676_run48 := by decide +kernel

private def box17503_1_gram676_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram676_run48.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4))).map Grid.toRows)
private def box17503_1_gram676_run56 : Option (Grid 11) := box17503_1_gram676_run56Rows.map Grid.ofRows
private theorem box17503_1_gram676_run56_eq : (box17503_1_gram676_run48.bind (run row17503Orientation.signs 8 0x9052504292a1a291a9819031a92191a842969276a98597a491a4)) = box17503_1_gram676_run56 := by decide +kernel

private def box17503_1_gram676_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram676_run56.bind (run row17503Orientation.signs 5 0x9052504292a1a291a981))).map Grid.toRows)
private def box17503_1_gram676_run64 : Option (Grid 11) := box17503_1_gram676_run64Rows.map Grid.ofRows
private theorem box17503_1_gram676_run64_eq : (box17503_1_gram676_run56.bind (run row17503Orientation.signs 5 0x9052504292a1a291a981)) = box17503_1_gram676_run64 := by decide +kernel

private theorem box17503_1_gram676_run : box17503_1_gram675_left.bind (run row17503Orientation.signs 69 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a98571a474539543504375a154a143814081a251a03175a853a851a884a1a381a081) = box17503_1_gram676_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a98571a474539543504375a154a143814081a251a03175a853a851a884a1a381a081 box17503_1_gram676_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a98571a474539543504375a154a143814081 box17503_1_gram676_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a985 box17503_1_gram676_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a1 box17503_1_gram676_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371 box17503_1_gram676_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a8 box17503_1_gram676_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543 box17503_1_gram676_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x9052504292a1a291a9819031a92191a842969276a98597a491a4 box17503_1_gram676_run56_eq (box17503_1_gram676_run64_eq))))))))

def box17503_1_gram676 : Tree 11 := .close 69 0x9052504292a1a291a9819031a92191a842969276a98597a491a4954392a1a981938191a8a98591a49543938191a8a98591a495439381725175a853a891a864a7a985954374a19381a371873153a891a8a98591a471a4954387a174a19381a371425191a850a887a5a98571a474539543504375a154a143814081a251a03175a853a851a884a1a381a081
private theorem box17503_1_gram676_checked : box17503_1_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram675_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram676_run (by decide +kernel)

private def box17503_1_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram675_right.bind (run row17503Orientation.signs 8 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a28597a487a174a1a37182a071a474a154a1a0817451a25175a851a887a3a083a381))).map Grid.toRows)
private def box17503_1_gram677_run0 : Option (Grid 11) := box17503_1_gram677_run0Rows.map Grid.ofRows
private theorem box17503_1_gram677_run0_eq : (box17503_1_gram675_right.bind (run row17503Orientation.signs 8 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a28597a487a174a1a37182a071a474a154a1a0817451a25175a851a887a3a083a381)) = box17503_1_gram677_run0 := by decide +kernel

private def box17503_1_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram677_run0.bind (run row17503Orientation.signs 8 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a28597a487a174a1a37182a071a474a154a1))).map Grid.toRows)
private def box17503_1_gram677_run8 : Option (Grid 11) := box17503_1_gram677_run8Rows.map Grid.ofRows
private theorem box17503_1_gram677_run8_eq : (box17503_1_gram677_run0.bind (run row17503Orientation.signs 8 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a28597a487a174a1a37182a071a474a154a1)) = box17503_1_gram677_run8 := by decide +kernel

private def box17503_1_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram677_run8.bind (run row17503Orientation.signs 8 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a285))).map Grid.toRows)
private def box17503_1_gram677_run16 : Option (Grid 11) := box17503_1_gram677_run16Rows.map Grid.ofRows
private theorem box17503_1_gram677_run16_eq : (box17503_1_gram677_run8.bind (run row17503Orientation.signs 8 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a285)) = box17503_1_gram677_run16 := by decide +kernel

private def box17503_1_gram677_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram677_run16.bind (run row17503Orientation.signs 8 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a1))).map Grid.toRows)
private def box17503_1_gram677_run24 : Option (Grid 11) := box17503_1_gram677_run24Rows.map Grid.ofRows
private theorem box17503_1_gram677_run24_eq : (box17503_1_gram677_run16.bind (run row17503Orientation.signs 8 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a1)) = box17503_1_gram677_run24 := by decide +kernel

private def box17503_1_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram677_run24.bind (run row17503Orientation.signs 8 0x21a721977296927692a19781a94191a2a974))).map Grid.toRows)
private def box17503_1_gram677_run32 : Option (Grid 11) := box17503_1_gram677_run32Rows.map Grid.ofRows
private theorem box17503_1_gram677_run32_eq : (box17503_1_gram677_run24.bind (run row17503Orientation.signs 8 0x21a721977296927692a19781a94191a2a974)) = box17503_1_gram677_run32 := by decide +kernel

private def box17503_1_gram677_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram677_run32.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_1_gram677_run40 : Option (Grid 11) := box17503_1_gram677_run40Rows.map Grid.ofRows
private theorem box17503_1_gram677_run40_eq : (box17503_1_gram677_run32.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_1_gram677_run40 := by decide +kernel

private theorem box17503_1_gram677_run : box17503_1_gram675_right.bind (run row17503Orientation.signs 41 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a28597a487a174a1a37182a071a474a154a1a0817451a25175a851a887a3a083a381) = box17503_1_gram677_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a28597a487a174a1a37182a071a474a154a1a0817451a25175a851a887a3a083a381 box17503_1_gram677_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a28597a487a174a1a37182a071a474a154a1 box17503_1_gram677_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a285 box17503_1_gram677_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a1 box17503_1_gram677_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x21a721977296927692a19781a94191a2a974 box17503_1_gram677_run32_eq (box17503_1_gram677_run40_eq)))))

def box17503_1_gram677 : Tree 11 := .close 41 0x21a721977296927692a19781a94191a2a974976272a121a072969276a285928572a182a021a0a2859543873182a053a8a28597a487a174a1a37182a071a474a154a1a0817451a25175a851a887a3a083a381
private theorem box17503_1_gram677_checked : box17503_1_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram675_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram677_run (by decide +kernel)

def box17503_1_gram675 : Tree 11 := .split 5 0x54a1438151a884a1a371 8 10 (-78446336151048) box17503_1_gram676 box17503_1_gram677
private theorem box17503_1_gram675_checked : box17503_1_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram674_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram675_run box17503_1_gram675_left_eq box17503_1_gram675_right_eq box17503_1_gram676_checked box17503_1_gram677_checked

private def box17503_1_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram674_right.bind (run row17503Orientation.signs 6 0x938191a451a440a1a081a371))).map Grid.toRows)
private def box17503_1_gram678_run0 : Option (Grid 11) := box17503_1_gram678_run0Rows.map Grid.ofRows
private theorem box17503_1_gram678_run0_eq : (box17503_1_gram674_right.bind (run row17503Orientation.signs 6 0x938191a451a440a1a081a371)) = box17503_1_gram678_run0 := by decide +kernel

private theorem box17503_1_gram678_run : box17503_1_gram674_right.bind (run row17503Orientation.signs 6 0x938191a451a440a1a081a371) = box17503_1_gram678_run0 :=
  box17503_1_gram678_run0_eq

private def box17503_1_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram678_run0 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram678_left : Option (Grid 11) := box17503_1_gram678_leftRows.map Grid.ofRows
private theorem box17503_1_gram678_left_eq : splitChild? row17503Orientation.signs box17503_1_gram678_run0 0 0 8 10 (-78446336151048) false = box17503_1_gram678_left := by decide +kernel

private def box17503_1_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram678_run0 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram678_right : Option (Grid 11) := box17503_1_gram678_rightRows.map Grid.ofRows
private theorem box17503_1_gram678_right_eq : splitChild? row17503Orientation.signs box17503_1_gram678_run0 0 0 8 10 (-78446336151048) true = box17503_1_gram678_right := by decide +kernel

private def box17503_1_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram678_left.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a19381745191a850a8a9859543504375a154a193814381a25175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_1_gram679_run0 : Option (Grid 11) := box17503_1_gram679_run0Rows.map Grid.ofRows
private theorem box17503_1_gram679_run0_eq : (box17503_1_gram678_left.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a19381745191a850a8a9859543504375a154a193814381a25175a853a891a851a884a1a381)) = box17503_1_gram679_run0 := by decide +kernel

private def box17503_1_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram679_run0.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a19381745191a850a8a9859543504375a154a19381))).map Grid.toRows)
private def box17503_1_gram679_run8 : Option (Grid 11) := box17503_1_gram679_run8Rows.map Grid.ofRows
private theorem box17503_1_gram679_run8_eq : (box17503_1_gram679_run0.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a19381745191a850a8a9859543504375a154a19381)) = box17503_1_gram679_run8 := by decide +kernel

private def box17503_1_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram679_run8.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a193817451))).map Grid.toRows)
private def box17503_1_gram679_run16 : Option (Grid 11) := box17503_1_gram679_run16Rows.map Grid.ofRows
private theorem box17503_1_gram679_run16_eq : (box17503_1_gram679_run8.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a193817451)) = box17503_1_gram679_run16 := by decide +kernel

private def box17503_1_gram679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram679_run16.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543))).map Grid.toRows)
private def box17503_1_gram679_run24 : Option (Grid 11) := box17503_1_gram679_run24Rows.map Grid.ofRows
private theorem box17503_1_gram679_run24_eq : (box17503_1_gram679_run16.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543)) = box17503_1_gram679_run24 := by decide +kernel

private def box17503_1_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram679_run24.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a1))).map Grid.toRows)
private def box17503_1_gram679_run32 : Option (Grid 11) := box17503_1_gram679_run32Rows.map Grid.ofRows
private theorem box17503_1_gram679_run32_eq : (box17503_1_gram679_run24.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a1)) = box17503_1_gram679_run32 := by decide +kernel

private def box17503_1_gram679_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram679_run32.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a9419031))).map Grid.toRows)
private def box17503_1_gram679_run40 : Option (Grid 11) := box17503_1_gram679_run40Rows.map Grid.ofRows
private theorem box17503_1_gram679_run40_eq : (box17503_1_gram679_run32.bind (run row17503Orientation.signs 8 0x921021a92197927691a4905297a19271a9419031)) = box17503_1_gram679_run40 := by decide +kernel

private def box17503_1_gram679_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram679_run40.bind (run row17503Orientation.signs 2 0x921021a9))).map Grid.toRows)
private def box17503_1_gram679_run48 : Option (Grid 11) := box17503_1_gram679_run48Rows.map Grid.ofRows
private theorem box17503_1_gram679_run48_eq : (box17503_1_gram679_run40.bind (run row17503Orientation.signs 2 0x921021a9)) = box17503_1_gram679_run48 := by decide +kernel

private theorem box17503_1_gram679_run : box17503_1_gram678_left.bind (run row17503Orientation.signs 50 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a19381745191a850a8a9859543504375a154a193814381a25175a853a891a851a884a1a381) = box17503_1_gram679_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a19381745191a850a8a9859543504375a154a193814381a25175a853a891a851a884a1a381 box17503_1_gram679_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a19381745191a850a8a9859543504375a154a19381 box17503_1_gram679_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a193817451 box17503_1_gram679_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543 box17503_1_gram679_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a1 box17503_1_gram679_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x921021a92197927691a4905297a19271a9419031 box17503_1_gram679_run40_eq (box17503_1_gram679_run48_eq))))))

def box17503_1_gram679 : Tree 11 := .close 50 0x921021a92197927691a4905297a19271a941903195a891a872969276a98591a497a192a17251a94195a891a8a98591a471a49543a9819381a98591a4954374a19381745191a850a8a9859543504375a154a193814381a25175a853a891a851a884a1a381
private theorem box17503_1_gram679_checked : box17503_1_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram678_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram679_run (by decide +kernel)

private def box17503_1_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram678_right.bind (run row17503Orientation.signs 8 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981938191a891a4a9859543938191a4a9859543504354a14381a25153a851a884a1))).map Grid.toRows)
private def box17503_1_gram680_run0 : Option (Grid 11) := box17503_1_gram680_run0Rows.map Grid.ofRows
private theorem box17503_1_gram680_run0_eq : (box17503_1_gram678_right.bind (run row17503Orientation.signs 8 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981938191a891a4a9859543938191a4a9859543504354a14381a25153a851a884a1)) = box17503_1_gram680_run0 := by decide +kernel

private def box17503_1_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram680_run0.bind (run row17503Orientation.signs 8 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981938191a891a4a9859543938191a4a985))).map Grid.toRows)
private def box17503_1_gram680_run8 : Option (Grid 11) := box17503_1_gram680_run8Rows.map Grid.ofRows
private theorem box17503_1_gram680_run8_eq : (box17503_1_gram680_run0.bind (run row17503Orientation.signs 8 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981938191a891a4a9859543938191a4a985)) = box17503_1_gram680_run8 := by decide +kernel

private def box17503_1_gram680_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram680_run8.bind (run row17503Orientation.signs 8 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981))).map Grid.toRows)
private def box17503_1_gram680_run16 : Option (Grid 11) := box17503_1_gram680_run16Rows.map Grid.ofRows
private theorem box17503_1_gram680_run16_eq : (box17503_1_gram680_run8.bind (run row17503Orientation.signs 8 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981)) = box17503_1_gram680_run16 := by decide +kernel

private def box17503_1_gram680_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram680_run16.bind (run row17503Orientation.signs 8 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981))).map Grid.toRows)
private def box17503_1_gram680_run24 : Option (Grid 11) := box17503_1_gram680_run24Rows.map Grid.ofRows
private theorem box17503_1_gram680_run24_eq : (box17503_1_gram680_run16.bind (run row17503Orientation.signs 8 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981)) = box17503_1_gram680_run24 := by decide +kernel

private def box17503_1_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram680_run24.bind (run row17503Orientation.signs 6 0x3190913090529271903195a8))).map Grid.toRows)
private def box17503_1_gram680_run32 : Option (Grid 11) := box17503_1_gram680_run32Rows.map Grid.ofRows
private theorem box17503_1_gram680_run32_eq : (box17503_1_gram680_run24.bind (run row17503Orientation.signs 6 0x3190913090529271903195a8)) = box17503_1_gram680_run32 := by decide +kernel

private theorem box17503_1_gram680_run : box17503_1_gram678_right.bind (run row17503Orientation.signs 38 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981938191a891a4a9859543938191a4a9859543504354a14381a25153a851a884a1) = box17503_1_gram680_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981938191a891a4a9859543938191a4a9859543504354a14381a25153a851a884a1 box17503_1_gram680_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981938191a891a4a9859543938191a4a985 box17503_1_gram680_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981 box17503_1_gram680_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981 box17503_1_gram680_run24_eq (box17503_1_gram680_run32_eq))))

def box17503_1_gram680 : Tree 11 := .close 38 0x3190913090529271903195a850a8729691a4a08397a192a1a391a981938191a8a98591a495a8a9859543a981938191a891a4a9859543938191a4a9859543504354a14381a25153a851a884a1
private theorem box17503_1_gram680_checked : box17503_1_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram678_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram680_run (by decide +kernel)

def box17503_1_gram678 : Tree 11 := .split 6 0x938191a451a440a1a081a371 8 10 (-78446336151048) box17503_1_gram679 box17503_1_gram680
private theorem box17503_1_gram678_checked : box17503_1_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram674_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram678_run box17503_1_gram678_left_eq box17503_1_gram678_right_eq box17503_1_gram679_checked box17503_1_gram680_checked

def box17503_1_gram674 : Tree 11 := .split 6 0x938191839381918393818031 1 10 (130282393000512) box17503_1_gram675 box17503_1_gram678
private theorem box17503_1_gram674_checked : box17503_1_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram673_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram674_run box17503_1_gram674_left_eq box17503_1_gram674_right_eq box17503_1_gram675_checked box17503_1_gram678_checked

private def box17503_1_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram673_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_1_gram681_run0 : Option (Grid 11) := box17503_1_gram681_run0Rows.map Grid.ofRows
private theorem box17503_1_gram681_run0_eq : (box17503_1_gram673_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_1_gram681_run0 := by decide +kernel

private theorem box17503_1_gram681_run : box17503_1_gram673_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_1_gram681_run0 :=
  box17503_1_gram681_run0_eq

private def box17503_1_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram681_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram681_left : Option (Grid 11) := box17503_1_gram681_leftRows.map Grid.ofRows
private theorem box17503_1_gram681_left_eq : splitChild? row17503Orientation.signs box17503_1_gram681_run0 0 0 1 10 (130282393000512) false = box17503_1_gram681_left := by decide +kernel

private def box17503_1_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram681_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram681_right : Option (Grid 11) := box17503_1_gram681_rightRows.map Grid.ofRows
private theorem box17503_1_gram681_right_eq : splitChild? row17503Orientation.signs box17503_1_gram681_run0 0 0 1 10 (130282393000512) true = box17503_1_gram681_right := by decide +kernel

private def box17503_1_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram681_left.bind (run row17503Orientation.signs 4 0x54a151a840a1a371))).map Grid.toRows)
private def box17503_1_gram682_run0 : Option (Grid 11) := box17503_1_gram682_run0Rows.map Grid.ofRows
private theorem box17503_1_gram682_run0_eq : (box17503_1_gram681_left.bind (run row17503Orientation.signs 4 0x54a151a840a1a371)) = box17503_1_gram682_run0 := by decide +kernel

private theorem box17503_1_gram682_run : box17503_1_gram681_left.bind (run row17503Orientation.signs 4 0x54a151a840a1a371) = box17503_1_gram682_run0 :=
  box17503_1_gram682_run0_eq

private def box17503_1_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram682_run0 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram682_left : Option (Grid 11) := box17503_1_gram682_leftRows.map Grid.ofRows
private theorem box17503_1_gram682_left_eq : splitChild? row17503Orientation.signs box17503_1_gram682_run0 0 0 8 10 (-78446336151048) false = box17503_1_gram682_left := by decide +kernel

private def box17503_1_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram682_run0 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram682_right : Option (Grid 11) := box17503_1_gram682_rightRows.map Grid.ofRows
private theorem box17503_1_gram682_right_eq : splitChild? row17503Orientation.signs box17503_1_gram682_run0 0 0 8 10 (-78446336151048) true = box17503_1_gram682_right := by decide +kernel

private def box17503_1_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram682_left.bind (run row17503Orientation.signs 8 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a98591a495a850a8a9859543504354a193814381a251a94153a891a851a884a1a081))).map Grid.toRows)
private def box17503_1_gram683_run0 : Option (Grid 11) := box17503_1_gram683_run0Rows.map Grid.ofRows
private theorem box17503_1_gram683_run0_eq : (box17503_1_gram682_left.bind (run row17503Orientation.signs 8 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a98591a495a850a8a9859543504354a193814381a251a94153a891a851a884a1a081)) = box17503_1_gram683_run0 := by decide +kernel

private def box17503_1_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram683_run0.bind (run row17503Orientation.signs 8 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a98591a495a850a8a9859543504354a19381))).map Grid.toRows)
private def box17503_1_gram683_run8 : Option (Grid 11) := box17503_1_gram683_run8Rows.map Grid.ofRows
private theorem box17503_1_gram683_run8_eq : (box17503_1_gram683_run0.bind (run row17503Orientation.signs 8 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a98591a495a850a8a9859543504354a19381)) = box17503_1_gram683_run8 := by decide +kernel

private def box17503_1_gram683_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram683_run8.bind (run row17503Orientation.signs 8 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a985))).map Grid.toRows)
private def box17503_1_gram683_run16 : Option (Grid 11) := box17503_1_gram683_run16Rows.map Grid.ofRows
private theorem box17503_1_gram683_run16_eq : (box17503_1_gram683_run8.bind (run row17503Orientation.signs 8 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a985)) = box17503_1_gram683_run16 := by decide +kernel

private def box17503_1_gram683_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram683_run16.bind (run row17503Orientation.signs 6 0x905292a1a271903195a893a8))).map Grid.toRows)
private def box17503_1_gram683_run24 : Option (Grid 11) := box17503_1_gram683_run24Rows.map Grid.ofRows
private theorem box17503_1_gram683_run24_eq : (box17503_1_gram683_run16.bind (run row17503Orientation.signs 6 0x905292a1a271903195a893a8)) = box17503_1_gram683_run24 := by decide +kernel

private theorem box17503_1_gram683_run : box17503_1_gram682_left.bind (run row17503Orientation.signs 30 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a98591a495a850a8a9859543504354a193814381a251a94153a891a851a884a1a081) = box17503_1_gram683_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a98591a495a850a8a9859543504354a193814381a251a94153a891a851a884a1a081 box17503_1_gram683_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a98591a495a850a8a9859543504354a19381 box17503_1_gram683_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a985 box17503_1_gram683_run16_eq (box17503_1_gram683_run24_eq)))

def box17503_1_gram683 : Tree 11 := .close 30 0x905292a1a271903195a893a8729691a497a192a1a391a94191a8a98591a495a850a8a9859543504354a193814381a251a94153a891a851a884a1a081
private theorem box17503_1_gram683_checked : box17503_1_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram682_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram683_run (by decide +kernel)

private def box17503_1_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram682_right.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a49543504375a174a154a1938143817451a251a94175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_1_gram684_run0 : Option (Grid 11) := box17503_1_gram684_run0Rows.map Grid.ofRows
private theorem box17503_1_gram684_run0_eq : (box17503_1_gram682_right.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a49543504375a174a154a1938143817451a251a94175a853a891a851a884a1a381)) = box17503_1_gram684_run0 := by decide +kernel

private def box17503_1_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram684_run0.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a49543504375a174a154a1938143817451))).map Grid.toRows)
private def box17503_1_gram684_run8 : Option (Grid 11) := box17503_1_gram684_run8Rows.map Grid.ofRows
private theorem box17503_1_gram684_run8_eq : (box17503_1_gram684_run0.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a49543504375a174a154a1938143817451)) = box17503_1_gram684_run8 := by decide +kernel

private def box17503_1_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram684_run8.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a4))).map Grid.toRows)
private def box17503_1_gram684_run16 : Option (Grid 11) := box17503_1_gram684_run16Rows.map Grid.ofRows
private theorem box17503_1_gram684_run16_eq : (box17503_1_gram684_run8.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a4)) = box17503_1_gram684_run16 := by decide +kernel

private def box17503_1_gram684_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram684_run16.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4))).map Grid.toRows)
private def box17503_1_gram684_run24 : Option (Grid 11) := box17503_1_gram684_run24Rows.map Grid.ofRows
private theorem box17503_1_gram684_run24_eq : (box17503_1_gram684_run16.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4)) = box17503_1_gram684_run24 := by decide +kernel

private def box17503_1_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram684_run24.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a4))).map Grid.toRows)
private def box17503_1_gram684_run32 : Option (Grid 11) := box17503_1_gram684_run32Rows.map Grid.ofRows
private theorem box17503_1_gram684_run32_eq : (box17503_1_gram684_run24.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a4)) = box17503_1_gram684_run32 := by decide +kernel

private def box17503_1_gram684_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram684_run32.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1))).map Grid.toRows)
private def box17503_1_gram684_run40 : Option (Grid 11) := box17503_1_gram684_run40Rows.map Grid.ofRows
private theorem box17503_1_gram684_run40_eq : (box17503_1_gram684_run32.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1)) = box17503_1_gram684_run40 := by decide +kernel

private def box17503_1_gram684_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram684_run40.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8))).map Grid.toRows)
private def box17503_1_gram684_run48 : Option (Grid 11) := box17503_1_gram684_run48Rows.map Grid.ofRows
private theorem box17503_1_gram684_run48_eq : (box17503_1_gram684_run40.bind (run row17503Orientation.signs 8 0x90319321913021309310321093a891a8)) = box17503_1_gram684_run48 := by decide +kernel

private theorem box17503_1_gram684_run : box17503_1_gram682_right.bind (run row17503Orientation.signs 56 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a49543504375a174a154a1938143817451a251a94175a853a891a851a884a1a381) = box17503_1_gram684_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a49543504375a174a154a1938143817451a251a94175a853a891a851a884a1a381 box17503_1_gram684_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a49543504375a174a154a1938143817451 box17503_1_gram684_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a4 box17503_1_gram684_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4 box17503_1_gram684_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a4 box17503_1_gram684_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1 box17503_1_gram684_run40_eq (box17503_1_gram684_run48_eq))))))

def box17503_1_gram684 : Tree 11 := .close 56 0x90319321913021309310321093a891a8219772969276a98591a4905297a192a1a941903195a893a891a89276a98597a491a495439381a94153a891a8a98591a4954374a1a371725193a850a8a98571a49543504375a174a154a1938143817451a251a94175a853a891a851a884a1a381
private theorem box17503_1_gram684_checked : box17503_1_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram682_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram684_run (by decide +kernel)

def box17503_1_gram682 : Tree 11 := .split 4 0x54a151a840a1a371 8 10 (-78446336151048) box17503_1_gram683 box17503_1_gram684
private theorem box17503_1_gram682_checked : box17503_1_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram681_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram682_run box17503_1_gram682_left_eq box17503_1_gram682_right_eq box17503_1_gram683_checked box17503_1_gram684_checked

private def box17503_1_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram681_right.bind (run row17503Orientation.signs 8 0x9543504354a19381438153a891a851a891a451a484a140a1a081a371))).map Grid.toRows)
private def box17503_1_gram685_run0 : Option (Grid 11) := box17503_1_gram685_run0Rows.map Grid.ofRows
private theorem box17503_1_gram685_run0_eq : (box17503_1_gram681_right.bind (run row17503Orientation.signs 8 0x9543504354a19381438153a891a851a891a451a484a140a1a081a371)) = box17503_1_gram685_run0 := by decide +kernel

private def box17503_1_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram685_run0.bind (run row17503Orientation.signs 6 0x9543504354a19381438153a8))).map Grid.toRows)
private def box17503_1_gram685_run8 : Option (Grid 11) := box17503_1_gram685_run8Rows.map Grid.ofRows
private theorem box17503_1_gram685_run8_eq : (box17503_1_gram685_run0.bind (run row17503Orientation.signs 6 0x9543504354a19381438153a8)) = box17503_1_gram685_run8 := by decide +kernel

private theorem box17503_1_gram685_run : box17503_1_gram681_right.bind (run row17503Orientation.signs 14 0x9543504354a19381438153a891a851a891a451a484a140a1a081a371) = box17503_1_gram685_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9543504354a19381438153a891a851a891a451a484a140a1a081a371 box17503_1_gram685_run0_eq (box17503_1_gram685_run8_eq)

private def box17503_1_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram685_run8 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram685_left : Option (Grid 11) := box17503_1_gram685_leftRows.map Grid.ofRows
private theorem box17503_1_gram685_left_eq : splitChild? row17503Orientation.signs box17503_1_gram685_run8 0 0 8 10 (-78446336151048) false = box17503_1_gram685_left := by decide +kernel

private def box17503_1_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram685_run8 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram685_right : Option (Grid 11) := box17503_1_gram685_rightRows.map Grid.ofRows
private theorem box17503_1_gram685_right_eq : splitChild? row17503Orientation.signs box17503_1_gram685_run8 0 0 8 10 (-78446336151048) true = box17503_1_gram685_right := by decide +kernel

private def box17503_1_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram685_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a891a8a98591a4954393814381a251a94153a891a851a8a98584a1))).map Grid.toRows)
private def box17503_1_gram686_run0 : Option (Grid 11) := box17503_1_gram686_run0Rows.map Grid.ofRows
private theorem box17503_1_gram686_run0_eq : (box17503_1_gram685_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a891a8a98591a4954393814381a251a94153a891a851a8a98584a1)) = box17503_1_gram686_run0 := by decide +kernel

private def box17503_1_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram686_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a891a8a98591a495439381))).map Grid.toRows)
private def box17503_1_gram686_run8 : Option (Grid 11) := box17503_1_gram686_run8Rows.map Grid.ofRows
private theorem box17503_1_gram686_run8_eq : (box17503_1_gram686_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a891a8a98591a495439381)) = box17503_1_gram686_run8 := by decide +kernel

private def box17503_1_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram686_run8.bind (run row17503Orientation.signs 6 0x931093a891a4905292a1a391))).map Grid.toRows)
private def box17503_1_gram686_run16 : Option (Grid 11) := box17503_1_gram686_run16Rows.map Grid.ofRows
private theorem box17503_1_gram686_run16_eq : (box17503_1_gram686_run8.bind (run row17503Orientation.signs 6 0x931093a891a4905292a1a391)) = box17503_1_gram686_run16 := by decide +kernel

private theorem box17503_1_gram686_run : box17503_1_gram685_left.bind (run row17503Orientation.signs 22 0x931093a891a4905292a1a391a941903195a891a8a98591a4954393814381a251a94153a891a851a8a98584a1) = box17503_1_gram686_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x931093a891a4905292a1a391a941903195a891a8a98591a4954393814381a251a94153a891a851a8a98584a1 box17503_1_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a891a4905292a1a391a941903195a891a8a98591a495439381 box17503_1_gram686_run8_eq (box17503_1_gram686_run16_eq))

def box17503_1_gram686 : Tree 11 := .close 22 0x931093a891a4905292a1a391a941903195a891a8a98591a4954393814381a251a94153a891a851a8a98584a1
private theorem box17503_1_gram686_checked : box17503_1_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram685_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram686_run (by decide +kernel)

private def box17503_1_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram685_right.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a941903195a893a891a8a98591a4954354a1a251a94153a891a851a850a8a985))).map Grid.toRows)
private def box17503_1_gram687_run0 : Option (Grid 11) := box17503_1_gram687_run0Rows.map Grid.ofRows
private theorem box17503_1_gram687_run0_eq : (box17503_1_gram685_right.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a941903195a893a891a8a98591a4954354a1a251a94153a891a851a850a8a985)) = box17503_1_gram687_run0 := by decide +kernel

private def box17503_1_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram687_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a941903195a893a891a8a98591a49543))).map Grid.toRows)
private def box17503_1_gram687_run8 : Option (Grid 11) := box17503_1_gram687_run8Rows.map Grid.ofRows
private theorem box17503_1_gram687_run8_eq : (box17503_1_gram687_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a941903195a893a891a8a98591a49543)) = box17503_1_gram687_run8 := by decide +kernel

private def box17503_1_gram687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram687_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391))).map Grid.toRows)
private def box17503_1_gram687_run16 : Option (Grid 11) := box17503_1_gram687_run16Rows.map Grid.ofRows
private theorem box17503_1_gram687_run16_eq : (box17503_1_gram687_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391)) = box17503_1_gram687_run16 := by decide +kernel

private theorem box17503_1_gram687_run : box17503_1_gram685_right.bind (run row17503Orientation.signs 24 0x31909130931093a891a4905292a1a391a941903195a893a891a8a98591a4954354a1a251a94153a891a851a850a8a985) = box17503_1_gram687_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x31909130931093a891a4905292a1a391a941903195a893a891a8a98591a4954354a1a251a94153a891a851a850a8a985 box17503_1_gram687_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x31909130931093a891a4905292a1a391a941903195a893a891a8a98591a49543 box17503_1_gram687_run8_eq (box17503_1_gram687_run16_eq))

def box17503_1_gram687 : Tree 11 := .close 24 0x31909130931093a891a4905292a1a391a941903195a893a891a8a98591a4954354a1a251a94153a891a851a850a8a985
private theorem box17503_1_gram687_checked : box17503_1_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram685_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram687_run (by decide +kernel)

def box17503_1_gram685 : Tree 11 := .split 14 0x9543504354a19381438153a891a851a891a451a484a140a1a081a371 8 10 (-78446336151048) box17503_1_gram686 box17503_1_gram687
private theorem box17503_1_gram685_checked : box17503_1_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram681_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram685_run box17503_1_gram685_left_eq box17503_1_gram685_right_eq box17503_1_gram686_checked box17503_1_gram687_checked

def box17503_1_gram681 : Tree 11 := .split 3 0xa08184318031 1 10 (130282393000512) box17503_1_gram682 box17503_1_gram685
private theorem box17503_1_gram681_checked : box17503_1_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram673_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram681_run box17503_1_gram681_left_eq box17503_1_gram681_right_eq box17503_1_gram682_checked box17503_1_gram685_checked

def box17503_1_gram673 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram674 box17503_1_gram681
theorem box17503_1_gram673_checked : box17503_1_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram672_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram673_run box17503_1_gram673_left_eq box17503_1_gram673_right_eq box17503_1_gram674_checked box17503_1_gram681_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
