module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram64_right.bind (run row19941Orientation.signs 5 0xb0737081817387b381b3))).map Grid.toRows)
private def box19941_29_gram82_run0 : Option (Grid 12) := box19941_29_gram82_run0Rows.map Grid.ofRows
private theorem box19941_29_gram82_run0_eq : (box19941_29_gram64_right.bind (run row19941Orientation.signs 5 0xb0737081817387b381b3)) = box19941_29_gram82_run0 := by decide +kernel

private theorem box19941_29_gram82_run : box19941_29_gram64_right.bind (run row19941Orientation.signs 5 0xb0737081817387b381b3) = box19941_29_gram82_run0 :=
  box19941_29_gram82_run0_eq

private def box19941_29_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram82_run0 0 0 1 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram82_left : Option (Grid 12) := box19941_29_gram82_leftRows.map Grid.ofRows
private theorem box19941_29_gram82_left_eq : splitChild? row19941Orientation.signs box19941_29_gram82_run0 0 0 1 11 (63077555366089) false = box19941_29_gram82_left := by decide +kernel

private def box19941_29_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram82_run0 0 0 1 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram82_right : Option (Grid 12) := box19941_29_gram82_rightRows.map Grid.ofRows
private theorem box19941_29_gram82_right_eq : splitChild? row19941Orientation.signs box19941_29_gram82_run0 0 0 1 11 (63077555366089) true = box19941_29_gram82_right := by decide +kernel

private def box19941_29_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram82_left.bind (run row19941Orientation.signs 32 0x60526532b671635161b02130321060b42153b65260526532b6716351b25161b021303210215360526532b67161b02130632032102153b652b25153412130321021536052653243b1b671435165205310431054b150b140b1b051b731b031))).map Grid.toRows)
private def box19941_29_gram83_run0 : Option (Grid 12) := box19941_29_gram83_run0Rows.map Grid.ofRows
private theorem box19941_29_gram83_run0_eq : (box19941_29_gram82_left.bind (run row19941Orientation.signs 32 0x60526532b671635161b02130321060b42153b65260526532b6716351b25161b021303210215360526532b67161b02130632032102153b652b25153412130321021536052653243b1b671435165205310431054b150b140b1b051b731b031)) = box19941_29_gram83_run0 := by decide +kernel

private def box19941_29_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram83_run0.bind (run row19941Orientation.signs 15 0x60526532b671635161b02130321060b42153b65260526532b6716351b251))).map Grid.toRows)
private def box19941_29_gram83_run32 : Option (Grid 12) := box19941_29_gram83_run32Rows.map Grid.ofRows
private theorem box19941_29_gram83_run32_eq : (box19941_29_gram83_run0.bind (run row19941Orientation.signs 15 0x60526532b671635161b02130321060b42153b65260526532b6716351b251)) = box19941_29_gram83_run32 := by decide +kernel

private theorem box19941_29_gram83_run : box19941_29_gram82_left.bind (run row19941Orientation.signs 47 0x60526532b671635161b02130321060b42153b65260526532b6716351b25161b021303210215360526532b67161b02130632032102153b652b25153412130321021536052653243b1b671435165205310431054b150b140b1b051b731b031) = box19941_29_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x60526532b671635161b02130321060b42153b65260526532b6716351b25161b021303210215360526532b67161b02130632032102153b652b25153412130321021536052653243b1b671435165205310431054b150b140b1b051b731b031 box19941_29_gram83_run0_eq (box19941_29_gram83_run32_eq)

private def box19941_29_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram83_run32 0 0 4 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram83_left : Option (Grid 12) := box19941_29_gram83_leftRows.map Grid.ofRows
private theorem box19941_29_gram83_left_eq : splitChild? row19941Orientation.signs box19941_29_gram83_run32 0 0 4 11 (40577268231256) false = box19941_29_gram83_left := by decide +kernel

private def box19941_29_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram83_run32 0 0 4 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram83_right : Option (Grid 12) := box19941_29_gram83_rightRows.map Grid.ofRows
private theorem box19941_29_gram83_right_eq : splitChild? row19941Orientation.signs box19941_29_gram83_run32 0 0 4 11 (40577268231256) true = box19941_29_gram83_right := by decide +kernel

private def box19941_29_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram83_left.bind (run row19941Orientation.signs 32 0x6052654060b4b654506260526532b05164b06350321060b421535062b652605265326351b25161b0b6802130321060b48694215360526532635164b061b0b68060b4869484b34351534164b0b68060b48694b65254b1b25184b064b0))).map Grid.toRows)
private def box19941_29_gram84_run0 : Option (Grid 12) := box19941_29_gram84_run0Rows.map Grid.ofRows
private theorem box19941_29_gram84_run0_eq : (box19941_29_gram83_left.bind (run row19941Orientation.signs 32 0x6052654060b4b654506260526532b05164b06350321060b421535062b652605265326351b25161b0b6802130321060b48694215360526532635164b061b0b68060b4869484b34351534164b0b68060b48694b65254b1b25184b064b0)) = box19941_29_gram84_run0 := by decide +kernel

private def box19941_29_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram84_run0.bind (run row19941Orientation.signs 14 0x6052654060b4b654506260526532b05164b06350321060b421535062))).map Grid.toRows)
private def box19941_29_gram84_run32 : Option (Grid 12) := box19941_29_gram84_run32Rows.map Grid.ofRows
private theorem box19941_29_gram84_run32_eq : (box19941_29_gram84_run0.bind (run row19941Orientation.signs 14 0x6052654060b4b654506260526532b05164b06350321060b421535062)) = box19941_29_gram84_run32 := by decide +kernel

private theorem box19941_29_gram84_run : box19941_29_gram83_left.bind (run row19941Orientation.signs 46 0x6052654060b4b654506260526532b05164b06350321060b421535062b652605265326351b25161b0b6802130321060b48694215360526532635164b061b0b68060b4869484b34351534164b0b68060b48694b65254b1b25184b064b0) = box19941_29_gram84_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x6052654060b4b654506260526532b05164b06350321060b421535062b652605265326351b25161b0b6802130321060b48694215360526532635164b061b0b68060b4869484b34351534164b0b68060b48694b65254b1b25184b064b0 box19941_29_gram84_run0_eq (box19941_29_gram84_run32_eq)

def box19941_29_gram84 : Tree 12 := .close 46 0x6052654060b4b654506260526532b05164b06350321060b421535062b652605265326351b25161b0b6802130321060b48694215360526532635164b061b0b68060b4869484b34351534164b0b68060b48694b65254b1b25184b064b0
private theorem box19941_29_gram84_checked : box19941_29_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram83_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram84_run (by decide +kernel)

private def box19941_29_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram83_right.bind (run row19941Orientation.signs 32 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b652605265326351b25164b061b0b6802130321060b4869484b32153b6526052653263514351b251534184b064b061b0b6802130321060b4869484b32153b6526052653254b143b140b1b6716351b25184b064b061b021303210))).map Grid.toRows)
private def box19941_29_gram85_run0 : Option (Grid 12) := box19941_29_gram85_run0Rows.map Grid.ofRows
private theorem box19941_29_gram85_run0_eq : (box19941_29_gram83_right.bind (run row19941Orientation.signs 32 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b652605265326351b25164b061b0b6802130321060b4869484b32153b6526052653263514351b251534184b064b061b0b6802130321060b4869484b32153b6526052653254b143b140b1b6716351b25184b064b061b021303210)) = box19941_29_gram85_run0 := by decide +kernel

private def box19941_29_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram85_run0.bind (run row19941Orientation.signs 32 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b652605265326351b25164b061b0b6802130321060b4869484b3))).map Grid.toRows)
private def box19941_29_gram85_run32 : Option (Grid 12) := box19941_29_gram85_run32Rows.map Grid.ofRows
private theorem box19941_29_gram85_run32_eq : (box19941_29_gram85_run0.bind (run row19941Orientation.signs 32 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b652605265326351b25164b061b0b6802130321060b4869484b3)) = box19941_29_gram85_run32 := by decide +kernel

private def box19941_29_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram85_run32.bind (run row19941Orientation.signs 32 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130))).map Grid.toRows)
private def box19941_29_gram85_run64 : Option (Grid 12) := box19941_29_gram85_run64Rows.map Grid.ofRows
private theorem box19941_29_gram85_run64_eq : (box19941_29_gram85_run32.bind (run row19941Orientation.signs 32 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130)) = box19941_29_gram85_run64 := by decide +kernel

private def box19941_29_gram85_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram85_run64.bind (run row19941Orientation.signs 32 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351))).map Grid.toRows)
private def box19941_29_gram85_run96 : Option (Grid 12) := box19941_29_gram85_run96Rows.map Grid.ofRows
private theorem box19941_29_gram85_run96_eq : (box19941_29_gram85_run64.bind (run row19941Orientation.signs 32 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351)) = box19941_29_gram85_run96 := by decide +kernel

private def box19941_29_gram85_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram85_run96.bind (run row19941Orientation.signs 32 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694))).map Grid.toRows)
private def box19941_29_gram85_run128 : Option (Grid 12) := box19941_29_gram85_run128Rows.map Grid.ofRows
private theorem box19941_29_gram85_run128_eq : (box19941_29_gram85_run96.bind (run row19941Orientation.signs 32 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694)) = box19941_29_gram85_run128 := by decide +kernel

private def box19941_29_gram85_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram85_run128.bind (run row19941Orientation.signs 11 0x61b460b4b65450626052653264b1b051b68063506130))).map Grid.toRows)
private def box19941_29_gram85_run160 : Option (Grid 12) := box19941_29_gram85_run160Rows.map Grid.ofRows
private theorem box19941_29_gram85_run160_eq : (box19941_29_gram85_run128.bind (run row19941Orientation.signs 11 0x61b460b4b65450626052653264b1b051b68063506130)) = box19941_29_gram85_run160 := by decide +kernel

private theorem box19941_29_gram85_run : box19941_29_gram83_right.bind (run row19941Orientation.signs 171 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b652605265326351b25164b061b0b6802130321060b4869484b32153b6526052653263514351b251534184b064b061b0b6802130321060b4869484b32153b6526052653254b143b140b1b6716351b25184b064b061b021303210) = box19941_29_gram85_run160 :=
  run_from_eq row19941Orientation.signs 32 139 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b652605265326351b25164b061b0b6802130321060b4869484b32153b6526052653263514351b251534184b064b061b0b6802130321060b4869484b32153b6526052653254b143b140b1b6716351b25184b064b061b021303210 box19941_29_gram85_run0_eq (run_from_eq row19941Orientation.signs 32 107 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b652605265326351b25164b061b0b6802130321060b4869484b3 box19941_29_gram85_run32_eq (run_from_eq row19941Orientation.signs 32 75 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130 box19941_29_gram85_run64_eq (run_from_eq row19941Orientation.signs 32 43 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351 box19941_29_gram85_run96_eq (run_from_eq row19941Orientation.signs 32 11 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694 box19941_29_gram85_run128_eq (box19941_29_gram85_run160_eq)))))

private def box19941_29_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram85_run160 0 0 3 11 (-124953344986882) false).map Grid.toRows)
private def box19941_29_gram85_left : Option (Grid 12) := box19941_29_gram85_leftRows.map Grid.ofRows
private theorem box19941_29_gram85_left_eq : splitChild? row19941Orientation.signs box19941_29_gram85_run160 0 0 3 11 (-124953344986882) false = box19941_29_gram85_left := by decide +kernel

private def box19941_29_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram85_run160 0 0 3 11 (-124953344986882) true).map Grid.toRows)
private def box19941_29_gram85_right : Option (Grid 12) := box19941_29_gram85_rightRows.map Grid.ofRows
private theorem box19941_29_gram85_right_eq : splitChild? row19941Orientation.signs box19941_29_gram85_run160 0 0 3 11 (-124953344986882) true = box19941_29_gram85_right := by decide +kernel

private def box19941_29_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram85_left.bind (run row19941Orientation.signs 6 0x605265325360635065406340))).map Grid.toRows)
private def box19941_29_gram86_run0 : Option (Grid 12) := box19941_29_gram86_run0Rows.map Grid.ofRows
private theorem box19941_29_gram86_run0_eq : (box19941_29_gram85_left.bind (run row19941Orientation.signs 6 0x605265325360635065406340)) = box19941_29_gram86_run0 := by decide +kernel

private theorem box19941_29_gram86_run : box19941_29_gram85_left.bind (run row19941Orientation.signs 6 0x605265325360635065406340) = box19941_29_gram86_run0 :=
  box19941_29_gram86_run0_eq

def box19941_29_gram86 : Tree 12 := .close 6 0x605265325360635065406340
private theorem box19941_29_gram86_checked : box19941_29_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram85_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram86_run (by decide +kernel)

private def box19941_29_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram85_right.bind (run row19941Orientation.signs 5 0xb65161b0b6406540b630))).map Grid.toRows)
private def box19941_29_gram87_run0 : Option (Grid 12) := box19941_29_gram87_run0Rows.map Grid.ofRows
private theorem box19941_29_gram87_run0_eq : (box19941_29_gram85_right.bind (run row19941Orientation.signs 5 0xb65161b0b6406540b630)) = box19941_29_gram87_run0 := by decide +kernel

private theorem box19941_29_gram87_run : box19941_29_gram85_right.bind (run row19941Orientation.signs 5 0xb65161b0b6406540b630) = box19941_29_gram87_run0 :=
  box19941_29_gram87_run0_eq

def box19941_29_gram87 : Tree 12 := .close 5 0xb65161b0b6406540b630
private theorem box19941_29_gram87_checked : box19941_29_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram85_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram87_run (by decide +kernel)

def box19941_29_gram85 : Tree 12 := .split 171 0x61b460b4b65450626052653264b1b051b6806350613060b4869480b350626052653264b1b05184b061b0b680635061b460b4869480b35062b6526052653264b16351b251b05184b061b0b6802130321061b460b48694215350626052653264b16351b05161b0b68061b460b486945062b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b6526052653264b16351b25161b0b6802130321061b460b486942153b652605265326351b25164b061b0b6802130321060b4869484b32153b6526052653263514351b251534184b064b061b0b6802130321060b4869484b32153b6526052653254b143b140b1b6716351b25184b064b061b021303210 3 11 (-124953344986882) box19941_29_gram86 box19941_29_gram87
private theorem box19941_29_gram85_checked : box19941_29_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram83_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram85_run box19941_29_gram85_left_eq box19941_29_gram85_right_eq box19941_29_gram86_checked box19941_29_gram87_checked

def box19941_29_gram83 : Tree 12 := .split 47 0x60526532b671635161b02130321060b42153b65260526532b6716351b25161b021303210215360526532b67161b02130632032102153b652b25153412130321021536052653243b1b671435165205310431054b150b140b1b051b731b031 4 11 (40577268231256) box19941_29_gram84 box19941_29_gram85
private theorem box19941_29_gram83_checked : box19941_29_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram83_run box19941_29_gram83_left_eq box19941_29_gram83_right_eq box19941_29_gram84_checked box19941_29_gram85_checked

private def box19941_29_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram82_right.bind (run row19941Orientation.signs 11 0x65716120605250b16571b0736153708181b3b251b051))).map Grid.toRows)
private def box19941_29_gram88_run0 : Option (Grid 12) := box19941_29_gram88_run0Rows.map Grid.ofRows
private theorem box19941_29_gram88_run0_eq : (box19941_29_gram82_right.bind (run row19941Orientation.signs 11 0x65716120605250b16571b0736153708181b3b251b051)) = box19941_29_gram88_run0 := by decide +kernel

private theorem box19941_29_gram88_run : box19941_29_gram82_right.bind (run row19941Orientation.signs 11 0x65716120605250b16571b0736153708181b3b251b051) = box19941_29_gram88_run0 :=
  box19941_29_gram88_run0_eq

private def box19941_29_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram88_run0 0 0 4 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram88_left : Option (Grid 12) := box19941_29_gram88_leftRows.map Grid.ofRows
private theorem box19941_29_gram88_left_eq : splitChild? row19941Orientation.signs box19941_29_gram88_run0 0 0 4 11 (40577268231256) false = box19941_29_gram88_left := by decide +kernel

private def box19941_29_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram88_run0 0 0 4 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram88_right : Option (Grid 12) := box19941_29_gram88_rightRows.map Grid.ofRows
private theorem box19941_29_gram88_right_eq : splitChild? row19941Orientation.signs box19941_29_gram88_run0 0 0 4 11 (40577268231256) true = box19941_29_gram88_right := by decide +kernel

private def box19941_29_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram88_left.bind (run row19941Orientation.signs 4 0x403143baa1b443b1))).map Grid.toRows)
private def box19941_29_gram89_run0 : Option (Grid 12) := box19941_29_gram89_run0Rows.map Grid.ofRows
private theorem box19941_29_gram89_run0_eq : (box19941_29_gram88_left.bind (run row19941Orientation.signs 4 0x403143baa1b443b1)) = box19941_29_gram89_run0 := by decide +kernel

private theorem box19941_29_gram89_run : box19941_29_gram88_left.bind (run row19941Orientation.signs 4 0x403143baa1b443b1) = box19941_29_gram89_run0 :=
  box19941_29_gram89_run0_eq

private def box19941_29_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram89_run0 0 0 1 11 (68702627149797) false).map Grid.toRows)
private def box19941_29_gram89_left : Option (Grid 12) := box19941_29_gram89_leftRows.map Grid.ofRows
private theorem box19941_29_gram89_left_eq : splitChild? row19941Orientation.signs box19941_29_gram89_run0 0 0 1 11 (68702627149797) false = box19941_29_gram89_left := by decide +kernel

private def box19941_29_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram89_run0 0 0 1 11 (68702627149797) true).map Grid.toRows)
private def box19941_29_gram89_right : Option (Grid 12) := box19941_29_gram89_rightRows.map Grid.ofRows
private theorem box19941_29_gram89_right_eq : splitChild? row19941Orientation.signs box19941_29_gram89_run0 0 0 1 11 (68702627149797) true = box19941_29_gram89_right := by decide +kernel

private def box19941_29_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram89_left.bind (run row19941Orientation.signs 30 0x215360526532b671503184b0213063206120321060b42153b65260526532b671b25153415031213063206120321043bab7a32153a3415341435154b1))).map Grid.toRows)
private def box19941_29_gram90_run0 : Option (Grid 12) := box19941_29_gram90_run0Rows.map Grid.ofRows
private theorem box19941_29_gram90_run0_eq : (box19941_29_gram89_left.bind (run row19941Orientation.signs 30 0x215360526532b671503184b0213063206120321060b42153b65260526532b671b25153415031213063206120321043bab7a32153a3415341435154b1)) = box19941_29_gram90_run0 := by decide +kernel

private theorem box19941_29_gram90_run : box19941_29_gram89_left.bind (run row19941Orientation.signs 30 0x215360526532b671503184b0213063206120321060b42153b65260526532b671b25153415031213063206120321043bab7a32153a3415341435154b1) = box19941_29_gram90_run0 :=
  box19941_29_gram90_run0_eq

private def box19941_29_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram90_run0 0 0 3 11 (-124953344986882) false).map Grid.toRows)
private def box19941_29_gram90_left : Option (Grid 12) := box19941_29_gram90_leftRows.map Grid.ofRows
private theorem box19941_29_gram90_left_eq : splitChild? row19941Orientation.signs box19941_29_gram90_run0 0 0 3 11 (-124953344986882) false = box19941_29_gram90_left := by decide +kernel

private def box19941_29_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram90_run0 0 0 3 11 (-124953344986882) true).map Grid.toRows)
private def box19941_29_gram90_right : Option (Grid 12) := box19941_29_gram90_rightRows.map Grid.ofRows
private theorem box19941_29_gram90_right_eq : splitChild? row19941Orientation.signs box19941_29_gram90_run0 0 0 3 11 (-124953344986882) true = box19941_29_gram90_right := by decide +kernel

private def box19941_29_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram90_left.bind (run row19941Orientation.signs 32 0x8094906292b1b980b9409076b26560b4918480a381736052a0b150b140b19781b671a3419041b031403164b09184a8b387b384b381b3a0b3b7a3b073a043a3b143b170b1b031))).map Grid.toRows)
private def box19941_29_gram91_run0 : Option (Grid 12) := box19941_29_gram91_run0Rows.map Grid.ofRows
private theorem box19941_29_gram91_run0_eq : (box19941_29_gram90_left.bind (run row19941Orientation.signs 32 0x8094906292b1b980b9409076b26560b4918480a381736052a0b150b140b19781b671a3419041b031403164b09184a8b387b384b381b3a0b3b7a3b073a043a3b143b170b1b031)) = box19941_29_gram91_run0 := by decide +kernel

private def box19941_29_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram91_run0.bind (run row19941Orientation.signs 3 0x8094906292b1))).map Grid.toRows)
private def box19941_29_gram91_run32 : Option (Grid 12) := box19941_29_gram91_run32Rows.map Grid.ofRows
private theorem box19941_29_gram91_run32_eq : (box19941_29_gram91_run0.bind (run row19941Orientation.signs 3 0x8094906292b1)) = box19941_29_gram91_run32 := by decide +kernel

private theorem box19941_29_gram91_run : box19941_29_gram90_left.bind (run row19941Orientation.signs 35 0x8094906292b1b980b9409076b26560b4918480a381736052a0b150b140b19781b671a3419041b031403164b09184a8b387b384b381b3a0b3b7a3b073a043a3b143b170b1b031) = box19941_29_gram91_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x8094906292b1b980b9409076b26560b4918480a381736052a0b150b140b19781b671a3419041b031403164b09184a8b387b384b381b3a0b3b7a3b073a043a3b143b170b1b031 box19941_29_gram91_run0_eq (box19941_29_gram91_run32_eq)

def box19941_29_gram91 : Tree 12 := .close 35 0x8094906292b1b980b9409076b26560b4918480a381736052a0b150b140b19781b671a3419041b031403164b09184a8b387b384b381b3a0b3b7a3b073a043a3b143b170b1b031
private theorem box19941_29_gram91_checked : box19941_29_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram90_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram91_run (by decide +kernel)

private def box19941_29_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram90_right.bind (run row19941Orientation.signs 17 0x6540653060b4b6526052653253b150b140b1b671b251b03164b02130632061203210))).map Grid.toRows)
private def box19941_29_gram92_run0 : Option (Grid 12) := box19941_29_gram92_run0Rows.map Grid.ofRows
private theorem box19941_29_gram92_run0_eq : (box19941_29_gram90_right.bind (run row19941Orientation.signs 17 0x6540653060b4b6526052653253b150b140b1b671b251b03164b02130632061203210)) = box19941_29_gram92_run0 := by decide +kernel

private theorem box19941_29_gram92_run : box19941_29_gram90_right.bind (run row19941Orientation.signs 17 0x6540653060b4b6526052653253b150b140b1b671b251b03164b02130632061203210) = box19941_29_gram92_run0 :=
  box19941_29_gram92_run0_eq

def box19941_29_gram92 : Tree 12 := .close 17 0x6540653060b4b6526052653253b150b140b1b671b251b03164b02130632061203210
private theorem box19941_29_gram92_checked : box19941_29_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram90_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram92_run (by decide +kernel)

def box19941_29_gram90 : Tree 12 := .split 30 0x215360526532b671503184b0213063206120321060b42153b65260526532b671b25153415031213063206120321043bab7a32153a3415341435154b1 3 11 (-124953344986882) box19941_29_gram91 box19941_29_gram92
private theorem box19941_29_gram90_checked : box19941_29_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram89_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram90_run box19941_29_gram90_left_eq box19941_29_gram90_right_eq box19941_29_gram91_checked box19941_29_gram92_checked

private def box19941_29_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram89_right.bind (run row19941Orientation.signs 32 0x80949062605292b1b251503184b0b980b9402130652032109076b26560b49184908481a3b0a380a32153605265329781b67153419041a0315031403184b064b0213063206120321043bab6a760b49184a8b370b3b7a387a381a3b0a380a371832153a671a3415341a031403184b064b043bab6a7a1b4a8b384b3a1b381b3a0b3b7a3b073a04354b1a3b143b1b671a671b051b731))).map Grid.toRows)
private def box19941_29_gram93_run0 : Option (Grid 12) := box19941_29_gram93_run0Rows.map Grid.ofRows
private theorem box19941_29_gram93_run0_eq : (box19941_29_gram89_right.bind (run row19941Orientation.signs 32 0x80949062605292b1b251503184b0b980b9402130652032109076b26560b49184908481a3b0a380a32153605265329781b67153419041a0315031403184b064b0213063206120321043bab6a760b49184a8b370b3b7a387a381a3b0a380a371832153a671a3415341a031403184b064b043bab6a7a1b4a8b384b3a1b381b3a0b3b7a3b073a04354b1a3b143b1b671a671b051b731)) = box19941_29_gram93_run0 := by decide +kernel

private def box19941_29_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram93_run0.bind (run row19941Orientation.signs 32 0x80949062605292b1b251503184b0b980b9402130652032109076b26560b49184908481a3b0a380a32153605265329781b67153419041a0315031403184b064b0213063206120321043bab6a760b49184a8b370b3))).map Grid.toRows)
private def box19941_29_gram93_run32 : Option (Grid 12) := box19941_29_gram93_run32Rows.map Grid.ofRows
private theorem box19941_29_gram93_run32_eq : (box19941_29_gram93_run0.bind (run row19941Orientation.signs 32 0x80949062605292b1b251503184b0b980b9402130652032109076b26560b49184908481a3b0a380a32153605265329781b67153419041a0315031403184b064b0213063206120321043bab6a760b49184a8b370b3)) = box19941_29_gram93_run32 := by decide +kernel

private def box19941_29_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram93_run32.bind (run row19941Orientation.signs 10 0x80949062605292b1b251503184b0b980b9402130))).map Grid.toRows)
private def box19941_29_gram93_run64 : Option (Grid 12) := box19941_29_gram93_run64Rows.map Grid.ofRows
private theorem box19941_29_gram93_run64_eq : (box19941_29_gram93_run32.bind (run row19941Orientation.signs 10 0x80949062605292b1b251503184b0b980b9402130)) = box19941_29_gram93_run64 := by decide +kernel

private theorem box19941_29_gram93_run : box19941_29_gram89_right.bind (run row19941Orientation.signs 74 0x80949062605292b1b251503184b0b980b9402130652032109076b26560b49184908481a3b0a380a32153605265329781b67153419041a0315031403184b064b0213063206120321043bab6a760b49184a8b370b3b7a387a381a3b0a380a371832153a671a3415341a031403184b064b043bab6a7a1b4a8b384b3a1b381b3a0b3b7a3b073a04354b1a3b143b1b671a671b051b731) = box19941_29_gram93_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0x80949062605292b1b251503184b0b980b9402130652032109076b26560b49184908481a3b0a380a32153605265329781b67153419041a0315031403184b064b0213063206120321043bab6a760b49184a8b370b3b7a387a381a3b0a380a371832153a671a3415341a031403184b064b043bab6a7a1b4a8b384b3a1b381b3a0b3b7a3b073a04354b1a3b143b1b671a671b051b731 box19941_29_gram93_run0_eq (run_from_eq row19941Orientation.signs 32 10 0x80949062605292b1b251503184b0b980b9402130652032109076b26560b49184908481a3b0a380a32153605265329781b67153419041a0315031403184b064b0213063206120321043bab6a760b49184a8b370b3 box19941_29_gram93_run32_eq (box19941_29_gram93_run64_eq))

def box19941_29_gram93 : Tree 12 := .close 74 0x80949062605292b1b251503184b0b980b9402130652032109076b26560b49184908481a3b0a380a32153605265329781b67153419041a0315031403184b064b0213063206120321043bab6a760b49184a8b370b3b7a387a381a3b0a380a371832153a671a3415341a031403184b064b043bab6a7a1b4a8b384b3a1b381b3a0b3b7a3b073a04354b1a3b143b1b671a671b051b731
private theorem box19941_29_gram93_checked : box19941_29_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram93_run (by decide +kernel)

def box19941_29_gram89 : Tree 12 := .split 4 0x403143baa1b443b1 1 11 (68702627149797) box19941_29_gram90 box19941_29_gram93
private theorem box19941_29_gram89_checked : box19941_29_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram88_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram89_run box19941_29_gram89_left_eq box19941_29_gram89_right_eq box19941_29_gram90_checked box19941_29_gram93_checked

private def box19941_29_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram88_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4))).map Grid.toRows)
private def box19941_29_gram94_run0 : Option (Grid 12) := box19941_29_gram94_run0Rows.map Grid.ofRows
private theorem box19941_29_gram94_run0_eq : (box19941_29_gram88_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4)) = box19941_29_gram94_run0 := by decide +kernel

private theorem box19941_29_gram94_run : box19941_29_gram88_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4) = box19941_29_gram94_run0 :=
  box19941_29_gram94_run0_eq

private def box19941_29_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram94_run0 0 0 1 11 (68702627149797) false).map Grid.toRows)
private def box19941_29_gram94_left : Option (Grid 12) := box19941_29_gram94_leftRows.map Grid.ofRows
private theorem box19941_29_gram94_left_eq : splitChild? row19941Orientation.signs box19941_29_gram94_run0 0 0 1 11 (68702627149797) false = box19941_29_gram94_left := by decide +kernel

private def box19941_29_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram94_run0 0 0 1 11 (68702627149797) true).map Grid.toRows)
private def box19941_29_gram94_right : Option (Grid 12) := box19941_29_gram94_rightRows.map Grid.ofRows
private theorem box19941_29_gram94_right_eq : splitChild? row19941Orientation.signs box19941_29_gram94_run0 0 0 1 11 (68702627149797) true = box19941_29_gram94_right := by decide +kernel

private def box19941_29_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram94_left.bind (run row19941Orientation.signs 12 0x65324351a051632043baa1b4b652605254b1b251b051b731))).map Grid.toRows)
private def box19941_29_gram95_run0 : Option (Grid 12) := box19941_29_gram95_run0Rows.map Grid.ofRows
private theorem box19941_29_gram95_run0_eq : (box19941_29_gram94_left.bind (run row19941Orientation.signs 12 0x65324351a051632043baa1b4b652605254b1b251b051b731)) = box19941_29_gram95_run0 := by decide +kernel

private theorem box19941_29_gram95_run : box19941_29_gram94_left.bind (run row19941Orientation.signs 12 0x65324351a051632043baa1b4b652605254b1b251b051b731) = box19941_29_gram95_run0 :=
  box19941_29_gram95_run0_eq

private def box19941_29_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram95_run0 0 0 3 11 (-124953344986882) false).map Grid.toRows)
private def box19941_29_gram95_left : Option (Grid 12) := box19941_29_gram95_leftRows.map Grid.ofRows
private theorem box19941_29_gram95_left_eq : splitChild? row19941Orientation.signs box19941_29_gram95_run0 0 0 3 11 (-124953344986882) false = box19941_29_gram95_left := by decide +kernel

private def box19941_29_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram95_run0 0 0 3 11 (-124953344986882) true).map Grid.toRows)
private def box19941_29_gram95_right : Option (Grid 12) := box19941_29_gram95_rightRows.map Grid.ofRows
private theorem box19941_29_gram95_right_eq : splitChild? row19941Orientation.signs box19941_29_gram95_run0 0 0 3 11 (-124953344986882) true = box19941_29_gram95_right := by decide +kernel

private def box19941_29_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram95_left.bind (run row19941Orientation.signs 32 0x809480a3906292719761726161b0b6807260b6a761b460b48694918460529781b67184b064b061b0a6306520a0b460b4918480a3718381736052a0b150b140b1b671b03184b0a8b387b381b370b3b073a3b170b1b731b031))).map Grid.toRows)
private def box19941_29_gram96_run0 : Option (Grid 12) := box19941_29_gram96_run0Rows.map Grid.ofRows
private theorem box19941_29_gram96_run0_eq : (box19941_29_gram95_left.bind (run row19941Orientation.signs 32 0x809480a3906292719761726161b0b6807260b6a761b460b48694918460529781b67184b064b061b0a6306520a0b460b4918480a3718381736052a0b150b140b1b671b03184b0a8b387b381b370b3b073a3b170b1b731b031)) = box19941_29_gram96_run0 := by decide +kernel

private def box19941_29_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram96_run0.bind (run row19941Orientation.signs 12 0x809480a3906292719761726161b0b6807260b6a761b460b4))).map Grid.toRows)
private def box19941_29_gram96_run32 : Option (Grid 12) := box19941_29_gram96_run32Rows.map Grid.ofRows
private theorem box19941_29_gram96_run32_eq : (box19941_29_gram96_run0.bind (run row19941Orientation.signs 12 0x809480a3906292719761726161b0b6807260b6a761b460b4)) = box19941_29_gram96_run32 := by decide +kernel

private theorem box19941_29_gram96_run : box19941_29_gram95_left.bind (run row19941Orientation.signs 44 0x809480a3906292719761726161b0b6807260b6a761b460b48694918460529781b67184b064b061b0a6306520a0b460b4918480a3718381736052a0b150b140b1b671b03184b0a8b387b381b370b3b073a3b170b1b731b031) = box19941_29_gram96_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x809480a3906292719761726161b0b6807260b6a761b460b48694918460529781b67184b064b061b0a6306520a0b460b4918480a3718381736052a0b150b140b1b671b03184b0a8b387b381b370b3b073a3b170b1b731b031 box19941_29_gram96_run0_eq (box19941_29_gram96_run32_eq)

def box19941_29_gram96 : Tree 12 := .close 44 0x809480a3906292719761726161b0b6807260b6a761b460b48694918460529781b67184b064b061b0a6306520a0b460b4918480a3718381736052a0b150b140b1b671b03184b0a8b387b381b370b3b073a3b170b1b731b031
private theorem box19941_29_gram96_checked : box19941_29_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram95_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram96_run (by decide +kernel)

private def box19941_29_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram95_right.bind (run row19941Orientation.signs 24 0x6094908490626052653263519041923184b064b061b0215060b49384918484b381b380b3605243b150b140b1b671b031))).map Grid.toRows)
private def box19941_29_gram97_run0 : Option (Grid 12) := box19941_29_gram97_run0Rows.map Grid.ofRows
private theorem box19941_29_gram97_run0_eq : (box19941_29_gram95_right.bind (run row19941Orientation.signs 24 0x6094908490626052653263519041923184b064b061b0215060b49384918484b381b380b3605243b150b140b1b671b031)) = box19941_29_gram97_run0 := by decide +kernel

private theorem box19941_29_gram97_run : box19941_29_gram95_right.bind (run row19941Orientation.signs 24 0x6094908490626052653263519041923184b064b061b0215060b49384918484b381b380b3605243b150b140b1b671b031) = box19941_29_gram97_run0 :=
  box19941_29_gram97_run0_eq

def box19941_29_gram97 : Tree 12 := .close 24 0x6094908490626052653263519041923184b064b061b0215060b49384918484b381b380b3605243b150b140b1b671b031
private theorem box19941_29_gram97_checked : box19941_29_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram95_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram97_run (by decide +kernel)

def box19941_29_gram95 : Tree 12 := .split 12 0x65324351a051632043baa1b4b652605254b1b251b051b731 3 11 (-124953344986882) box19941_29_gram96 box19941_29_gram97
private theorem box19941_29_gram95_checked : box19941_29_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram94_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram95_run box19941_29_gram95_left_eq box19941_29_gram95_right_eq box19941_29_gram96_checked box19941_29_gram97_checked

private def box19941_29_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram94_right.bind (run row19941Orientation.signs 30 0x215384b080a37183a0b460b4b6526052653250b140b1b671a0515341632043baa8b3b0736052a3b150b17081a5b4a1b481b3b07354b170b1b051b731))).map Grid.toRows)
private def box19941_29_gram98_run0 : Option (Grid 12) := box19941_29_gram98_run0Rows.map Grid.ofRows
private theorem box19941_29_gram98_run0_eq : (box19941_29_gram94_right.bind (run row19941Orientation.signs 30 0x215384b080a37183a0b460b4b6526052653250b140b1b671a0515341632043baa8b3b0736052a3b150b17081a5b4a1b481b3b07354b170b1b051b731)) = box19941_29_gram98_run0 := by decide +kernel

private theorem box19941_29_gram98_run : box19941_29_gram94_right.bind (run row19941Orientation.signs 30 0x215384b080a37183a0b460b4b6526052653250b140b1b671a0515341632043baa8b3b0736052a3b150b17081a5b4a1b481b3b07354b170b1b051b731) = box19941_29_gram98_run0 :=
  box19941_29_gram98_run0_eq

private def box19941_29_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram98_run0 0 0 3 11 (-124953344986882) false).map Grid.toRows)
private def box19941_29_gram98_left : Option (Grid 12) := box19941_29_gram98_leftRows.map Grid.ofRows
private theorem box19941_29_gram98_left_eq : splitChild? row19941Orientation.signs box19941_29_gram98_run0 0 0 3 11 (-124953344986882) false = box19941_29_gram98_left := by decide +kernel

private def box19941_29_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram98_run0 0 0 3 11 (-124953344986882) true).map Grid.toRows)
private def box19941_29_gram98_right : Option (Grid 12) := box19941_29_gram98_rightRows.map Grid.ofRows
private theorem box19941_29_gram98_right_eq : splitChild? row19941Orientation.signs box19941_29_gram98_run0 0 0 3 11 (-124953344986882) true = box19941_29_gram98_right := by decide +kernel

private def box19941_29_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram98_left.bind (run row19941Orientation.signs 32 0x8094906292b1b98184b0b980b9409076b26560b4918480a38173b6526052653250b140b19781b671b2519041403184b064b0213063206120321043ba9184a8b387b381b3a0b370b380a3b0732153a3b153b143b1b731b031))).map Grid.toRows)
private def box19941_29_gram99_run0 : Option (Grid 12) := box19941_29_gram99_run0Rows.map Grid.ofRows
private theorem box19941_29_gram99_run0_eq : (box19941_29_gram98_left.bind (run row19941Orientation.signs 32 0x8094906292b1b98184b0b980b9409076b26560b4918480a38173b6526052653250b140b19781b671b2519041403184b064b0213063206120321043ba9184a8b387b381b3a0b370b380a3b0732153a3b153b143b1b731b031)) = box19941_29_gram99_run0 := by decide +kernel

private def box19941_29_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram99_run0.bind (run row19941Orientation.signs 12 0x8094906292b1b98184b0b980b9409076b26560b4918480a3))).map Grid.toRows)
private def box19941_29_gram99_run32 : Option (Grid 12) := box19941_29_gram99_run32Rows.map Grid.ofRows
private theorem box19941_29_gram99_run32_eq : (box19941_29_gram99_run0.bind (run row19941Orientation.signs 12 0x8094906292b1b98184b0b980b9409076b26560b4918480a3)) = box19941_29_gram99_run32 := by decide +kernel

private theorem box19941_29_gram99_run : box19941_29_gram98_left.bind (run row19941Orientation.signs 44 0x8094906292b1b98184b0b980b9409076b26560b4918480a38173b6526052653250b140b19781b671b2519041403184b064b0213063206120321043ba9184a8b387b381b3a0b370b380a3b0732153a3b153b143b1b731b031) = box19941_29_gram99_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x8094906292b1b98184b0b980b9409076b26560b4918480a38173b6526052653250b140b19781b671b2519041403184b064b0213063206120321043ba9184a8b387b381b3a0b370b380a3b0732153a3b153b143b1b731b031 box19941_29_gram99_run0_eq (box19941_29_gram99_run32_eq)

def box19941_29_gram99 : Tree 12 := .close 44 0x8094906292b1b98184b0b980b9409076b26560b4918480a38173b6526052653250b140b19781b671b2519041403184b064b0213063206120321043ba9184a8b387b381b3a0b370b380a3b0732153a3b153b143b1b731b031
private theorem box19941_29_gram99_checked : box19941_29_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram98_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram99_run (by decide +kernel)

private def box19941_29_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram98_right.bind (run row19941Orientation.signs 32 0x8094906292a0a9409286907660b486949084b65482a3a25360529781b671904184b064b081b0652053103210b6a7a0b460b4918480a3718381732153b6526052653264b1a0b150b140b1b671b2515341b03184b0a630213063206120321043ba61b460b4a8b387b381b380a3b073215364b1a3b1b671213061203210))).map Grid.toRows)
private def box19941_29_gram100_run0 : Option (Grid 12) := box19941_29_gram100_run0Rows.map Grid.ofRows
private theorem box19941_29_gram100_run0_eq : (box19941_29_gram98_right.bind (run row19941Orientation.signs 32 0x8094906292a0a9409286907660b486949084b65482a3a25360529781b671904184b064b081b0652053103210b6a7a0b460b4918480a3718381732153b6526052653264b1a0b150b140b1b671b2515341b03184b0a630213063206120321043ba61b460b4a8b387b381b380a3b073215364b1a3b1b671213061203210)) = box19941_29_gram100_run0 := by decide +kernel

private def box19941_29_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram100_run0.bind (run row19941Orientation.signs 30 0x8094906292a0a9409286907660b486949084b65482a3a25360529781b671904184b064b081b0652053103210b6a7a0b460b4918480a3718381732153))).map Grid.toRows)
private def box19941_29_gram100_run32 : Option (Grid 12) := box19941_29_gram100_run32Rows.map Grid.ofRows
private theorem box19941_29_gram100_run32_eq : (box19941_29_gram100_run0.bind (run row19941Orientation.signs 30 0x8094906292a0a9409286907660b486949084b65482a3a25360529781b671904184b064b081b0652053103210b6a7a0b460b4918480a3718381732153)) = box19941_29_gram100_run32 := by decide +kernel

private theorem box19941_29_gram100_run : box19941_29_gram98_right.bind (run row19941Orientation.signs 62 0x8094906292a0a9409286907660b486949084b65482a3a25360529781b671904184b064b081b0652053103210b6a7a0b460b4918480a3718381732153b6526052653264b1a0b150b140b1b671b2515341b03184b0a630213063206120321043ba61b460b4a8b387b381b380a3b073215364b1a3b1b671213061203210) = box19941_29_gram100_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x8094906292a0a9409286907660b486949084b65482a3a25360529781b671904184b064b081b0652053103210b6a7a0b460b4918480a3718381732153b6526052653264b1a0b150b140b1b671b2515341b03184b0a630213063206120321043ba61b460b4a8b387b381b380a3b073215364b1a3b1b671213061203210 box19941_29_gram100_run0_eq (box19941_29_gram100_run32_eq)

def box19941_29_gram100 : Tree 12 := .close 62 0x8094906292a0a9409286907660b486949084b65482a3a25360529781b671904184b064b081b0652053103210b6a7a0b460b4918480a3718381732153b6526052653264b1a0b150b140b1b671b2515341b03184b0a630213063206120321043ba61b460b4a8b387b381b380a3b073215364b1a3b1b671213061203210
private theorem box19941_29_gram100_checked : box19941_29_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram100_run (by decide +kernel)

def box19941_29_gram98 : Tree 12 := .split 30 0x215384b080a37183a0b460b4b6526052653250b140b1b671a0515341632043baa8b3b0736052a3b150b17081a5b4a1b481b3b07354b170b1b051b731 3 11 (-124953344986882) box19941_29_gram99 box19941_29_gram100
private theorem box19941_29_gram98_checked : box19941_29_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram94_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram98_run box19941_29_gram98_left_eq box19941_29_gram98_right_eq box19941_29_gram99_checked box19941_29_gram100_checked

def box19941_29_gram94 : Tree 12 := .split 2 0xa2b5a5b4 1 11 (68702627149797) box19941_29_gram95 box19941_29_gram98
private theorem box19941_29_gram94_checked : box19941_29_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram88_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram94_run box19941_29_gram94_left_eq box19941_29_gram94_right_eq box19941_29_gram95_checked box19941_29_gram98_checked

def box19941_29_gram88 : Tree 12 := .split 11 0x65716120605250b16571b0736153708181b3b251b051 4 11 (40577268231256) box19941_29_gram89 box19941_29_gram94
private theorem box19941_29_gram88_checked : box19941_29_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram82_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram88_run box19941_29_gram88_left_eq box19941_29_gram88_right_eq box19941_29_gram89_checked box19941_29_gram94_checked

def box19941_29_gram82 : Tree 12 := .split 5 0xb0737081817387b381b3 1 11 (63077555366089) box19941_29_gram83 box19941_29_gram88
theorem box19941_29_gram82_checked : box19941_29_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram64_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram82_run box19941_29_gram82_left_eq box19941_29_gram82_right_eq box19941_29_gram83_checked box19941_29_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
