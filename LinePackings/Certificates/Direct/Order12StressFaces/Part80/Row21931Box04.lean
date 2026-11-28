module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21931 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21931_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21931Pattern row21931Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box21931_4_start : Option (Grid 12) := box21931_4_startRows.map Grid.ofRows
private theorem box21931_4_start_eq : (some (angleStart row21931Pattern row21931Cuts (208221114021707, 208590549928640))) = box21931_4_start := by decide +kernel

private def box21931_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_start.bind (run row21931Orientation.signs 9 0x2153b2759175978395838571537173518531))).map Grid.toRows)
private def box21931_4_gram0_run0 : Option (Grid 12) := box21931_4_gram0_run0Rows.map Grid.ofRows
private theorem box21931_4_gram0_run0_eq : (box21931_4_start.bind (run row21931Orientation.signs 9 0x2153b2759175978395838571537173518531)) = box21931_4_gram0_run0 := by decide +kernel

private theorem box21931_4_gram0_run : box21931_4_start.bind (run row21931Orientation.signs 9 0x2153b2759175978395838571537173518531) = box21931_4_gram0_run0 :=
  box21931_4_gram0_run0_eq

private def box21931_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_4_gram0_run0 0 0 2 4 (-114806863151870) false).map Grid.toRows)
private def box21931_4_gram0_left : Option (Grid 12) := box21931_4_gram0_leftRows.map Grid.ofRows
private theorem box21931_4_gram0_left_eq : splitChild? row21931Orientation.signs box21931_4_gram0_run0 0 0 2 4 (-114806863151870) false = box21931_4_gram0_left := by decide +kernel

private def box21931_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_4_gram0_run0 0 0 2 4 (-114806863151870) true).map Grid.toRows)
private def box21931_4_gram0_right : Option (Grid 12) := box21931_4_gram0_rightRows.map Grid.ofRows
private theorem box21931_4_gram0_right_eq : splitChild? row21931Orientation.signs box21931_4_gram0_run0 0 0 2 4 (-114806863151870) true = box21931_4_gram0_right := by decide +kernel

private def box21931_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram0_left.bind (run row21931Orientation.signs 32 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b753b253215375323210b4a7b7a4b7532153753221303210b4a7b7a4b7532153753221303210b4a7b7a4215321303210b4a7b753215321303210))).map Grid.toRows)
private def box21931_4_gram1_run0 : Option (Grid 12) := box21931_4_gram1_run0Rows.map Grid.ofRows
private theorem box21931_4_gram1_run0_eq : (box21931_4_gram0_left.bind (run row21931Orientation.signs 32 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b753b253215375323210b4a7b7a4b7532153753221303210b4a7b7a4b7532153753221303210b4a7b7a4215321303210b4a7b753215321303210)) = box21931_4_gram1_run0 := by decide +kernel

private def box21931_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram1_run0.bind (run row21931Orientation.signs 7 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7))).map Grid.toRows)
private def box21931_4_gram1_run32 : Option (Grid 12) := box21931_4_gram1_run32Rows.map Grid.ofRows
private theorem box21931_4_gram1_run32_eq : (box21931_4_gram1_run0.bind (run row21931Orientation.signs 7 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7)) = box21931_4_gram1_run32 := by decide +kernel

private theorem box21931_4_gram1_run : box21931_4_gram0_left.bind (run row21931Orientation.signs 39 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b753b253215375323210b4a7b7a4b7532153753221303210b4a7b7a4b7532153753221303210b4a7b7a4215321303210b4a7b753215321303210) = box21931_4_gram1_run32 :=
  run_from_eq row21931Orientation.signs 32 7 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b753b253215375323210b4a7b7a4b7532153753221303210b4a7b7a4b7532153753221303210b4a7b7a4215321303210b4a7b753215321303210 box21931_4_gram1_run0_eq (box21931_4_gram1_run32_eq)

private def box21931_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_4_gram1_run32 0 0 1 2 (86088202525086) false).map Grid.toRows)
private def box21931_4_gram1_left : Option (Grid 12) := box21931_4_gram1_leftRows.map Grid.ofRows
private theorem box21931_4_gram1_left_eq : splitChild? row21931Orientation.signs box21931_4_gram1_run32 0 0 1 2 (86088202525086) false = box21931_4_gram1_left := by decide +kernel

private def box21931_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_4_gram1_run32 0 0 1 2 (86088202525086) true).map Grid.toRows)
private def box21931_4_gram1_right : Option (Grid 12) := box21931_4_gram1_rightRows.map Grid.ofRows
private theorem box21931_4_gram1_right_eq : splitChild? row21931Orientation.signs box21931_4_gram1_run32 0 0 1 2 (86088202525086) true = box21931_4_gram1_right := by decide +kernel

private def box21931_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram1_left.bind (run row21931Orientation.signs 32 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054a5b354b3b2a3b2532153a3b24372b732a532a132a051a34142314031532150213210b4a743b5b7a4a274a5b39573b2532153a3b2a1b24372a342a042b732a53242315421a32153213210b4a743b5a1b4b7a4a274b174b25321534372b732b132a341423153213210b4a743b5a1b4b7a4b25321534372b732b132325154215321))).map Grid.toRows)
private def box21931_4_gram2_run0 : Option (Grid 12) := box21931_4_gram2_run0Rows.map Grid.ofRows
private theorem box21931_4_gram2_run0_eq : (box21931_4_gram1_left.bind (run row21931Orientation.signs 32 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054a5b354b3b2a3b2532153a3b24372b732a532a132a051a34142314031532150213210b4a743b5b7a4a274a5b39573b2532153a3b2a1b24372a342a042b732a53242315421a32153213210b4a743b5a1b4b7a4a274b174b25321534372b732b132a341423153213210b4a743b5a1b4b7a4b25321534372b732b132325154215321)) = box21931_4_gram2_run0 := by decide +kernel

private def box21931_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram2_run0.bind (run row21931Orientation.signs 32 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054a5b354b3b2a3b2532153a3b24372b732a532a132a051a34142314031532150213210b4a743b5b7a4a274a5b39573b2532153a3b2a1b24372a342a042b732a532))).map Grid.toRows)
private def box21931_4_gram2_run32 : Option (Grid 12) := box21931_4_gram2_run32Rows.map Grid.ofRows
private theorem box21931_4_gram2_run32_eq : (box21931_4_gram2_run0.bind (run row21931Orientation.signs 32 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054a5b354b3b2a3b2532153a3b24372b732a532a132a051a34142314031532150213210b4a743b5b7a4a274a5b39573b2532153a3b2a1b24372a342a042b732a532)) = box21931_4_gram2_run32 := by decide +kernel

private def box21931_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram2_run32.bind (run row21931Orientation.signs 32 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054))).map Grid.toRows)
private def box21931_4_gram2_run64 : Option (Grid 12) := box21931_4_gram2_run64Rows.map Grid.ofRows
private theorem box21931_4_gram2_run64_eq : (box21931_4_gram2_run32.bind (run row21931Orientation.signs 32 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054)) = box21931_4_gram2_run64 := by decide +kernel

private def box21931_4_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram2_run64.bind (run row21931Orientation.signs 32 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4))).map Grid.toRows)
private def box21931_4_gram2_run96 : Option (Grid 12) := box21931_4_gram2_run96Rows.map Grid.ofRows
private theorem box21931_4_gram2_run96_eq : (box21931_4_gram2_run64.bind (run row21931Orientation.signs 32 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4)) = box21931_4_gram2_run96 := by decide +kernel

private def box21931_4_gram2_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram2_run96.bind (run row21931Orientation.signs 32 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674))).map Grid.toRows)
private def box21931_4_gram2_run128 : Option (Grid 12) := box21931_4_gram2_run128Rows.map Grid.ofRows
private theorem box21931_4_gram2_run128_eq : (box21931_4_gram2_run96.bind (run row21931Orientation.signs 32 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674)) = box21931_4_gram2_run128 := by decide +kernel

private def box21931_4_gram2_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram2_run128.bind (run row21931Orientation.signs 10 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4))).map Grid.toRows)
private def box21931_4_gram2_run160 : Option (Grid 12) := box21931_4_gram2_run160Rows.map Grid.ofRows
private theorem box21931_4_gram2_run160_eq : (box21931_4_gram2_run128.bind (run row21931Orientation.signs 10 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4)) = box21931_4_gram2_run160 := by decide +kernel

private theorem box21931_4_gram2_run : box21931_4_gram1_left.bind (run row21931Orientation.signs 170 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054a5b354b3b2a3b2532153a3b24372b732a532a132a051a34142314031532150213210b4a743b5b7a4a274a5b39573b2532153a3b2a1b24372a342a042b732a53242315421a32153213210b4a743b5a1b4b7a4a274b174b25321534372b732b132a341423153213210b4a743b5a1b4b7a4b25321534372b732b132325154215321) = box21931_4_gram2_run160 :=
  run_from_eq row21931Orientation.signs 32 138 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054a5b354b3b2a3b2532153a3b24372b732a532a132a051a34142314031532150213210b4a743b5b7a4a274a5b39573b2532153a3b2a1b24372a342a042b732a53242315421a32153213210b4a743b5a1b4b7a4a274b174b25321534372b732b132a341423153213210b4a743b5a1b4b7a4b25321534372b732b132325154215321 box21931_4_gram2_run0_eq (run_from_eq row21931Orientation.signs 32 106 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054a5b354b3b2a3b2532153a3b24372b732a532a132a051a34142314031532150213210b4a743b5b7a4a274a5b39573b2532153a3b2a1b24372a342a042b732a532 box21931_4_gram2_run32_eq (run_from_eq row21931Orientation.signs 32 74 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054 box21931_4_gram2_run64_eq (run_from_eq row21931Orientation.signs 32 42 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4 box21931_4_gram2_run96_eq (run_from_eq row21931Orientation.signs 32 10 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674 box21931_4_gram2_run128_eq (box21931_4_gram2_run160_eq)))))

def box21931_4_gram2 : Tree 12 := .close 170 0xa264a6b0b690b64040b9b4a7a09770b460b4b7a4b094a2749754b054a054a5b354b370b39573a9b260a2b732978153717351a34142314031502194b092a0b6909460b6403210b4a792a643b54375b7a471a4a674a274b354b054a054a5b354b3b2a39173b2532153a9b2a3b2b3a260a27642b7327532a132978153717351a051a3414231403192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b2b3a243727642b732a532a132978192717351a34142315321a9b03210b4a7a9b543b5b7a471a4a274b054a054a5b354b3b2a3b2532153a3b24372b732a532a132a051a34142314031532150213210b4a743b5b7a4a274a5b39573b2532153a3b2a1b24372a342a042b732a53242315421a32153213210b4a743b5a1b4b7a4a274b174b25321534372b732b132a341423153213210b4a743b5a1b4b7a4b25321534372b732b132325154215321
private theorem box21931_4_gram2_checked : box21931_4_gram2.checkToFrom row21931Orientation.signs (fun _ => false) box21931_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box21931_4_gram2_run (by decide +kernel)

private def box21931_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram1_right.bind (run row21931Orientation.signs 9 0x74bab4534372b73242315421432121303210))).map Grid.toRows)
private def box21931_4_gram3_run0 : Option (Grid 12) := box21931_4_gram3_run0Rows.map Grid.ofRows
private theorem box21931_4_gram3_run0_eq : (box21931_4_gram1_right.bind (run row21931Orientation.signs 9 0x74bab4534372b73242315421432121303210)) = box21931_4_gram3_run0 := by decide +kernel

private theorem box21931_4_gram3_run : box21931_4_gram1_right.bind (run row21931Orientation.signs 9 0x74bab4534372b73242315421432121303210) = box21931_4_gram3_run0 :=
  box21931_4_gram3_run0_eq

def box21931_4_gram3 : Tree 12 := .close 9 0x74bab4534372b73242315421432121303210
private theorem box21931_4_gram3_checked : box21931_4_gram3.checkToFrom row21931Orientation.signs (fun _ => false) box21931_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box21931_4_gram3_run (by decide +kernel)

def box21931_4_gram1 : Tree 12 := .split 39 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b753b253215375323210b4a7b7a4b7532153753221303210b4a7b7a4b7532153753221303210b4a7b7a4215321303210b4a7b753215321303210 1 2 (86088202525086) box21931_4_gram2 box21931_4_gram3
private theorem box21931_4_gram1_checked : box21931_4_gram1.checkToFrom row21931Orientation.signs (fun _ => false) box21931_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box21931_4_gram1_run box21931_4_gram1_left_eq box21931_4_gram1_right_eq box21931_4_gram2_checked box21931_4_gram3_checked

private def box21931_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram0_right.bind (run row21931Orientation.signs 32 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b753b25375323210b4a7b7a4215321303210b4a7b7a4b7532153753221303210b4a7b7a4215321303210b4a78264b753215321303210))).map Grid.toRows)
private def box21931_4_gram4_run0 : Option (Grid 12) := box21931_4_gram4_run0Rows.map Grid.ofRows
private theorem box21931_4_gram4_run0_eq : (box21931_4_gram0_right.bind (run row21931Orientation.signs 32 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b753b25375323210b4a7b7a4215321303210b4a7b7a4b7532153753221303210b4a7b7a4215321303210b4a78264b753215321303210)) = box21931_4_gram4_run0 := by decide +kernel

private def box21931_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram4_run0.bind (run row21931Orientation.signs 3 0xb4a7b7a4b4a7))).map Grid.toRows)
private def box21931_4_gram4_run32 : Option (Grid 12) := box21931_4_gram4_run32Rows.map Grid.ofRows
private theorem box21931_4_gram4_run32_eq : (box21931_4_gram4_run0.bind (run row21931Orientation.signs 3 0xb4a7b7a4b4a7)) = box21931_4_gram4_run32 := by decide +kernel

private theorem box21931_4_gram4_run : box21931_4_gram0_right.bind (run row21931Orientation.signs 35 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b753b25375323210b4a7b7a4215321303210b4a7b7a4b7532153753221303210b4a7b7a4215321303210b4a78264b753215321303210) = box21931_4_gram4_run32 :=
  run_from_eq row21931Orientation.signs 32 3 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b753b25375323210b4a7b7a4215321303210b4a7b7a4b7532153753221303210b4a7b7a4215321303210b4a78264b753215321303210 box21931_4_gram4_run0_eq (box21931_4_gram4_run32_eq)

private def box21931_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_4_gram4_run32 0 0 1 2 (86088202525086) false).map Grid.toRows)
private def box21931_4_gram4_left : Option (Grid 12) := box21931_4_gram4_leftRows.map Grid.ofRows
private theorem box21931_4_gram4_left_eq : splitChild? row21931Orientation.signs box21931_4_gram4_run32 0 0 1 2 (86088202525086) false = box21931_4_gram4_left := by decide +kernel

private def box21931_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_4_gram4_run32 0 0 1 2 (86088202525086) true).map Grid.toRows)
private def box21931_4_gram4_right : Option (Grid 12) := box21931_4_gram4_rightRows.map Grid.ofRows
private theorem box21931_4_gram4_right_eq : splitChild? row21931Orientation.signs box21931_4_gram4_run32 0 0 1 2 (86088202525086) true = box21931_4_gram4_right := by decide +kernel

private def box21931_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram4_left.bind (run row21931Orientation.signs 32 0xba62b690b640a674a274b2a3b253a3b2b3a260727642b042704242314031a3213210b4a7b7a4a274b2532153a3b243b24372b732b0517051a3414231532150213210b4a7a187b7a4b253215343b24372a842b732b13232515321))).map Grid.toRows)
private def box21931_4_gram5_run0 : Option (Grid 12) := box21931_4_gram5_run0Rows.map Grid.ofRows
private theorem box21931_4_gram5_run0_eq : (box21931_4_gram4_left.bind (run row21931Orientation.signs 32 0xba62b690b640a674a274b2a3b253a3b2b3a260727642b042704242314031a3213210b4a7b7a4a274b2532153a3b243b24372b732b0517051a3414231532150213210b4a7a187b7a4b253215343b24372a842b732b13232515321)) = box21931_4_gram5_run0 := by decide +kernel

private def box21931_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram5_run0.bind (run row21931Orientation.signs 13 0xba62b690b640a674a274b2a3b253a3b2b3a260727642b0427042))).map Grid.toRows)
private def box21931_4_gram5_run32 : Option (Grid 12) := box21931_4_gram5_run32Rows.map Grid.ofRows
private theorem box21931_4_gram5_run32_eq : (box21931_4_gram5_run0.bind (run row21931Orientation.signs 13 0xba62b690b640a674a274b2a3b253a3b2b3a260727642b0427042)) = box21931_4_gram5_run32 := by decide +kernel

private theorem box21931_4_gram5_run : box21931_4_gram4_left.bind (run row21931Orientation.signs 45 0xba62b690b640a674a274b2a3b253a3b2b3a260727642b042704242314031a3213210b4a7b7a4a274b2532153a3b243b24372b732b0517051a3414231532150213210b4a7a187b7a4b253215343b24372a842b732b13232515321) = box21931_4_gram5_run32 :=
  run_from_eq row21931Orientation.signs 32 13 0xba62b690b640a674a274b2a3b253a3b2b3a260727642b042704242314031a3213210b4a7b7a4a274b2532153a3b243b24372b732b0517051a3414231532150213210b4a7a187b7a4b253215343b24372a842b732b13232515321 box21931_4_gram5_run0_eq (box21931_4_gram5_run32_eq)

def box21931_4_gram5 : Tree 12 := .close 45 0xba62b690b640a674a274b2a3b253a3b2b3a260727642b042704242314031a3213210b4a7b7a4a274b2532153a3b243b24372b732b0517051a3414231532150213210b4a7a187b7a4b253215343b24372a842b732b13232515321
private theorem box21931_4_gram5_checked : box21931_4_gram5.checkToFrom row21931Orientation.signs (fun _ => false) box21931_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box21931_4_gram5_run (by decide +kernel)

private def box21931_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_4_gram4_right.bind (run row21931Orientation.signs 11 0xb7a4b732b43273213210b4a7b2534372b73221303210))).map Grid.toRows)
private def box21931_4_gram6_run0 : Option (Grid 12) := box21931_4_gram6_run0Rows.map Grid.ofRows
private theorem box21931_4_gram6_run0_eq : (box21931_4_gram4_right.bind (run row21931Orientation.signs 11 0xb7a4b732b43273213210b4a7b2534372b73221303210)) = box21931_4_gram6_run0 := by decide +kernel

private theorem box21931_4_gram6_run : box21931_4_gram4_right.bind (run row21931Orientation.signs 11 0xb7a4b732b43273213210b4a7b2534372b73221303210) = box21931_4_gram6_run0 :=
  box21931_4_gram6_run0_eq

def box21931_4_gram6 : Tree 12 := .close 11 0xb7a4b732b43273213210b4a7b2534372b73221303210
private theorem box21931_4_gram6_checked : box21931_4_gram6.checkToFrom row21931Orientation.signs (fun _ => false) box21931_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box21931_4_gram6_run (by decide +kernel)

def box21931_4_gram4 : Tree 12 := .split 35 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b753b25375323210b4a7b7a4215321303210b4a7b7a4b7532153753221303210b4a7b7a4215321303210b4a78264b753215321303210 1 2 (86088202525086) box21931_4_gram5 box21931_4_gram6
private theorem box21931_4_gram4_checked : box21931_4_gram4.checkToFrom row21931Orientation.signs (fun _ => false) box21931_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21931_4_gram4_run box21931_4_gram4_left_eq box21931_4_gram4_right_eq box21931_4_gram5_checked box21931_4_gram6_checked

def box21931_4_gram0 : Tree 12 := .split 9 0x2153b2759175978395838571537173518531 2 4 (-114806863151870) box21931_4_gram1 box21931_4_gram4
private theorem box21931_4_gram0_checked : box21931_4_gram0.checkToFrom row21931Orientation.signs (fun _ => false) box21931_4_start = true :=
  Tree.checkToFrom_split_eq box21931_4_gram0_run box21931_4_gram0_left_eq box21931_4_gram0_right_eq box21931_4_gram1_checked box21931_4_gram4_checked

def box21931_4 : CoherenceTree 12 := .box box21931_4_gram0

theorem box21931_4_checked : box21931_4.withAngles row21931Pattern row21931Orientation.signs row21931Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21931Pattern) (s := row21931Orientation.signs) (cuts := row21931Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21931_4_gram0)
    box21931_4_start_eq box21931_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
