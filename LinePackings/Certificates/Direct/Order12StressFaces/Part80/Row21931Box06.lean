module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21931 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21931_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21931Pattern row21931Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box21931_6_start : Option (Grid 12) := box21931_6_startRows.map Grid.ofRows
private theorem box21931_6_start_eq : (some (angleStart row21931Pattern row21931Cuts (208959985835573, 209329421742506))) = box21931_6_start := by decide +kernel

private def box21931_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_start.bind (run row21931Orientation.signs 22 0x213032109173215397813210213032109175768497839583b273215395718571537173513251853121303210))).map Grid.toRows)
private def box21931_6_gram0_run0 : Option (Grid 12) := box21931_6_gram0_run0Rows.map Grid.ofRows
private theorem box21931_6_gram0_run0_eq : (box21931_6_start.bind (run row21931Orientation.signs 22 0x213032109173215397813210213032109175768497839583b273215395718571537173513251853121303210)) = box21931_6_gram0_run0 := by decide +kernel

private theorem box21931_6_gram0_run : box21931_6_start.bind (run row21931Orientation.signs 22 0x213032109173215397813210213032109175768497839583b273215395718571537173513251853121303210) = box21931_6_gram0_run0 :=
  box21931_6_gram0_run0_eq

private def box21931_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_6_gram0_run0 0 0 2 4 (-115224863587317) false).map Grid.toRows)
private def box21931_6_gram0_left : Option (Grid 12) := box21931_6_gram0_leftRows.map Grid.ofRows
private theorem box21931_6_gram0_left_eq : splitChild? row21931Orientation.signs box21931_6_gram0_run0 0 0 2 4 (-115224863587317) false = box21931_6_gram0_left := by decide +kernel

private def box21931_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_6_gram0_run0 0 0 2 4 (-115224863587317) true).map Grid.toRows)
private def box21931_6_gram0_right : Option (Grid 12) := box21931_6_gram0_rightRows.map Grid.ofRows
private theorem box21931_6_gram0_right_eq : splitChild? row21931Orientation.signs box21931_6_gram0_run0 0 0 2 4 (-115224863587317) true = box21931_6_gram0_right := by decide +kernel

private theorem box21931_6_gram1_run : box21931_6_gram0_left.bind (run row21931Orientation.signs 0 0x0) = box21931_6_gram0_left :=
  run_from_zero row21931Orientation.signs 0 box21931_6_gram0_left

private def box21931_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_6_gram0_left 0 0 1 2 (87770709322683) false).map Grid.toRows)
private def box21931_6_gram1_left : Option (Grid 12) := box21931_6_gram1_leftRows.map Grid.ofRows
private theorem box21931_6_gram1_left_eq : splitChild? row21931Orientation.signs box21931_6_gram0_left 0 0 1 2 (87770709322683) false = box21931_6_gram1_left := by decide +kernel

private def box21931_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_6_gram0_left 0 0 1 2 (87770709322683) true).map Grid.toRows)
private def box21931_6_gram1_right : Option (Grid 12) := box21931_6_gram1_rightRows.map Grid.ofRows
private theorem box21931_6_gram1_right_eq : splitChild? row21931Orientation.signs box21931_6_gram0_left 0 0 1 2 (87770709322683) true = box21931_6_gram1_right := by decide +kernel

private def box21931_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram1_left.bind (run row21931Orientation.signs 32 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7b7a44231542153219210b4a7a9b5b7a471a4a5b3957392739173b2532153a3b24372b732a5327532a132978195717351b4a7b7a471a4a274b732a1324231a32153213210b4a7b7a42153a3b2a1b2a342a1423210b4a7a274b2532153b732b1324351a3414231542153213210b25321534372a142435132514231542153213210))).map Grid.toRows)
private def box21931_6_gram2_run0 : Option (Grid 12) := box21931_6_gram2_run0Rows.map Grid.ofRows
private theorem box21931_6_gram2_run0_eq : (box21931_6_gram1_left.bind (run row21931Orientation.signs 32 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7b7a44231542153219210b4a7a9b5b7a471a4a5b3957392739173b2532153a3b24372b732a5327532a132978195717351b4a7b7a471a4a274b732a1324231a32153213210b4a7b7a42153a3b2a1b2a342a1423210b4a7a274b2532153b732b1324351a3414231542153213210b25321534372a142435132514231542153213210)) = box21931_6_gram2_run0 := by decide +kernel

private def box21931_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram2_run0.bind (run row21931Orientation.signs 32 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7b7a44231542153219210b4a7a9b5b7a471a4a5b3957392739173b2532153a3b24372b732a5327532a132978195717351b4a7b7a471a4a274b732a1324231a321))).map Grid.toRows)
private def box21931_6_gram2_run32 : Option (Grid 12) := box21931_6_gram2_run32Rows.map Grid.ofRows
private theorem box21931_6_gram2_run32_eq : (box21931_6_gram2_run0.bind (run row21931Orientation.signs 32 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7b7a44231542153219210b4a7a9b5b7a471a4a5b3957392739173b2532153a3b24372b732a5327532a132978195717351b4a7b7a471a4a274b732a1324231a321)) = box21931_6_gram2_run32 := by decide +kernel

private def box21931_6_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram2_run32.bind (run row21931Orientation.signs 32 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7))).map Grid.toRows)
private def box21931_6_gram2_run64 : Option (Grid 12) := box21931_6_gram2_run64Rows.map Grid.ofRows
private theorem box21931_6_gram2_run64_eq : (box21931_6_gram2_run32.bind (run row21931Orientation.signs 32 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7)) = box21931_6_gram2_run64 := by decide +kernel

private def box21931_6_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram2_run64.bind (run row21931Orientation.signs 32 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b24372))).map Grid.toRows)
private def box21931_6_gram2_run96 : Option (Grid 12) := box21931_6_gram2_run96Rows.map Grid.ofRows
private theorem box21931_6_gram2_run96_eq : (box21931_6_gram2_run64.bind (run row21931Orientation.signs 32 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b24372)) = box21931_6_gram2_run96 := by decide +kernel

private def box21931_6_gram2_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram2_run96.bind (run row21931Orientation.signs 31 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b3))).map Grid.toRows)
private def box21931_6_gram2_run128 : Option (Grid 12) := box21931_6_gram2_run128Rows.map Grid.ofRows
private theorem box21931_6_gram2_run128_eq : (box21931_6_gram2_run96.bind (run row21931Orientation.signs 31 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b3)) = box21931_6_gram2_run128 := by decide +kernel

private theorem box21931_6_gram2_run : box21931_6_gram1_left.bind (run row21931Orientation.signs 159 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7b7a44231542153219210b4a7a9b5b7a471a4a5b3957392739173b2532153a3b24372b732a5327532a132978195717351b4a7b7a471a4a274b732a1324231a32153213210b4a7b7a42153a3b2a1b2a342a1423210b4a7a274b2532153b732b1324351a3414231542153213210b25321534372a142435132514231542153213210) = box21931_6_gram2_run128 :=
  run_from_eq row21931Orientation.signs 32 127 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7b7a44231542153219210b4a7a9b5b7a471a4a5b3957392739173b2532153a3b24372b732a5327532a132978195717351b4a7b7a471a4a274b732a1324231a32153213210b4a7b7a42153a3b2a1b2a342a1423210b4a7a274b2532153b732b1324351a3414231542153213210b25321534372a142435132514231542153213210 box21931_6_gram2_run0_eq (run_from_eq row21931Orientation.signs 32 95 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7b7a44231542153219210b4a7a9b5b7a471a4a5b3957392739173b2532153a3b24372b732a5327532a132978195717351b4a7b7a471a4a274b732a1324231a321 box21931_6_gram2_run32_eq (run_from_eq row21931Orientation.signs 32 63 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7 box21931_6_gram2_run64_eq (run_from_eq row21931Orientation.signs 32 31 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b24372 box21931_6_gram2_run96_eq (box21931_6_gram2_run128_eq))))

private def box21931_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_6_gram2_run128 0 0 2 4 (-133998965269417) false).map Grid.toRows)
private def box21931_6_gram2_left : Option (Grid 12) := box21931_6_gram2_leftRows.map Grid.ofRows
private theorem box21931_6_gram2_left_eq : splitChild? row21931Orientation.signs box21931_6_gram2_run128 0 0 2 4 (-133998965269417) false = box21931_6_gram2_left := by decide +kernel

private def box21931_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_6_gram2_run128 0 0 2 4 (-133998965269417) true).map Grid.toRows)
private def box21931_6_gram2_right : Option (Grid 12) := box21931_6_gram2_rightRows.map Grid.ofRows
private theorem box21931_6_gram2_right_eq : splitChild? row21931Orientation.signs box21931_6_gram2_run128 0 0 2 4 (-133998965269417) true = box21931_6_gram2_right := by decide +kernel

private def box21931_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram2_left.bind (run row21931Orientation.signs 32 0xb3a2b3923251a34192a0b2902190a130913092a690a6a096a674a274b054a054a5b3b2a3a9b2a3b260a2549243727642a051a3414231403194b092103210b4a7b09792a643b5b7a470a4a674a2747064b254b054a5b354b395739173b2532153a9b243727642a0425042b7327532a132978153717351a051a34142314031502192103210))).map Grid.toRows)
private def box21931_6_gram3_run0 : Option (Grid 12) := box21931_6_gram3_run0Rows.map Grid.ofRows
private theorem box21931_6_gram3_run0_eq : (box21931_6_gram2_left.bind (run row21931Orientation.signs 32 0xb3a2b3923251a34192a0b2902190a130913092a690a6a096a674a274b054a054a5b3b2a3a9b2a3b260a2549243727642a051a3414231403194b092103210b4a7b09792a643b5b7a470a4a674a2747064b254b054a5b354b395739173b2532153a9b243727642a0425042b7327532a132978153717351a051a34142314031502192103210)) = box21931_6_gram3_run0 := by decide +kernel

private def box21931_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram3_run0.bind (run row21931Orientation.signs 32 0xb3a2b3923251a34192a0b2902190a130913092a690a6a096a674a274b054a054a5b3b2a3a9b2a3b260a2549243727642a051a3414231403194b092103210b4a7b09792a6))).map Grid.toRows)
private def box21931_6_gram3_run32 : Option (Grid 12) := box21931_6_gram3_run32Rows.map Grid.ofRows
private theorem box21931_6_gram3_run32_eq : (box21931_6_gram3_run0.bind (run row21931Orientation.signs 32 0xb3a2b3923251a34192a0b2902190a130913092a690a6a096a674a274b054a054a5b3b2a3a9b2a3b260a2549243727642a051a3414231403194b092103210b4a7b09792a6)) = box21931_6_gram3_run32 := by decide +kernel

private def box21931_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram3_run32.bind (run row21931Orientation.signs 2 0xb3a2b392))).map Grid.toRows)
private def box21931_6_gram3_run64 : Option (Grid 12) := box21931_6_gram3_run64Rows.map Grid.ofRows
private theorem box21931_6_gram3_run64_eq : (box21931_6_gram3_run32.bind (run row21931Orientation.signs 2 0xb3a2b392)) = box21931_6_gram3_run64 := by decide +kernel

private theorem box21931_6_gram3_run : box21931_6_gram2_left.bind (run row21931Orientation.signs 66 0xb3a2b3923251a34192a0b2902190a130913092a690a6a096a674a274b054a054a5b3b2a3a9b2a3b260a2549243727642a051a3414231403194b092103210b4a7b09792a643b5b7a470a4a674a2747064b254b054a5b354b395739173b2532153a9b243727642a0425042b7327532a132978153717351a051a34142314031502192103210) = box21931_6_gram3_run64 :=
  run_from_eq row21931Orientation.signs 32 34 0xb3a2b3923251a34192a0b2902190a130913092a690a6a096a674a274b054a054a5b3b2a3a9b2a3b260a2549243727642a051a3414231403194b092103210b4a7b09792a643b5b7a470a4a674a2747064b254b054a5b354b395739173b2532153a9b243727642a0425042b7327532a132978153717351a051a34142314031502192103210 box21931_6_gram3_run0_eq (run_from_eq row21931Orientation.signs 32 2 0xb3a2b3923251a34192a0b2902190a130913092a690a6a096a674a274b054a054a5b3b2a3a9b2a3b260a2549243727642a051a3414231403194b092103210b4a7b09792a6 box21931_6_gram3_run32_eq (box21931_6_gram3_run64_eq))

def box21931_6_gram3 : Tree 12 := .close 66 0xb3a2b3923251a34192a0b2902190a130913092a690a6a096a674a274b054a054a5b3b2a3a9b2a3b260a2549243727642a051a3414231403194b092103210b4a7b09792a643b5b7a470a4a674a2747064b254b054a5b354b395739173b2532153a9b243727642a0425042b7327532a132978153717351a051a34142314031502192103210
private theorem box21931_6_gram3_checked : box21931_6_gram3.checkToFrom row21931Orientation.signs (fun _ => false) box21931_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box21931_6_gram3_run (by decide +kernel)

private def box21931_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram2_right.bind (run row21931Orientation.signs 29 0xb293b3a23251a341b2902190a130913092a690a6b096a096b05454b3b2a3a9b2a3b2b6a2b4a260a2a0924372a0514031502192a6a674a2747642))).map Grid.toRows)
private def box21931_6_gram4_run0 : Option (Grid 12) := box21931_6_gram4_run0Rows.map Grid.ofRows
private theorem box21931_6_gram4_run0_eq : (box21931_6_gram2_right.bind (run row21931Orientation.signs 29 0xb293b3a23251a341b2902190a130913092a690a6b096a096b05454b3b2a3a9b2a3b2b6a2b4a260a2a0924372a0514031502192a6a674a2747642)) = box21931_6_gram4_run0 := by decide +kernel

private theorem box21931_6_gram4_run : box21931_6_gram2_right.bind (run row21931Orientation.signs 29 0xb293b3a23251a341b2902190a130913092a690a6b096a096b05454b3b2a3a9b2a3b2b6a2b4a260a2a0924372a0514031502192a6a674a2747642) = box21931_6_gram4_run0 :=
  box21931_6_gram4_run0_eq

def box21931_6_gram4 : Tree 12 := .close 29 0xb293b3a23251a341b2902190a130913092a690a6b096a096b05454b3b2a3a9b2a3b2b6a2b4a260a2a0924372a0514031502192a6a674a2747642
private theorem box21931_6_gram4_checked : box21931_6_gram4.checkToFrom row21931Orientation.signs (fun _ => false) box21931_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box21931_6_gram4_run (by decide +kernel)

def box21931_6_gram2 : Tree 12 := .split 159 0xb4a792a6b7a471a4a674a274b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a274a5b354b3b2a39173b2532153a9b2a3b243727642b732a132978153717351a341423192103210b4a792a643b5b7a471a4a674a27454b3b2a391732153a9b2a3b243727642b732a13297817351a34142313210b4a792a643b5b7a471a4a67454b3b2a3b2532153a9b2a3b243727642b732a1327351a3413210b4a743b5b7a4a274b4a7b7a44231542153219210b4a7a9b5b7a471a4a5b3957392739173b2532153a3b24372b732a5327532a132978195717351b4a7b7a471a4a274b732a1324231a32153213210b4a7b7a42153a3b2a1b2a342a1423210b4a7a274b2532153b732b1324351a3414231542153213210b25321534372a142435132514231542153213210 2 4 (-133998965269417) box21931_6_gram3 box21931_6_gram4
private theorem box21931_6_gram2_checked : box21931_6_gram2.checkToFrom row21931Orientation.signs (fun _ => false) box21931_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box21931_6_gram2_run box21931_6_gram2_left_eq box21931_6_gram2_right_eq box21931_6_gram3_checked box21931_6_gram4_checked

private def box21931_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram1_right.bind (run row21931Orientation.signs 1 0x4021))).map Grid.toRows)
private def box21931_6_gram5_run0 : Option (Grid 12) := box21931_6_gram5_run0Rows.map Grid.ofRows
private theorem box21931_6_gram5_run0_eq : (box21931_6_gram1_right.bind (run row21931Orientation.signs 1 0x4021)) = box21931_6_gram5_run0 := by decide +kernel

private theorem box21931_6_gram5_run : box21931_6_gram1_right.bind (run row21931Orientation.signs 1 0x4021) = box21931_6_gram5_run0 :=
  box21931_6_gram5_run0_eq

def box21931_6_gram5 : Tree 12 := .close 1 0x4021
private theorem box21931_6_gram5_checked : box21931_6_gram5.checkToFrom row21931Orientation.signs (fun _ => false) box21931_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box21931_6_gram5_run (by decide +kernel)

def box21931_6_gram1 : Tree 12 := .split 0 0x0 1 2 (87770709322683) box21931_6_gram2 box21931_6_gram5
private theorem box21931_6_gram1_checked : box21931_6_gram1.checkToFrom row21931Orientation.signs (fun _ => false) box21931_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21931_6_gram1_run box21931_6_gram1_left_eq box21931_6_gram1_right_eq box21931_6_gram2_checked box21931_6_gram5_checked

private def box21931_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram0_right.bind (run row21931Orientation.signs 32 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210a398b4a7b7a4b753b2532153a842753221303210b4a742a6b7a4a674b75321537642753221303210b4a742a6b7a4a6742153764221303210b4a7b7a4b7532153753221303210b4a78264b753215321303210))).map Grid.toRows)
private def box21931_6_gram6_run0 : Option (Grid 12) := box21931_6_gram6_run0Rows.map Grid.ofRows
private theorem box21931_6_gram6_run0_eq : (box21931_6_gram0_right.bind (run row21931Orientation.signs 32 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210a398b4a7b7a4b753b2532153a842753221303210b4a742a6b7a4a674b75321537642753221303210b4a742a6b7a4a6742153764221303210b4a7b7a4b7532153753221303210b4a78264b753215321303210)) = box21931_6_gram6_run0 := by decide +kernel

private def box21931_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram6_run0.bind (run row21931Orientation.signs 25 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210a398b4a7b7a4b753b2532153a84275322130))).map Grid.toRows)
private def box21931_6_gram6_run32 : Option (Grid 12) := box21931_6_gram6_run32Rows.map Grid.ofRows
private theorem box21931_6_gram6_run32_eq : (box21931_6_gram6_run0.bind (run row21931Orientation.signs 25 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210a398b4a7b7a4b753b2532153a84275322130)) = box21931_6_gram6_run32 := by decide +kernel

private theorem box21931_6_gram6_run : box21931_6_gram0_right.bind (run row21931Orientation.signs 57 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210a398b4a7b7a4b753b2532153a842753221303210b4a742a6b7a4a674b75321537642753221303210b4a742a6b7a4a6742153764221303210b4a7b7a4b7532153753221303210b4a78264b753215321303210) = box21931_6_gram6_run32 :=
  run_from_eq row21931Orientation.signs 32 25 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210a398b4a7b7a4b753b2532153a842753221303210b4a742a6b7a4a674b75321537642753221303210b4a742a6b7a4a6742153764221303210b4a7b7a4b7532153753221303210b4a78264b753215321303210 box21931_6_gram6_run0_eq (box21931_6_gram6_run32_eq)

private def box21931_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_6_gram6_run32 0 0 1 2 (87770709322683) false).map Grid.toRows)
private def box21931_6_gram6_left : Option (Grid 12) := box21931_6_gram6_leftRows.map Grid.ofRows
private theorem box21931_6_gram6_left_eq : splitChild? row21931Orientation.signs box21931_6_gram6_run32 0 0 1 2 (87770709322683) false = box21931_6_gram6_left := by decide +kernel

private def box21931_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_6_gram6_run32 0 0 1 2 (87770709322683) true).map Grid.toRows)
private def box21931_6_gram6_right : Option (Grid 12) := box21931_6_gram6_rightRows.map Grid.ofRows
private theorem box21931_6_gram6_right_eq : splitChild? row21931Orientation.signs box21931_6_gram6_run32 0 0 1 2 (87770709322683) true = box21931_6_gram6_right := by decide +kernel

private def box21931_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram6_left.bind (run row21931Orientation.signs 32 0xa09490a3a9b294b2a3b2b4a2a092a9b092a0a960946092a6a096a674a274b2a3a9b2a3b2b0a260727642b042a0427042a051a34142314031a9b5a274a5b3b2a343a24372a342a532a132b0514231a2749283a3b243b24372a342423150213210b4a7b7a4a27482749573b253215343b243727532b13242313210b4a7b7a4215343b2b73253213210b4a7b7a4b2532153b732703232515321))).map Grid.toRows)
private def box21931_6_gram7_run0 : Option (Grid 12) := box21931_6_gram7_run0Rows.map Grid.ofRows
private theorem box21931_6_gram7_run0_eq : (box21931_6_gram6_left.bind (run row21931Orientation.signs 32 0xa09490a3a9b294b2a3b2b4a2a092a9b092a0a960946092a6a096a674a274b2a3a9b2a3b2b0a260727642b042a0427042a051a34142314031a9b5a274a5b3b2a343a24372a342a532a132b0514231a2749283a3b243b24372a342423150213210b4a7b7a4a27482749573b253215343b243727532b13242313210b4a7b7a4215343b2b73253213210b4a7b7a4b2532153b732703232515321)) = box21931_6_gram7_run0 := by decide +kernel

private def box21931_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram7_run0.bind (run row21931Orientation.signs 32 0xa09490a3a9b294b2a3b2b4a2a092a9b092a0a960946092a6a096a674a274b2a3a9b2a3b2b0a260727642b042a0427042a051a34142314031a9b5a274a5b3b2a343a24372a342a532a132b0514231a2749283a3b243b24372))).map Grid.toRows)
private def box21931_6_gram7_run32 : Option (Grid 12) := box21931_6_gram7_run32Rows.map Grid.ofRows
private theorem box21931_6_gram7_run32_eq : (box21931_6_gram7_run0.bind (run row21931Orientation.signs 32 0xa09490a3a9b294b2a3b2b4a2a092a9b092a0a960946092a6a096a674a274b2a3a9b2a3b2b0a260727642b042a0427042a051a34142314031a9b5a274a5b3b2a343a24372a342a532a132b0514231a2749283a3b243b24372)) = box21931_6_gram7_run32 := by decide +kernel

private def box21931_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram7_run32.bind (run row21931Orientation.signs 12 0xa09490a3a9b294b2a3b2b4a2a092a9b092a0a960946092a6))).map Grid.toRows)
private def box21931_6_gram7_run64 : Option (Grid 12) := box21931_6_gram7_run64Rows.map Grid.ofRows
private theorem box21931_6_gram7_run64_eq : (box21931_6_gram7_run32.bind (run row21931Orientation.signs 12 0xa09490a3a9b294b2a3b2b4a2a092a9b092a0a960946092a6)) = box21931_6_gram7_run64 := by decide +kernel

private theorem box21931_6_gram7_run : box21931_6_gram6_left.bind (run row21931Orientation.signs 76 0xa09490a3a9b294b2a3b2b4a2a092a9b092a0a960946092a6a096a674a274b2a3a9b2a3b2b0a260727642b042a0427042a051a34142314031a9b5a274a5b3b2a343a24372a342a532a132b0514231a2749283a3b243b24372a342423150213210b4a7b7a4a27482749573b253215343b243727532b13242313210b4a7b7a4215343b2b73253213210b4a7b7a4b2532153b732703232515321) = box21931_6_gram7_run64 :=
  run_from_eq row21931Orientation.signs 32 44 0xa09490a3a9b294b2a3b2b4a2a092a9b092a0a960946092a6a096a674a274b2a3a9b2a3b2b0a260727642b042a0427042a051a34142314031a9b5a274a5b3b2a343a24372a342a532a132b0514231a2749283a3b243b24372a342423150213210b4a7b7a4a27482749573b253215343b243727532b13242313210b4a7b7a4215343b2b73253213210b4a7b7a4b2532153b732703232515321 box21931_6_gram7_run0_eq (run_from_eq row21931Orientation.signs 32 12 0xa09490a3a9b294b2a3b2b4a2a092a9b092a0a960946092a6a096a674a274b2a3a9b2a3b2b0a260727642b042a0427042a051a34142314031a9b5a274a5b3b2a343a24372a342a532a132b0514231a2749283a3b243b24372 box21931_6_gram7_run32_eq (box21931_6_gram7_run64_eq))

def box21931_6_gram7 : Tree 12 := .close 76 0xa09490a3a9b294b2a3b2b4a2a092a9b092a0a960946092a6a096a674a274b2a3a9b2a3b2b0a260727642b042a0427042a051a34142314031a9b5a274a5b3b2a343a24372a342a532a132b0514231a2749283a3b243b24372a342423150213210b4a7b7a4a27482749573b253215343b243727532b13242313210b4a7b7a4215343b2b73253213210b4a7b7a4b2532153b732703232515321
private theorem box21931_6_gram7_checked : box21931_6_gram7.checkToFrom row21931Orientation.signs (fun _ => false) box21931_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box21931_6_gram7_run (by decide +kernel)

private def box21931_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_6_gram6_right.bind (run row21931Orientation.signs 23 0x97b5b7a495737532b432537197217321213092103210b4a7b7a49173b2534372b732713297217321213092103210))).map Grid.toRows)
private def box21931_6_gram8_run0 : Option (Grid 12) := box21931_6_gram8_run0Rows.map Grid.ofRows
private theorem box21931_6_gram8_run0_eq : (box21931_6_gram6_right.bind (run row21931Orientation.signs 23 0x97b5b7a495737532b432537197217321213092103210b4a7b7a49173b2534372b732713297217321213092103210)) = box21931_6_gram8_run0 := by decide +kernel

private theorem box21931_6_gram8_run : box21931_6_gram6_right.bind (run row21931Orientation.signs 23 0x97b5b7a495737532b432537197217321213092103210b4a7b7a49173b2534372b732713297217321213092103210) = box21931_6_gram8_run0 :=
  box21931_6_gram8_run0_eq

def box21931_6_gram8 : Tree 12 := .close 23 0x97b5b7a495737532b432537197217321213092103210b4a7b7a49173b2534372b732713297217321213092103210
private theorem box21931_6_gram8_checked : box21931_6_gram8.checkToFrom row21931Orientation.signs (fun _ => false) box21931_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box21931_6_gram8_run (by decide +kernel)

def box21931_6_gram6 : Tree 12 := .split 57 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210a398b4a7b7a4b753b2532153a842753221303210b4a742a6b7a4a674b75321537642753221303210b4a742a6b7a4a6742153764221303210b4a7b7a4b7532153753221303210b4a78264b753215321303210 1 2 (87770709322683) box21931_6_gram7 box21931_6_gram8
private theorem box21931_6_gram6_checked : box21931_6_gram6.checkToFrom row21931Orientation.signs (fun _ => false) box21931_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21931_6_gram6_run box21931_6_gram6_left_eq box21931_6_gram6_right_eq box21931_6_gram7_checked box21931_6_gram8_checked

def box21931_6_gram0 : Tree 12 := .split 22 0x213032109173215397813210213032109175768497839583b273215395718571537173513251853121303210 2 4 (-115224863587317) box21931_6_gram1 box21931_6_gram6
private theorem box21931_6_gram0_checked : box21931_6_gram0.checkToFrom row21931Orientation.signs (fun _ => false) box21931_6_start = true :=
  Tree.checkToFrom_split_eq box21931_6_gram0_run box21931_6_gram0_left_eq box21931_6_gram0_right_eq box21931_6_gram1_checked box21931_6_gram6_checked

def box21931_6 : CoherenceTree 12 := .box box21931_6_gram0

theorem box21931_6_checked : box21931_6.withAngles row21931Pattern row21931Orientation.signs row21931Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21931Pattern) (s := row21931Orientation.signs) (cuts := row21931Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21931_6_gram0)
    box21931_6_start_eq box21931_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
