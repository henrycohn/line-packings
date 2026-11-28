module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21892 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21892_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21892Pattern row21892Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box21892_1_start : Option (Grid 12) := box21892_1_startRows.map Grid.ofRows
private theorem box21892_1_start_eq : (some (angleStart row21892Pattern row21892Cuts (204526754952379, 205265626766245))) = box21892_1_start := by decide +kernel

private def box21892_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_1_start.bind (run row21892Orientation.signs 32 0xb27321532130321073b8b198b1a5b5739173b75321532130321073b8b75321532130321073b8b75321532130321073b8b75321532130321073b8b753215373b8a1869175b093b1839573b75395727351))).map Grid.toRows)
private def box21892_1_gram0_run0 : Option (Grid 12) := box21892_1_gram0_run0Rows.map Grid.ofRows
private theorem box21892_1_gram0_run0_eq : (box21892_1_start.bind (run row21892Orientation.signs 32 0xb27321532130321073b8b198b1a5b5739173b75321532130321073b8b75321532130321073b8b75321532130321073b8b75321532130321073b8b753215373b8a1869175b093b1839573b75395727351)) = box21892_1_gram0_run0 := by decide +kernel

private def box21892_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_1_gram0_run0.bind (run row21892Orientation.signs 8 0xb27321532130321073b8b198b1a5b573))).map Grid.toRows)
private def box21892_1_gram0_run32 : Option (Grid 12) := box21892_1_gram0_run32Rows.map Grid.ofRows
private theorem box21892_1_gram0_run32_eq : (box21892_1_gram0_run0.bind (run row21892Orientation.signs 8 0xb27321532130321073b8b198b1a5b573)) = box21892_1_gram0_run32 := by decide +kernel

private theorem box21892_1_gram0_run : box21892_1_start.bind (run row21892Orientation.signs 40 0xb27321532130321073b8b198b1a5b5739173b75321532130321073b8b75321532130321073b8b75321532130321073b8b75321532130321073b8b753215373b8a1869175b093b1839573b75395727351) = box21892_1_gram0_run32 :=
  run_from_eq row21892Orientation.signs 32 8 0xb27321532130321073b8b198b1a5b5739173b75321532130321073b8b75321532130321073b8b75321532130321073b8b75321532130321073b8b753215373b8a1869175b093b1839573b75395727351 box21892_1_gram0_run0_eq (box21892_1_gram0_run32_eq)

private def box21892_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_1_gram0_run32 0 0 2 11 (-102503650474592) false).map Grid.toRows)
private def box21892_1_gram0_left : Option (Grid 12) := box21892_1_gram0_leftRows.map Grid.ofRows
private theorem box21892_1_gram0_left_eq : splitChild? row21892Orientation.signs box21892_1_gram0_run32 0 0 2 11 (-102503650474592) false = box21892_1_gram0_left := by decide +kernel

private def box21892_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_1_gram0_run32 0 0 2 11 (-102503650474592) true).map Grid.toRows)
private def box21892_1_gram0_right : Option (Grid 12) := box21892_1_gram0_rightRows.map Grid.ofRows
private theorem box21892_1_gram0_right_eq : splitChild? row21892Orientation.signs box21892_1_gram0_run32 0 0 2 11 (-102503650474592) true = box21892_1_gram0_right := by decide +kernel

private def box21892_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_1_gram0_left.bind (run row21892Orientation.signs 2 0xb352b532))).map Grid.toRows)
private def box21892_1_gram1_run0 : Option (Grid 12) := box21892_1_gram1_run0Rows.map Grid.ofRows
private theorem box21892_1_gram1_run0_eq : (box21892_1_gram0_left.bind (run row21892Orientation.signs 2 0xb352b532)) = box21892_1_gram1_run0 := by decide +kernel

private theorem box21892_1_gram1_run : box21892_1_gram0_left.bind (run row21892Orientation.signs 2 0xb352b532) = box21892_1_gram1_run0 :=
  box21892_1_gram1_run0_eq

def box21892_1_gram1 : Tree 12 := .close 2 0xb352b532
private theorem box21892_1_gram1_checked : box21892_1_gram1.checkToFrom row21892Orientation.signs (fun _ => false) box21892_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box21892_1_gram1_run (by decide +kernel)

private def box21892_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_1_gram0_right.bind (run row21892Orientation.signs 32 0x821021b380b3b273b0328091b7818271b231b03121303210b198b1a582b381b321b39173b532321073b8b198a186b1a581b321b3b273917361b2b732b53273b8b198a186b1a581b3b273917361b2b732b53273b8b198a186b1a581b3b2739173b25361b2b732b532321073b8b198a186b1a5b2739173b253215361b2b732b5322130321073b8a186b1a5b273b253215361b2b732b53221303210b273b253215321303210))).map Grid.toRows)
private def box21892_1_gram2_run0 : Option (Grid 12) := box21892_1_gram2_run0Rows.map Grid.ofRows
private theorem box21892_1_gram2_run0_eq : (box21892_1_gram0_right.bind (run row21892Orientation.signs 32 0x821021b380b3b273b0328091b7818271b231b03121303210b198b1a582b381b321b39173b532321073b8b198a186b1a581b321b3b273917361b2b732b53273b8b198a186b1a581b3b273917361b2b732b53273b8b198a186b1a581b3b2739173b25361b2b732b532321073b8b198a186b1a5b2739173b253215361b2b732b5322130321073b8a186b1a5b273b253215361b2b732b53221303210b273b253215321303210)) = box21892_1_gram2_run0 := by decide +kernel

private def box21892_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_1_gram2_run0.bind (run row21892Orientation.signs 32 0x821021b380b3b273b0328091b7818271b231b03121303210b198b1a582b381b321b39173b532321073b8b198a186b1a581b321b3b273917361b2b732b53273b8b198a186b1a581b3b273917361b2b732b53273b8b198a186b1a581b3b2739173b25361b2))).map Grid.toRows)
private def box21892_1_gram2_run32 : Option (Grid 12) := box21892_1_gram2_run32Rows.map Grid.ofRows
private theorem box21892_1_gram2_run32_eq : (box21892_1_gram2_run0.bind (run row21892Orientation.signs 32 0x821021b380b3b273b0328091b7818271b231b03121303210b198b1a582b381b321b39173b532321073b8b198a186b1a581b321b3b273917361b2b732b53273b8b198a186b1a581b3b273917361b2b732b53273b8b198a186b1a581b3b2739173b25361b2)) = box21892_1_gram2_run32 := by decide +kernel

private def box21892_1_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_1_gram2_run32.bind (run row21892Orientation.signs 18 0x821021b380b3b273b0328091b7818271b231b03121303210b198b1a582b381b321b39173))).map Grid.toRows)
private def box21892_1_gram2_run64 : Option (Grid 12) := box21892_1_gram2_run64Rows.map Grid.ofRows
private theorem box21892_1_gram2_run64_eq : (box21892_1_gram2_run32.bind (run row21892Orientation.signs 18 0x821021b380b3b273b0328091b7818271b231b03121303210b198b1a582b381b321b39173)) = box21892_1_gram2_run64 := by decide +kernel

private theorem box21892_1_gram2_run : box21892_1_gram0_right.bind (run row21892Orientation.signs 82 0x821021b380b3b273b0328091b7818271b231b03121303210b198b1a582b381b321b39173b532321073b8b198a186b1a581b321b3b273917361b2b732b53273b8b198a186b1a581b3b273917361b2b732b53273b8b198a186b1a581b3b2739173b25361b2b732b532321073b8b198a186b1a5b2739173b253215361b2b732b5322130321073b8a186b1a5b273b253215361b2b732b53221303210b273b253215321303210) = box21892_1_gram2_run64 :=
  run_from_eq row21892Orientation.signs 32 50 0x821021b380b3b273b0328091b7818271b231b03121303210b198b1a582b381b321b39173b532321073b8b198a186b1a581b321b3b273917361b2b732b53273b8b198a186b1a581b3b273917361b2b732b53273b8b198a186b1a581b3b2739173b25361b2b732b532321073b8b198a186b1a5b2739173b253215361b2b732b5322130321073b8a186b1a5b273b253215361b2b732b53221303210b273b253215321303210 box21892_1_gram2_run0_eq (run_from_eq row21892Orientation.signs 32 18 0x821021b380b3b273b0328091b7818271b231b03121303210b198b1a582b381b321b39173b532321073b8b198a186b1a581b321b3b273917361b2b732b53273b8b198a186b1a581b3b273917361b2b732b53273b8b198a186b1a581b3b2739173b25361b2 box21892_1_gram2_run32_eq (box21892_1_gram2_run64_eq))

def box21892_1_gram2 : Tree 12 := .close 82 0x821021b380b3b273b0328091b7818271b231b03121303210b198b1a582b381b321b39173b532321073b8b198a186b1a581b321b3b273917361b2b732b53273b8b198a186b1a581b3b273917361b2b732b53273b8b198a186b1a581b3b2739173b25361b2b732b532321073b8b198a186b1a5b2739173b253215361b2b732b5322130321073b8a186b1a5b273b253215361b2b732b53221303210b273b253215321303210
private theorem box21892_1_gram2_checked : box21892_1_gram2.checkToFrom row21892Orientation.signs (fun _ => false) box21892_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box21892_1_gram2_run (by decide +kernel)

def box21892_1_gram0 : Tree 12 := .split 40 0xb27321532130321073b8b198b1a5b5739173b75321532130321073b8b75321532130321073b8b75321532130321073b8b75321532130321073b8b753215373b8a1869175b093b1839573b75395727351 2 11 (-102503650474592) box21892_1_gram1 box21892_1_gram2
private theorem box21892_1_gram0_checked : box21892_1_gram0.checkToFrom row21892Orientation.signs (fun _ => false) box21892_1_start = true :=
  Tree.checkToFrom_split_eq box21892_1_gram0_run box21892_1_gram0_left_eq box21892_1_gram0_right_eq box21892_1_gram1_checked box21892_1_gram2_checked

def box21892_1 : CoherenceTree 12 := .box box21892_1_gram0

theorem box21892_1_checked : box21892_1.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21892Pattern) (s := row21892Orientation.signs) (cuts := row21892Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box21892_1_gram0)
    box21892_1_start_eq box21892_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
