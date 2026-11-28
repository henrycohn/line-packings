module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12717_11_start : Option (Grid 12) := box12717_11_startRows.map Grid.ofRows
private theorem box12717_11_start_eq : (some (angleStart row12717Pattern row12717Cuts (207851678114774, 208221114021707))) = box12717_11_start := by decide +kernel

private def box12717_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_11_start.bind (run row12717Orientation.signs 24 0x9543403174985398b384b49398439543814353984398b384b4939843954353984398b384b4939843954361a743955394))).map Grid.toRows)
private def box12717_11_gram0_run0 : Option (Grid 12) := box12717_11_gram0_run0Rows.map Grid.ofRows
private theorem box12717_11_gram0_run0_eq : (box12717_11_start.bind (run row12717Orientation.signs 24 0x9543403174985398b384b49398439543814353984398b384b4939843954353984398b384b4939843954361a743955394)) = box12717_11_gram0_run0 := by decide +kernel

private theorem box12717_11_gram0_run : box12717_11_start.bind (run row12717Orientation.signs 24 0x9543403174985398b384b49398439543814353984398b384b4939843954353984398b384b4939843954361a743955394) = box12717_11_gram0_run0 :=
  box12717_11_gram0_run0_eq

private def box12717_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_11_gram0_run0 0 0 3 10 (-134631305759457) false).map Grid.toRows)
private def box12717_11_gram0_left : Option (Grid 12) := box12717_11_gram0_leftRows.map Grid.ofRows
private theorem box12717_11_gram0_left_eq : splitChild? row12717Orientation.signs box12717_11_gram0_run0 0 0 3 10 (-134631305759457) false = box12717_11_gram0_left := by decide +kernel

private def box12717_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_11_gram0_run0 0 0 3 10 (-134631305759457) true).map Grid.toRows)
private def box12717_11_gram0_right : Option (Grid 12) := box12717_11_gram0_rightRows.map Grid.ofRows
private theorem box12717_11_gram0_right_eq : splitChild? row12717Orientation.signs box12717_11_gram0_run0 0 0 3 10 (-134631305759457) true = box12717_11_gram0_right := by decide +kernel

private def box12717_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_11_gram0_left.bind (run row12717Orientation.signs 2 0xa954a943))).map Grid.toRows)
private def box12717_11_gram1_run0 : Option (Grid 12) := box12717_11_gram1_run0Rows.map Grid.ofRows
private theorem box12717_11_gram1_run0_eq : (box12717_11_gram0_left.bind (run row12717Orientation.signs 2 0xa954a943)) = box12717_11_gram1_run0 := by decide +kernel

private theorem box12717_11_gram1_run : box12717_11_gram0_left.bind (run row12717Orientation.signs 2 0xa954a943) = box12717_11_gram1_run0 :=
  box12717_11_gram1_run0_eq

private def box12717_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_11_gram1_run0 0 0 3 10 (-171426209890582) false).map Grid.toRows)
private def box12717_11_gram1_left : Option (Grid 12) := box12717_11_gram1_leftRows.map Grid.ofRows
private theorem box12717_11_gram1_left_eq : splitChild? row12717Orientation.signs box12717_11_gram1_run0 0 0 3 10 (-171426209890582) false = box12717_11_gram1_left := by decide +kernel

private def box12717_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_11_gram1_run0 0 0 3 10 (-171426209890582) true).map Grid.toRows)
private def box12717_11_gram1_right : Option (Grid 12) := box12717_11_gram1_rightRows.map Grid.ofRows
private theorem box12717_11_gram1_right_eq : splitChild? row12717Orientation.signs box12717_11_gram1_run0 0 0 3 10 (-171426209890582) true = box12717_11_gram1_right := by decide +kernel

private def box12717_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_11_gram1_left.bind (run row12717Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12717_11_gram2_run0 : Option (Grid 12) := box12717_11_gram2_run0Rows.map Grid.ofRows
private theorem box12717_11_gram2_run0_eq : (box12717_11_gram1_left.bind (run row12717Orientation.signs 1 0xa031)) = box12717_11_gram2_run0 := by decide +kernel

private theorem box12717_11_gram2_run : box12717_11_gram1_left.bind (run row12717Orientation.signs 1 0xa031) = box12717_11_gram2_run0 :=
  box12717_11_gram2_run0_eq

def box12717_11_gram2 : Tree 12 := .close 1 0xa031
private theorem box12717_11_gram2_checked : box12717_11_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box12717_11_gram2_run (by decide +kernel)

private def box12717_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_11_gram1_right.bind (run row12717Orientation.signs 4 0x91a7914393a787a3))).map Grid.toRows)
private def box12717_11_gram3_run0 : Option (Grid 12) := box12717_11_gram3_run0Rows.map Grid.ofRows
private theorem box12717_11_gram3_run0_eq : (box12717_11_gram1_right.bind (run row12717Orientation.signs 4 0x91a7914393a787a3)) = box12717_11_gram3_run0 := by decide +kernel

private theorem box12717_11_gram3_run : box12717_11_gram1_right.bind (run row12717Orientation.signs 4 0x91a7914393a787a3) = box12717_11_gram3_run0 :=
  box12717_11_gram3_run0_eq

private def box12717_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_11_gram3_run0 0 0 3 4 (50049143073933) false).map Grid.toRows)
private def box12717_11_gram3_left : Option (Grid 12) := box12717_11_gram3_leftRows.map Grid.ofRows
private theorem box12717_11_gram3_left_eq : splitChild? row12717Orientation.signs box12717_11_gram3_run0 0 0 3 4 (50049143073933) false = box12717_11_gram3_left := by decide +kernel

private def box12717_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_11_gram3_run0 0 0 3 4 (50049143073933) true).map Grid.toRows)
private def box12717_11_gram3_right : Option (Grid 12) := box12717_11_gram3_rightRows.map Grid.ofRows
private theorem box12717_11_gram3_right_eq : splitChild? row12717Orientation.signs box12717_11_gram3_run0 0 0 3 4 (50049143073933) true = box12717_11_gram3_right := by decide +kernel

private def box12717_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_11_gram3_left.bind (run row12717Orientation.signs 23 0x643064b963a796a163a160a1a67161a06120a07360a221a0b498a194a05470935093a07390437081873190314031))).map Grid.toRows)
private def box12717_11_gram4_run0 : Option (Grid 12) := box12717_11_gram4_run0Rows.map Grid.ofRows
private theorem box12717_11_gram4_run0_eq : (box12717_11_gram3_left.bind (run row12717Orientation.signs 23 0x643064b963a796a163a160a1a67161a06120a07360a221a0b498a194a05470935093a07390437081873190314031)) = box12717_11_gram4_run0 := by decide +kernel

private theorem box12717_11_gram4_run : box12717_11_gram3_left.bind (run row12717Orientation.signs 23 0x643064b963a796a163a160a1a67161a06120a07360a221a0b498a194a05470935093a07390437081873190314031) = box12717_11_gram4_run0 :=
  box12717_11_gram4_run0_eq

def box12717_11_gram4 : Tree 12 := .close 23 0x643064b963a796a163a160a1a67161a06120a07360a221a0b498a194a05470935093a07390437081873190314031
private theorem box12717_11_gram4_checked : box12717_11_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12717_11_gram4_run (by decide +kernel)

private def box12717_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_11_gram3_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_11_gram5_run0 : Option (Grid 12) := box12717_11_gram5_run0Rows.map Grid.ofRows
private theorem box12717_11_gram5_run0_eq : (box12717_11_gram3_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_11_gram5_run0 := by decide +kernel

private theorem box12717_11_gram5_run : box12717_11_gram3_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_11_gram5_run0 :=
  box12717_11_gram5_run0_eq

def box12717_11_gram5 : Tree 12 := .close 1 0x9341
private theorem box12717_11_gram5_checked : box12717_11_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box12717_11_gram5_run (by decide +kernel)

def box12717_11_gram3 : Tree 12 := .split 4 0x91a7914393a787a3 3 4 (50049143073933) box12717_11_gram4 box12717_11_gram5
private theorem box12717_11_gram3_checked : box12717_11_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12717_11_gram3_run box12717_11_gram3_left_eq box12717_11_gram3_right_eq box12717_11_gram4_checked box12717_11_gram5_checked

def box12717_11_gram1 : Tree 12 := .split 2 0xa954a943 3 10 (-171426209890582) box12717_11_gram2 box12717_11_gram3
private theorem box12717_11_gram1_checked : box12717_11_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_11_gram1_run box12717_11_gram1_left_eq box12717_11_gram1_right_eq box12717_11_gram2_checked box12717_11_gram3_checked

private def box12717_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_11_gram0_right.bind (run row12717Orientation.signs 32 0x5194a0548193a0735073708191a78795a19475a191a7a194519491a7a19491a7a19491a7a194509891a7a1949143904391a7a19491a7a19493a791a7a395a19491439081903193a791a7a39575a4a19496b38193914374a993a763a791a7a394a954a953))).map Grid.toRows)
private def box12717_11_gram6_run0 : Option (Grid 12) := box12717_11_gram6_run0Rows.map Grid.ofRows
private theorem box12717_11_gram6_run0_eq : (box12717_11_gram0_right.bind (run row12717Orientation.signs 32 0x5194a0548193a0735073708191a78795a19475a191a7a194519491a7a19491a7a19491a7a194509891a7a1949143904391a7a19491a7a19493a791a7a395a19491439081903193a791a7a39575a4a19496b38193914374a993a763a791a7a394a954a953)) = box12717_11_gram6_run0 := by decide +kernel

private def box12717_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_11_gram6_run0.bind (run row12717Orientation.signs 18 0x5194a0548193a0735073708191a78795a19475a191a7a194519491a7a19491a7a19491a7))).map Grid.toRows)
private def box12717_11_gram6_run32 : Option (Grid 12) := box12717_11_gram6_run32Rows.map Grid.ofRows
private theorem box12717_11_gram6_run32_eq : (box12717_11_gram6_run0.bind (run row12717Orientation.signs 18 0x5194a0548193a0735073708191a78795a19475a191a7a194519491a7a19491a7a19491a7)) = box12717_11_gram6_run32 := by decide +kernel

private theorem box12717_11_gram6_run : box12717_11_gram0_right.bind (run row12717Orientation.signs 50 0x5194a0548193a0735073708191a78795a19475a191a7a194519491a7a19491a7a19491a7a194509891a7a1949143904391a7a19491a7a19493a791a7a395a19491439081903193a791a7a39575a4a19496b38193914374a993a763a791a7a394a954a953) = box12717_11_gram6_run32 :=
  run_from_eq row12717Orientation.signs 32 18 0x5194a0548193a0735073708191a78795a19475a191a7a194519491a7a19491a7a19491a7a194509891a7a1949143904391a7a19491a7a19493a791a7a395a19491439081903193a791a7a39575a4a19496b38193914374a993a763a791a7a394a954a953 box12717_11_gram6_run0_eq (box12717_11_gram6_run32_eq)

private def box12717_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_11_gram6_run32 0 0 3 10 (-105288922842098) false).map Grid.toRows)
private def box12717_11_gram6_left : Option (Grid 12) := box12717_11_gram6_leftRows.map Grid.ofRows
private theorem box12717_11_gram6_left_eq : splitChild? row12717Orientation.signs box12717_11_gram6_run32 0 0 3 10 (-105288922842098) false = box12717_11_gram6_left := by decide +kernel

private def box12717_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_11_gram6_run32 0 0 3 10 (-105288922842098) true).map Grid.toRows)
private def box12717_11_gram6_right : Option (Grid 12) := box12717_11_gram6_rightRows.map Grid.ofRows
private theorem box12717_11_gram6_right_eq : splitChild? row12717Orientation.signs box12717_11_gram6_run32 0 0 3 10 (-105288922842098) true = box12717_11_gram6_right := by decide +kernel

private def box12717_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_11_gram6_left.bind (run row12717Orientation.signs 22 0x604363a260a1647161a061306320321064b9b49821a6a194914360a2615221a093a76597a07375a170818731))).map Grid.toRows)
private def box12717_11_gram7_run0 : Option (Grid 12) := box12717_11_gram7_run0Rows.map Grid.ofRows
private theorem box12717_11_gram7_run0_eq : (box12717_11_gram6_left.bind (run row12717Orientation.signs 22 0x604363a260a1647161a061306320321064b9b49821a6a194914360a2615221a093a76597a07375a170818731)) = box12717_11_gram7_run0 := by decide +kernel

private theorem box12717_11_gram7_run : box12717_11_gram6_left.bind (run row12717Orientation.signs 22 0x604363a260a1647161a061306320321064b9b49821a6a194914360a2615221a093a76597a07375a170818731) = box12717_11_gram7_run0 :=
  box12717_11_gram7_run0_eq

def box12717_11_gram7 : Tree 12 := .close 22 0x604363a260a1647161a061306320321064b9b49821a6a194914360a2615221a093a76597a07375a170818731
private theorem box12717_11_gram7_checked : box12717_11_gram7.checkToFrom row12717Orientation.signs (fun _ => false) box12717_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12717_11_gram7_run (by decide +kernel)

private def box12717_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_11_gram6_right.bind (run row12717Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12717_11_gram8_run0 : Option (Grid 12) := box12717_11_gram8_run0Rows.map Grid.ofRows
private theorem box12717_11_gram8_run0_eq : (box12717_11_gram6_right.bind (run row12717Orientation.signs 1 0xa031)) = box12717_11_gram8_run0 := by decide +kernel

private theorem box12717_11_gram8_run : box12717_11_gram6_right.bind (run row12717Orientation.signs 1 0xa031) = box12717_11_gram8_run0 :=
  box12717_11_gram8_run0_eq

def box12717_11_gram8 : Tree 12 := .close 1 0xa031
private theorem box12717_11_gram8_checked : box12717_11_gram8.checkToFrom row12717Orientation.signs (fun _ => false) box12717_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box12717_11_gram8_run (by decide +kernel)

def box12717_11_gram6 : Tree 12 := .split 50 0x5194a0548193a0735073708191a78795a19475a191a7a194519491a7a19491a7a19491a7a194509891a7a1949143904391a7a19491a7a19493a791a7a395a19491439081903193a791a7a39575a4a19496b38193914374a993a763a791a7a394a954a953 3 10 (-105288922842098) box12717_11_gram7 box12717_11_gram8
private theorem box12717_11_gram6_checked : box12717_11_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12717_11_gram6_run box12717_11_gram6_left_eq box12717_11_gram6_right_eq box12717_11_gram7_checked box12717_11_gram8_checked

def box12717_11_gram0 : Tree 12 := .split 24 0x9543403174985398b384b49398439543814353984398b384b4939843954353984398b384b4939843954361a743955394 3 10 (-134631305759457) box12717_11_gram1 box12717_11_gram6
private theorem box12717_11_gram0_checked : box12717_11_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_11_start = true :=
  Tree.checkToFrom_split_eq box12717_11_gram0_run box12717_11_gram0_left_eq box12717_11_gram0_right_eq box12717_11_gram1_checked box12717_11_gram6_checked

def box12717_11 : CoherenceTree 12 := .box box12717_11_gram0

theorem box12717_11_checked : box12717_11.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12717_11_gram0)
    box12717_11_start_eq box12717_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
