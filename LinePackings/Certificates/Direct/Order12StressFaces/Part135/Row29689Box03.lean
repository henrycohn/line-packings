module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box29689_3_start : Option (Grid 12) := box29689_3_startRows.map Grid.ofRows
private theorem box29689_3_start_eq : (some (angleStart row29689Pattern row29689Cuts (205635062673177, 206004498580110))) = box29689_3_start := by decide +kernel

private def box29689_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_3_start.bind (run row29689Orientation.signs 12 0x70623210b4a760a2a47021303210b2a760a7819485912130))).map Grid.toRows)
private def box29689_3_gram0_run0 : Option (Grid 12) := box29689_3_gram0_run0Rows.map Grid.ofRows
private theorem box29689_3_gram0_run0_eq : (box29689_3_start.bind (run row29689Orientation.signs 12 0x70623210b4a760a2a47021303210b2a760a7819485912130)) = box29689_3_gram0_run0 := by decide +kernel

private theorem box29689_3_gram0_run : box29689_3_start.bind (run row29689Orientation.signs 12 0x70623210b4a760a2a47021303210b2a760a7819485912130) = box29689_3_gram0_run0 :=
  box29689_3_gram0_run0_eq

private def box29689_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_3_gram0_run0 0 0 2 3 (82541775892064) false).map Grid.toRows)
private def box29689_3_gram0_left : Option (Grid 12) := box29689_3_gram0_leftRows.map Grid.ofRows
private theorem box29689_3_gram0_left_eq : splitChild? row29689Orientation.signs box29689_3_gram0_run0 0 0 2 3 (82541775892064) false = box29689_3_gram0_left := by decide +kernel

private def box29689_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_3_gram0_run0 0 0 2 3 (82541775892064) true).map Grid.toRows)
private def box29689_3_gram0_right : Option (Grid 12) := box29689_3_gram0_rightRows.map Grid.ofRows
private theorem box29689_3_gram0_right_eq : splitChild? row29689Orientation.signs box29689_3_gram0_run0 0 0 2 3 (82541775892064) true = box29689_3_gram0_right := by decide +kernel

private def box29689_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_3_gram0_left.bind (run row29689Orientation.signs 2 0xa153a532))).map Grid.toRows)
private def box29689_3_gram1_run0 : Option (Grid 12) := box29689_3_gram1_run0Rows.map Grid.ofRows
private theorem box29689_3_gram1_run0_eq : (box29689_3_gram0_left.bind (run row29689Orientation.signs 2 0xa153a532)) = box29689_3_gram1_run0 := by decide +kernel

private theorem box29689_3_gram1_run : box29689_3_gram0_left.bind (run row29689Orientation.signs 2 0xa153a532) = box29689_3_gram1_run0 :=
  box29689_3_gram1_run0_eq

private def box29689_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_3_gram1_run0 0 0 2 3 (50762665064875) false).map Grid.toRows)
private def box29689_3_gram1_left : Option (Grid 12) := box29689_3_gram1_leftRows.map Grid.ofRows
private theorem box29689_3_gram1_left_eq : splitChild? row29689Orientation.signs box29689_3_gram1_run0 0 0 2 3 (50762665064875) false = box29689_3_gram1_left := by decide +kernel

private def box29689_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_3_gram1_run0 0 0 2 3 (50762665064875) true).map Grid.toRows)
private def box29689_3_gram1_right : Option (Grid 12) := box29689_3_gram1_rightRows.map Grid.ofRows
private theorem box29689_3_gram1_right_eq : splitChild? row29689Orientation.signs box29689_3_gram1_run0 0 0 2 3 (50762665064875) true = box29689_3_gram1_right := by decide +kernel

private def box29689_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_3_gram1_left.bind (run row29689Orientation.signs 32 0x948694b595848632853254915291965194515321b4a0b470a4705470964095b7b09775a652a683969486b07597a350939653a53240a1a93150319621532121a0a47095b7b09775a6836497a392a3526361a27062a532a13290a140a1a921532121a0a4705263965373a263a260a27362a132a03292302130))).map Grid.toRows)
private def box29689_3_gram2_run0 : Option (Grid 12) := box29689_3_gram2_run0Rows.map Grid.ofRows
private theorem box29689_3_gram2_run0_eq : (box29689_3_gram1_left.bind (run row29689Orientation.signs 32 0x948694b595848632853254915291965194515321b4a0b470a4705470964095b7b09775a652a683969486b07597a350939653a53240a1a93150319621532121a0a47095b7b09775a6836497a392a3526361a27062a532a13290a140a1a921532121a0a4705263965373a263a260a27362a132a03292302130)) = box29689_3_gram2_run0 := by decide +kernel

private def box29689_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_3_gram2_run0.bind (run row29689Orientation.signs 28 0x948694b595848632853254915291965194515321b4a0b470a4705470964095b7b09775a652a683969486b07597a350939653a53240a1a931))).map Grid.toRows)
private def box29689_3_gram2_run32 : Option (Grid 12) := box29689_3_gram2_run32Rows.map Grid.ofRows
private theorem box29689_3_gram2_run32_eq : (box29689_3_gram2_run0.bind (run row29689Orientation.signs 28 0x948694b595848632853254915291965194515321b4a0b470a4705470964095b7b09775a652a683969486b07597a350939653a53240a1a931)) = box29689_3_gram2_run32 := by decide +kernel

private theorem box29689_3_gram2_run : box29689_3_gram1_left.bind (run row29689Orientation.signs 60 0x948694b595848632853254915291965194515321b4a0b470a4705470964095b7b09775a652a683969486b07597a350939653a53240a1a93150319621532121a0a47095b7b09775a6836497a392a3526361a27062a532a13290a140a1a921532121a0a4705263965373a263a260a27362a132a03292302130) = box29689_3_gram2_run32 :=
  run_from_eq row29689Orientation.signs 32 28 0x948694b595848632853254915291965194515321b4a0b470a4705470964095b7b09775a652a683969486b07597a350939653a53240a1a93150319621532121a0a47095b7b09775a6836497a392a3526361a27062a532a13290a140a1a921532121a0a4705263965373a263a260a27362a132a03292302130 box29689_3_gram2_run0_eq (box29689_3_gram2_run32_eq)

def box29689_3_gram2 : Tree 12 := .close 60 0x948694b595848632853254915291965194515321b4a0b470a4705470964095b7b09775a652a683969486b07597a350939653a53240a1a93150319621532121a0a47095b7b09775a6836497a392a3526361a27062a532a13290a140a1a921532121a0a4705263965373a263a260a27362a132a03292302130
private theorem box29689_3_gram2_checked : box29689_3_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box29689_3_gram2_run (by decide +kernel)

private def box29689_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_3_gram1_right.bind (run row29689Orientation.signs 20 0x52a640a1a521a47052a692a140a1a521a47052a640a1a521a47040a1a470526363a2a132a0322130))).map Grid.toRows)
private def box29689_3_gram3_run0 : Option (Grid 12) := box29689_3_gram3_run0Rows.map Grid.ofRows
private theorem box29689_3_gram3_run0_eq : (box29689_3_gram1_right.bind (run row29689Orientation.signs 20 0x52a640a1a521a47052a692a140a1a521a47052a640a1a521a47040a1a470526363a2a132a0322130)) = box29689_3_gram3_run0 := by decide +kernel

private theorem box29689_3_gram3_run : box29689_3_gram1_right.bind (run row29689Orientation.signs 20 0x52a640a1a521a47052a692a140a1a521a47052a640a1a521a47040a1a470526363a2a132a0322130) = box29689_3_gram3_run0 :=
  box29689_3_gram3_run0_eq

private def box29689_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_3_gram3_run0 0 0 2 3 (66652220478469) false).map Grid.toRows)
private def box29689_3_gram3_left : Option (Grid 12) := box29689_3_gram3_leftRows.map Grid.ofRows
private theorem box29689_3_gram3_left_eq : splitChild? row29689Orientation.signs box29689_3_gram3_run0 0 0 2 3 (66652220478469) false = box29689_3_gram3_left := by decide +kernel

private def box29689_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_3_gram3_run0 0 0 2 3 (66652220478469) true).map Grid.toRows)
private def box29689_3_gram3_right : Option (Grid 12) := box29689_3_gram3_rightRows.map Grid.ofRows
private theorem box29689_3_gram3_right_eq : splitChild? row29689Orientation.signs box29689_3_gram3_run0 0 0 2 3 (66652220478469) true = box29689_3_gram3_right := by decide +kernel

private def box29689_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_3_gram3_left.bind (run row29689Orientation.signs 32 0x859385638392539286728742953242a1859152919281925183215321a470429895b775a6816497a392a3a563526373a263a261a27362a932a532a132a03294a1a9215321a4702130))).map Grid.toRows)
private def box29689_3_gram4_run0 : Option (Grid 12) := box29689_3_gram4_run0Rows.map Grid.ofRows
private theorem box29689_3_gram4_run0_eq : (box29689_3_gram3_left.bind (run row29689Orientation.signs 32 0x859385638392539286728742953242a1859152919281925183215321a470429895b775a6816497a392a3a563526373a263a261a27362a932a532a132a03294a1a9215321a4702130)) = box29689_3_gram4_run0 := by decide +kernel

private def box29689_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_3_gram4_run0.bind (run row29689Orientation.signs 4 0x8593856383925392))).map Grid.toRows)
private def box29689_3_gram4_run32 : Option (Grid 12) := box29689_3_gram4_run32Rows.map Grid.ofRows
private theorem box29689_3_gram4_run32_eq : (box29689_3_gram4_run0.bind (run row29689Orientation.signs 4 0x8593856383925392)) = box29689_3_gram4_run32 := by decide +kernel

private theorem box29689_3_gram4_run : box29689_3_gram3_left.bind (run row29689Orientation.signs 36 0x859385638392539286728742953242a1859152919281925183215321a470429895b775a6816497a392a3a563526373a263a261a27362a932a532a132a03294a1a9215321a4702130) = box29689_3_gram4_run32 :=
  run_from_eq row29689Orientation.signs 32 4 0x859385638392539286728742953242a1859152919281925183215321a470429895b775a6816497a392a3a563526373a263a261a27362a932a532a132a03294a1a9215321a4702130 box29689_3_gram4_run0_eq (box29689_3_gram4_run32_eq)

def box29689_3_gram4 : Tree 12 := .close 36 0x859385638392539286728742953242a1859152919281925183215321a470429895b775a6816497a392a3a563526373a263a261a27362a932a532a132a03294a1a9215321a4702130
private theorem box29689_3_gram4_checked : box29689_3_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box29689_3_gram4_run (by decide +kernel)

private def box29689_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_3_gram3_right.bind (run row29689Orientation.signs 19 0x953292a152919281532195b775a6816497a3526373a263a261a27362a932a132a921a5212130))).map Grid.toRows)
private def box29689_3_gram5_run0 : Option (Grid 12) := box29689_3_gram5_run0Rows.map Grid.ofRows
private theorem box29689_3_gram5_run0_eq : (box29689_3_gram3_right.bind (run row29689Orientation.signs 19 0x953292a152919281532195b775a6816497a3526373a263a261a27362a932a132a921a5212130)) = box29689_3_gram5_run0 := by decide +kernel

private theorem box29689_3_gram5_run : box29689_3_gram3_right.bind (run row29689Orientation.signs 19 0x953292a152919281532195b775a6816497a3526373a263a261a27362a932a132a921a5212130) = box29689_3_gram5_run0 :=
  box29689_3_gram5_run0_eq

def box29689_3_gram5 : Tree 12 := .close 19 0x953292a152919281532195b775a6816497a3526373a263a261a27362a932a132a921a5212130
private theorem box29689_3_gram5_checked : box29689_3_gram5.checkToFrom row29689Orientation.signs (fun _ => false) box29689_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box29689_3_gram5_run (by decide +kernel)

def box29689_3_gram3 : Tree 12 := .split 20 0x52a640a1a521a47052a692a140a1a521a47052a640a1a521a47040a1a470526363a2a132a0322130 2 3 (66652220478469) box29689_3_gram4 box29689_3_gram5
private theorem box29689_3_gram3_checked : box29689_3_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box29689_3_gram3_run box29689_3_gram3_left_eq box29689_3_gram3_right_eq box29689_3_gram4_checked box29689_3_gram5_checked

def box29689_3_gram1 : Tree 12 := .split 2 0xa153a532 2 3 (50762665064875) box29689_3_gram2 box29689_3_gram3
private theorem box29689_3_gram1_checked : box29689_3_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_3_gram1_run box29689_3_gram1_left_eq box29689_3_gram1_right_eq box29689_3_gram2_checked box29689_3_gram3_checked

private def box29689_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_3_gram0_right.bind (run row29689Orientation.signs 32 0xb3929281b2a02130321092bab375b0758164b293756373a263a261a27362a132a03292815031a9215321502121303210b3758164526373a261a2a162a1322130))).map Grid.toRows)
private def box29689_3_gram6_run0 : Option (Grid 12) := box29689_3_gram6_run0Rows.map Grid.ofRows
private theorem box29689_3_gram6_run0_eq : (box29689_3_gram0_right.bind (run row29689Orientation.signs 32 0xb3929281b2a02130321092bab375b0758164b293756373a263a261a27362a132a03292815031a9215321502121303210b3758164526373a261a2a162a1322130)) = box29689_3_gram6_run0 := by decide +kernel

private theorem box29689_3_gram6_run : box29689_3_gram0_right.bind (run row29689Orientation.signs 32 0xb3929281b2a02130321092bab375b0758164b293756373a263a261a27362a132a03292815031a9215321502121303210b3758164526373a261a2a162a1322130) = box29689_3_gram6_run0 :=
  box29689_3_gram6_run0_eq

def box29689_3_gram6 : Tree 12 := .close 32 0xb3929281b2a02130321092bab375b0758164b293756373a263a261a27362a132a03292815031a9215321502121303210b3758164526373a261a2a162a1322130
private theorem box29689_3_gram6_checked : box29689_3_gram6.checkToFrom row29689Orientation.signs (fun _ => false) box29689_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_3_gram6_run (by decide +kernel)

def box29689_3_gram0 : Tree 12 := .split 12 0x70623210b4a760a2a47021303210b2a760a7819485912130 2 3 (82541775892064) box29689_3_gram1 box29689_3_gram6
private theorem box29689_3_gram0_checked : box29689_3_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_3_start = true :=
  Tree.checkToFrom_split_eq box29689_3_gram0_run box29689_3_gram0_left_eq box29689_3_gram0_right_eq box29689_3_gram1_checked box29689_3_gram6_checked

def box29689_3 : CoherenceTree 12 := .box box29689_3_gram0

theorem box29689_3_checked : box29689_3.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box29689_3_gram0)
    box29689_3_start_eq box29689_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
