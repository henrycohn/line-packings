module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box29689_6_start : Option (Grid 12) := box29689_6_startRows.map Grid.ofRows
private theorem box29689_6_start_eq : (some (angleStart row29689Pattern row29689Cuts (206743370393976, 207112806300908))) = box29689_6_start := by decide +kernel

private def box29689_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_start.bind (run row29689Orientation.signs 12 0x7062321060a22130b2a760a7a186965381a2a8628591b491))).map Grid.toRows)
private def box29689_6_gram0_run0 : Option (Grid 12) := box29689_6_gram0_run0Rows.map Grid.ofRows
private theorem box29689_6_gram0_run0_eq : (box29689_6_start.bind (run row29689Orientation.signs 12 0x7062321060a22130b2a760a7a186965381a2a8628591b491)) = box29689_6_gram0_run0 := by decide +kernel

private theorem box29689_6_gram0_run : box29689_6_start.bind (run row29689Orientation.signs 12 0x7062321060a22130b2a760a7a186965381a2a8628591b491) = box29689_6_gram0_run0 :=
  box29689_6_gram0_run0_eq

private def box29689_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_6_gram0_run0 0 0 2 3 (85345727823410) false).map Grid.toRows)
private def box29689_6_gram0_left : Option (Grid 12) := box29689_6_gram0_leftRows.map Grid.ofRows
private theorem box29689_6_gram0_left_eq : splitChild? row29689Orientation.signs box29689_6_gram0_run0 0 0 2 3 (85345727823410) false = box29689_6_gram0_left := by decide +kernel

private def box29689_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_6_gram0_run0 0 0 2 3 (85345727823410) true).map Grid.toRows)
private def box29689_6_gram0_right : Option (Grid 12) := box29689_6_gram0_rightRows.map Grid.ofRows
private theorem box29689_6_gram0_right_eq : splitChild? row29689Orientation.signs box29689_6_gram0_run0 0 0 2 3 (85345727823410) true = box29689_6_gram0_right := by decide +kernel

private theorem box29689_6_gram1_run : box29689_6_gram0_left.bind (run row29689Orientation.signs 0 0x0) = box29689_6_gram0_left :=
  run_from_zero row29689Orientation.signs 0 box29689_6_gram0_left

private def box29689_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_6_gram0_left 0 0 2 3 (53788381110751) false).map Grid.toRows)
private def box29689_6_gram1_left : Option (Grid 12) := box29689_6_gram1_leftRows.map Grid.ofRows
private theorem box29689_6_gram1_left_eq : splitChild? row29689Orientation.signs box29689_6_gram0_left 0 0 2 3 (53788381110751) false = box29689_6_gram1_left := by decide +kernel

private def box29689_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_6_gram0_left 0 0 2 3 (53788381110751) true).map Grid.toRows)
private def box29689_6_gram1_right : Option (Grid 12) := box29689_6_gram1_rightRows.map Grid.ofRows
private theorem box29689_6_gram1_right_eq : splitChild? row29689Orientation.signs box29689_6_gram0_left 0 0 2 3 (53788381110751) true = box29689_6_gram1_right := by decide +kernel

private def box29689_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram1_left.bind (run row29689Orientation.signs 32 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632a532a13240a150315321b2a0a47095b7b09775a652a68396b375b275b07597a3509396538632a53240a1a931532121a0a47095b775a652a6839697a39653a532a13240a19651a931532121a0a47095b775a652a6a532a13290a140a15321a47097a352639753a931532121a0526373a263a261a27362a1328032832192302130))).map Grid.toRows)
private def box29689_6_gram2_run0 : Option (Grid 12) := box29689_6_gram2_run0Rows.map Grid.ofRows
private theorem box29689_6_gram2_run0_eq : (box29689_6_gram1_left.bind (run row29689Orientation.signs 32 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632a532a13240a150315321b2a0a47095b7b09775a652a68396b375b275b07597a3509396538632a53240a1a931532121a0a47095b775a652a6839697a39653a532a13240a19651a931532121a0a47095b775a652a6a532a13290a140a15321a47097a352639753a931532121a0526373a263a261a27362a1328032832192302130)) = box29689_6_gram2_run0 := by decide +kernel

private def box29689_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram2_run0.bind (run row29689Orientation.signs 32 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632a532a13240a150315321b2a0a47095b7b09775a652a68396b375b275b07597a3509396538632a53240a1a931532121a0a47095b775a652a6839697a39653a532))).map Grid.toRows)
private def box29689_6_gram2_run32 : Option (Grid 12) := box29689_6_gram2_run32Rows.map Grid.ofRows
private theorem box29689_6_gram2_run32_eq : (box29689_6_gram2_run0.bind (run row29689Orientation.signs 32 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632a532a13240a150315321b2a0a47095b7b09775a652a68396b375b275b07597a3509396538632a53240a1a931532121a0a47095b775a652a6839697a39653a532)) = box29689_6_gram2_run32 := by decide +kernel

private def box29689_6_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram2_run32.bind (run row29689Orientation.signs 32 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632))).map Grid.toRows)
private def box29689_6_gram2_run64 : Option (Grid 12) := box29689_6_gram2_run64Rows.map Grid.ofRows
private theorem box29689_6_gram2_run64_eq : (box29689_6_gram2_run32.bind (run row29689Orientation.signs 32 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632)) = box29689_6_gram2_run64 := by decide +kernel

private def box29689_6_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram2_run64.bind (run row29689Orientation.signs 32 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a6))).map Grid.toRows)
private def box29689_6_gram2_run96 : Option (Grid 12) := box29689_6_gram2_run96Rows.map Grid.ofRows
private theorem box29689_6_gram2_run96_eq : (box29689_6_gram2_run64.bind (run row29689Orientation.signs 32 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a6)) = box29689_6_gram2_run96 := by decide +kernel

private def box29689_6_gram2_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram2_run96.bind (run row29689Orientation.signs 24 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a6))).map Grid.toRows)
private def box29689_6_gram2_run128 : Option (Grid 12) := box29689_6_gram2_run128Rows.map Grid.ofRows
private theorem box29689_6_gram2_run128_eq : (box29689_6_gram2_run96.bind (run row29689Orientation.signs 24 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a6)) = box29689_6_gram2_run128 := by decide +kernel

private theorem box29689_6_gram2_run : box29689_6_gram1_left.bind (run row29689Orientation.signs 152 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632a532a13240a150315321b2a0a47095b7b09775a652a68396b375b275b07597a3509396538632a53240a1a931532121a0a47095b775a652a6839697a39653a532a13240a19651a931532121a0a47095b775a652a6a532a13290a140a15321a47097a352639753a931532121a0526373a263a261a27362a1328032832192302130) = box29689_6_gram2_run128 :=
  run_from_eq row29689Orientation.signs 32 120 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632a532a13240a150315321b2a0a47095b7b09775a652a68396b375b275b07597a3509396538632a53240a1a931532121a0a47095b775a652a6839697a39653a532a13240a19651a931532121a0a47095b775a652a6a532a13290a140a15321a47097a352639753a931532121a0526373a263a261a27362a1328032832192302130 box29689_6_gram2_run0_eq (run_from_eq row29689Orientation.signs 32 88 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632a532a13240a150315321b2a0a47095b7b09775a652a68396b375b275b07597a3509396538632a53240a1a931532121a0a47095b775a652a6839697a39653a532 box29689_6_gram2_run32_eq (run_from_eq row29689Orientation.signs 32 56 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632 box29689_6_gram2_run64_eq (run_from_eq row29689Orientation.signs 32 24 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a6 box29689_6_gram2_run96_eq (box29689_6_gram2_run128_eq))))

private def box29689_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_6_gram2_run128 0 0 2 3 (38009707754421) false).map Grid.toRows)
private def box29689_6_gram2_left : Option (Grid 12) := box29689_6_gram2_leftRows.map Grid.ofRows
private theorem box29689_6_gram2_left_eq : splitChild? row29689Orientation.signs box29689_6_gram2_run128 0 0 2 3 (38009707754421) false = box29689_6_gram2_left := by decide +kernel

private def box29689_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_6_gram2_run128 0 0 2 3 (38009707754421) true).map Grid.toRows)
private def box29689_6_gram2_right : Option (Grid 12) := box29689_6_gram2_rightRows.map Grid.ofRows
private theorem box29689_6_gram2_right_eq : splitChild? row29689Orientation.signs box29689_6_gram2_run128 0 0 2 3 (38009707754421) true = box29689_6_gram2_right := by decide +kernel

private def box29689_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram2_left.bind (run row29689Orientation.signs 6 0xb653b6a2b3a263a253212130))).map Grid.toRows)
private def box29689_6_gram3_run0 : Option (Grid 12) := box29689_6_gram3_run0Rows.map Grid.ofRows
private theorem box29689_6_gram3_run0_eq : (box29689_6_gram2_left.bind (run row29689Orientation.signs 6 0xb653b6a2b3a263a253212130)) = box29689_6_gram3_run0 := by decide +kernel

private theorem box29689_6_gram3_run : box29689_6_gram2_left.bind (run row29689Orientation.signs 6 0xb653b6a2b3a263a253212130) = box29689_6_gram3_run0 :=
  box29689_6_gram3_run0_eq

def box29689_6_gram3 : Tree 12 := .close 6 0xb653b6a2b3a263a253212130
private theorem box29689_6_gram3_checked : box29689_6_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box29689_6_gram3_run (by decide +kernel)

private def box29689_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram2_right.bind (run row29689Orientation.signs 21 0xb198819661b5b1658174b863b6539653b6a2b3a263a2b1a271a261a28672b3529632a132968153212130))).map Grid.toRows)
private def box29689_6_gram4_run0 : Option (Grid 12) := box29689_6_gram4_run0Rows.map Grid.ofRows
private theorem box29689_6_gram4_run0_eq : (box29689_6_gram2_right.bind (run row29689Orientation.signs 21 0xb198819661b5b1658174b863b6539653b6a2b3a263a2b1a271a261a28672b3529632a132968153212130)) = box29689_6_gram4_run0 := by decide +kernel

private theorem box29689_6_gram4_run : box29689_6_gram2_right.bind (run row29689Orientation.signs 21 0xb198819661b5b1658174b863b6539653b6a2b3a263a2b1a271a261a28672b3529632a132968153212130) = box29689_6_gram4_run0 :=
  box29689_6_gram4_run0_eq

def box29689_6_gram4 : Tree 12 := .close 21 0xb198819661b5b1658174b863b6539653b6a2b3a263a2b1a271a261a28672b3529632a132968153212130
private theorem box29689_6_gram4_checked : box29689_6_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box29689_6_gram4_run (by decide +kernel)

def box29689_6_gram2 : Tree 12 := .split 152 0x83b9b29895b775a6b2a652a6b37581749283b6539253a5b287a2b3a2b832a832b632a532974083b9b29895b787a675a652a69486b375b275928396539253a5b2b3a2b8328632a53240a15321a470a8b983b9b29895b775a652a6b3a2b83283b9b298b375b275b3a2b832a532b29875a652a6b832a532b8a0a8b98074b854853240a15491a9315321b4a0b470a47095b775a654a652a683969486b375b275b0759653925387a2b3a271a261a2a8328632a532a13240a150315321b2a0a47095b7b09775a652a68396b375b275b07597a3509396538632a53240a1a931532121a0a47095b775a652a6839697a39653a532a13240a19651a931532121a0a47095b775a652a6a532a13290a140a15321a47097a352639753a931532121a0526373a263a261a27362a1328032832192302130 2 3 (38009707754421) box29689_6_gram3 box29689_6_gram4
private theorem box29689_6_gram2_checked : box29689_6_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box29689_6_gram2_run box29689_6_gram2_left_eq box29689_6_gram2_right_eq box29689_6_gram3_checked box29689_6_gram4_checked

private def box29689_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram1_right.bind (run row29689Orientation.signs 6 0x40a1a470a132a03295212130))).map Grid.toRows)
private def box29689_6_gram5_run0 : Option (Grid 12) := box29689_6_gram5_run0Rows.map Grid.ofRows
private theorem box29689_6_gram5_run0_eq : (box29689_6_gram1_right.bind (run row29689Orientation.signs 6 0x40a1a470a132a03295212130)) = box29689_6_gram5_run0 := by decide +kernel

private theorem box29689_6_gram5_run : box29689_6_gram1_right.bind (run row29689Orientation.signs 6 0x40a1a470a132a03295212130) = box29689_6_gram5_run0 :=
  box29689_6_gram5_run0_eq

private def box29689_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_6_gram5_run0 0 0 2 3 (69567054467080) false).map Grid.toRows)
private def box29689_6_gram5_left : Option (Grid 12) := box29689_6_gram5_leftRows.map Grid.ofRows
private theorem box29689_6_gram5_left_eq : splitChild? row29689Orientation.signs box29689_6_gram5_run0 0 0 2 3 (69567054467080) false = box29689_6_gram5_left := by decide +kernel

private def box29689_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_6_gram5_run0 0 0 2 3 (69567054467080) true).map Grid.toRows)
private def box29689_6_gram5_right : Option (Grid 12) := box29689_6_gram5_rightRows.map Grid.ofRows
private theorem box29689_6_gram5_right_eq : splitChild? row29689Orientation.signs box29689_6_gram5_run0 0 0 2 3 (69567054467080) true = box29689_6_gram5_right := by decide +kernel

private def box29689_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram5_left.bind (run row29689Orientation.signs 32 0x9165968491846184946396534382867264728742813243a142a15321a470429895b775a683965263965394a140a196819621a5215321a47095b7816497a392a37563526373a263a261a27362a932a132a03292a140a1a921a4702130))).map Grid.toRows)
private def box29689_6_gram6_run0 : Option (Grid 12) := box29689_6_gram6_run0Rows.map Grid.ofRows
private theorem box29689_6_gram6_run0_eq : (box29689_6_gram5_left.bind (run row29689Orientation.signs 32 0x9165968491846184946396534382867264728742813243a142a15321a470429895b775a683965263965394a140a196819621a5215321a47095b7816497a392a37563526373a263a261a27362a932a132a03292a140a1a921a4702130)) = box29689_6_gram6_run0 := by decide +kernel

private def box29689_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram6_run0.bind (run row29689Orientation.signs 14 0x9165968491846184946396534382867264728742813243a142a15321))).map Grid.toRows)
private def box29689_6_gram6_run32 : Option (Grid 12) := box29689_6_gram6_run32Rows.map Grid.ofRows
private theorem box29689_6_gram6_run32_eq : (box29689_6_gram6_run0.bind (run row29689Orientation.signs 14 0x9165968491846184946396534382867264728742813243a142a15321)) = box29689_6_gram6_run32 := by decide +kernel

private theorem box29689_6_gram6_run : box29689_6_gram5_left.bind (run row29689Orientation.signs 46 0x9165968491846184946396534382867264728742813243a142a15321a470429895b775a683965263965394a140a196819621a5215321a47095b7816497a392a37563526373a263a261a27362a932a132a03292a140a1a921a4702130) = box29689_6_gram6_run32 :=
  run_from_eq row29689Orientation.signs 32 14 0x9165968491846184946396534382867264728742813243a142a15321a470429895b775a683965263965394a140a196819621a5215321a47095b7816497a392a37563526373a263a261a27362a932a132a03292a140a1a921a4702130 box29689_6_gram6_run0_eq (box29689_6_gram6_run32_eq)

def box29689_6_gram6 : Tree 12 := .close 46 0x9165968491846184946396534382867264728742813243a142a15321a470429895b775a683965263965394a140a196819621a5215321a47095b7816497a392a37563526373a263a261a27362a932a132a03292a140a1a921a4702130
private theorem box29689_6_gram6_checked : box29689_6_gram6.checkToFrom row29689Orientation.signs (fun _ => false) box29689_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box29689_6_gram6_run (by decide +kernel)

private def box29689_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram5_right.bind (run row29689Orientation.signs 19 0x817487a3a89383928192918291329281a8218321816492a373a271a261a27362a132a9212130))).map Grid.toRows)
private def box29689_6_gram7_run0 : Option (Grid 12) := box29689_6_gram7_run0Rows.map Grid.ofRows
private theorem box29689_6_gram7_run0_eq : (box29689_6_gram5_right.bind (run row29689Orientation.signs 19 0x817487a3a89383928192918291329281a8218321816492a373a271a261a27362a132a9212130)) = box29689_6_gram7_run0 := by decide +kernel

private theorem box29689_6_gram7_run : box29689_6_gram5_right.bind (run row29689Orientation.signs 19 0x817487a3a89383928192918291329281a8218321816492a373a271a261a27362a132a9212130) = box29689_6_gram7_run0 :=
  box29689_6_gram7_run0_eq

def box29689_6_gram7 : Tree 12 := .close 19 0x817487a3a89383928192918291329281a8218321816492a373a271a261a27362a132a9212130
private theorem box29689_6_gram7_checked : box29689_6_gram7.checkToFrom row29689Orientation.signs (fun _ => false) box29689_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box29689_6_gram7_run (by decide +kernel)

def box29689_6_gram5 : Tree 12 := .split 6 0x40a1a470a132a03295212130 2 3 (69567054467080) box29689_6_gram6 box29689_6_gram7
private theorem box29689_6_gram5_checked : box29689_6_gram5.checkToFrom row29689Orientation.signs (fun _ => false) box29689_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box29689_6_gram5_run box29689_6_gram5_left_eq box29689_6_gram5_right_eq box29689_6_gram6_checked box29689_6_gram7_checked

def box29689_6_gram1 : Tree 12 := .split 0 0x0 2 3 (53788381110751) box29689_6_gram2 box29689_6_gram5
private theorem box29689_6_gram1_checked : box29689_6_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_6_gram1_run box29689_6_gram1_left_eq box29689_6_gram1_right_eq box29689_6_gram2_checked box29689_6_gram5_checked

private def box29689_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_6_gram0_right.bind (run row29689Orientation.signs 26 0x91b5b1929532913292a1b28192815231b821b2a021303210b07581645263b1a261a2a132a0325031532150212130321052632130))).map Grid.toRows)
private def box29689_6_gram8_run0 : Option (Grid 12) := box29689_6_gram8_run0Rows.map Grid.ofRows
private theorem box29689_6_gram8_run0_eq : (box29689_6_gram0_right.bind (run row29689Orientation.signs 26 0x91b5b1929532913292a1b28192815231b821b2a021303210b07581645263b1a261a2a132a0325031532150212130321052632130)) = box29689_6_gram8_run0 := by decide +kernel

private theorem box29689_6_gram8_run : box29689_6_gram0_right.bind (run row29689Orientation.signs 26 0x91b5b1929532913292a1b28192815231b821b2a021303210b07581645263b1a261a2a132a0325031532150212130321052632130) = box29689_6_gram8_run0 :=
  box29689_6_gram8_run0_eq

def box29689_6_gram8 : Tree 12 := .close 26 0x91b5b1929532913292a1b28192815231b821b2a021303210b07581645263b1a261a2a132a0325031532150212130321052632130
private theorem box29689_6_gram8_checked : box29689_6_gram8.checkToFrom row29689Orientation.signs (fun _ => false) box29689_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_6_gram8_run (by decide +kernel)

def box29689_6_gram0 : Tree 12 := .split 12 0x7062321060a22130b2a760a7a186965381a2a8628591b491 2 3 (85345727823410) box29689_6_gram1 box29689_6_gram8
private theorem box29689_6_gram0_checked : box29689_6_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_6_start = true :=
  Tree.checkToFrom_split_eq box29689_6_gram0_run box29689_6_gram0_left_eq box29689_6_gram0_right_eq box29689_6_gram1_checked box29689_6_gram8_checked

def box29689_6 : CoherenceTree 12 := .box box29689_6_gram0

theorem box29689_6_checked : box29689_6.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box29689_6_gram0)
    box29689_6_start_eq box29689_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
