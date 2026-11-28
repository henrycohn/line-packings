module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box29689_5_start : Option (Grid 12) := box29689_5_startRows.map Grid.ofRows
private theorem box29689_5_start_eq : (some (angleStart row29689Pattern row29689Cuts (206373934487043, 206743370393976))) = box29689_5_start := by decide +kernel

private def box29689_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_5_start.bind (run row29689Orientation.signs 16 0xa1647062a470321060a2706221303210b2a760a781a260a2a8628591b4912130))).map Grid.toRows)
private def box29689_5_gram0_run0 : Option (Grid 12) := box29689_5_gram0_run0Rows.map Grid.ofRows
private theorem box29689_5_gram0_run0_eq : (box29689_5_start.bind (run row29689Orientation.signs 16 0xa1647062a470321060a2706221303210b2a760a781a260a2a8628591b4912130)) = box29689_5_gram0_run0 := by decide +kernel

private theorem box29689_5_gram0_run : box29689_5_start.bind (run row29689Orientation.signs 16 0xa1647062a470321060a2706221303210b2a760a781a260a2a8628591b4912130) = box29689_5_gram0_run0 :=
  box29689_5_gram0_run0_eq

private def box29689_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_5_gram0_run0 0 0 2 3 (84379814535654) false).map Grid.toRows)
private def box29689_5_gram0_left : Option (Grid 12) := box29689_5_gram0_leftRows.map Grid.ofRows
private theorem box29689_5_gram0_left_eq : splitChild? row29689Orientation.signs box29689_5_gram0_run0 0 0 2 3 (84379814535654) false = box29689_5_gram0_left := by decide +kernel

private def box29689_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_5_gram0_run0 0 0 2 3 (84379814535654) true).map Grid.toRows)
private def box29689_5_gram0_right : Option (Grid 12) := box29689_5_gram0_rightRows.map Grid.ofRows
private theorem box29689_5_gram0_right_eq : splitChild? row29689Orientation.signs box29689_5_gram0_run0 0 0 2 3 (84379814535654) true = box29689_5_gram0_right := by decide +kernel

private theorem box29689_5_gram1_run : box29689_5_gram0_left.bind (run row29689Orientation.signs 0 0x0) = box29689_5_gram0_left :=
  run_from_zero row29689Orientation.signs 0 box29689_5_gram0_left

private def box29689_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_5_gram0_left 0 0 2 3 (52763208004217) false).map Grid.toRows)
private def box29689_5_gram1_left : Option (Grid 12) := box29689_5_gram1_leftRows.map Grid.ofRows
private theorem box29689_5_gram1_left_eq : splitChild? row29689Orientation.signs box29689_5_gram0_left 0 0 2 3 (52763208004217) false = box29689_5_gram1_left := by decide +kernel

private def box29689_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_5_gram0_left 0 0 2 3 (52763208004217) true).map Grid.toRows)
private def box29689_5_gram1_right : Option (Grid 12) := box29689_5_gram1_rightRows.map Grid.ofRows
private theorem box29689_5_gram1_right_eq : splitChild? row29689Orientation.signs box29689_5_gram0_left 0 0 2 3 (52763208004217) true = box29689_5_gram1_right := by decide +kernel

private def box29689_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_5_gram1_left.bind (run row29689Orientation.signs 32 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632a532853240a15491a931503196215321b4a0b2a021a0b470a47095b7b09775a654a652a683969486b375b275b075806497a3b0935093965361a2a532a132903240a19651a93150319621532121a0a470943095b775a697a392a352639753965361a2a532a13240a1a931532121a04370526373a263a27362a132832192302130))).map Grid.toRows)
private def box29689_5_gram2_run0 : Option (Grid 12) := box29689_5_gram2_run0Rows.map Grid.ofRows
private theorem box29689_5_gram2_run0_eq : (box29689_5_gram1_left.bind (run row29689Orientation.signs 32 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632a532853240a15491a931503196215321b4a0b2a021a0b470a47095b7b09775a654a652a683969486b375b275b075806497a3b0935093965361a2a532a132903240a19651a93150319621532121a0a470943095b775a697a392a352639753965361a2a532a13240a1a931532121a04370526373a263a27362a132832192302130)) = box29689_5_gram2_run0 := by decide +kernel

private def box29689_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_5_gram2_run0.bind (run row29689Orientation.signs 32 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632a532853240a15491a931503196215321b4a0b2a021a0b470a47095b7b09775a654a652a683969486b375b275b075806497a3b0935093965361a2a532a1329032))).map Grid.toRows)
private def box29689_5_gram2_run32 : Option (Grid 12) := box29689_5_gram2_run32Rows.map Grid.ofRows
private theorem box29689_5_gram2_run32_eq : (box29689_5_gram2_run0.bind (run row29689Orientation.signs 32 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632a532853240a15491a931503196215321b4a0b2a021a0b470a47095b7b09775a654a652a683969486b375b275b075806497a3b0935093965361a2a532a1329032)) = box29689_5_gram2_run32 := by decide +kernel

private def box29689_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_5_gram2_run32.bind (run row29689Orientation.signs 32 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632))).map Grid.toRows)
private def box29689_5_gram2_run64 : Option (Grid 12) := box29689_5_gram2_run64Rows.map Grid.ofRows
private theorem box29689_5_gram2_run64_eq : (box29689_5_gram2_run32.bind (run row29689Orientation.signs 32 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632)) = box29689_5_gram2_run64 := by decide +kernel

private def box29689_5_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_5_gram2_run64.bind (run row29689Orientation.signs 32 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a6))).map Grid.toRows)
private def box29689_5_gram2_run96 : Option (Grid 12) := box29689_5_gram2_run96Rows.map Grid.ofRows
private theorem box29689_5_gram2_run96_eq : (box29689_5_gram2_run64.bind (run row29689Orientation.signs 32 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a6)) = box29689_5_gram2_run96 := by decide +kernel

private def box29689_5_gram2_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_5_gram2_run96.bind (run row29689Orientation.signs 13 0x8532859152919281532183b995b775a652a6b375817497549753))).map Grid.toRows)
private def box29689_5_gram2_run128 : Option (Grid 12) := box29689_5_gram2_run128Rows.map Grid.ofRows
private theorem box29689_5_gram2_run128_eq : (box29689_5_gram2_run96.bind (run row29689Orientation.signs 13 0x8532859152919281532183b995b775a652a6b375817497549753)) = box29689_5_gram2_run128 := by decide +kernel

private theorem box29689_5_gram2_run : box29689_5_gram1_left.bind (run row29689Orientation.signs 141 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632a532853240a15491a931503196215321b4a0b2a021a0b470a47095b7b09775a654a652a683969486b375b275b075806497a3b0935093965361a2a532a132903240a19651a93150319621532121a0a470943095b775a697a392a352639753965361a2a532a13240a1a931532121a04370526373a263a27362a132832192302130) = box29689_5_gram2_run128 :=
  run_from_eq row29689Orientation.signs 32 109 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632a532853240a15491a931503196215321b4a0b2a021a0b470a47095b7b09775a654a652a683969486b375b275b075806497a3b0935093965361a2a532a132903240a19651a93150319621532121a0a470943095b775a697a392a352639753965361a2a532a13240a1a931532121a04370526373a263a27362a132832192302130 box29689_5_gram2_run0_eq (run_from_eq row29689Orientation.signs 32 77 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632a532853240a15491a931503196215321b4a0b2a021a0b470a47095b7b09775a654a652a683969486b375b275b075806497a3b0935093965361a2a532a1329032 box29689_5_gram2_run32_eq (run_from_eq row29689Orientation.signs 32 45 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632 box29689_5_gram2_run64_eq (run_from_eq row29689Orientation.signs 32 13 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a6 box29689_5_gram2_run96_eq (box29689_5_gram2_run128_eq))))

def box29689_5_gram2 : Tree 12 := .close 141 0x8532859152919281532183b995b775a652a6b375817497549753a5b287a2b832a832a53254919740a8b9b29895b787a675a654a652a6839694867195b2759653a5b2b3a2b8328632a5325321a47097409640a8b9b29895b775a652a6839694869653b8328632a53240a15321b8a0b2a0a47097409640a8b995b7b09775a652a683969486b375b275b0758074b85497a3965387a2b3a2a8328632a532853240a15491a931503196215321b4a0b2a021a0b470a47095b7b09775a654a652a683969486b375b275b075806497a3b0935093965361a2a532a132903240a19651a93150319621532121a0a470943095b775a697a392a352639753965361a2a532a13240a1a931532121a04370526373a263a27362a132832192302130
private theorem box29689_5_gram2_checked : box29689_5_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box29689_5_gram2_run (by decide +kernel)

private def box29689_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_5_gram1_right.bind (run row29689Orientation.signs 9 0x40a1a47040a1a470526363a2a132a0322130))).map Grid.toRows)
private def box29689_5_gram3_run0 : Option (Grid 12) := box29689_5_gram3_run0Rows.map Grid.ofRows
private theorem box29689_5_gram3_run0_eq : (box29689_5_gram1_right.bind (run row29689Orientation.signs 9 0x40a1a47040a1a470526363a2a132a0322130)) = box29689_5_gram3_run0 := by decide +kernel

private theorem box29689_5_gram3_run : box29689_5_gram1_right.bind (run row29689Orientation.signs 9 0x40a1a47040a1a470526363a2a132a0322130) = box29689_5_gram3_run0 :=
  box29689_5_gram3_run0_eq

private def box29689_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_5_gram3_run0 0 0 2 3 (68571511269935) false).map Grid.toRows)
private def box29689_5_gram3_left : Option (Grid 12) := box29689_5_gram3_leftRows.map Grid.ofRows
private theorem box29689_5_gram3_left_eq : splitChild? row29689Orientation.signs box29689_5_gram3_run0 0 0 2 3 (68571511269935) false = box29689_5_gram3_left := by decide +kernel

private def box29689_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_5_gram3_run0 0 0 2 3 (68571511269935) true).map Grid.toRows)
private def box29689_5_gram3_right : Option (Grid 12) := box29689_5_gram3_rightRows.map Grid.ofRows
private theorem box29689_5_gram3_right_eq : splitChild? row29689Orientation.signs box29689_5_gram3_run0 0 0 2 3 (68571511269935) true = box29689_5_gram3_right := by decide +kernel

private def box29689_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_5_gram3_left.bind (run row29689Orientation.signs 27 0x429892849253948294a142a15321a47095b775a697a392a3a563526373a263a27362a932a532a132a03292a140a1a9215321a4702130))).map Grid.toRows)
private def box29689_5_gram4_run0 : Option (Grid 12) := box29689_5_gram4_run0Rows.map Grid.ofRows
private theorem box29689_5_gram4_run0_eq : (box29689_5_gram3_left.bind (run row29689Orientation.signs 27 0x429892849253948294a142a15321a47095b775a697a392a3a563526373a263a27362a932a532a132a03292a140a1a9215321a4702130)) = box29689_5_gram4_run0 := by decide +kernel

private theorem box29689_5_gram4_run : box29689_5_gram3_left.bind (run row29689Orientation.signs 27 0x429892849253948294a142a15321a47095b775a697a392a3a563526373a263a27362a932a532a132a03292a140a1a9215321a4702130) = box29689_5_gram4_run0 :=
  box29689_5_gram4_run0_eq

def box29689_5_gram4 : Tree 12 := .close 27 0x429892849253948294a142a15321a47095b775a697a392a3a563526373a263a27362a932a532a132a03292a140a1a9215321a4702130
private theorem box29689_5_gram4_checked : box29689_5_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box29689_5_gram4_run (by decide +kernel)

private def box29689_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_5_gram3_right.bind (run row29689Orientation.signs 12 0x109391829132903290a19281816492a361a2a132a9212130))).map Grid.toRows)
private def box29689_5_gram5_run0 : Option (Grid 12) := box29689_5_gram5_run0Rows.map Grid.ofRows
private theorem box29689_5_gram5_run0_eq : (box29689_5_gram3_right.bind (run row29689Orientation.signs 12 0x109391829132903290a19281816492a361a2a132a9212130)) = box29689_5_gram5_run0 := by decide +kernel

private theorem box29689_5_gram5_run : box29689_5_gram3_right.bind (run row29689Orientation.signs 12 0x109391829132903290a19281816492a361a2a132a9212130) = box29689_5_gram5_run0 :=
  box29689_5_gram5_run0_eq

def box29689_5_gram5 : Tree 12 := .close 12 0x109391829132903290a19281816492a361a2a132a9212130
private theorem box29689_5_gram5_checked : box29689_5_gram5.checkToFrom row29689Orientation.signs (fun _ => false) box29689_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box29689_5_gram5_run (by decide +kernel)

def box29689_5_gram3 : Tree 12 := .split 9 0x40a1a47040a1a470526363a2a132a0322130 2 3 (68571511269935) box29689_5_gram4 box29689_5_gram5
private theorem box29689_5_gram3_checked : box29689_5_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box29689_5_gram3_run box29689_5_gram3_left_eq box29689_5_gram3_right_eq box29689_5_gram4_checked box29689_5_gram5_checked

def box29689_5_gram1 : Tree 12 := .split 0 0x0 2 3 (52763208004217) box29689_5_gram2 box29689_5_gram3
private theorem box29689_5_gram1_checked : box29689_5_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_5_gram1_run box29689_5_gram1_left_eq box29689_5_gram1_right_eq box29689_5_gram2_checked box29689_5_gram3_checked

private def box29689_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_5_gram0_right.bind (run row29689Orientation.signs 27 0x21b5b293526363a2b192913292a19281b2a021303210b375b075b365816473a263a261a2a132a0325031532150212130321052632130))).map Grid.toRows)
private def box29689_5_gram6_run0 : Option (Grid 12) := box29689_5_gram6_run0Rows.map Grid.ofRows
private theorem box29689_5_gram6_run0_eq : (box29689_5_gram0_right.bind (run row29689Orientation.signs 27 0x21b5b293526363a2b192913292a19281b2a021303210b375b075b365816473a263a261a2a132a0325031532150212130321052632130)) = box29689_5_gram6_run0 := by decide +kernel

private theorem box29689_5_gram6_run : box29689_5_gram0_right.bind (run row29689Orientation.signs 27 0x21b5b293526363a2b192913292a19281b2a021303210b375b075b365816473a263a261a2a132a0325031532150212130321052632130) = box29689_5_gram6_run0 :=
  box29689_5_gram6_run0_eq

def box29689_5_gram6 : Tree 12 := .close 27 0x21b5b293526363a2b192913292a19281b2a021303210b375b075b365816473a263a261a2a132a0325031532150212130321052632130
private theorem box29689_5_gram6_checked : box29689_5_gram6.checkToFrom row29689Orientation.signs (fun _ => false) box29689_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_5_gram6_run (by decide +kernel)

def box29689_5_gram0 : Tree 12 := .split 16 0xa1647062a470321060a2706221303210b2a760a781a260a2a8628591b4912130 2 3 (84379814535654) box29689_5_gram1 box29689_5_gram6
private theorem box29689_5_gram0_checked : box29689_5_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_5_start = true :=
  Tree.checkToFrom_split_eq box29689_5_gram0_run box29689_5_gram0_left_eq box29689_5_gram0_right_eq box29689_5_gram1_checked box29689_5_gram6_checked

def box29689_5 : CoherenceTree 12 := .box box29689_5_gram0

theorem box29689_5_checked : box29689_5.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box29689_5_gram0)
    box29689_5_start_eq box29689_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
