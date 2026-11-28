module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box29689_13_start : Option (Grid 12) := box29689_13_startRows.map Grid.ofRows
private theorem box29689_13_start_eq : (some (angleStart row29689Pattern row29689Cuts (209329421742506, 209698857649439))) = box29689_13_start := by decide +kernel

private def box29689_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_start.bind (run row29689Orientation.signs 12 0x3210819421606130a15360a2a5b7b2a760a79653a862b891))).map Grid.toRows)
private def box29689_13_gram0_run0 : Option (Grid 12) := box29689_13_gram0_run0Rows.map Grid.ofRows
private theorem box29689_13_gram0_run0_eq : (box29689_13_start.bind (run row29689Orientation.signs 12 0x3210819421606130a15360a2a5b7b2a760a79653a862b891)) = box29689_13_gram0_run0 := by decide +kernel

private theorem box29689_13_gram0_run : box29689_13_start.bind (run row29689Orientation.signs 12 0x3210819421606130a15360a2a5b7b2a760a79653a862b891) = box29689_13_gram0_run0 :=
  box29689_13_gram0_run0_eq

private def box29689_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram0_run0 0 0 2 3 (93022419643289) false).map Grid.toRows)
private def box29689_13_gram0_left : Option (Grid 12) := box29689_13_gram0_leftRows.map Grid.ofRows
private theorem box29689_13_gram0_left_eq : splitChild? row29689Orientation.signs box29689_13_gram0_run0 0 0 2 3 (93022419643289) false = box29689_13_gram0_left := by decide +kernel

private def box29689_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram0_run0 0 0 2 3 (93022419643289) true).map Grid.toRows)
private def box29689_13_gram0_right : Option (Grid 12) := box29689_13_gram0_rightRows.map Grid.ofRows
private theorem box29689_13_gram0_right_eq : splitChild? row29689Orientation.signs box29689_13_gram0_run0 0 0 2 3 (93022419643289) true = box29689_13_gram0_right := by decide +kernel

private theorem box29689_13_gram1_run : box29689_13_gram0_left.bind (run row29689Orientation.signs 0 0x0) = box29689_13_gram0_left :=
  run_from_zero row29689Orientation.signs 0 box29689_13_gram0_left

private def box29689_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram0_left 0 0 2 3 (61449395798445) false).map Grid.toRows)
private def box29689_13_gram1_left : Option (Grid 12) := box29689_13_gram1_leftRows.map Grid.ofRows
private theorem box29689_13_gram1_left_eq : splitChild? row29689Orientation.signs box29689_13_gram0_left 0 0 2 3 (61449395798445) false = box29689_13_gram1_left := by decide +kernel

private def box29689_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram0_left 0 0 2 3 (61449395798445) true).map Grid.toRows)
private def box29689_13_gram1_right : Option (Grid 12) := box29689_13_gram1_rightRows.map Grid.ofRows
private theorem box29689_13_gram1_right_eq : splitChild? row29689Orientation.signs box29689_13_gram0_left 0 0 2 3 (61449395798445) true = box29689_13_gram1_right := by decide +kernel

private def box29689_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram1_left.bind (run row29689Orientation.signs 10 0xa93121a092a3a132a93121a0526363a2a1322130))).map Grid.toRows)
private def box29689_13_gram2_run0 : Option (Grid 12) := box29689_13_gram2_run0Rows.map Grid.ofRows
private theorem box29689_13_gram2_run0_eq : (box29689_13_gram1_left.bind (run row29689Orientation.signs 10 0xa93121a092a3a132a93121a0526363a2a1322130)) = box29689_13_gram2_run0 := by decide +kernel

private theorem box29689_13_gram2_run : box29689_13_gram1_left.bind (run row29689Orientation.signs 10 0xa93121a092a3a132a93121a0526363a2a1322130) = box29689_13_gram2_run0 :=
  box29689_13_gram2_run0_eq

private def box29689_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram2_run0 0 0 2 3 (45662883876023) false).map Grid.toRows)
private def box29689_13_gram2_left : Option (Grid 12) := box29689_13_gram2_leftRows.map Grid.ofRows
private theorem box29689_13_gram2_left_eq : splitChild? row29689Orientation.signs box29689_13_gram2_run0 0 0 2 3 (45662883876023) false = box29689_13_gram2_left := by decide +kernel

private def box29689_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram2_run0 0 0 2 3 (45662883876023) true).map Grid.toRows)
private def box29689_13_gram2_right : Option (Grid 12) := box29689_13_gram2_rightRows.map Grid.ofRows
private theorem box29689_13_gram2_right_eq : splitChild? row29689Orientation.signs box29689_13_gram2_run0 0 0 2 3 (45662883876023) true = box29689_13_gram2_right := by decide +kernel

private def box29689_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram2_left.bind (run row29689Orientation.signs 32 0x2096927697b596b590a3b653b7a2b6a2b3a29632a9b1b291925195215321923095b7b197b7a675a6b2a62195b165526391639753b65396539253a5b2b6a2b3a271a261a2a532a132903292515321b670b29895b775a661952195b275b0755263965392537062b8329632a53253215021b2a021a08320b3a995b7b09775a6b275807497a390a3b093a563526387a2b3a273a263a260a273627062a932a832a532a132a03290328321532192302130))).map Grid.toRows)
private def box29689_13_gram3_run0 : Option (Grid 12) := box29689_13_gram3_run0Rows.map Grid.ofRows
private theorem box29689_13_gram3_run0_eq : (box29689_13_gram2_left.bind (run row29689Orientation.signs 32 0x2096927697b596b590a3b653b7a2b6a2b3a29632a9b1b291925195215321923095b7b197b7a675a6b2a62195b165526391639753b65396539253a5b2b6a2b3a271a261a2a532a132903292515321b670b29895b775a661952195b275b0755263965392537062b8329632a53253215021b2a021a08320b3a995b7b09775a6b275807497a390a3b093a563526387a2b3a273a263a260a273627062a932a832a532a132a03290328321532192302130)) = box29689_13_gram3_run0 := by decide +kernel

private def box29689_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram3_run0.bind (run row29689Orientation.signs 32 0x2096927697b596b590a3b653b7a2b6a2b3a29632a9b1b291925195215321923095b7b197b7a675a6b2a62195b165526391639753b65396539253a5b2b6a2b3a271a261a2a532a132903292515321b670b29895b775a661952195b275b0755263965392537062b8329632a5325321))).map Grid.toRows)
private def box29689_13_gram3_run32 : Option (Grid 12) := box29689_13_gram3_run32Rows.map Grid.ofRows
private theorem box29689_13_gram3_run32_eq : (box29689_13_gram3_run0.bind (run row29689Orientation.signs 32 0x2096927697b596b590a3b653b7a2b6a2b3a29632a9b1b291925195215321923095b7b197b7a675a6b2a62195b165526391639753b65396539253a5b2b6a2b3a271a261a2a532a132903292515321b670b29895b775a661952195b275b0755263965392537062b8329632a5325321)) = box29689_13_gram3_run32 := by decide +kernel

private def box29689_13_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram3_run32.bind (run row29689Orientation.signs 23 0x2096927697b596b590a3b653b7a2b6a2b3a29632a9b1b291925195215321923095b7b197b7a675a6b2a62195b165))).map Grid.toRows)
private def box29689_13_gram3_run64 : Option (Grid 12) := box29689_13_gram3_run64Rows.map Grid.ofRows
private theorem box29689_13_gram3_run64_eq : (box29689_13_gram3_run32.bind (run row29689Orientation.signs 23 0x2096927697b596b590a3b653b7a2b6a2b3a29632a9b1b291925195215321923095b7b197b7a675a6b2a62195b165)) = box29689_13_gram3_run64 := by decide +kernel

private theorem box29689_13_gram3_run : box29689_13_gram2_left.bind (run row29689Orientation.signs 87 0x2096927697b596b590a3b653b7a2b6a2b3a29632a9b1b291925195215321923095b7b197b7a675a6b2a62195b165526391639753b65396539253a5b2b6a2b3a271a261a2a532a132903292515321b670b29895b775a661952195b275b0755263965392537062b8329632a53253215021b2a021a08320b3a995b7b09775a6b275807497a390a3b093a563526387a2b3a273a263a260a273627062a932a832a532a132a03290328321532192302130) = box29689_13_gram3_run64 :=
  run_from_eq row29689Orientation.signs 32 55 0x2096927697b596b590a3b653b7a2b6a2b3a29632a9b1b291925195215321923095b7b197b7a675a6b2a62195b165526391639753b65396539253a5b2b6a2b3a271a261a2a532a132903292515321b670b29895b775a661952195b275b0755263965392537062b8329632a53253215021b2a021a08320b3a995b7b09775a6b275807497a390a3b093a563526387a2b3a273a263a260a273627062a932a832a532a132a03290328321532192302130 box29689_13_gram3_run0_eq (run_from_eq row29689Orientation.signs 32 23 0x2096927697b596b590a3b653b7a2b6a2b3a29632a9b1b291925195215321923095b7b197b7a675a6b2a62195b165526391639753b65396539253a5b2b6a2b3a271a261a2a532a132903292515321b670b29895b775a661952195b275b0755263965392537062b8329632a5325321 box29689_13_gram3_run32_eq (box29689_13_gram3_run64_eq))

def box29689_13_gram3 : Tree 12 := .close 87 0x2096927697b596b590a3b653b7a2b6a2b3a29632a9b1b291925195215321923095b7b197b7a675a6b2a62195b165526391639753b65396539253a5b2b6a2b3a271a261a2a532a132903292515321b670b29895b775a661952195b275b0755263965392537062b8329632a53253215021b2a021a08320b3a995b7b09775a6b275807497a390a3b093a563526387a2b3a273a263a260a273627062a932a832a532a132a03290328321532192302130
private theorem box29689_13_gram3_checked : box29689_13_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box29689_13_gram3_run (by decide +kernel)

private def box29689_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram2_right.bind (run row29689Orientation.signs 32 0x83b995b7b83240a1a47083b975a6b375b27552639753b832a53240a15321a47083b9b09775a65263b832a532532183b9b375b2755263b83240a15321a47075a6b375b2755263a53240a15321a4705263532175a6a56352637062a532532197a3526373a263a260a27362a132a032832153212130))).map Grid.toRows)
private def box29689_13_gram4_run0 : Option (Grid 12) := box29689_13_gram4_run0Rows.map Grid.ofRows
private theorem box29689_13_gram4_run0_eq : (box29689_13_gram2_right.bind (run row29689Orientation.signs 32 0x83b995b7b83240a1a47083b975a6b375b27552639753b832a53240a15321a47083b9b09775a65263b832a532532183b9b375b2755263b83240a15321a47075a6b375b2755263a53240a15321a4705263532175a6a56352637062a532532197a3526373a263a260a27362a132a032832153212130)) = box29689_13_gram4_run0 := by decide +kernel

private def box29689_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram4_run0.bind (run row29689Orientation.signs 26 0x83b995b7b83240a1a47083b975a6b375b27552639753b832a53240a15321a47083b9b09775a65263b832a532532183b9b375b275))).map Grid.toRows)
private def box29689_13_gram4_run32 : Option (Grid 12) := box29689_13_gram4_run32Rows.map Grid.ofRows
private theorem box29689_13_gram4_run32_eq : (box29689_13_gram4_run0.bind (run row29689Orientation.signs 26 0x83b995b7b83240a1a47083b975a6b375b27552639753b832a53240a15321a47083b9b09775a65263b832a532532183b9b375b275)) = box29689_13_gram4_run32 := by decide +kernel

private theorem box29689_13_gram4_run : box29689_13_gram2_right.bind (run row29689Orientation.signs 58 0x83b995b7b83240a1a47083b975a6b375b27552639753b832a53240a15321a47083b9b09775a65263b832a532532183b9b375b2755263b83240a15321a47075a6b375b2755263a53240a15321a4705263532175a6a56352637062a532532197a3526373a263a260a27362a132a032832153212130) = box29689_13_gram4_run32 :=
  run_from_eq row29689Orientation.signs 32 26 0x83b995b7b83240a1a47083b975a6b375b27552639753b832a53240a15321a47083b9b09775a65263b832a532532183b9b375b2755263b83240a15321a47075a6b375b2755263a53240a15321a4705263532175a6a56352637062a532532197a3526373a263a260a27362a132a032832153212130 box29689_13_gram4_run0_eq (box29689_13_gram4_run32_eq)

private def box29689_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram4_run32 0 0 2 3 (53556139837234) false).map Grid.toRows)
private def box29689_13_gram4_left : Option (Grid 12) := box29689_13_gram4_leftRows.map Grid.ofRows
private theorem box29689_13_gram4_left_eq : splitChild? row29689Orientation.signs box29689_13_gram4_run32 0 0 2 3 (53556139837234) false = box29689_13_gram4_left := by decide +kernel

private def box29689_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram4_run32 0 0 2 3 (53556139837234) true).map Grid.toRows)
private def box29689_13_gram4_right : Option (Grid 12) := box29689_13_gram4_rightRows.map Grid.ofRows
private theorem box29689_13_gram4_right_eq : splitChild? row29689Orientation.signs box29689_13_gram4_run32 0 0 2 3 (53556139837234) true = box29689_13_gram4_right := by decide +kernel

private def box29689_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram4_left.bind (run row29689Orientation.signs 32 0x8174875487a2a832853281328591549195b7549775a683969486817491639753965387a2a83296328632a53295215321b7a06470874095b7b09775a68396b07597a3a56375635263965373a263a271a261a260a27062a93296328632a532a132a03290328032603240a1503153215021a47092302130))).map Grid.toRows)
private def box29689_13_gram5_run0 : Option (Grid 12) := box29689_13_gram5_run0Rows.map Grid.ofRows
private theorem box29689_13_gram5_run0_eq : (box29689_13_gram4_left.bind (run row29689Orientation.signs 32 0x8174875487a2a832853281328591549195b7549775a683969486817491639753965387a2a83296328632a53295215321b7a06470874095b7b09775a68396b07597a3a56375635263965373a263a271a261a260a27062a93296328632a532a132a03290328032603240a1503153215021a47092302130)) = box29689_13_gram5_run0 := by decide +kernel

private def box29689_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram5_run0.bind (run row29689Orientation.signs 27 0x8174875487a2a832853281328591549195b7549775a683969486817491639753965387a2a83296328632a53295215321b7a064708740))).map Grid.toRows)
private def box29689_13_gram5_run32 : Option (Grid 12) := box29689_13_gram5_run32Rows.map Grid.ofRows
private theorem box29689_13_gram5_run32_eq : (box29689_13_gram5_run0.bind (run row29689Orientation.signs 27 0x8174875487a2a832853281328591549195b7549775a683969486817491639753965387a2a83296328632a53295215321b7a064708740)) = box29689_13_gram5_run32 := by decide +kernel

private theorem box29689_13_gram5_run : box29689_13_gram4_left.bind (run row29689Orientation.signs 59 0x8174875487a2a832853281328591549195b7549775a683969486817491639753965387a2a83296328632a53295215321b7a06470874095b7b09775a68396b07597a3a56375635263965373a263a271a261a260a27062a93296328632a532a132a03290328032603240a1503153215021a47092302130) = box29689_13_gram5_run32 :=
  run_from_eq row29689Orientation.signs 32 27 0x8174875487a2a832853281328591549195b7549775a683969486817491639753965387a2a83296328632a53295215321b7a06470874095b7b09775a68396b07597a3a56375635263965373a263a271a261a260a27062a93296328632a532a132a03290328032603240a1503153215021a47092302130 box29689_13_gram5_run0_eq (box29689_13_gram5_run32_eq)

def box29689_13_gram5 : Tree 12 := .close 59 0x8174875487a2a832853281328591549195b7549775a683969486817491639753965387a2a83296328632a53295215321b7a06470874095b7b09775a68396b07597a3a56375635263965373a263a271a261a260a27062a93296328632a532a132a03290328032603240a1503153215021a47092302130
private theorem box29689_13_gram5_checked : box29689_13_gram5.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box29689_13_gram5_run (by decide +kernel)

private def box29689_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram4_right.bind (run row29689Orientation.signs 32 0x97b5b79597a3a932953292815321b7a095b7b09775a6b07581747563526387a27062a832839697a392a387639753965373a263a271a260a296328632a532a132a03290325031532150212130))).map Grid.toRows)
private def box29689_13_gram6_run0 : Option (Grid 12) := box29689_13_gram6_run0Rows.map Grid.ofRows
private theorem box29689_13_gram6_run0_eq : (box29689_13_gram4_right.bind (run row29689Orientation.signs 32 0x97b5b79597a3a932953292815321b7a095b7b09775a6b07581747563526387a27062a832839697a392a387639753965373a263a271a260a296328632a532a132a03290325031532150212130)) = box29689_13_gram6_run0 := by decide +kernel

private def box29689_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram6_run0.bind (run row29689Orientation.signs 6 0x97b5b79597a3a93295329281))).map Grid.toRows)
private def box29689_13_gram6_run32 : Option (Grid 12) := box29689_13_gram6_run32Rows.map Grid.ofRows
private theorem box29689_13_gram6_run32_eq : (box29689_13_gram6_run0.bind (run row29689Orientation.signs 6 0x97b5b79597a3a93295329281)) = box29689_13_gram6_run32 := by decide +kernel

private theorem box29689_13_gram6_run : box29689_13_gram4_right.bind (run row29689Orientation.signs 38 0x97b5b79597a3a932953292815321b7a095b7b09775a6b07581747563526387a27062a832839697a392a387639753965373a263a271a260a296328632a532a132a03290325031532150212130) = box29689_13_gram6_run32 :=
  run_from_eq row29689Orientation.signs 32 6 0x97b5b79597a3a932953292815321b7a095b7b09775a6b07581747563526387a27062a832839697a392a387639753965373a263a271a260a296328632a532a132a03290325031532150212130 box29689_13_gram6_run0_eq (box29689_13_gram6_run32_eq)

def box29689_13_gram6 : Tree 12 := .close 38 0x97b5b79597a3a932953292815321b7a095b7b09775a6b07581747563526387a27062a832839697a392a387639753965373a263a271a260a296328632a532a132a03290325031532150212130
private theorem box29689_13_gram6_checked : box29689_13_gram6.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box29689_13_gram6_run (by decide +kernel)

def box29689_13_gram4 : Tree 12 := .split 58 0x83b995b7b83240a1a47083b975a6b375b27552639753b832a53240a15321a47083b9b09775a65263b832a532532183b9b375b2755263b83240a15321a47075a6b375b2755263a53240a15321a4705263532175a6a56352637062a532532197a3526373a263a260a27362a132a032832153212130 2 3 (53556139837234) box29689_13_gram5 box29689_13_gram6
private theorem box29689_13_gram4_checked : box29689_13_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box29689_13_gram4_run box29689_13_gram4_left_eq box29689_13_gram4_right_eq box29689_13_gram5_checked box29689_13_gram6_checked

def box29689_13_gram2 : Tree 12 := .split 10 0xa93121a092a3a132a93121a0526363a2a1322130 2 3 (45662883876023) box29689_13_gram3 box29689_13_gram4
private theorem box29689_13_gram2_checked : box29689_13_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box29689_13_gram2_run box29689_13_gram2_left_eq box29689_13_gram2_right_eq box29689_13_gram3_checked box29689_13_gram4_checked

private theorem box29689_13_gram7_run : box29689_13_gram1_right.bind (run row29689Orientation.signs 0 0x0) = box29689_13_gram1_right :=
  run_from_zero row29689Orientation.signs 0 box29689_13_gram1_right

private def box29689_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram1_right 0 0 2 3 (77235907720867) false).map Grid.toRows)
private def box29689_13_gram7_left : Option (Grid 12) := box29689_13_gram7_leftRows.map Grid.ofRows
private theorem box29689_13_gram7_left_eq : splitChild? row29689Orientation.signs box29689_13_gram1_right 0 0 2 3 (77235907720867) false = box29689_13_gram7_left := by decide +kernel

private def box29689_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram1_right 0 0 2 3 (77235907720867) true).map Grid.toRows)
private def box29689_13_gram7_right : Option (Grid 12) := box29689_13_gram7_rightRows.map Grid.ofRows
private theorem box29689_13_gram7_right_eq : splitChild? row29689Orientation.signs box29689_13_gram1_right 0 0 2 3 (77235907720867) true = box29689_13_gram7_right := by decide +kernel

private def box29689_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram7_left.bind (run row29689Orientation.signs 25 0x816464a7a47040a1a47040a1a47040a1a4705263706292a140a1a9315321a470526363a261a270a260a27362a132a0322130))).map Grid.toRows)
private def box29689_13_gram8_run0 : Option (Grid 12) := box29689_13_gram8_run0Rows.map Grid.ofRows
private theorem box29689_13_gram8_run0_eq : (box29689_13_gram7_left.bind (run row29689Orientation.signs 25 0x816464a7a47040a1a47040a1a47040a1a4705263706292a140a1a9315321a470526363a261a270a260a27362a132a0322130)) = box29689_13_gram8_run0 := by decide +kernel

private theorem box29689_13_gram8_run : box29689_13_gram7_left.bind (run row29689Orientation.signs 25 0x816464a7a47040a1a47040a1a47040a1a4705263706292a140a1a9315321a470526363a261a270a260a27362a132a0322130) = box29689_13_gram8_run0 :=
  box29689_13_gram8_run0_eq

private def box29689_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram8_run0 0 0 2 3 (69342651759656) false).map Grid.toRows)
private def box29689_13_gram8_left : Option (Grid 12) := box29689_13_gram8_leftRows.map Grid.ofRows
private theorem box29689_13_gram8_left_eq : splitChild? row29689Orientation.signs box29689_13_gram8_run0 0 0 2 3 (69342651759656) false = box29689_13_gram8_left := by decide +kernel

private def box29689_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_13_gram8_run0 0 0 2 3 (69342651759656) true).map Grid.toRows)
private def box29689_13_gram8_right : Option (Grid 12) := box29689_13_gram8_rightRows.map Grid.ofRows
private theorem box29689_13_gram8_right_eq : splitChild? row29689Orientation.signs box29689_13_gram8_run0 0 0 2 3 (69342651759656) true = box29689_13_gram8_right := by decide +kernel

private def box29689_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram8_left.bind (run row29689Orientation.signs 19 0x429894639263965343a142a1532195b797a37563526373a263a2a9329632a132928153212130))).map Grid.toRows)
private def box29689_13_gram9_run0 : Option (Grid 12) := box29689_13_gram9_run0Rows.map Grid.ofRows
private theorem box29689_13_gram9_run0_eq : (box29689_13_gram8_left.bind (run row29689Orientation.signs 19 0x429894639263965343a142a1532195b797a37563526373a263a2a9329632a132928153212130)) = box29689_13_gram9_run0 := by decide +kernel

private theorem box29689_13_gram9_run : box29689_13_gram8_left.bind (run row29689Orientation.signs 19 0x429894639263965343a142a1532195b797a37563526373a263a2a9329632a132928153212130) = box29689_13_gram9_run0 :=
  box29689_13_gram9_run0_eq

def box29689_13_gram9 : Tree 12 := .close 19 0x429894639263965343a142a1532195b797a37563526373a263a2a9329632a132928153212130
private theorem box29689_13_gram9_checked : box29689_13_gram9.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box29689_13_gram9_run (by decide +kernel)

private def box29689_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram8_right.bind (run row29689Orientation.signs 32 0x32959284946352639653948243a142a19281532142a0a470647095b7816497a392a391a37563526373a263a270a260a2a93296328632a1326132a0329281832153212130))).map Grid.toRows)
private def box29689_13_gram10_run0 : Option (Grid 12) := box29689_13_gram10_run0Rows.map Grid.ofRows
private theorem box29689_13_gram10_run0_eq : (box29689_13_gram8_right.bind (run row29689Orientation.signs 32 0x32959284946352639653948243a142a19281532142a0a470647095b7816497a392a391a37563526373a263a270a260a2a93296328632a1326132a0329281832153212130)) = box29689_13_gram10_run0 := by decide +kernel

private def box29689_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram10_run0.bind (run row29689Orientation.signs 2 0x32959284))).map Grid.toRows)
private def box29689_13_gram10_run32 : Option (Grid 12) := box29689_13_gram10_run32Rows.map Grid.ofRows
private theorem box29689_13_gram10_run32_eq : (box29689_13_gram10_run0.bind (run row29689Orientation.signs 2 0x32959284)) = box29689_13_gram10_run32 := by decide +kernel

private theorem box29689_13_gram10_run : box29689_13_gram8_right.bind (run row29689Orientation.signs 34 0x32959284946352639653948243a142a19281532142a0a470647095b7816497a392a391a37563526373a263a270a260a2a93296328632a1326132a0329281832153212130) = box29689_13_gram10_run32 :=
  run_from_eq row29689Orientation.signs 32 2 0x32959284946352639653948243a142a19281532142a0a470647095b7816497a392a391a37563526373a263a270a260a2a93296328632a1326132a0329281832153212130 box29689_13_gram10_run0_eq (box29689_13_gram10_run32_eq)

def box29689_13_gram10 : Tree 12 := .close 34 0x32959284946352639653948243a142a19281532142a0a470647095b7816497a392a391a37563526373a263a270a260a2a93296328632a1326132a0329281832153212130
private theorem box29689_13_gram10_checked : box29689_13_gram10.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box29689_13_gram10_run (by decide +kernel)

def box29689_13_gram8 : Tree 12 := .split 25 0x816464a7a47040a1a47040a1a47040a1a4705263706292a140a1a9315321a470526363a261a270a260a27362a132a0322130 2 3 (69342651759656) box29689_13_gram9 box29689_13_gram10
private theorem box29689_13_gram8_checked : box29689_13_gram8.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box29689_13_gram8_run box29689_13_gram8_left_eq box29689_13_gram8_right_eq box29689_13_gram9_checked box29689_13_gram10_checked

private def box29689_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram7_right.bind (run row29689Orientation.signs 32 0xb653b6a2b392b672b291928192ba8174b29387a2a83291329281a92183b9b375817487a292a19281a921b821a8218721b275816475635263b3a273a263a2b1a273627162a132613253212130))).map Grid.toRows)
private def box29689_13_gram11_run0 : Option (Grid 12) := box29689_13_gram11_run0Rows.map Grid.ofRows
private theorem box29689_13_gram11_run0_eq : (box29689_13_gram7_right.bind (run row29689Orientation.signs 32 0xb653b6a2b392b672b291928192ba8174b29387a2a83291329281a92183b9b375817487a292a19281a921b821a8218721b275816475635263b3a273a263a2b1a273627162a132613253212130)) = box29689_13_gram11_run0 := by decide +kernel

private def box29689_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram11_run0.bind (run row29689Orientation.signs 6 0xb653b6a2b392b672b2919281))).map Grid.toRows)
private def box29689_13_gram11_run32 : Option (Grid 12) := box29689_13_gram11_run32Rows.map Grid.ofRows
private theorem box29689_13_gram11_run32_eq : (box29689_13_gram11_run0.bind (run row29689Orientation.signs 6 0xb653b6a2b392b672b2919281)) = box29689_13_gram11_run32 := by decide +kernel

private theorem box29689_13_gram11_run : box29689_13_gram7_right.bind (run row29689Orientation.signs 38 0xb653b6a2b392b672b291928192ba8174b29387a2a83291329281a92183b9b375817487a292a19281a921b821a8218721b275816475635263b3a273a263a2b1a273627162a132613253212130) = box29689_13_gram11_run32 :=
  run_from_eq row29689Orientation.signs 32 6 0xb653b6a2b392b672b291928192ba8174b29387a2a83291329281a92183b9b375817487a292a19281a921b821a8218721b275816475635263b3a273a263a2b1a273627162a132613253212130 box29689_13_gram11_run0_eq (box29689_13_gram11_run32_eq)

def box29689_13_gram11 : Tree 12 := .close 38 0xb653b6a2b392b672b291928192ba8174b29387a2a83291329281a92183b9b375817487a292a19281a921b821a8218721b275816475635263b3a273a263a2b1a273627162a132613253212130
private theorem box29689_13_gram11_checked : box29689_13_gram11.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box29689_13_gram11_run (by decide +kernel)

def box29689_13_gram7 : Tree 12 := .split 0 0x0 2 3 (77235907720867) box29689_13_gram8 box29689_13_gram11
private theorem box29689_13_gram7_checked : box29689_13_gram7.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box29689_13_gram7_run box29689_13_gram7_left_eq box29689_13_gram7_right_eq box29689_13_gram8_checked box29689_13_gram11_checked

def box29689_13_gram1 : Tree 12 := .split 0 0x0 2 3 (61449395798445) box29689_13_gram2 box29689_13_gram7
private theorem box29689_13_gram1_checked : box29689_13_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_13_gram1_run box29689_13_gram1_left_eq box29689_13_gram1_right_eq box29689_13_gram2_checked box29689_13_gram7_checked

private def box29689_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_13_gram0_right.bind (run row29689Orientation.signs 27 0x817487a27162a83281326132a821872183212130321083b98164b3a2a16271626132b82121303210b27581645263b1a2a13261322130))).map Grid.toRows)
private def box29689_13_gram12_run0 : Option (Grid 12) := box29689_13_gram12_run0Rows.map Grid.ofRows
private theorem box29689_13_gram12_run0_eq : (box29689_13_gram0_right.bind (run row29689Orientation.signs 27 0x817487a27162a83281326132a821872183212130321083b98164b3a2a16271626132b82121303210b27581645263b1a2a13261322130)) = box29689_13_gram12_run0 := by decide +kernel

private theorem box29689_13_gram12_run : box29689_13_gram0_right.bind (run row29689Orientation.signs 27 0x817487a27162a83281326132a821872183212130321083b98164b3a2a16271626132b82121303210b27581645263b1a2a13261322130) = box29689_13_gram12_run0 :=
  box29689_13_gram12_run0_eq

def box29689_13_gram12 : Tree 12 := .close 27 0x817487a27162a83281326132a821872183212130321083b98164b3a2a16271626132b82121303210b27581645263b1a2a13261322130
private theorem box29689_13_gram12_checked : box29689_13_gram12.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_13_gram12_run (by decide +kernel)

def box29689_13_gram0 : Tree 12 := .split 12 0x3210819421606130a15360a2a5b7b2a760a79653a862b891 2 3 (93022419643289) box29689_13_gram1 box29689_13_gram12
private theorem box29689_13_gram0_checked : box29689_13_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_13_start = true :=
  Tree.checkToFrom_split_eq box29689_13_gram0_run box29689_13_gram0_left_eq box29689_13_gram0_right_eq box29689_13_gram1_checked box29689_13_gram12_checked

def box29689_13 : CoherenceTree 12 := .box box29689_13_gram0

theorem box29689_13_checked : box29689_13.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box29689_13_gram0)
    box29689_13_start_eq box29689_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
