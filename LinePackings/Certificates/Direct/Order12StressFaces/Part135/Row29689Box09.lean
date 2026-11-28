module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box29689_9_start : Option (Grid 12) := box29689_9_startRows.map Grid.ofRows
private theorem box29689_9_start_eq : (some (angleStart row29689Pattern row29689Cuts (207851678114774, 208221114021707))) = box29689_9_start := by decide +kernel

private def box29689_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_start.bind (run row29689Orientation.signs 10 0x3210819470622160613060a2b2a7b0a760a7a862))).map Grid.toRows)
private def box29689_9_gram0_run0 : Option (Grid 12) := box29689_9_gram0_run0Rows.map Grid.ofRows
private theorem box29689_9_gram0_run0_eq : (box29689_9_start.bind (run row29689Orientation.signs 10 0x3210819470622160613060a2b2a7b0a760a7a862)) = box29689_9_gram0_run0 := by decide +kernel

private theorem box29689_9_gram0_run : box29689_9_start.bind (run row29689Orientation.signs 10 0x3210819470622160613060a2b2a7b0a760a7a862) = box29689_9_gram0_run0 :=
  box29689_9_gram0_run0_eq

private def box29689_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_9_gram0_run0 0 0 2 3 (88700572772343) false).map Grid.toRows)
private def box29689_9_gram0_left : Option (Grid 12) := box29689_9_gram0_leftRows.map Grid.ofRows
private theorem box29689_9_gram0_left_eq : splitChild? row29689Orientation.signs box29689_9_gram0_run0 0 0 2 3 (88700572772343) false = box29689_9_gram0_left := by decide +kernel

private def box29689_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_9_gram0_run0 0 0 2 3 (88700572772343) true).map Grid.toRows)
private def box29689_9_gram0_right : Option (Grid 12) := box29689_9_gram0_rightRows.map Grid.ofRows
private theorem box29689_9_gram0_right_eq : splitChild? row29689Orientation.signs box29689_9_gram0_run0 0 0 2 3 (88700572772343) true = box29689_9_gram0_right := by decide +kernel

private def box29689_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram0_left.bind (run row29689Orientation.signs 2 0xa1865263))).map Grid.toRows)
private def box29689_9_gram1_run0 : Option (Grid 12) := box29689_9_gram1_run0Rows.map Grid.ofRows
private theorem box29689_9_gram1_run0_eq : (box29689_9_gram0_left.bind (run row29689Orientation.signs 2 0xa1865263)) = box29689_9_gram1_run0 := by decide +kernel

private theorem box29689_9_gram1_run : box29689_9_gram0_left.bind (run row29689Orientation.signs 2 0xa1865263) = box29689_9_gram1_run0 :=
  box29689_9_gram1_run0_eq

private def box29689_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_9_gram1_run0 0 0 2 3 (57098271588720) false).map Grid.toRows)
private def box29689_9_gram1_left : Option (Grid 12) := box29689_9_gram1_leftRows.map Grid.ofRows
private theorem box29689_9_gram1_left_eq : splitChild? row29689Orientation.signs box29689_9_gram1_run0 0 0 2 3 (57098271588720) false = box29689_9_gram1_left := by decide +kernel

private def box29689_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_9_gram1_run0 0 0 2 3 (57098271588720) true).map Grid.toRows)
private def box29689_9_gram1_right : Option (Grid 12) := box29689_9_gram1_rightRows.map Grid.ofRows
private theorem box29689_9_gram1_right_eq : splitChild? row29689Orientation.signs box29689_9_gram1_run0 0 0 2 3 (57098271588720) true = box29689_9_gram1_right := by decide +kernel

private def box29689_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram1_left.bind (run row29689Orientation.signs 28 0x526340a15321a47095b740a1a47097a3526340a1a931532121a0a47092a35263a132a931532121a0526373a263a273629532a13292302130))).map Grid.toRows)
private def box29689_9_gram2_run0 : Option (Grid 12) := box29689_9_gram2_run0Rows.map Grid.ofRows
private theorem box29689_9_gram2_run0_eq : (box29689_9_gram1_left.bind (run row29689Orientation.signs 28 0x526340a15321a47095b740a1a47097a3526340a1a931532121a0a47092a35263a132a931532121a0526373a263a273629532a13292302130)) = box29689_9_gram2_run0 := by decide +kernel

private theorem box29689_9_gram2_run : box29689_9_gram1_left.bind (run row29689Orientation.signs 28 0x526340a15321a47095b740a1a47097a3526340a1a931532121a0a47092a35263a132a931532121a0526373a263a273629532a13292302130) = box29689_9_gram2_run0 :=
  box29689_9_gram2_run0_eq

private def box29689_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_9_gram2_run0 0 0 2 3 (41297120996909) false).map Grid.toRows)
private def box29689_9_gram2_left : Option (Grid 12) := box29689_9_gram2_leftRows.map Grid.ofRows
private theorem box29689_9_gram2_left_eq : splitChild? row29689Orientation.signs box29689_9_gram2_run0 0 0 2 3 (41297120996909) false = box29689_9_gram2_left := by decide +kernel

private def box29689_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_9_gram2_run0 0 0 2 3 (41297120996909) true).map Grid.toRows)
private def box29689_9_gram2_right : Option (Grid 12) := box29689_9_gram2_rightRows.map Grid.ofRows
private theorem box29689_9_gram2_right_eq : splitChild? row29689Orientation.signs box29689_9_gram2_run0 0 0 2 3 (41297120996909) true = box29689_9_gram2_right := by decide +kernel

private def box29689_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram2_left.bind (run row29689Orientation.signs 21 0x53a2a562a53252919251532121a095b775a697a3a563526373a263a2a932a532a132a032532192302130))).map Grid.toRows)
private def box29689_9_gram3_run0 : Option (Grid 12) := box29689_9_gram3_run0Rows.map Grid.ofRows
private theorem box29689_9_gram3_run0_eq : (box29689_9_gram2_left.bind (run row29689Orientation.signs 21 0x53a2a562a53252919251532121a095b775a697a3a563526373a263a2a932a532a132a032532192302130)) = box29689_9_gram3_run0 := by decide +kernel

private theorem box29689_9_gram3_run : box29689_9_gram2_left.bind (run row29689Orientation.signs 21 0x53a2a562a53252919251532121a095b775a697a3a563526373a263a2a932a532a132a032532192302130) = box29689_9_gram3_run0 :=
  box29689_9_gram3_run0_eq

def box29689_9_gram3 : Tree 12 := .close 21 0x53a2a562a53252919251532121a095b775a697a3a563526373a263a2a932a532a132a032532192302130
private theorem box29689_9_gram3_checked : box29689_9_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box29689_9_gram3_run (by decide +kernel)

private def box29689_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram2_right.bind (run row29689Orientation.signs 32 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a683969486b375b275b075509392838763526397539653b3a2b83296328632a53240a150315321b2a0a47095b7b09775a68396b375b275b07597a3509352639653925370628632a53290a140a1a93196315321a47095b775a6839697a3a5635263965373a263a271a261a260a2a9329632a532a132a03240a183215321a4702130))).map Grid.toRows)
private def box29689_9_gram4_run0 : Option (Grid 12) := box29689_9_gram4_run0Rows.map Grid.ofRows
private theorem box29689_9_gram4_run0_eq : (box29689_9_gram2_right.bind (run row29689Orientation.signs 32 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a683969486b375b275b075509392838763526397539653b3a2b83296328632a53240a150315321b2a0a47095b7b09775a68396b375b275b07597a3509352639653925370628632a53290a140a1a93196315321a47095b775a6839697a3a5635263965373a263a271a261a260a2a9329632a532a132a03240a183215321a4702130)) = box29689_9_gram4_run0 := by decide +kernel

private def box29689_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram4_run0.bind (run row29689Orientation.signs 32 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a683969486b375b275b075509392838763526397539653b3a2b83296328632a53240a150315321b2a0a47095b7b09775a68396b375b275b07597a3509352639653))).map Grid.toRows)
private def box29689_9_gram4_run32 : Option (Grid 12) := box29689_9_gram4_run32Rows.map Grid.ofRows
private theorem box29689_9_gram4_run32_eq : (box29689_9_gram4_run0.bind (run row29689Orientation.signs 32 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a683969486b375b275b075509392838763526397539653b3a2b83296328632a53240a150315321b2a0a47095b7b09775a68396b375b275b07597a3509352639653)) = box29689_9_gram4_run32 := by decide +kernel

private def box29689_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram4_run32.bind (run row29689Orientation.signs 32 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a6))).map Grid.toRows)
private def box29689_9_gram4_run64 : Option (Grid 12) := box29689_9_gram4_run64Rows.map Grid.ofRows
private theorem box29689_9_gram4_run64_eq : (box29689_9_gram4_run32.bind (run row29689Orientation.signs 32 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a6)) = box29689_9_gram4_run64 := by decide +kernel

private def box29689_9_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram4_run64.bind (run row29689Orientation.signs 11 0xb975958475849754975387a2a8328532859154919451))).map Grid.toRows)
private def box29689_9_gram4_run96 : Option (Grid 12) := box29689_9_gram4_run96Rows.map Grid.ofRows
private theorem box29689_9_gram4_run96_eq : (box29689_9_gram4_run64.bind (run row29689Orientation.signs 11 0xb975958475849754975387a2a8328532859154919451)) = box29689_9_gram4_run96 := by decide +kernel

private theorem box29689_9_gram4_run : box29689_9_gram2_right.bind (run row29689Orientation.signs 107 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a683969486b375b275b075509392838763526397539653b3a2b83296328632a53240a150315321b2a0a47095b7b09775a68396b375b275b07597a3509352639653925370628632a53290a140a1a93196315321a47095b775a6839697a3a5635263965373a263a271a261a260a2a9329632a532a132a03240a183215321a4702130) = box29689_9_gram4_run96 :=
  run_from_eq row29689Orientation.signs 32 75 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a683969486b375b275b075509392838763526397539653b3a2b83296328632a53240a150315321b2a0a47095b7b09775a68396b375b275b07597a3509352639653925370628632a53290a140a1a93196315321a47095b775a6839697a3a5635263965373a263a271a261a260a2a9329632a532a132a03240a183215321a4702130 box29689_9_gram4_run0_eq (run_from_eq row29689Orientation.signs 32 43 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a683969486b375b275b075509392838763526397539653b3a2b83296328632a53240a150315321b2a0a47095b7b09775a68396b375b275b07597a3509352639653 box29689_9_gram4_run32_eq (run_from_eq row29689Orientation.signs 32 11 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a6 box29689_9_gram4_run64_eq (box29689_9_gram4_run96_eq)))

def box29689_9_gram4 : Tree 12 := .close 107 0xb975958475849754975387a2a832853285915491945195415321b7a0974083b995b75497b09775a69486b375b0758174526391639753965387a2b832a83296328632a532549150315321b7a09740b29895b7b09775a683969486b375b275b075509392838763526397539653b3a2b83296328632a53240a150315321b2a0a47095b7b09775a68396b375b275b07597a3509352639653925370628632a53290a140a1a93196315321a47095b775a6839697a3a5635263965373a263a271a261a260a2a9329632a532a132a03240a183215321a4702130
private theorem box29689_9_gram4_checked : box29689_9_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box29689_9_gram4_run (by decide +kernel)

def box29689_9_gram2 : Tree 12 := .split 28 0x526340a15321a47095b740a1a47097a3526340a1a931532121a0a47092a35263a132a931532121a0526373a263a273629532a13292302130 2 3 (41297120996909) box29689_9_gram3 box29689_9_gram4
private theorem box29689_9_gram2_checked : box29689_9_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box29689_9_gram2_run box29689_9_gram2_left_eq box29689_9_gram2_right_eq box29689_9_gram3_checked box29689_9_gram4_checked

private def box29689_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram1_right.bind (run row29689Orientation.signs 11 0x40a19521a470706240a1a470526360a2a132a0322130))).map Grid.toRows)
private def box29689_9_gram5_run0 : Option (Grid 12) := box29689_9_gram5_run0Rows.map Grid.ofRows
private theorem box29689_9_gram5_run0_eq : (box29689_9_gram1_right.bind (run row29689Orientation.signs 11 0x40a19521a470706240a1a470526360a2a132a0322130)) = box29689_9_gram5_run0 := by decide +kernel

private theorem box29689_9_gram5_run : box29689_9_gram1_right.bind (run row29689Orientation.signs 11 0x40a19521a470706240a1a470526360a2a132a0322130) = box29689_9_gram5_run0 :=
  box29689_9_gram5_run0_eq

private def box29689_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_9_gram5_run0 0 0 2 3 (72899422180531) false).map Grid.toRows)
private def box29689_9_gram5_left : Option (Grid 12) := box29689_9_gram5_leftRows.map Grid.ofRows
private theorem box29689_9_gram5_left_eq : splitChild? row29689Orientation.signs box29689_9_gram5_run0 0 0 2 3 (72899422180531) false = box29689_9_gram5_left := by decide +kernel

private def box29689_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_9_gram5_run0 0 0 2 3 (72899422180531) true).map Grid.toRows)
private def box29689_9_gram5_right : Option (Grid 12) := box29689_9_gram5_rightRows.map Grid.ofRows
private theorem box29689_9_gram5_right_eq : splitChild? row29689Orientation.signs box29689_9_gram5_run0 0 0 2 3 (72899422180531) true = box29689_9_gram5_right := by decide +kernel

private def box29689_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram5_left.bind (run row29689Orientation.signs 32 0x2153539252919281532195b775a6817497a3526387a2a932a8329281a541a821a521532183b954a6b3758164876352638632a541b821a5215321b8a0a47064a775a654a68396b195b275b07583648164806452639653803243a140a15031a5215321a470647095b775a6839697a392a3526397539653706240a19681a931a8219621a52183215321a470a51095b7816497a392a3756352639753965373a263a271a261a260a27362a132a03240a1a92153215021a4702130))).map Grid.toRows)
private def box29689_9_gram6_run0 : Option (Grid 12) := box29689_9_gram6_run0Rows.map Grid.ofRows
private theorem box29689_9_gram6_run0_eq : (box29689_9_gram5_left.bind (run row29689Orientation.signs 32 0x2153539252919281532195b775a6817497a3526387a2a932a8329281a541a821a521532183b954a6b3758164876352638632a541b821a5215321b8a0a47064a775a654a68396b195b275b07583648164806452639653803243a140a15031a5215321a470647095b775a6839697a392a3526397539653706240a19681a931a8219621a52183215321a470a51095b7816497a392a3756352639753965373a263a271a261a260a27362a132a03240a1a92153215021a4702130)) = box29689_9_gram6_run0 := by decide +kernel

private def box29689_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram6_run0.bind (run row29689Orientation.signs 32 0x2153539252919281532195b775a6817497a3526387a2a932a8329281a541a821a521532183b954a6b3758164876352638632a541b821a5215321b8a0a47064a775a654a68396b195b275b07583648164806452639653803243a140a15031a5215321a470647095b775a6839697a392a35263975396537062))).map Grid.toRows)
private def box29689_9_gram6_run32 : Option (Grid 12) := box29689_9_gram6_run32Rows.map Grid.ofRows
private theorem box29689_9_gram6_run32_eq : (box29689_9_gram6_run0.bind (run row29689Orientation.signs 32 0x2153539252919281532195b775a6817497a3526387a2a932a8329281a541a821a521532183b954a6b3758164876352638632a541b821a5215321b8a0a47064a775a654a68396b195b275b07583648164806452639653803243a140a15031a5215321a470647095b775a6839697a392a35263975396537062)) = box29689_9_gram6_run32 := by decide +kernel

private def box29689_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram6_run32.bind (run row29689Orientation.signs 28 0x2153539252919281532195b775a6817497a3526387a2a932a8329281a541a821a521532183b954a6b3758164876352638632a541b821a521))).map Grid.toRows)
private def box29689_9_gram6_run64 : Option (Grid 12) := box29689_9_gram6_run64Rows.map Grid.ofRows
private theorem box29689_9_gram6_run64_eq : (box29689_9_gram6_run32.bind (run row29689Orientation.signs 28 0x2153539252919281532195b775a6817497a3526387a2a932a8329281a541a821a521532183b954a6b3758164876352638632a541b821a521)) = box29689_9_gram6_run64 := by decide +kernel

private theorem box29689_9_gram6_run : box29689_9_gram5_left.bind (run row29689Orientation.signs 92 0x2153539252919281532195b775a6817497a3526387a2a932a8329281a541a821a521532183b954a6b3758164876352638632a541b821a5215321b8a0a47064a775a654a68396b195b275b07583648164806452639653803243a140a15031a5215321a470647095b775a6839697a392a3526397539653706240a19681a931a8219621a52183215321a470a51095b7816497a392a3756352639753965373a263a271a261a260a27362a132a03240a1a92153215021a4702130) = box29689_9_gram6_run64 :=
  run_from_eq row29689Orientation.signs 32 60 0x2153539252919281532195b775a6817497a3526387a2a932a8329281a541a821a521532183b954a6b3758164876352638632a541b821a5215321b8a0a47064a775a654a68396b195b275b07583648164806452639653803243a140a15031a5215321a470647095b775a6839697a392a3526397539653706240a19681a931a8219621a52183215321a470a51095b7816497a392a3756352639753965373a263a271a261a260a27362a132a03240a1a92153215021a4702130 box29689_9_gram6_run0_eq (run_from_eq row29689Orientation.signs 32 28 0x2153539252919281532195b775a6817497a3526387a2a932a8329281a541a821a521532183b954a6b3758164876352638632a541b821a5215321b8a0a47064a775a654a68396b195b275b07583648164806452639653803243a140a15031a5215321a470647095b775a6839697a392a35263975396537062 box29689_9_gram6_run32_eq (box29689_9_gram6_run64_eq))

def box29689_9_gram6 : Tree 12 := .close 92 0x2153539252919281532195b775a6817497a3526387a2a932a8329281a541a821a521532183b954a6b3758164876352638632a541b821a5215321b8a0a47064a775a654a68396b195b275b07583648164806452639653803243a140a15031a5215321a470647095b775a6839697a392a3526397539653706240a19681a931a8219621a52183215321a470a51095b7816497a392a3756352639753965373a263a271a261a260a27362a132a03240a1a92153215021a4702130
private theorem box29689_9_gram6_checked : box29689_9_gram6.checkToFrom row29689Orientation.signs (fun _ => false) box29689_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box29689_9_gram6_run (by decide +kernel)

private def box29689_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram5_right.bind (run row29689Orientation.signs 29 0x91535392915295325291928195b7817497a3526387a2a93291329281a8218721816492a3756373a263a271a261a27362a13292a1a92153212130))).map Grid.toRows)
private def box29689_9_gram7_run0 : Option (Grid 12) := box29689_9_gram7_run0Rows.map Grid.ofRows
private theorem box29689_9_gram7_run0_eq : (box29689_9_gram5_right.bind (run row29689Orientation.signs 29 0x91535392915295325291928195b7817497a3526387a2a93291329281a8218721816492a3756373a263a271a261a27362a13292a1a92153212130)) = box29689_9_gram7_run0 := by decide +kernel

private theorem box29689_9_gram7_run : box29689_9_gram5_right.bind (run row29689Orientation.signs 29 0x91535392915295325291928195b7817497a3526387a2a93291329281a8218721816492a3756373a263a271a261a27362a13292a1a92153212130) = box29689_9_gram7_run0 :=
  box29689_9_gram7_run0_eq

def box29689_9_gram7 : Tree 12 := .close 29 0x91535392915295325291928195b7817497a3526387a2a93291329281a8218721816492a3756373a263a271a261a27362a13292a1a92153212130
private theorem box29689_9_gram7_checked : box29689_9_gram7.checkToFrom row29689Orientation.signs (fun _ => false) box29689_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box29689_9_gram7_run (by decide +kernel)

def box29689_9_gram5 : Tree 12 := .split 11 0x40a19521a470706240a1a470526360a2a132a0322130 2 3 (72899422180531) box29689_9_gram6 box29689_9_gram7
private theorem box29689_9_gram5_checked : box29689_9_gram5.checkToFrom row29689Orientation.signs (fun _ => false) box29689_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box29689_9_gram5_run box29689_9_gram5_left_eq box29689_9_gram5_right_eq box29689_9_gram6_checked box29689_9_gram7_checked

def box29689_9_gram1 : Tree 12 := .split 2 0xa1865263 2 3 (57098271588720) box29689_9_gram2 box29689_9_gram5
private theorem box29689_9_gram1_checked : box29689_9_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_9_gram1_run box29689_9_gram1_left_eq box29689_9_gram1_right_eq box29689_9_gram2_checked box29689_9_gram5_checked

private def box29689_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_9_gram0_right.bind (run row29689Orientation.signs 20 0x32b9b375b2937563b3a273a263a2736292a1928153212130321081645263a1326132213032102130))).map Grid.toRows)
private def box29689_9_gram8_run0 : Option (Grid 12) := box29689_9_gram8_run0Rows.map Grid.ofRows
private theorem box29689_9_gram8_run0_eq : (box29689_9_gram0_right.bind (run row29689Orientation.signs 20 0x32b9b375b2937563b3a273a263a2736292a1928153212130321081645263a1326132213032102130)) = box29689_9_gram8_run0 := by decide +kernel

private theorem box29689_9_gram8_run : box29689_9_gram0_right.bind (run row29689Orientation.signs 20 0x32b9b375b2937563b3a273a263a2736292a1928153212130321081645263a1326132213032102130) = box29689_9_gram8_run0 :=
  box29689_9_gram8_run0_eq

def box29689_9_gram8 : Tree 12 := .close 20 0x32b9b375b2937563b3a273a263a2736292a1928153212130321081645263a1326132213032102130
private theorem box29689_9_gram8_checked : box29689_9_gram8.checkToFrom row29689Orientation.signs (fun _ => false) box29689_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_9_gram8_run (by decide +kernel)

def box29689_9_gram0 : Tree 12 := .split 10 0x3210819470622160613060a2b2a7b0a760a7a862 2 3 (88700572772343) box29689_9_gram1 box29689_9_gram8
private theorem box29689_9_gram0_checked : box29689_9_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_9_start = true :=
  Tree.checkToFrom_split_eq box29689_9_gram0_run box29689_9_gram0_left_eq box29689_9_gram0_right_eq box29689_9_gram1_checked box29689_9_gram8_checked

def box29689_9 : CoherenceTree 12 := .box box29689_9_gram0

theorem box29689_9_checked : box29689_9.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box29689_9_gram0)
    box29689_9_start_eq box29689_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
