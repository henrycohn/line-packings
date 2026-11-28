module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

/-! # Gram checks for row 23860 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_20_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram26_left.bind (run row23860Orientation.signs 11 0x32404253324042534351405191b0b960a5b454b1b051))).map Grid.toRows)
private def box23860_20_gram27_run0 : Option (Grid 12) := box23860_20_gram27_run0Rows.map Grid.ofRows
private theorem box23860_20_gram27_run0_eq : (box23860_20_gram26_left.bind (run row23860Orientation.signs 11 0x32404253324042534351405191b0b960a5b454b1b051)) = box23860_20_gram27_run0 := by decide +kernel

private theorem box23860_20_gram27_run : box23860_20_gram26_left.bind (run row23860Orientation.signs 11 0x32404253324042534351405191b0b960a5b454b1b051) = box23860_20_gram27_run0 :=
  box23860_20_gram27_run0_eq

private def box23860_20_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram27_run0 0 0 0 5 (197420697097418) false).map Grid.toRows)
private def box23860_20_gram27_left : Option (Grid 12) := box23860_20_gram27_leftRows.map Grid.ofRows
private theorem box23860_20_gram27_left_eq : splitChild? row23860Orientation.signs box23860_20_gram27_run0 0 0 0 5 (197420697097418) false = box23860_20_gram27_left := by decide +kernel

private def box23860_20_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram27_run0 0 0 0 5 (197420697097418) true).map Grid.toRows)
private def box23860_20_gram27_right : Option (Grid 12) := box23860_20_gram27_rightRows.map Grid.ofRows
private theorem box23860_20_gram27_right_eq : splitChild? row23860Orientation.signs box23860_20_gram27_run0 0 0 0 5 (197420697097418) true = box23860_20_gram27_right := by decide +kernel

private def box23860_20_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram27_left.bind (run row23860Orientation.signs 9 0x324042536052654363424351405195315310))).map Grid.toRows)
private def box23860_20_gram28_run0 : Option (Grid 12) := box23860_20_gram28_run0Rows.map Grid.ofRows
private theorem box23860_20_gram28_run0_eq : (box23860_20_gram27_left.bind (run row23860Orientation.signs 9 0x324042536052654363424351405195315310)) = box23860_20_gram28_run0 := by decide +kernel

private theorem box23860_20_gram28_run : box23860_20_gram27_left.bind (run row23860Orientation.signs 9 0x324042536052654363424351405195315310) = box23860_20_gram28_run0 :=
  box23860_20_gram28_run0_eq

private def box23860_20_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram28_run0 0 0 1 11 (75121280451725) false).map Grid.toRows)
private def box23860_20_gram28_left : Option (Grid 12) := box23860_20_gram28_leftRows.map Grid.ofRows
private theorem box23860_20_gram28_left_eq : splitChild? row23860Orientation.signs box23860_20_gram28_run0 0 0 1 11 (75121280451725) false = box23860_20_gram28_left := by decide +kernel

private def box23860_20_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram28_run0 0 0 1 11 (75121280451725) true).map Grid.toRows)
private def box23860_20_gram28_right : Option (Grid 12) := box23860_20_gram28_rightRows.map Grid.ofRows
private theorem box23860_20_gram28_right_eq : splitChild? row23860Orientation.signs box23860_20_gram28_run0 0 0 1 11 (75121280451725) true = box23860_20_gram28_right := by decide +kernel

private def box23860_20_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram28_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a8b485b4a5438432ba90ba4082a7a895a395a5439543a243a07298b194b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a3954253a54395439043a372604270324351405194b064b0b9603240b310738598b3425354b1b351b051))).map Grid.toRows)
private def box23860_20_gram29_run0 : Option (Grid 12) := box23860_20_gram29_run0Rows.map Grid.ofRows
private theorem box23860_20_gram29_run0_eq : (box23860_20_gram28_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a8b485b4a5438432ba90ba4082a7a895a395a5439543a243a07298b194b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a3954253a54395439043a372604270324351405194b064b0b9603240b310738598b3425354b1b351b051)) = box23860_20_gram29_run0 := by decide +kernel

private def box23860_20_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram29_run0.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a8b485b4a5438432ba90ba4082a7a895a395a5439543a243a07298b194b0b960a395a543))).map Grid.toRows)
private def box23860_20_gram29_run32 : Option (Grid 12) := box23860_20_gram29_run32Rows.map Grid.ofRows
private theorem box23860_20_gram29_run32_eq : (box23860_20_gram29_run0.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a8b485b4a5438432ba90ba4082a7a895a395a5439543a243a07298b194b0b960a395a543)) = box23860_20_gram29_run32 := by decide +kernel

private theorem box23860_20_gram29_run : box23860_20_gram28_left.bind (run row23860Orientation.signs 53 0x43a9a3b8a875a8b485b4a5438432ba90ba4082a7a895a395a5439543a243a07298b194b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a3954253a54395439043a372604270324351405194b064b0b9603240b310738598b3425354b1b351b051) = box23860_20_gram29_run32 :=
  run_from_eq row23860Orientation.signs 32 21 0x43a9a3b8a875a8b485b4a5438432ba90ba4082a7a895a395a5439543a243a07298b194b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a3954253a54395439043a372604270324351405194b064b0b9603240b310738598b3425354b1b351b051 box23860_20_gram29_run0_eq (box23860_20_gram29_run32_eq)

def box23860_20_gram29 : Tree 12 := .close 53 0x43a9a3b8a875a8b485b4a5438432ba90ba4082a7a895a395a5439543a243a07298b194b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a3954253a54395439043a372604270324351405194b064b0b9603240b310738598b3425354b1b351b051
private theorem box23860_20_gram29_checked : box23860_20_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram28_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram29_run (by decide +kernel)

private def box23860_20_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram28_right.bind (run row23860Orientation.signs 32 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40a395a543a243a0439043a0726042a395a5439543a24394b064b0b960a395a54395439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a3954253a54395439043a3726042703294b064b0b960324073854253a2439043a372604275324351405194b064b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_20_gram30_run0 : Option (Grid 12) := box23860_20_gram30_run0Rows.map Grid.ofRows
private theorem box23860_20_gram30_run0_eq : (box23860_20_gram28_right.bind (run row23860Orientation.signs 32 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40a395a543a243a0439043a0726042a395a5439543a24394b064b0b960a395a54395439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a3954253a54395439043a3726042703294b064b0b960324073854253a2439043a372604275324351405194b064b0b9603240b3107385425385b154b1b051)) = box23860_20_gram30_run0 := by decide +kernel

private def box23860_20_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram30_run0.bind (run row23860Orientation.signs 32 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40a395a543a243a0439043a0726042a395a5439543a24394b064b0b960a395a54395439043604294b064b0b9603240a3954253a54395439043604294b064b0b960))).map Grid.toRows)
private def box23860_20_gram30_run32 : Option (Grid 12) := box23860_20_gram30_run32Rows.map Grid.ofRows
private theorem box23860_20_gram30_run32_eq : (box23860_20_gram30_run0.bind (run row23860Orientation.signs 32 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40a395a543a243a0439043a0726042a395a5439543a24394b064b0b960a395a54395439043604294b064b0b9603240a3954253a54395439043604294b064b0b960)) = box23860_20_gram30_run32 := by decide +kernel

private def box23860_20_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram30_run32.bind (run row23860Orientation.signs 32 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40))).map Grid.toRows)
private def box23860_20_gram30_run64 : Option (Grid 12) := box23860_20_gram30_run64Rows.map Grid.ofRows
private theorem box23860_20_gram30_run64_eq : (box23860_20_gram30_run32.bind (run row23860Orientation.signs 32 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40)) = box23860_20_gram30_run64 := by decide +kernel

private def box23860_20_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram30_run64.bind (run row23860Orientation.signs 23 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a0726042))).map Grid.toRows)
private def box23860_20_gram30_run96 : Option (Grid 12) := box23860_20_gram30_run96Rows.map Grid.ofRows
private theorem box23860_20_gram30_run96_eq : (box23860_20_gram30_run64.bind (run row23860Orientation.signs 23 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a0726042)) = box23860_20_gram30_run96 := by decide +kernel

private theorem box23860_20_gram30_run : box23860_20_gram28_right.bind (run row23860Orientation.signs 119 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40a395a543a243a0439043a0726042a395a5439543a24394b064b0b960a395a54395439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a3954253a54395439043a3726042703294b064b0b960324073854253a2439043a372604275324351405194b064b0b9603240b3107385425385b154b1b051) = box23860_20_gram30_run96 :=
  run_from_eq row23860Orientation.signs 32 87 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40a395a543a243a0439043a0726042a395a5439543a24394b064b0b960a395a54395439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a3954253a54395439043a3726042703294b064b0b960324073854253a2439043a372604275324351405194b064b0b9603240b3107385425385b154b1b051 box23860_20_gram30_run0_eq (run_from_eq row23860Orientation.signs 32 55 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40a395a543a243a0439043a0726042a395a5439543a24394b064b0b960a395a54395439043604294b064b0b9603240a3954253a54395439043604294b064b0b960 box23860_20_gram30_run32_eq (run_from_eq row23860Orientation.signs 32 23 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40 box23860_20_gram30_run64_eq (box23860_20_gram30_run96_eq)))

private def box23860_20_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram30_run96 0 0 0 5 (192297565565474) false).map Grid.toRows)
private def box23860_20_gram30_left : Option (Grid 12) := box23860_20_gram30_leftRows.map Grid.ofRows
private theorem box23860_20_gram30_left_eq : splitChild? row23860Orientation.signs box23860_20_gram30_run96 0 0 0 5 (192297565565474) false = box23860_20_gram30_left := by decide +kernel

private def box23860_20_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram30_run96 0 0 0 5 (192297565565474) true).map Grid.toRows)
private def box23860_20_gram30_right : Option (Grid 12) := box23860_20_gram30_rightRows.map Grid.ofRows
private theorem box23860_20_gram30_right_eq : splitChild? row23860Orientation.signs box23860_20_gram30_run96 0 0 0 5 (192297565565474) true = box23860_20_gram30_right := by decide +kernel

private def box23860_20_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram30_left.bind (run row23860Orientation.signs 11 0x304143a9a3b8a895a87598b3a543b3514351ba905310))).map Grid.toRows)
private def box23860_20_gram31_run0 : Option (Grid 12) := box23860_20_gram31_run0Rows.map Grid.ofRows
private theorem box23860_20_gram31_run0_eq : (box23860_20_gram30_left.bind (run row23860Orientation.signs 11 0x304143a9a3b8a895a87598b3a543b3514351ba905310)) = box23860_20_gram31_run0 := by decide +kernel

private theorem box23860_20_gram31_run : box23860_20_gram30_left.bind (run row23860Orientation.signs 11 0x304143a9a3b8a895a87598b3a543b3514351ba905310) = box23860_20_gram31_run0 :=
  box23860_20_gram31_run0_eq

def box23860_20_gram31 : Tree 12 := .close 11 0x304143a9a3b8a895a87598b3a543b3514351ba905310
private theorem box23860_20_gram31_checked : box23860_20_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram30_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram31_run (by decide +kernel)

private def box23860_20_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram30_right.bind (run row23860Orientation.signs 32 0xa06464a3a693a643604363424231403164b0324063a943a9a3b8a087a895a395a87580b498b342538053a54395438432b3514351b05140519531a6b0ba9021505310))).map Grid.toRows)
private def box23860_20_gram32_run0 : Option (Grid 12) := box23860_20_gram32_run0Rows.map Grid.ofRows
private theorem box23860_20_gram32_run0_eq : (box23860_20_gram30_right.bind (run row23860Orientation.signs 32 0xa06464a3a693a643604363424231403164b0324063a943a9a3b8a087a895a395a87580b498b342538053a54395438432b3514351b05140519531a6b0ba9021505310)) = box23860_20_gram32_run0 := by decide +kernel

private def box23860_20_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram32_run0.bind (run row23860Orientation.signs 1 0xa064))).map Grid.toRows)
private def box23860_20_gram32_run32 : Option (Grid 12) := box23860_20_gram32_run32Rows.map Grid.ofRows
private theorem box23860_20_gram32_run32_eq : (box23860_20_gram32_run0.bind (run row23860Orientation.signs 1 0xa064)) = box23860_20_gram32_run32 := by decide +kernel

private theorem box23860_20_gram32_run : box23860_20_gram30_right.bind (run row23860Orientation.signs 33 0xa06464a3a693a643604363424231403164b0324063a943a9a3b8a087a895a395a87580b498b342538053a54395438432b3514351b05140519531a6b0ba9021505310) = box23860_20_gram32_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0xa06464a3a693a643604363424231403164b0324063a943a9a3b8a087a895a395a87580b498b342538053a54395438432b3514351b05140519531a6b0ba9021505310 box23860_20_gram32_run0_eq (box23860_20_gram32_run32_eq)

def box23860_20_gram32 : Tree 12 := .close 33 0xa06464a3a693a643604363424231403164b0324063a943a9a3b8a087a895a395a87580b498b342538053a54395438432b3514351b05140519531a6b0ba9021505310
private theorem box23860_20_gram32_checked : box23860_20_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram30_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram32_run (by decide +kernel)

def box23860_20_gram30 : Tree 12 := .split 119 0xa3b9a0b9a3b882a7a895a87598b3a5439543a07294b0ba90b960ba40a3b9a3b8a895a875a543a2439043a072604294b064b0ba90ba40a3b9a3b8a895a875a543a243a072ba90b960ba40a3b9a3b8a895a87598b3a543a243a072604264b0ba90ba40a3b9a243a072ba90b960ba40a395a543a243a0439043a0726042a395a5439543a24394b064b0b960a395a54395439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a3954253a54395439043a3726042703294b064b0b960324073854253a2439043a372604275324351405194b064b0b9603240b3107385425385b154b1b051 0 5 (192297565565474) box23860_20_gram31 box23860_20_gram32
private theorem box23860_20_gram30_checked : box23860_20_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram28_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram30_run box23860_20_gram30_left_eq box23860_20_gram30_right_eq box23860_20_gram31_checked box23860_20_gram32_checked

def box23860_20_gram28 : Tree 12 := .split 9 0x324042536052654363424351405195315310 1 11 (75121280451725) box23860_20_gram29 box23860_20_gram30
private theorem box23860_20_gram28_checked : box23860_20_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram27_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram28_run box23860_20_gram28_left_eq box23860_20_gram28_right_eq box23860_20_gram29_checked box23860_20_gram30_checked

private def box23860_20_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram27_right.bind (run row23860Orientation.signs 32 0xa395a54395439043604294b064b0b960a395a54390436042a395a543954394b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54390436042a395a543a395a543954394b064b0b960a3954253a54395439043604294b064b0b9603240a39442539043604294b064b0b960324042539043604294b064b0b9603240945342534351b0514051953121505310))).map Grid.toRows)
private def box23860_20_gram33_run0 : Option (Grid 12) := box23860_20_gram33_run0Rows.map Grid.ofRows
private theorem box23860_20_gram33_run0_eq : (box23860_20_gram27_right.bind (run row23860Orientation.signs 32 0xa395a54395439043604294b064b0b960a395a54390436042a395a543954394b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54390436042a395a543a395a543954394b064b0b960a3954253a54395439043604294b064b0b9603240a39442539043604294b064b0b960324042539043604294b064b0b9603240945342534351b0514051953121505310)) = box23860_20_gram33_run0 := by decide +kernel

private def box23860_20_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram33_run0.bind (run row23860Orientation.signs 32 0xa395a54395439043604294b064b0b960a395a54390436042a395a543954394b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54390436042a395a543a395a543954394b064b0b960a395))).map Grid.toRows)
private def box23860_20_gram33_run32 : Option (Grid 12) := box23860_20_gram33_run32Rows.map Grid.ofRows
private theorem box23860_20_gram33_run32_eq : (box23860_20_gram33_run0.bind (run row23860Orientation.signs 32 0xa395a54395439043604294b064b0b960a395a54390436042a395a543954394b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54390436042a395a543a395a543954394b064b0b960a395)) = box23860_20_gram33_run32 := by decide +kernel

private def box23860_20_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram33_run32.bind (run row23860Orientation.signs 15 0xa395a54395439043604294b064b0b960a395a54390436042a395a5439543))).map Grid.toRows)
private def box23860_20_gram33_run64 : Option (Grid 12) := box23860_20_gram33_run64Rows.map Grid.ofRows
private theorem box23860_20_gram33_run64_eq : (box23860_20_gram33_run32.bind (run row23860Orientation.signs 15 0xa395a54395439043604294b064b0b960a395a54390436042a395a5439543)) = box23860_20_gram33_run64 := by decide +kernel

private theorem box23860_20_gram33_run : box23860_20_gram27_right.bind (run row23860Orientation.signs 79 0xa395a54395439043604294b064b0b960a395a54390436042a395a543954394b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54390436042a395a543a395a543954394b064b0b960a3954253a54395439043604294b064b0b9603240a39442539043604294b064b0b960324042539043604294b064b0b9603240945342534351b0514051953121505310) = box23860_20_gram33_run64 :=
  run_from_eq row23860Orientation.signs 32 47 0xa395a54395439043604294b064b0b960a395a54390436042a395a543954394b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54390436042a395a543a395a543954394b064b0b960a3954253a54395439043604294b064b0b9603240a39442539043604294b064b0b960324042539043604294b064b0b9603240945342534351b0514051953121505310 box23860_20_gram33_run0_eq (run_from_eq row23860Orientation.signs 32 15 0xa395a54395439043604294b064b0b960a395a54390436042a395a543954394b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54390436042a395a543a395a543954394b064b0b960a395 box23860_20_gram33_run32_eq (box23860_20_gram33_run64_eq))

private def box23860_20_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram33_run64 0 0 1 11 (75121280451725) false).map Grid.toRows)
private def box23860_20_gram33_left : Option (Grid 12) := box23860_20_gram33_leftRows.map Grid.ofRows
private theorem box23860_20_gram33_left_eq : splitChild? row23860Orientation.signs box23860_20_gram33_run64 0 0 1 11 (75121280451725) false = box23860_20_gram33_left := by decide +kernel

private def box23860_20_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram33_run64 0 0 1 11 (75121280451725) true).map Grid.toRows)
private def box23860_20_gram33_right : Option (Grid 12) := box23860_20_gram33_rightRows.map Grid.ofRows
private theorem box23860_20_gram33_right_eq : splitChild? row23860Orientation.signs box23860_20_gram33_run64 0 0 1 11 (75121280451725) true = box23860_20_gram33_right := by decide +kernel

private def box23860_20_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram33_left.bind (run row23860Orientation.signs 32 0x94a774a697a576a49753a643a5439543a3727532762194b064b0a690b960742071b974a973b8b79897a573a5b795a39598b361939753a5439543a243a0439043a07263426042753294b064b0b960712097a5a3957385945342532153a5439543a243604270324351405194b064b091b0b9603240a3954253a543954385b154b1b351b051))).map Grid.toRows)
private def box23860_20_gram34_run0 : Option (Grid 12) := box23860_20_gram34_run0Rows.map Grid.ofRows
private theorem box23860_20_gram34_run0_eq : (box23860_20_gram33_left.bind (run row23860Orientation.signs 32 0x94a774a697a576a49753a643a5439543a3727532762194b064b0a690b960742071b974a973b8b79897a573a5b795a39598b361939753a5439543a243a0439043a07263426042753294b064b0b960712097a5a3957385945342532153a5439543a243604270324351405194b064b091b0b9603240a3954253a543954385b154b1b351b051)) = box23860_20_gram34_run0 := by decide +kernel

private def box23860_20_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram34_run0.bind (run row23860Orientation.signs 32 0x94a774a697a576a49753a643a5439543a3727532762194b064b0a690b960742071b974a973b8b79897a573a5b795a39598b361939753a5439543a243a0439043a0726342))).map Grid.toRows)
private def box23860_20_gram34_run32 : Option (Grid 12) := box23860_20_gram34_run32Rows.map Grid.ofRows
private theorem box23860_20_gram34_run32_eq : (box23860_20_gram34_run0.bind (run row23860Orientation.signs 32 0x94a774a697a576a49753a643a5439543a3727532762194b064b0a690b960742071b974a973b8b79897a573a5b795a39598b361939753a5439543a243a0439043a0726342)) = box23860_20_gram34_run32 := by decide +kernel

private def box23860_20_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram34_run32.bind (run row23860Orientation.signs 2 0x94a774a6))).map Grid.toRows)
private def box23860_20_gram34_run64 : Option (Grid 12) := box23860_20_gram34_run64Rows.map Grid.ofRows
private theorem box23860_20_gram34_run64_eq : (box23860_20_gram34_run32.bind (run row23860Orientation.signs 2 0x94a774a6)) = box23860_20_gram34_run64 := by decide +kernel

private theorem box23860_20_gram34_run : box23860_20_gram33_left.bind (run row23860Orientation.signs 66 0x94a774a697a576a49753a643a5439543a3727532762194b064b0a690b960742071b974a973b8b79897a573a5b795a39598b361939753a5439543a243a0439043a07263426042753294b064b0b960712097a5a3957385945342532153a5439543a243604270324351405194b064b091b0b9603240a3954253a543954385b154b1b351b051) = box23860_20_gram34_run64 :=
  run_from_eq row23860Orientation.signs 32 34 0x94a774a697a576a49753a643a5439543a3727532762194b064b0a690b960742071b974a973b8b79897a573a5b795a39598b361939753a5439543a243a0439043a07263426042753294b064b0b960712097a5a3957385945342532153a5439543a243604270324351405194b064b091b0b9603240a3954253a543954385b154b1b351b051 box23860_20_gram34_run0_eq (run_from_eq row23860Orientation.signs 32 2 0x94a774a697a576a49753a643a5439543a3727532762194b064b0a690b960742071b974a973b8b79897a573a5b795a39598b361939753a5439543a243a0439043a0726342 box23860_20_gram34_run32_eq (box23860_20_gram34_run64_eq))

def box23860_20_gram34 : Tree 12 := .close 66 0x94a774a697a576a49753a643a5439543a3727532762194b064b0a690b960742071b974a973b8b79897a573a5b795a39598b361939753a5439543a243a0439043a07263426042753294b064b0b960712097a5a3957385945342532153a5439543a243604270324351405194b064b091b0b9603240a3954253a543954385b154b1b351b051
private theorem box23860_20_gram34_checked : box23860_20_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram33_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram34_run (by decide +kernel)

private def box23860_20_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram33_right.bind (run row23860Orientation.signs 32 0x304143a9a3b8a875a54385b194b0ba90b960ba40a3b8a395a875a54395439043a0726042813294b064b0ba90b960ba40324082a7a895a39598b342532153a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a2439043604270324351405194b064b0b9603240a3954253a543954385b154b1b351b05194b0b960))).map Grid.toRows)
private def box23860_20_gram35_run0 : Option (Grid 12) := box23860_20_gram35_run0Rows.map Grid.ofRows
private theorem box23860_20_gram35_run0_eq : (box23860_20_gram33_right.bind (run row23860Orientation.signs 32 0x304143a9a3b8a875a54385b194b0ba90b960ba40a3b8a395a875a54395439043a0726042813294b064b0ba90b960ba40324082a7a895a39598b342532153a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a2439043604270324351405194b064b0b9603240a3954253a543954385b154b1b351b05194b0b960)) = box23860_20_gram35_run0 := by decide +kernel

private def box23860_20_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram35_run0.bind (run row23860Orientation.signs 32 0x304143a9a3b8a875a54385b194b0ba90b960ba40a3b8a395a875a54395439043a0726042813294b064b0ba90b960ba40324082a7a895a39598b342532153a5439543a243))).map Grid.toRows)
private def box23860_20_gram35_run32 : Option (Grid 12) := box23860_20_gram35_run32Rows.map Grid.ofRows
private theorem box23860_20_gram35_run32_eq : (box23860_20_gram35_run0.bind (run row23860Orientation.signs 32 0x304143a9a3b8a875a54385b194b0ba90b960ba40a3b8a395a875a54395439043a0726042813294b064b0ba90b960ba40324082a7a895a39598b342532153a5439543a243)) = box23860_20_gram35_run32 := by decide +kernel

private def box23860_20_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram35_run32.bind (run row23860Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box23860_20_gram35_run64 : Option (Grid 12) := box23860_20_gram35_run64Rows.map Grid.ofRows
private theorem box23860_20_gram35_run64_eq : (box23860_20_gram35_run32.bind (run row23860Orientation.signs 2 0x304143a9)) = box23860_20_gram35_run64 := by decide +kernel

private theorem box23860_20_gram35_run : box23860_20_gram33_right.bind (run row23860Orientation.signs 66 0x304143a9a3b8a875a54385b194b0ba90b960ba40a3b8a395a875a54395439043a0726042813294b064b0ba90b960ba40324082a7a895a39598b342532153a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a2439043604270324351405194b064b0b9603240a3954253a543954385b154b1b351b05194b0b960) = box23860_20_gram35_run64 :=
  run_from_eq row23860Orientation.signs 32 34 0x304143a9a3b8a875a54385b194b0ba90b960ba40a3b8a395a875a54395439043a0726042813294b064b0ba90b960ba40324082a7a895a39598b342532153a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a2439043604270324351405194b064b0b9603240a3954253a543954385b154b1b351b05194b0b960 box23860_20_gram35_run0_eq (run_from_eq row23860Orientation.signs 32 2 0x304143a9a3b8a875a54385b194b0ba90b960ba40a3b8a395a875a54395439043a0726042813294b064b0ba90b960ba40324082a7a895a39598b342532153a5439543a243 box23860_20_gram35_run32_eq (box23860_20_gram35_run64_eq))

def box23860_20_gram35 : Tree 12 := .close 66 0x304143a9a3b8a875a54385b194b0ba90b960ba40a3b8a395a875a54395439043a0726042813294b064b0ba90b960ba40324082a7a895a39598b342532153a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a2439043604270324351405194b064b0b9603240a3954253a543954385b154b1b351b05194b0b960
private theorem box23860_20_gram35_checked : box23860_20_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram33_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram35_run (by decide +kernel)

def box23860_20_gram33 : Tree 12 := .split 79 0xa395a54395439043604294b064b0b960a395a54390436042a395a543954394b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54390436042a395a543a395a543954394b064b0b960a3954253a54395439043604294b064b0b9603240a39442539043604294b064b0b960324042539043604294b064b0b9603240945342534351b0514051953121505310 1 11 (75121280451725) box23860_20_gram34 box23860_20_gram35
private theorem box23860_20_gram33_checked : box23860_20_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram27_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram33_run box23860_20_gram33_left_eq box23860_20_gram33_right_eq box23860_20_gram34_checked box23860_20_gram35_checked

def box23860_20_gram27 : Tree 12 := .split 11 0x32404253324042534351405191b0b960a5b454b1b051 0 5 (197420697097418) box23860_20_gram28 box23860_20_gram33
theorem box23860_20_gram27_checked : box23860_20_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram26_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram27_run box23860_20_gram27_left_eq box23860_20_gram27_right_eq box23860_20_gram28_checked box23860_20_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
