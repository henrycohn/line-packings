module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds

/-! # Gram checks for row 23860 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_22_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram30_left.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
private def box23860_22_gram31_run0 : Option (Grid 12) := box23860_22_gram31_run0Rows.map Grid.ofRows
private theorem box23860_22_gram31_run0_eq : (box23860_22_gram30_left.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_22_gram31_run0 := by decide +kernel

private theorem box23860_22_gram31_run : box23860_22_gram30_left.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_22_gram31_run0 :=
  box23860_22_gram31_run0_eq

private def box23860_22_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram31_run0 0 0 0 5 (197798472811222) false).map Grid.toRows)
private def box23860_22_gram31_left : Option (Grid 12) := box23860_22_gram31_leftRows.map Grid.ofRows
private theorem box23860_22_gram31_left_eq : splitChild? row23860Orientation.signs box23860_22_gram31_run0 0 0 0 5 (197798472811222) false = box23860_22_gram31_left := by decide +kernel

private def box23860_22_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram31_run0 0 0 0 5 (197798472811222) true).map Grid.toRows)
private def box23860_22_gram31_right : Option (Grid 12) := box23860_22_gram31_rightRows.map Grid.ofRows
private theorem box23860_22_gram31_right_eq : splitChild? row23860Orientation.signs box23860_22_gram31_run0 0 0 0 5 (197798472811222) true = box23860_22_gram31_right := by decide +kernel

private def box23860_22_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram31_left.bind (run row23860Orientation.signs 19 0x6042753264b0a243a372604232404253953164b091b0b9603240738542534351b05140515310))).map Grid.toRows)
private def box23860_22_gram32_run0 : Option (Grid 12) := box23860_22_gram32_run0Rows.map Grid.ofRows
private theorem box23860_22_gram32_run0_eq : (box23860_22_gram31_left.bind (run row23860Orientation.signs 19 0x6042753264b0a243a372604232404253953164b091b0b9603240738542534351b05140515310)) = box23860_22_gram32_run0 := by decide +kernel

private theorem box23860_22_gram32_run : box23860_22_gram31_left.bind (run row23860Orientation.signs 19 0x6042753264b0a243a372604232404253953164b091b0b9603240738542534351b05140515310) = box23860_22_gram32_run0 :=
  box23860_22_gram32_run0_eq

private def box23860_22_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram32_run0 0 0 1 11 (75646556414806) false).map Grid.toRows)
private def box23860_22_gram32_left : Option (Grid 12) := box23860_22_gram32_leftRows.map Grid.ofRows
private theorem box23860_22_gram32_left_eq : splitChild? row23860Orientation.signs box23860_22_gram32_run0 0 0 1 11 (75646556414806) false = box23860_22_gram32_left := by decide +kernel

private def box23860_22_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram32_run0 0 0 1 11 (75646556414806) true).map Grid.toRows)
private def box23860_22_gram32_right : Option (Grid 12) := box23860_22_gram32_rightRows.map Grid.ofRows
private theorem box23860_22_gram32_right_eq : splitChild? row23860Orientation.signs box23860_22_gram32_run0 0 0 1 11 (75646556414806) true = box23860_22_gram32_right := by decide +kernel

private def box23860_22_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram32_left.bind (run row23860Orientation.signs 32 0xa273a243a3723240a3b943a9a3b873b8a87585b4b7a473a4a543a2438432743294b0b9a0ba90b960ba40a0b9a3b882a7a895a395a87573a498b3a5439543a2439043a0726042743294b064b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b96032407420a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a3954253a54395439043a372604270324351405194b064b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_22_gram33_run0 : Option (Grid 12) := box23860_22_gram33_run0Rows.map Grid.ofRows
private theorem box23860_22_gram33_run0_eq : (box23860_22_gram32_left.bind (run row23860Orientation.signs 32 0xa273a243a3723240a3b943a9a3b873b8a87585b4b7a473a4a543a2438432743294b0b9a0ba90b960ba40a0b9a3b882a7a895a395a87573a498b3a5439543a2439043a0726042743294b064b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b96032407420a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a3954253a54395439043a372604270324351405194b064b0b9603240b3107385425385b154b1b051)) = box23860_22_gram33_run0 := by decide +kernel

private def box23860_22_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram33_run0.bind (run row23860Orientation.signs 32 0xa273a243a3723240a3b943a9a3b873b8a87585b4b7a473a4a543a2438432743294b0b9a0ba90b960ba40a0b9a3b882a7a895a395a87573a498b3a5439543a2439043a0726042743294b064b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b96032407420a3954253a5439543a2439043604294b064b0))).map Grid.toRows)
private def box23860_22_gram33_run32 : Option (Grid 12) := box23860_22_gram33_run32Rows.map Grid.ofRows
private theorem box23860_22_gram33_run32_eq : (box23860_22_gram33_run0.bind (run row23860Orientation.signs 32 0xa273a243a3723240a3b943a9a3b873b8a87585b4b7a473a4a543a2438432743294b0b9a0ba90b960ba40a0b9a3b882a7a895a395a87573a498b3a5439543a2439043a0726042743294b064b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b96032407420a3954253a5439543a2439043604294b064b0)) = box23860_22_gram33_run32 := by decide +kernel

private def box23860_22_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram33_run32.bind (run row23860Orientation.signs 31 0xa273a243a3723240a3b943a9a3b873b8a87585b4b7a473a4a543a2438432743294b0b9a0ba90b960ba40a0b9a3b882a7a895a395a87573a498b3a5439543))).map Grid.toRows)
private def box23860_22_gram33_run64 : Option (Grid 12) := box23860_22_gram33_run64Rows.map Grid.ofRows
private theorem box23860_22_gram33_run64_eq : (box23860_22_gram33_run32.bind (run row23860Orientation.signs 31 0xa273a243a3723240a3b943a9a3b873b8a87585b4b7a473a4a543a2438432743294b0b9a0ba90b960ba40a0b9a3b882a7a895a395a87573a498b3a5439543)) = box23860_22_gram33_run64 := by decide +kernel

private theorem box23860_22_gram33_run : box23860_22_gram32_left.bind (run row23860Orientation.signs 95 0xa273a243a3723240a3b943a9a3b873b8a87585b4b7a473a4a543a2438432743294b0b9a0ba90b960ba40a0b9a3b882a7a895a395a87573a498b3a5439543a2439043a0726042743294b064b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b96032407420a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a3954253a54395439043a372604270324351405194b064b0b9603240b3107385425385b154b1b051) = box23860_22_gram33_run64 :=
  run_from_eq row23860Orientation.signs 32 63 0xa273a243a3723240a3b943a9a3b873b8a87585b4b7a473a4a543a2438432743294b0b9a0ba90b960ba40a0b9a3b882a7a895a395a87573a498b3a5439543a2439043a0726042743294b064b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b96032407420a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a3954253a54395439043a372604270324351405194b064b0b9603240b3107385425385b154b1b051 box23860_22_gram33_run0_eq (run_from_eq row23860Orientation.signs 32 31 0xa273a243a3723240a3b943a9a3b873b8a87585b4b7a473a4a543a2438432743294b0b9a0ba90b960ba40a0b9a3b882a7a895a395a87573a498b3a5439543a2439043a0726042743294b064b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b96032407420a3954253a5439543a2439043604294b064b0 box23860_22_gram33_run32_eq (box23860_22_gram33_run64_eq))

def box23860_22_gram33 : Tree 12 := .close 95 0xa273a243a3723240a3b943a9a3b873b8a87585b4b7a473a4a543a2438432743294b0b9a0ba90b960ba40a0b9a3b882a7a895a395a87573a498b3a5439543a2439043a0726042743294b064b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b96032407420a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a3954253a54395439043a372604270324351405194b064b0b9603240b3107385425385b154b1b051
private theorem box23860_22_gram33_checked : box23860_22_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram32_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram33_run (by decide +kernel)

private def box23860_22_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram32_right.bind (run row23860Orientation.signs 32 0xa3b9a24364b0b960ba40a395a5439543a0439043a072604294b064b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a395a54395439043604294b064b0b960a3954253a54395439043a3726042703294b064b0b960324073854253a2439043a372604275324351405194b064b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_22_gram34_run0 : Option (Grid 12) := box23860_22_gram34_run0Rows.map Grid.ofRows
private theorem box23860_22_gram34_run0_eq : (box23860_22_gram32_right.bind (run row23860Orientation.signs 32 0xa3b9a24364b0b960ba40a395a5439543a0439043a072604294b064b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a395a54395439043604294b064b0b960a3954253a54395439043a3726042703294b064b0b960324073854253a2439043a372604275324351405194b064b0b9603240b3107385425385b154b1b051)) = box23860_22_gram34_run0 := by decide +kernel

private def box23860_22_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram34_run0.bind (run row23860Orientation.signs 32 0xa3b9a24364b0b960ba40a395a5439543a0439043a072604294b064b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a395a54395439043604294b064b0))).map Grid.toRows)
private def box23860_22_gram34_run32 : Option (Grid 12) := box23860_22_gram34_run32Rows.map Grid.ofRows
private theorem box23860_22_gram34_run32_eq : (box23860_22_gram34_run0.bind (run row23860Orientation.signs 32 0xa3b9a24364b0b960ba40a395a5439543a0439043a072604294b064b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a395a54395439043604294b064b0)) = box23860_22_gram34_run32 := by decide +kernel

private def box23860_22_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram34_run32.bind (run row23860Orientation.signs 3 0xa3b9a24364b0))).map Grid.toRows)
private def box23860_22_gram34_run64 : Option (Grid 12) := box23860_22_gram34_run64Rows.map Grid.ofRows
private theorem box23860_22_gram34_run64_eq : (box23860_22_gram34_run32.bind (run row23860Orientation.signs 3 0xa3b9a24364b0)) = box23860_22_gram34_run64 := by decide +kernel

private theorem box23860_22_gram34_run : box23860_22_gram32_right.bind (run row23860Orientation.signs 67 0xa3b9a24364b0b960ba40a395a5439543a0439043a072604294b064b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a395a54395439043604294b064b0b960a3954253a54395439043a3726042703294b064b0b960324073854253a2439043a372604275324351405194b064b0b9603240b3107385425385b154b1b051) = box23860_22_gram34_run64 :=
  run_from_eq row23860Orientation.signs 32 35 0xa3b9a24364b0b960ba40a395a5439543a0439043a072604294b064b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a395a54395439043604294b064b0b960a3954253a54395439043a3726042703294b064b0b960324073854253a2439043a372604275324351405194b064b0b9603240b3107385425385b154b1b051 box23860_22_gram34_run0_eq (run_from_eq row23860Orientation.signs 32 3 0xa3b9a24364b0b960ba40a395a5439543a0439043a072604294b064b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a395a54395439043604294b064b0 box23860_22_gram34_run32_eq (box23860_22_gram34_run64_eq))

private def box23860_22_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram34_run64 0 0 0 5 (192679511182713) false).map Grid.toRows)
private def box23860_22_gram34_left : Option (Grid 12) := box23860_22_gram34_leftRows.map Grid.ofRows
private theorem box23860_22_gram34_left_eq : splitChild? row23860Orientation.signs box23860_22_gram34_run64 0 0 0 5 (192679511182713) false = box23860_22_gram34_left := by decide +kernel

private def box23860_22_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram34_run64 0 0 0 5 (192679511182713) true).map Grid.toRows)
private def box23860_22_gram34_right : Option (Grid 12) := box23860_22_gram34_rightRows.map Grid.ofRows
private theorem box23860_22_gram34_right_eq : splitChild? row23860Orientation.signs box23860_22_gram34_run64 0 0 0 5 (192679511182713) true = box23860_22_gram34_right := by decide +kernel

private def box23860_22_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram34_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b3a5439543904360428432813294b064b0ba90b960ba40324082a7a895a39598b3825342538053a5439543a2439043a0726042b3514351b0514051953121505310))).map Grid.toRows)
private def box23860_22_gram35_run0 : Option (Grid 12) := box23860_22_gram35_run0Rows.map Grid.ofRows
private theorem box23860_22_gram35_run0_eq : (box23860_22_gram34_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b3a5439543904360428432813294b064b0ba90b960ba40324082a7a895a39598b3825342538053a5439543a2439043a0726042b3514351b0514051953121505310)) = box23860_22_gram35_run0 := by decide +kernel

private def box23860_22_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram35_run0.bind (run row23860Orientation.signs 16 0x43a9a3b8a895a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b3))).map Grid.toRows)
private def box23860_22_gram35_run32 : Option (Grid 12) := box23860_22_gram35_run32Rows.map Grid.ofRows
private theorem box23860_22_gram35_run32_eq : (box23860_22_gram35_run0.bind (run row23860Orientation.signs 16 0x43a9a3b8a895a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b3)) = box23860_22_gram35_run32 := by decide +kernel

private theorem box23860_22_gram35_run : box23860_22_gram34_left.bind (run row23860Orientation.signs 48 0x43a9a3b8a895a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b3a5439543904360428432813294b064b0ba90b960ba40324082a7a895a39598b3825342538053a5439543a2439043a0726042b3514351b0514051953121505310) = box23860_22_gram35_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0x43a9a3b8a895a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b3a5439543904360428432813294b064b0ba90b960ba40324082a7a895a39598b3825342538053a5439543a2439043a0726042b3514351b0514051953121505310 box23860_22_gram35_run0_eq (box23860_22_gram35_run32_eq)

def box23860_22_gram35 : Tree 12 := .close 48 0x43a9a3b8a895a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b3a5439543904360428432813294b064b0ba90b960ba40324082a7a895a39598b3825342538053a5439543a2439043a0726042b3514351b0514051953121505310
private theorem box23860_22_gram35_checked : box23860_22_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram34_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram35_run (by decide +kernel)

private def box23860_22_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram34_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a54385b194b0ba90b960ba40a087a895a395a87580b498b3a54395436042843294b064b0b960a3958253425381538053a54395439043b3514351b051405195315310))).map Grid.toRows)
private def box23860_22_gram36_run0 : Option (Grid 12) := box23860_22_gram36_run0Rows.map Grid.ofRows
private theorem box23860_22_gram36_run0_eq : (box23860_22_gram34_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a54385b194b0ba90b960ba40a087a895a395a87580b498b3a54395436042843294b064b0b960a3958253425381538053a54395439043b3514351b051405195315310)) = box23860_22_gram36_run0 := by decide +kernel

private def box23860_22_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram36_run0.bind (run row23860Orientation.signs 4 0x43a9a3b8a875a543))).map Grid.toRows)
private def box23860_22_gram36_run32 : Option (Grid 12) := box23860_22_gram36_run32Rows.map Grid.ofRows
private theorem box23860_22_gram36_run32_eq : (box23860_22_gram36_run0.bind (run row23860Orientation.signs 4 0x43a9a3b8a875a543)) = box23860_22_gram36_run32 := by decide +kernel

private theorem box23860_22_gram36_run : box23860_22_gram34_right.bind (run row23860Orientation.signs 36 0x43a9a3b8a875a54385b194b0ba90b960ba40a087a895a395a87580b498b3a54395436042843294b064b0b960a3958253425381538053a54395439043b3514351b051405195315310) = box23860_22_gram36_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x43a9a3b8a875a54385b194b0ba90b960ba40a087a895a395a87580b498b3a54395436042843294b064b0b960a3958253425381538053a54395439043b3514351b051405195315310 box23860_22_gram36_run0_eq (box23860_22_gram36_run32_eq)

def box23860_22_gram36 : Tree 12 := .close 36 0x43a9a3b8a875a54385b194b0ba90b960ba40a087a895a395a87580b498b3a54395436042843294b064b0b960a3958253425381538053a54395439043b3514351b051405195315310
private theorem box23860_22_gram36_checked : box23860_22_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram34_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram36_run (by decide +kernel)

def box23860_22_gram34 : Tree 12 := .split 67 0xa3b9a24364b0b960ba40a395a5439543a0439043a072604294b064b0b960a395a543a24390436042a3954253a543954394b064b0b9603240a395a54395439043604294b064b0b960a3954253a54395439043a3726042703294b064b0b960324073854253a2439043a372604275324351405194b064b0b9603240b3107385425385b154b1b051 0 5 (192679511182713) box23860_22_gram35 box23860_22_gram36
private theorem box23860_22_gram34_checked : box23860_22_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram32_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram34_run box23860_22_gram34_left_eq box23860_22_gram34_right_eq box23860_22_gram35_checked box23860_22_gram36_checked

def box23860_22_gram32 : Tree 12 := .split 19 0x6042753264b0a243a372604232404253953164b091b0b9603240738542534351b05140515310 1 11 (75646556414806) box23860_22_gram33 box23860_22_gram34
private theorem box23860_22_gram32_checked : box23860_22_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram31_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram32_run box23860_22_gram32_left_eq box23860_22_gram32_right_eq box23860_22_gram33_checked box23860_22_gram34_checked

private def box23860_22_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram31_right.bind (run row23860Orientation.signs 32 0x9043604294b064b0b96042539043a3726042a24194b064b0b96032407385a243a143a3726042753273854253953164b091b0b960324042534351b051405121505310))).map Grid.toRows)
private def box23860_22_gram37_run0 : Option (Grid 12) := box23860_22_gram37_run0Rows.map Grid.ofRows
private theorem box23860_22_gram37_run0_eq : (box23860_22_gram31_right.bind (run row23860Orientation.signs 32 0x9043604294b064b0b96042539043a3726042a24194b064b0b96032407385a243a143a3726042753273854253953164b091b0b960324042534351b051405121505310)) = box23860_22_gram37_run0 := by decide +kernel

private def box23860_22_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram37_run0.bind (run row23860Orientation.signs 1 0x9043))).map Grid.toRows)
private def box23860_22_gram37_run32 : Option (Grid 12) := box23860_22_gram37_run32Rows.map Grid.ofRows
private theorem box23860_22_gram37_run32_eq : (box23860_22_gram37_run0.bind (run row23860Orientation.signs 1 0x9043)) = box23860_22_gram37_run32 := by decide +kernel

private theorem box23860_22_gram37_run : box23860_22_gram31_right.bind (run row23860Orientation.signs 33 0x9043604294b064b0b96042539043a3726042a24194b064b0b96032407385a243a143a3726042753273854253953164b091b0b960324042534351b051405121505310) = box23860_22_gram37_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x9043604294b064b0b96042539043a3726042a24194b064b0b96032407385a243a143a3726042753273854253953164b091b0b960324042534351b051405121505310 box23860_22_gram37_run0_eq (box23860_22_gram37_run32_eq)

private def box23860_22_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram37_run32 0 0 1 11 (75646556414806) false).map Grid.toRows)
private def box23860_22_gram37_left : Option (Grid 12) := box23860_22_gram37_leftRows.map Grid.ofRows
private theorem box23860_22_gram37_left_eq : splitChild? row23860Orientation.signs box23860_22_gram37_run32 0 0 1 11 (75646556414806) false = box23860_22_gram37_left := by decide +kernel

private def box23860_22_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram37_run32 0 0 1 11 (75646556414806) true).map Grid.toRows)
private def box23860_22_gram37_right : Option (Grid 12) := box23860_22_gram37_rightRows.map Grid.ofRows
private theorem box23860_22_gram37_right_eq : splitChild? row23860Orientation.signs box23860_22_gram37_run32 0 0 1 11 (75646556414806) true = box23860_22_gram37_right := by decide +kernel

private def box23860_22_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram37_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a87585b4a543843294b0ba90b960ba4082a7a895a39598b34253a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a24390436042703294b064b0b9603240a3954253a5439543904360424351405194b064b0b9603240b310a3954253a5439543904385b154b140b1b351b05194b0b960))).map Grid.toRows)
private def box23860_22_gram38_run0 : Option (Grid 12) := box23860_22_gram38_run0Rows.map Grid.ofRows
private theorem box23860_22_gram38_run0_eq : (box23860_22_gram37_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a87585b4a543843294b0ba90b960ba4082a7a895a39598b34253a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a24390436042703294b064b0b9603240a3954253a5439543904360424351405194b064b0b9603240b310a3954253a5439543904385b154b140b1b351b05194b0b960)) = box23860_22_gram38_run0 := by decide +kernel

private def box23860_22_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram38_run0.bind (run row23860Orientation.signs 31 0x43a9a3b8a87585b4a543843294b0ba90b960ba4082a7a895a39598b34253a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a243))).map Grid.toRows)
private def box23860_22_gram38_run32 : Option (Grid 12) := box23860_22_gram38_run32Rows.map Grid.ofRows
private theorem box23860_22_gram38_run32_eq : (box23860_22_gram38_run0.bind (run row23860Orientation.signs 31 0x43a9a3b8a87585b4a543843294b0ba90b960ba4082a7a895a39598b34253a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a243)) = box23860_22_gram38_run32 := by decide +kernel

private theorem box23860_22_gram38_run : box23860_22_gram37_left.bind (run row23860Orientation.signs 63 0x43a9a3b8a87585b4a543843294b0ba90b960ba4082a7a895a39598b34253a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a24390436042703294b064b0b9603240a3954253a5439543904360424351405194b064b0b9603240b310a3954253a5439543904385b154b140b1b351b05194b0b960) = box23860_22_gram38_run32 :=
  run_from_eq row23860Orientation.signs 32 31 0x43a9a3b8a87585b4a543843294b0ba90b960ba4082a7a895a39598b34253a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a24390436042703294b064b0b9603240a3954253a5439543904360424351405194b064b0b9603240b310a3954253a5439543904385b154b140b1b351b05194b0b960 box23860_22_gram38_run0_eq (box23860_22_gram38_run32_eq)

def box23860_22_gram38 : Tree 12 := .close 63 0x43a9a3b8a87585b4a543843294b0ba90b960ba4082a7a895a39598b34253a5439543a243a0439043a072604294b064b0b9603240a3954253a5439543a24390436042703294b064b0b9603240a3954253a5439543904360424351405194b064b0b9603240b310a3954253a5439543904385b154b140b1b351b05194b0b960
private theorem box23860_22_gram38_checked : box23860_22_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram37_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram38_run (by decide +kernel)

private def box23860_22_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram37_right.bind (run row23860Orientation.signs 32 0xa3b897a573a5a395a875a5439543a072813285b194b0ba90b96082a7a895a395a875a5439543a2439043a0726042813285b194b064b0b960ba4082a7a895a39598b3a5439543a2439043a0726042813294b064b0b96082a7a895a39598b3a5439543a2439043604294b064b0b960a395a543954390436042753294b064b0b960a3954253a543954390436042703285b194b064b0b9603240a395a54390436042a39542532153a54395434351405194b064b0b960324054b1b351b051))).map Grid.toRows)
private def box23860_22_gram39_run0 : Option (Grid 12) := box23860_22_gram39_run0Rows.map Grid.ofRows
private theorem box23860_22_gram39_run0_eq : (box23860_22_gram37_right.bind (run row23860Orientation.signs 32 0xa3b897a573a5a395a875a5439543a072813285b194b0ba90b96082a7a895a395a875a5439543a2439043a0726042813285b194b064b0b960ba4082a7a895a39598b3a5439543a2439043a0726042813294b064b0b96082a7a895a39598b3a5439543a2439043604294b064b0b960a395a543954390436042753294b064b0b960a3954253a543954390436042703285b194b064b0b9603240a395a54390436042a39542532153a54395434351405194b064b0b960324054b1b351b051)) = box23860_22_gram39_run0 := by decide +kernel

private def box23860_22_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram39_run0.bind (run row23860Orientation.signs 32 0xa3b897a573a5a395a875a5439543a072813285b194b0ba90b96082a7a895a395a875a5439543a2439043a0726042813285b194b064b0b960ba4082a7a895a39598b3a5439543a2439043a0726042813294b064b0b96082a7a895a39598b3a5439543a2439043604294b064b0b960a395a543954390436042753294b0))).map Grid.toRows)
private def box23860_22_gram39_run32 : Option (Grid 12) := box23860_22_gram39_run32Rows.map Grid.ofRows
private theorem box23860_22_gram39_run32_eq : (box23860_22_gram39_run0.bind (run row23860Orientation.signs 32 0xa3b897a573a5a395a875a5439543a072813285b194b0ba90b96082a7a895a395a875a5439543a2439043a0726042813285b194b064b0b960ba4082a7a895a39598b3a5439543a2439043a0726042813294b064b0b96082a7a895a39598b3a5439543a2439043604294b064b0b960a395a543954390436042753294b0)) = box23860_22_gram39_run32 := by decide +kernel

private def box23860_22_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram39_run32.bind (run row23860Orientation.signs 30 0xa3b897a573a5a395a875a5439543a072813285b194b0ba90b96082a7a895a395a875a5439543a2439043a0726042813285b194b064b0b960ba4082a7))).map Grid.toRows)
private def box23860_22_gram39_run64 : Option (Grid 12) := box23860_22_gram39_run64Rows.map Grid.ofRows
private theorem box23860_22_gram39_run64_eq : (box23860_22_gram39_run32.bind (run row23860Orientation.signs 30 0xa3b897a573a5a395a875a5439543a072813285b194b0ba90b96082a7a895a395a875a5439543a2439043a0726042813285b194b064b0b960ba4082a7)) = box23860_22_gram39_run64 := by decide +kernel

private theorem box23860_22_gram39_run : box23860_22_gram37_right.bind (run row23860Orientation.signs 94 0xa3b897a573a5a395a875a5439543a072813285b194b0ba90b96082a7a895a395a875a5439543a2439043a0726042813285b194b064b0b960ba4082a7a895a39598b3a5439543a2439043a0726042813294b064b0b96082a7a895a39598b3a5439543a2439043604294b064b0b960a395a543954390436042753294b064b0b960a3954253a543954390436042703285b194b064b0b9603240a395a54390436042a39542532153a54395434351405194b064b0b960324054b1b351b051) = box23860_22_gram39_run64 :=
  run_from_eq row23860Orientation.signs 32 62 0xa3b897a573a5a395a875a5439543a072813285b194b0ba90b96082a7a895a395a875a5439543a2439043a0726042813285b194b064b0b960ba4082a7a895a39598b3a5439543a2439043a0726042813294b064b0b96082a7a895a39598b3a5439543a2439043604294b064b0b960a395a543954390436042753294b064b0b960a3954253a543954390436042703285b194b064b0b9603240a395a54390436042a39542532153a54395434351405194b064b0b960324054b1b351b051 box23860_22_gram39_run0_eq (run_from_eq row23860Orientation.signs 32 30 0xa3b897a573a5a395a875a5439543a072813285b194b0ba90b96082a7a895a395a875a5439543a2439043a0726042813285b194b064b0b960ba4082a7a895a39598b3a5439543a2439043a0726042813294b064b0b96082a7a895a39598b3a5439543a2439043604294b064b0b960a395a543954390436042753294b0 box23860_22_gram39_run32_eq (box23860_22_gram39_run64_eq))

private def box23860_22_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram39_run64 0 0 0 5 (202917434439731) false).map Grid.toRows)
private def box23860_22_gram39_left : Option (Grid 12) := box23860_22_gram39_leftRows.map Grid.ofRows
private theorem box23860_22_gram39_left_eq : splitChild? row23860Orientation.signs box23860_22_gram39_run64 0 0 0 5 (202917434439731) false = box23860_22_gram39_left := by decide +kernel

private def box23860_22_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram39_run64 0 0 0 5 (202917434439731) true).map Grid.toRows)
private def box23860_22_gram39_right : Option (Grid 12) := box23860_22_gram39_rightRows.map Grid.ofRows
private theorem box23860_22_gram39_right_eq : splitChild? row23860Orientation.signs box23860_22_gram39_run64 0 0 0 5 (202917434439731) true = box23860_22_gram39_right := by decide +kernel

private def box23860_22_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram39_left.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a54385b194b0ba90b960ba40a395a543954360428132b3514351b0514051953121505310))).map Grid.toRows)
private def box23860_22_gram40_run0 : Option (Grid 12) := box23860_22_gram40_run0Rows.map Grid.ofRows
private theorem box23860_22_gram40_run0_eq : (box23860_22_gram39_left.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a54385b194b0ba90b960ba40a395a543954360428132b3514351b0514051953121505310)) = box23860_22_gram40_run0 := by decide +kernel

private theorem box23860_22_gram40_run : box23860_22_gram39_left.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a54385b194b0ba90b960ba40a395a543954360428132b3514351b0514051953121505310) = box23860_22_gram40_run0 :=
  box23860_22_gram40_run0_eq

def box23860_22_gram40 : Tree 12 := .close 21 0x43a9a3b8a875a54385b194b0ba90b960ba40a395a543954360428132b3514351b0514051953121505310
private theorem box23860_22_gram40_checked : box23860_22_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram39_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram40_run (by decide +kernel)

private def box23860_22_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram39_right.bind (run row23860Orientation.signs 32 0x94a797a595b374a39753a54395437532743294b0b960324074a9a3b873b897a573a5b795a3959785a87598b395b34253a5439043753285b1b3514351b0514051953194a0ba905310))).map Grid.toRows)
private def box23860_22_gram41_run0 : Option (Grid 12) := box23860_22_gram41_run0Rows.map Grid.ofRows
private theorem box23860_22_gram41_run0_eq : (box23860_22_gram39_right.bind (run row23860Orientation.signs 32 0x94a797a595b374a39753a54395437532743294b0b960324074a9a3b873b897a573a5b795a3959785a87598b395b34253a5439043753285b1b3514351b0514051953194a0ba905310)) = box23860_22_gram41_run0 := by decide +kernel

private def box23860_22_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram41_run0.bind (run row23860Orientation.signs 4 0x94a797a595b374a3))).map Grid.toRows)
private def box23860_22_gram41_run32 : Option (Grid 12) := box23860_22_gram41_run32Rows.map Grid.ofRows
private theorem box23860_22_gram41_run32_eq : (box23860_22_gram41_run0.bind (run row23860Orientation.signs 4 0x94a797a595b374a3)) = box23860_22_gram41_run32 := by decide +kernel

private theorem box23860_22_gram41_run : box23860_22_gram39_right.bind (run row23860Orientation.signs 36 0x94a797a595b374a39753a54395437532743294b0b960324074a9a3b873b897a573a5b795a3959785a87598b395b34253a5439043753285b1b3514351b0514051953194a0ba905310) = box23860_22_gram41_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x94a797a595b374a39753a54395437532743294b0b960324074a9a3b873b897a573a5b795a3959785a87598b395b34253a5439043753285b1b3514351b0514051953194a0ba905310 box23860_22_gram41_run0_eq (box23860_22_gram41_run32_eq)

def box23860_22_gram41 : Tree 12 := .close 36 0x94a797a595b374a39753a54395437532743294b0b960324074a9a3b873b897a573a5b795a3959785a87598b395b34253a5439043753285b1b3514351b0514051953194a0ba905310
private theorem box23860_22_gram41_checked : box23860_22_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram39_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram41_run (by decide +kernel)

def box23860_22_gram39 : Tree 12 := .split 94 0xa3b897a573a5a395a875a5439543a072813285b194b0ba90b96082a7a895a395a875a5439543a2439043a0726042813285b194b064b0b960ba4082a7a895a39598b3a5439543a2439043a0726042813294b064b0b96082a7a895a39598b3a5439543a2439043604294b064b0b960a395a543954390436042753294b064b0b960a3954253a543954390436042703285b194b064b0b9603240a395a54390436042a39542532153a54395434351405194b064b0b960324054b1b351b051 0 5 (202917434439731) box23860_22_gram40 box23860_22_gram41
private theorem box23860_22_gram39_checked : box23860_22_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram37_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram39_run box23860_22_gram39_left_eq box23860_22_gram39_right_eq box23860_22_gram40_checked box23860_22_gram41_checked

def box23860_22_gram37 : Tree 12 := .split 33 0x9043604294b064b0b96042539043a3726042a24194b064b0b96032407385a243a143a3726042753273854253953164b091b0b960324042534351b051405121505310 1 11 (75646556414806) box23860_22_gram38 box23860_22_gram39
private theorem box23860_22_gram37_checked : box23860_22_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram31_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram37_run box23860_22_gram37_left_eq box23860_22_gram37_right_eq box23860_22_gram38_checked box23860_22_gram39_checked

def box23860_22_gram31 : Tree 12 := .split 2 0xa5b454b1 0 5 (197798472811222) box23860_22_gram32 box23860_22_gram37
theorem box23860_22_gram31_checked : box23860_22_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram30_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram31_run box23860_22_gram31_left_eq box23860_22_gram31_right_eq box23860_22_gram32_checked box23860_22_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
