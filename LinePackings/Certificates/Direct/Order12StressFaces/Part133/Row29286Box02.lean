module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29286 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29286_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29286Pattern row29286Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box29286_2_start : Option (Grid 12) := box29286_2_startRows.map Grid.ofRows
private theorem box29286_2_start_eq : (some (angleStart row29286Pattern row29286Cuts (207482242207841, 207851678114774))) = box29286_2_start := by decide +kernel

private def box29286_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_start.bind (run row29286Orientation.signs 32 0xb3a9b1a3ba935263328121303210b3a9ba93328121303210b3a9ba93328121303210b3a9b3a8a58691a3ba938163a853a1533281947021303210b3a9a586618598a3ba938163a8537091328121303210b3a9b3a8a5866185719491a3ba938163a853a15321303210b3a9b3a8a58661858163a853b794a5837190a470947092709740))).map Grid.toRows)
private def box29286_2_gram0_run0 : Option (Grid 12) := box29286_2_gram0_run0Rows.map Grid.ofRows
private theorem box29286_2_gram0_run0_eq : (box29286_2_start.bind (run row29286Orientation.signs 32 0xb3a9b1a3ba935263328121303210b3a9ba93328121303210b3a9ba93328121303210b3a9b3a8a58691a3ba938163a853a1533281947021303210b3a9a586618598a3ba938163a8537091328121303210b3a9b3a8a5866185719491a3ba938163a853a15321303210b3a9b3a8a58661858163a853b794a5837190a470947092709740)) = box29286_2_gram0_run0 := by decide +kernel

private def box29286_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram0_run0.bind (run row29286Orientation.signs 32 0xb3a9b1a3ba935263328121303210b3a9ba93328121303210b3a9ba93328121303210b3a9b3a8a58691a3ba938163a853a1533281947021303210b3a9a586618598a3))).map Grid.toRows)
private def box29286_2_gram0_run32 : Option (Grid 12) := box29286_2_gram0_run32Rows.map Grid.ofRows
private theorem box29286_2_gram0_run32_eq : (box29286_2_gram0_run0.bind (run row29286Orientation.signs 32 0xb3a9b1a3ba935263328121303210b3a9ba93328121303210b3a9ba93328121303210b3a9b3a8a58691a3ba938163a853a1533281947021303210b3a9a586618598a3)) = box29286_2_gram0_run32 := by decide +kernel

private def box29286_2_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram0_run32.bind (run row29286Orientation.signs 1 0xb3a9))).map Grid.toRows)
private def box29286_2_gram0_run64 : Option (Grid 12) := box29286_2_gram0_run64Rows.map Grid.ofRows
private theorem box29286_2_gram0_run64_eq : (box29286_2_gram0_run32.bind (run row29286Orientation.signs 1 0xb3a9)) = box29286_2_gram0_run64 := by decide +kernel

private theorem box29286_2_gram0_run : box29286_2_start.bind (run row29286Orientation.signs 65 0xb3a9b1a3ba935263328121303210b3a9ba93328121303210b3a9ba93328121303210b3a9b3a8a58691a3ba938163a853a1533281947021303210b3a9a586618598a3ba938163a8537091328121303210b3a9b3a8a5866185719491a3ba938163a853a15321303210b3a9b3a8a58661858163a853b794a5837190a470947092709740) = box29286_2_gram0_run64 :=
  run_from_eq row29286Orientation.signs 32 33 0xb3a9b1a3ba935263328121303210b3a9ba93328121303210b3a9ba93328121303210b3a9b3a8a58691a3ba938163a853a1533281947021303210b3a9a586618598a3ba938163a8537091328121303210b3a9b3a8a5866185719491a3ba938163a853a15321303210b3a9b3a8a58661858163a853b794a5837190a470947092709740 box29286_2_gram0_run0_eq (run_from_eq row29286Orientation.signs 32 1 0xb3a9b1a3ba935263328121303210b3a9ba93328121303210b3a9ba93328121303210b3a9b3a8a58691a3ba938163a853a1533281947021303210b3a9a586618598a3 box29286_2_gram0_run32_eq (box29286_2_gram0_run64_eq))

private def box29286_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_2_gram0_run64 0 0 1 11 (100818669291580) false).map Grid.toRows)
private def box29286_2_gram0_left : Option (Grid 12) := box29286_2_gram0_leftRows.map Grid.ofRows
private theorem box29286_2_gram0_left_eq : splitChild? row29286Orientation.signs box29286_2_gram0_run64 0 0 1 11 (100818669291580) false = box29286_2_gram0_left := by decide +kernel

private def box29286_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_2_gram0_run64 0 0 1 11 (100818669291580) true).map Grid.toRows)
private def box29286_2_gram0_right : Option (Grid 12) := box29286_2_gram0_rightRows.map Grid.ofRows
private theorem box29286_2_gram0_right_eq : splitChild? row29286Orientation.signs box29286_2_gram0_run64 0 0 1 11 (100818669291580) true = box29286_2_gram0_right := by decide +kernel

private def box29286_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram0_left.bind (run row29286Orientation.signs 15 0xb28121303210b1a354b13281213032103281213032103281b25121303210))).map Grid.toRows)
private def box29286_2_gram1_run0 : Option (Grid 12) := box29286_2_gram1_run0Rows.map Grid.ofRows
private theorem box29286_2_gram1_run0_eq : (box29286_2_gram0_left.bind (run row29286Orientation.signs 15 0xb28121303210b1a354b13281213032103281213032103281b25121303210)) = box29286_2_gram1_run0 := by decide +kernel

private theorem box29286_2_gram1_run : box29286_2_gram0_left.bind (run row29286Orientation.signs 15 0xb28121303210b1a354b13281213032103281213032103281b25121303210) = box29286_2_gram1_run0 :=
  box29286_2_gram1_run0_eq

private def box29286_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_2_gram1_run0 0 0 3 11 (-91570555955684) false).map Grid.toRows)
private def box29286_2_gram1_left : Option (Grid 12) := box29286_2_gram1_leftRows.map Grid.ofRows
private theorem box29286_2_gram1_left_eq : splitChild? row29286Orientation.signs box29286_2_gram1_run0 0 0 3 11 (-91570555955684) false = box29286_2_gram1_left := by decide +kernel

private def box29286_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_2_gram1_run0 0 0 3 11 (-91570555955684) true).map Grid.toRows)
private def box29286_2_gram1_right : Option (Grid 12) := box29286_2_gram1_rightRows.map Grid.ofRows
private theorem box29286_2_gram1_right_eq : splitChild? row29286Orientation.signs box29286_2_gram1_run0 0 0 3 11 (-91570555955684) true = box29286_2_gram1_right := by decide +kernel

private def box29286_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram1_left.bind (run row29286Orientation.signs 26 0x431043ba40bab3a9a0b7b0a7a4b5a0b4b0a4a5b3ba93b083b09140515031b74053ba50bab3a9b1a8b0a8a1b5a5b3b0a3ba93b083))).map Grid.toRows)
private def box29286_2_gram2_run0 : Option (Grid 12) := box29286_2_gram2_run0Rows.map Grid.ofRows
private theorem box29286_2_gram2_run0_eq : (box29286_2_gram1_left.bind (run row29286Orientation.signs 26 0x431043ba40bab3a9a0b7b0a7a4b5a0b4b0a4a5b3ba93b083b09140515031b74053ba50bab3a9b1a8b0a8a1b5a5b3b0a3ba93b083)) = box29286_2_gram2_run0 := by decide +kernel

private theorem box29286_2_gram2_run : box29286_2_gram1_left.bind (run row29286Orientation.signs 26 0x431043ba40bab3a9a0b7b0a7a4b5a0b4b0a4a5b3ba93b083b09140515031b74053ba50bab3a9b1a8b0a8a1b5a5b3b0a3ba93b083) = box29286_2_gram2_run0 :=
  box29286_2_gram2_run0_eq

def box29286_2_gram2 : Tree 12 := .close 26 0x431043ba40bab3a9a0b7b0a7a4b5a0b4b0a4a5b3ba93b083b09140515031b74053ba50bab3a9b1a8b0a8a1b5a5b3b0a3ba93b083
private theorem box29286_2_gram2_checked : box29286_2_gram2.checkToFrom row29286Orientation.signs (fun _ => false) box29286_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box29286_2_gram2_run (by decide +kernel)

private def box29286_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram1_right.bind (run row29286Orientation.signs 14 0xa174a1b37192a4b192b1b2819281ba31213032b8a1b598b3b1a3ba93))).map Grid.toRows)
private def box29286_2_gram3_run0 : Option (Grid 12) := box29286_2_gram3_run0Rows.map Grid.ofRows
private theorem box29286_2_gram3_run0_eq : (box29286_2_gram1_right.bind (run row29286Orientation.signs 14 0xa174a1b37192a4b192b1b2819281ba31213032b8a1b598b3b1a3ba93)) = box29286_2_gram3_run0 := by decide +kernel

private theorem box29286_2_gram3_run : box29286_2_gram1_right.bind (run row29286Orientation.signs 14 0xa174a1b37192a4b192b1b2819281ba31213032b8a1b598b3b1a3ba93) = box29286_2_gram3_run0 :=
  box29286_2_gram3_run0_eq

def box29286_2_gram3 : Tree 12 := .close 14 0xa174a1b37192a4b192b1b2819281ba31213032b8a1b598b3b1a3ba93
private theorem box29286_2_gram3_checked : box29286_2_gram3.checkToFrom row29286Orientation.signs (fun _ => false) box29286_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box29286_2_gram3_run (by decide +kernel)

def box29286_2_gram1 : Tree 12 := .split 15 0xb28121303210b1a354b13281213032103281213032103281b25121303210 3 11 (-91570555955684) box29286_2_gram2 box29286_2_gram3
private theorem box29286_2_gram1_checked : box29286_2_gram1.checkToFrom row29286Orientation.signs (fun _ => false) box29286_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box29286_2_gram1_run box29286_2_gram1_left_eq box29286_2_gram1_right_eq box29286_2_gram2_checked box29286_2_gram3_checked

private def box29286_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram0_right.bind (run row29286Orientation.signs 32 0x73bab097a1b5b1a3ba93b740b397b097b051b74050bab097b051b74050bab097b740b0977390b740b097b740b097b74097404297b0977091409192815281b74021303210b0974097719491a34091328171909470b740974021303210b097a1b591a3ba93709140913281b741719021303210b3a9b0a8a1b57194b1a391a3ba933281b05121303210b3a9a1b5ba9342919281328121303210))).map Grid.toRows)
private def box29286_2_gram4_run0 : Option (Grid 12) := box29286_2_gram4_run0Rows.map Grid.ofRows
private theorem box29286_2_gram4_run0_eq : (box29286_2_gram0_right.bind (run row29286Orientation.signs 32 0x73bab097a1b5b1a3ba93b740b397b097b051b74050bab097b051b74050bab097b740b0977390b740b097b740b097b74097404297b0977091409192815281b74021303210b0974097719491a34091328171909470b740974021303210b097a1b591a3ba93709140913281b741719021303210b3a9b0a8a1b57194b1a391a3ba933281b05121303210b3a9a1b5ba9342919281328121303210)) = box29286_2_gram4_run0 := by decide +kernel

private def box29286_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram4_run0.bind (run row29286Orientation.signs 32 0x73bab097a1b5b1a3ba93b740b397b097b051b74050bab097b051b74050bab097b740b0977390b740b097b740b097b74097404297b0977091409192815281b74021303210b0974097719491a34091328171909470b7409740))).map Grid.toRows)
private def box29286_2_gram4_run32 : Option (Grid 12) := box29286_2_gram4_run32Rows.map Grid.ofRows
private theorem box29286_2_gram4_run32_eq : (box29286_2_gram4_run0.bind (run row29286Orientation.signs 32 0x73bab097a1b5b1a3ba93b740b397b097b051b74050bab097b051b74050bab097b740b0977390b740b097b740b097b74097404297b0977091409192815281b74021303210b0974097719491a34091328171909470b7409740)) = box29286_2_gram4_run32 := by decide +kernel

private def box29286_2_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram4_run32.bind (run row29286Orientation.signs 12 0x73bab097a1b5b1a3ba93b740b397b097b051b74050bab097))).map Grid.toRows)
private def box29286_2_gram4_run64 : Option (Grid 12) := box29286_2_gram4_run64Rows.map Grid.ofRows
private theorem box29286_2_gram4_run64_eq : (box29286_2_gram4_run32.bind (run row29286Orientation.signs 12 0x73bab097a1b5b1a3ba93b740b397b097b051b74050bab097)) = box29286_2_gram4_run64 := by decide +kernel

private theorem box29286_2_gram4_run : box29286_2_gram0_right.bind (run row29286Orientation.signs 76 0x73bab097a1b5b1a3ba93b740b397b097b051b74050bab097b051b74050bab097b740b0977390b740b097b740b097b74097404297b0977091409192815281b74021303210b0974097719491a34091328171909470b740974021303210b097a1b591a3ba93709140913281b741719021303210b3a9b0a8a1b57194b1a391a3ba933281b05121303210b3a9a1b5ba9342919281328121303210) = box29286_2_gram4_run64 :=
  run_from_eq row29286Orientation.signs 32 44 0x73bab097a1b5b1a3ba93b740b397b097b051b74050bab097b051b74050bab097b740b0977390b740b097b740b097b74097404297b0977091409192815281b74021303210b0974097719491a34091328171909470b740974021303210b097a1b591a3ba93709140913281b741719021303210b3a9b0a8a1b57194b1a391a3ba933281b05121303210b3a9a1b5ba9342919281328121303210 box29286_2_gram4_run0_eq (run_from_eq row29286Orientation.signs 32 12 0x73bab097a1b5b1a3ba93b740b397b097b051b74050bab097b051b74050bab097b740b0977390b740b097b740b097b74097404297b0977091409192815281b74021303210b0974097719491a34091328171909470b7409740 box29286_2_gram4_run32_eq (box29286_2_gram4_run64_eq))

private def box29286_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_2_gram4_run64 0 0 1 11 (133612548947651) false).map Grid.toRows)
private def box29286_2_gram4_left : Option (Grid 12) := box29286_2_gram4_leftRows.map Grid.ofRows
private theorem box29286_2_gram4_left_eq : splitChild? row29286Orientation.signs box29286_2_gram4_run64 0 0 1 11 (133612548947651) false = box29286_2_gram4_left := by decide +kernel

private def box29286_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_2_gram4_run64 0 0 1 11 (133612548947651) true).map Grid.toRows)
private def box29286_2_gram4_right : Option (Grid 12) := box29286_2_gram4_rightRows.map Grid.ofRows
private theorem box29286_2_gram4_right_eq : splitChild? row29286Orientation.signs box29286_2_gram4_run64 0 0 1 11 (133612548947651) true = box29286_2_gram4_right := by decide +kernel

private def box29286_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram4_left.bind (run row29286Orientation.signs 29 0x321032b8b2a8a2b7b39721977194b27491a3a853928197b094b0a2b092b0ba90b7907190ba70b740531073b990b7b097a1b591a350b1b051b740))).map Grid.toRows)
private def box29286_2_gram5_run0 : Option (Grid 12) := box29286_2_gram5_run0Rows.map Grid.ofRows
private theorem box29286_2_gram5_run0_eq : (box29286_2_gram4_left.bind (run row29286Orientation.signs 29 0x321032b8b2a8a2b7b39721977194b27491a3a853928197b094b0a2b092b0ba90b7907190ba70b740531073b990b7b097a1b591a350b1b051b740)) = box29286_2_gram5_run0 := by decide +kernel

private theorem box29286_2_gram5_run : box29286_2_gram4_left.bind (run row29286Orientation.signs 29 0x321032b8b2a8a2b7b39721977194b27491a3a853928197b094b0a2b092b0ba90b7907190ba70b740531073b990b7b097a1b591a350b1b051b740) = box29286_2_gram5_run0 :=
  box29286_2_gram5_run0_eq

def box29286_2_gram5 : Tree 12 := .close 29 0x321032b8b2a8a2b7b39721977194b27491a3a853928197b094b0a2b092b0ba90b7907190ba70b740531073b990b7b097a1b591a350b1b051b740
private theorem box29286_2_gram5_checked : box29286_2_gram5.checkToFrom row29286Orientation.signs (fun _ => false) box29286_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box29286_2_gram5_run (by decide +kernel)

private def box29286_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram4_right.bind (run row29286Orientation.signs 32 0x10b4b07440737082804287b18491845143514251405153415431b7902190437080ba87b973b9b3a890b7b09791a3ba93a893928398b154b150b1b3714371b051b741))).map Grid.toRows)
private def box29286_2_gram6_run0 : Option (Grid 12) := box29286_2_gram6_run0Rows.map Grid.ofRows
private theorem box29286_2_gram6_run0_eq : (box29286_2_gram4_right.bind (run row29286Orientation.signs 32 0x10b4b07440737082804287b18491845143514251405153415431b7902190437080ba87b973b9b3a890b7b09791a3ba93a893928398b154b150b1b3714371b051b741)) = box29286_2_gram6_run0 := by decide +kernel

private def box29286_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_2_gram6_run0.bind (run row29286Orientation.signs 1 0x10b4))).map Grid.toRows)
private def box29286_2_gram6_run32 : Option (Grid 12) := box29286_2_gram6_run32Rows.map Grid.ofRows
private theorem box29286_2_gram6_run32_eq : (box29286_2_gram6_run0.bind (run row29286Orientation.signs 1 0x10b4)) = box29286_2_gram6_run32 := by decide +kernel

private theorem box29286_2_gram6_run : box29286_2_gram4_right.bind (run row29286Orientation.signs 33 0x10b4b07440737082804287b18491845143514251405153415431b7902190437080ba87b973b9b3a890b7b09791a3ba93a893928398b154b150b1b3714371b051b741) = box29286_2_gram6_run32 :=
  run_from_eq row29286Orientation.signs 32 1 0x10b4b07440737082804287b18491845143514251405153415431b7902190437080ba87b973b9b3a890b7b09791a3ba93a893928398b154b150b1b3714371b051b741 box29286_2_gram6_run0_eq (box29286_2_gram6_run32_eq)

def box29286_2_gram6 : Tree 12 := .close 33 0x10b4b07440737082804287b18491845143514251405153415431b7902190437080ba87b973b9b3a890b7b09791a3ba93a893928398b154b150b1b3714371b051b741
private theorem box29286_2_gram6_checked : box29286_2_gram6.checkToFrom row29286Orientation.signs (fun _ => false) box29286_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box29286_2_gram6_run (by decide +kernel)

def box29286_2_gram4 : Tree 12 := .split 76 0x73bab097a1b5b1a3ba93b740b397b097b051b74050bab097b051b74050bab097b740b0977390b740b097b740b097b74097404297b0977091409192815281b74021303210b0974097719491a34091328171909470b740974021303210b097a1b591a3ba93709140913281b741719021303210b3a9b0a8a1b57194b1a391a3ba933281b05121303210b3a9a1b5ba9342919281328121303210 1 11 (133612548947651) box29286_2_gram5 box29286_2_gram6
private theorem box29286_2_gram4_checked : box29286_2_gram4.checkToFrom row29286Orientation.signs (fun _ => false) box29286_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box29286_2_gram4_run box29286_2_gram4_left_eq box29286_2_gram4_right_eq box29286_2_gram5_checked box29286_2_gram6_checked

def box29286_2_gram0 : Tree 12 := .split 65 0xb3a9b1a3ba935263328121303210b3a9ba93328121303210b3a9ba93328121303210b3a9b3a8a58691a3ba938163a853a1533281947021303210b3a9a586618598a3ba938163a8537091328121303210b3a9b3a8a5866185719491a3ba938163a853a15321303210b3a9b3a8a58661858163a853b794a5837190a470947092709740 1 11 (100818669291580) box29286_2_gram1 box29286_2_gram4
private theorem box29286_2_gram0_checked : box29286_2_gram0.checkToFrom row29286Orientation.signs (fun _ => false) box29286_2_start = true :=
  Tree.checkToFrom_split_eq box29286_2_gram0_run box29286_2_gram0_left_eq box29286_2_gram0_right_eq box29286_2_gram1_checked box29286_2_gram4_checked

def box29286_2 : CoherenceTree 12 := .box box29286_2_gram0

theorem box29286_2_checked : box29286_2.withAngles row29286Pattern row29286Orientation.signs row29286Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29286Pattern) (s := row29286Orientation.signs) (cuts := row29286Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box29286_2_gram0)
    box29286_2_start_eq box29286_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
