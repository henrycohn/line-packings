module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box23832_4_start : Option (Grid 12) := box23832_4_startRows.map Grid.ofRows
private theorem box23832_4_start_eq : (some (angleStart row23832Pattern row23832Cuts (206004498580110, 206373934487043))) = box23832_4_start := by decide +kernel

private def box23832_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_start.bind (run row23832Orientation.signs 26 0xb2532153b13221303210b25321532130321021303210b08321538051502121303210619495b385b3b09395832153325121303210))).map Grid.toRows)
private def box23832_4_gram0_run0 : Option (Grid 12) := box23832_4_gram0_run0Rows.map Grid.ofRows
private theorem box23832_4_gram0_run0_eq : (box23832_4_start.bind (run row23832Orientation.signs 26 0xb2532153b13221303210b25321532130321021303210b08321538051502121303210619495b385b3b09395832153325121303210)) = box23832_4_gram0_run0 := by decide +kernel

private theorem box23832_4_gram0_run : box23832_4_start.bind (run row23832Orientation.signs 26 0xb2532153b13221303210b25321532130321021303210b08321538051502121303210619495b385b3b09395832153325121303210) = box23832_4_gram0_run0 :=
  box23832_4_gram0_run0_eq

private def box23832_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_4_gram0_run0 0 0 1 11 (124650955419173) false).map Grid.toRows)
private def box23832_4_gram0_left : Option (Grid 12) := box23832_4_gram0_leftRows.map Grid.ofRows
private theorem box23832_4_gram0_left_eq : splitChild? row23832Orientation.signs box23832_4_gram0_run0 0 0 1 11 (124650955419173) false = box23832_4_gram0_left := by decide +kernel

private def box23832_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_4_gram0_run0 0 0 1 11 (124650955419173) true).map Grid.toRows)
private def box23832_4_gram0_right : Option (Grid 12) := box23832_4_gram0_rightRows.map Grid.ofRows
private theorem box23832_4_gram0_right_eq : splitChild? row23832Orientation.signs box23832_4_gram0_run0 0 0 1 11 (124650955419173) true = box23832_4_gram0_right := by decide +kernel

private def box23832_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_gram0_left.bind (run row23832Orientation.signs 19 0x10b3b083b152b051b2318031502121303210b19891b521b581b380b3b253b132b05121303210))).map Grid.toRows)
private def box23832_4_gram1_run0 : Option (Grid 12) := box23832_4_gram1_run0Rows.map Grid.ofRows
private theorem box23832_4_gram1_run0_eq : (box23832_4_gram0_left.bind (run row23832Orientation.signs 19 0x10b3b083b152b051b2318031502121303210b19891b521b581b380b3b253b132b05121303210)) = box23832_4_gram1_run0 := by decide +kernel

private theorem box23832_4_gram1_run : box23832_4_gram0_left.bind (run row23832Orientation.signs 19 0x10b3b083b152b051b2318031502121303210b19891b521b581b380b3b253b132b05121303210) = box23832_4_gram1_run0 :=
  box23832_4_gram1_run0_eq

def box23832_4_gram1 : Tree 12 := .close 19 0x10b3b083b152b051b2318031502121303210b19891b521b581b380b3b253b132b05121303210
private theorem box23832_4_gram1_checked : box23832_4_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_4_gram1_run (by decide +kernel)

private def box23832_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_gram0_right.bind (run row23832Orientation.signs 2 0xa1b45021))).map Grid.toRows)
private def box23832_4_gram2_run0 : Option (Grid 12) := box23832_4_gram2_run0Rows.map Grid.ofRows
private theorem box23832_4_gram2_run0_eq : (box23832_4_gram0_right.bind (run row23832Orientation.signs 2 0xa1b45021)) = box23832_4_gram2_run0 := by decide +kernel

private theorem box23832_4_gram2_run : box23832_4_gram0_right.bind (run row23832Orientation.signs 2 0xa1b45021) = box23832_4_gram2_run0 :=
  box23832_4_gram2_run0_eq

private def box23832_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_4_gram2_run0 0 0 1 11 (147486554588882) false).map Grid.toRows)
private def box23832_4_gram2_left : Option (Grid 12) := box23832_4_gram2_leftRows.map Grid.ofRows
private theorem box23832_4_gram2_left_eq : splitChild? row23832Orientation.signs box23832_4_gram2_run0 0 0 1 11 (147486554588882) false = box23832_4_gram2_left := by decide +kernel

private def box23832_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_4_gram2_run0 0 0 1 11 (147486554588882) true).map Grid.toRows)
private def box23832_4_gram2_right : Option (Grid 12) := box23832_4_gram2_rightRows.map Grid.ofRows
private theorem box23832_4_gram2_right_eq : splitChild? row23832Orientation.signs box23832_4_gram2_run0 0 0 1 11 (147486554588882) true = box23832_4_gram2_right := by decide +kernel

private def box23832_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_gram2_left.bind (run row23832Orientation.signs 32 0x97b876b873b8a375a5b360b2b732b69073b8a375a5b360b2b7327532b69073b8a37560b2b7327532b69073b860b2b732a541b69073b860b2b73273b87385a194b253b7324051502194b032b0b690213053b973b895b3b25360b2b732a58140519541502194b032b0b690213053b991b521b57385a394a1949083b25360b243519541534132b061b0b69080b354b143b1b051))).map Grid.toRows)
private def box23832_4_gram3_run0 : Option (Grid 12) := box23832_4_gram3_run0Rows.map Grid.ofRows
private theorem box23832_4_gram3_run0_eq : (box23832_4_gram2_left.bind (run row23832Orientation.signs 32 0x97b876b873b8a375a5b360b2b732b69073b8a375a5b360b2b7327532b69073b8a37560b2b7327532b69073b860b2b732a541b69073b860b2b73273b87385a194b253b7324051502194b032b0b690213053b973b895b3b25360b2b732a58140519541502194b032b0b690213053b991b521b57385a394a1949083b25360b243519541534132b061b0b69080b354b143b1b051)) = box23832_4_gram3_run0 := by decide +kernel

private def box23832_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_gram3_run0.bind (run row23832Orientation.signs 32 0x97b876b873b8a375a5b360b2b732b69073b8a375a5b360b2b7327532b69073b8a37560b2b7327532b69073b860b2b732a541b69073b860b2b73273b87385a194b253b7324051502194b032b0b690213053b9))).map Grid.toRows)
private def box23832_4_gram3_run32 : Option (Grid 12) := box23832_4_gram3_run32Rows.map Grid.ofRows
private theorem box23832_4_gram3_run32_eq : (box23832_4_gram3_run0.bind (run row23832Orientation.signs 32 0x97b876b873b8a375a5b360b2b732b69073b8a375a5b360b2b7327532b69073b8a37560b2b7327532b69073b860b2b732a541b69073b860b2b73273b87385a194b253b7324051502194b032b0b690213053b9)) = box23832_4_gram3_run32 := by decide +kernel

private def box23832_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_gram3_run32.bind (run row23832Orientation.signs 9 0x97b876b873b8a375a5b360b2b732b69073b8))).map Grid.toRows)
private def box23832_4_gram3_run64 : Option (Grid 12) := box23832_4_gram3_run64Rows.map Grid.ofRows
private theorem box23832_4_gram3_run64_eq : (box23832_4_gram3_run32.bind (run row23832Orientation.signs 9 0x97b876b873b8a375a5b360b2b732b69073b8)) = box23832_4_gram3_run64 := by decide +kernel

private theorem box23832_4_gram3_run : box23832_4_gram2_left.bind (run row23832Orientation.signs 73 0x97b876b873b8a375a5b360b2b732b69073b8a375a5b360b2b7327532b69073b8a37560b2b7327532b69073b860b2b732a541b69073b860b2b73273b87385a194b253b7324051502194b032b0b690213053b973b895b3b25360b2b732a58140519541502194b032b0b690213053b991b521b57385a394a1949083b25360b243519541534132b061b0b69080b354b143b1b051) = box23832_4_gram3_run64 :=
  run_from_eq row23832Orientation.signs 32 41 0x97b876b873b8a375a5b360b2b732b69073b8a375a5b360b2b7327532b69073b8a37560b2b7327532b69073b860b2b732a541b69073b860b2b73273b87385a194b253b7324051502194b032b0b690213053b973b895b3b25360b2b732a58140519541502194b032b0b690213053b991b521b57385a394a1949083b25360b243519541534132b061b0b69080b354b143b1b051 box23832_4_gram3_run0_eq (run_from_eq row23832Orientation.signs 32 9 0x97b876b873b8a375a5b360b2b732b69073b8a375a5b360b2b7327532b69073b8a37560b2b7327532b69073b860b2b732a541b69073b860b2b73273b87385a194b253b7324051502194b032b0b690213053b9 box23832_4_gram3_run32_eq (box23832_4_gram3_run64_eq))

private def box23832_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_4_gram3_run64 0 0 1 11 (136068755004027) false).map Grid.toRows)
private def box23832_4_gram3_left : Option (Grid 12) := box23832_4_gram3_leftRows.map Grid.ofRows
private theorem box23832_4_gram3_left_eq : splitChild? row23832Orientation.signs box23832_4_gram3_run64 0 0 1 11 (136068755004027) false = box23832_4_gram3_left := by decide +kernel

private def box23832_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_4_gram3_run64 0 0 1 11 (136068755004027) true).map Grid.toRows)
private def box23832_4_gram3_right : Option (Grid 12) := box23832_4_gram3_rightRows.map Grid.ofRows
private theorem box23832_4_gram3_right_eq : splitChild? row23832Orientation.signs box23832_4_gram3_run64 0 0 1 11 (136068755004027) true = box23832_4_gram3_right := by decide +kernel

private def box23832_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_gram3_left.bind (run row23832Orientation.signs 32 0x428774a676a482b342b1849194b064b0b69074902130321097b876b864a7428774a691b521b576a4709484b382b37453b25360b2b73275324051534194b064b0b690321021b560b254b143b150b1b0516490))).map Grid.toRows)
private def box23832_4_gram4_run0 : Option (Grid 12) := box23832_4_gram4_run0Rows.map Grid.ofRows
private theorem box23832_4_gram4_run0_eq : (box23832_4_gram3_left.bind (run row23832Orientation.signs 32 0x428774a676a482b342b1849194b064b0b69074902130321097b876b864a7428774a691b521b576a4709484b382b37453b25360b2b73275324051534194b064b0b690321021b560b254b143b150b1b0516490)) = box23832_4_gram4_run0 := by decide +kernel

private def box23832_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_gram4_run0.bind (run row23832Orientation.signs 9 0x428774a676a482b342b1849194b064b0b690))).map Grid.toRows)
private def box23832_4_gram4_run32 : Option (Grid 12) := box23832_4_gram4_run32Rows.map Grid.ofRows
private theorem box23832_4_gram4_run32_eq : (box23832_4_gram4_run0.bind (run row23832Orientation.signs 9 0x428774a676a482b342b1849194b064b0b690)) = box23832_4_gram4_run32 := by decide +kernel

private theorem box23832_4_gram4_run : box23832_4_gram3_left.bind (run row23832Orientation.signs 41 0x428774a676a482b342b1849194b064b0b69074902130321097b876b864a7428774a691b521b576a4709484b382b37453b25360b2b73275324051534194b064b0b690321021b560b254b143b150b1b0516490) = box23832_4_gram4_run32 :=
  run_from_eq row23832Orientation.signs 32 9 0x428774a676a482b342b1849194b064b0b69074902130321097b876b864a7428774a691b521b576a4709484b382b37453b25360b2b73275324051534194b064b0b690321021b560b254b143b150b1b0516490 box23832_4_gram4_run0_eq (box23832_4_gram4_run32_eq)

def box23832_4_gram4 : Tree 12 := .close 41 0x428774a676a482b342b1849194b064b0b69074902130321097b876b864a7428774a691b521b576a4709484b382b37453b25360b2b73275324051534194b064b0b690321021b560b254b143b150b1b0516490
private theorem box23832_4_gram4_checked : box23832_4_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box23832_4_gram4_run (by decide +kernel)

private def box23832_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_gram3_right.bind (run row23832Orientation.signs 32 0x906494b390836072704270327691978143514051503164b032b0b6906190b640813061a864a7428774a6a18691b573857185a875a1b476a47194a584a87495b385b394b384b382b391b381b371b390b380b384537453b2534253a54360b2753254b153b143b140b1b051b03161b064906190))).map Grid.toRows)
private def box23832_4_gram5_run0 : Option (Grid 12) := box23832_4_gram5_run0Rows.map Grid.ofRows
private theorem box23832_4_gram5_run0_eq : (box23832_4_gram3_right.bind (run row23832Orientation.signs 32 0x906494b390836072704270327691978143514051503164b032b0b6906190b640813061a864a7428774a6a18691b573857185a875a1b476a47194a584a87495b385b394b384b382b391b381b371b390b380b384537453b2534253a54360b2753254b153b143b140b1b051b03161b064906190)) = box23832_4_gram5_run0 := by decide +kernel

private def box23832_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_gram5_run0.bind (run row23832Orientation.signs 25 0x906494b390836072704270327691978143514051503164b032b0b6906190b640813061a864a7428774a6a18691b573857185))).map Grid.toRows)
private def box23832_4_gram5_run32 : Option (Grid 12) := box23832_4_gram5_run32Rows.map Grid.ofRows
private theorem box23832_4_gram5_run32_eq : (box23832_4_gram5_run0.bind (run row23832Orientation.signs 25 0x906494b390836072704270327691978143514051503164b032b0b6906190b640813061a864a7428774a6a18691b573857185)) = box23832_4_gram5_run32 := by decide +kernel

private theorem box23832_4_gram5_run : box23832_4_gram3_right.bind (run row23832Orientation.signs 57 0x906494b390836072704270327691978143514051503164b032b0b6906190b640813061a864a7428774a6a18691b573857185a875a1b476a47194a584a87495b385b394b384b382b391b381b371b390b380b384537453b2534253a54360b2753254b153b143b140b1b051b03161b064906190) = box23832_4_gram5_run32 :=
  run_from_eq row23832Orientation.signs 32 25 0x906494b390836072704270327691978143514051503164b032b0b6906190b640813061a864a7428774a6a18691b573857185a875a1b476a47194a584a87495b385b394b384b382b391b381b371b390b380b384537453b2534253a54360b2753254b153b143b140b1b051b03161b064906190 box23832_4_gram5_run0_eq (box23832_4_gram5_run32_eq)

def box23832_4_gram5 : Tree 12 := .close 57 0x906494b390836072704270327691978143514051503164b032b0b6906190b640813061a864a7428774a6a18691b573857185a875a1b476a47194a584a87495b385b394b384b382b391b381b371b390b380b384537453b2534253a54360b2753254b153b143b140b1b051b03161b064906190
private theorem box23832_4_gram5_checked : box23832_4_gram5.checkToFrom row23832Orientation.signs (fun _ => false) box23832_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box23832_4_gram5_run (by decide +kernel)

def box23832_4_gram3 : Tree 12 := .split 73 0x97b876b873b8a375a5b360b2b732b69073b8a375a5b360b2b7327532b69073b8a37560b2b7327532b69073b860b2b732a541b69073b860b2b73273b87385a194b253b7324051502194b032b0b690213053b973b895b3b25360b2b732a58140519541502194b032b0b690213053b991b521b57385a394a1949083b25360b243519541534132b061b0b69080b354b143b1b051 1 11 (136068755004027) box23832_4_gram4 box23832_4_gram5
private theorem box23832_4_gram3_checked : box23832_4_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box23832_4_gram3_run box23832_4_gram3_left_eq box23832_4_gram3_right_eq box23832_4_gram4_checked box23832_4_gram5_checked

private def box23832_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_4_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_4_gram6_run0 : Option (Grid 12) := box23832_4_gram6_run0Rows.map Grid.ofRows
private theorem box23832_4_gram6_run0_eq : (box23832_4_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_4_gram6_run0 := by decide +kernel

private theorem box23832_4_gram6_run : box23832_4_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_4_gram6_run0 :=
  box23832_4_gram6_run0_eq

def box23832_4_gram6 : Tree 12 := .close 1 0xb031
private theorem box23832_4_gram6_checked : box23832_4_gram6.checkToFrom row23832Orientation.signs (fun _ => false) box23832_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_4_gram6_run (by decide +kernel)

def box23832_4_gram2 : Tree 12 := .split 2 0xa1b45021 1 11 (147486554588882) box23832_4_gram3 box23832_4_gram6
private theorem box23832_4_gram2_checked : box23832_4_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_4_gram2_run box23832_4_gram2_left_eq box23832_4_gram2_right_eq box23832_4_gram3_checked box23832_4_gram6_checked

def box23832_4_gram0 : Tree 12 := .split 26 0xb2532153b13221303210b25321532130321021303210b08321538051502121303210619495b385b3b09395832153325121303210 1 11 (124650955419173) box23832_4_gram1 box23832_4_gram2
private theorem box23832_4_gram0_checked : box23832_4_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_4_start = true :=
  Tree.checkToFrom_split_eq box23832_4_gram0_run box23832_4_gram0_left_eq box23832_4_gram0_right_eq box23832_4_gram1_checked box23832_4_gram2_checked

def box23832_4 : CoherenceTree 12 := .box box23832_4_gram0

theorem box23832_4_checked : box23832_4.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23832_4_gram0)
    box23832_4_start_eq box23832_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
