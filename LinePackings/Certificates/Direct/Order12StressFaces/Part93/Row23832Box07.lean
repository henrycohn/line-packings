module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box23832_7_start : Option (Grid 12) := box23832_7_startRows.map Grid.ofRows
private theorem box23832_7_start_eq : (some (angleStart row23832Pattern row23832Cuts (207112806300908, 207482242207841))) = box23832_7_start := by decide +kernel

private def box23832_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_7_start.bind (run row23832Orientation.signs 19 0x21303210b2532153321021538051502121303210215321303210b198b0932153614021303210))).map Grid.toRows)
private def box23832_7_gram0_run0 : Option (Grid 12) := box23832_7_gram0_run0Rows.map Grid.ofRows
private theorem box23832_7_gram0_run0_eq : (box23832_7_start.bind (run row23832Orientation.signs 19 0x21303210b2532153321021538051502121303210215321303210b198b0932153614021303210)) = box23832_7_gram0_run0 := by decide +kernel

private theorem box23832_7_gram0_run : box23832_7_start.bind (run row23832Orientation.signs 19 0x21303210b2532153321021538051502121303210215321303210b198b0932153614021303210) = box23832_7_gram0_run0 :=
  box23832_7_gram0_run0_eq

private def box23832_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_7_gram0_run0 0 0 1 11 (118350266887546) false).map Grid.toRows)
private def box23832_7_gram0_left : Option (Grid 12) := box23832_7_gram0_leftRows.map Grid.ofRows
private theorem box23832_7_gram0_left_eq : splitChild? row23832Orientation.signs box23832_7_gram0_run0 0 0 1 11 (118350266887546) false = box23832_7_gram0_left := by decide +kernel

private def box23832_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_7_gram0_run0 0 0 1 11 (118350266887546) true).map Grid.toRows)
private def box23832_7_gram0_right : Option (Grid 12) := box23832_7_gram0_rightRows.map Grid.ofRows
private theorem box23832_7_gram0_right_eq : splitChild? row23832Orientation.signs box23832_7_gram0_run0 0 0 1 11 (118350266887546) true = box23832_7_gram0_right := by decide +kernel

private def box23832_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_7_gram0_left.bind (run row23832Orientation.signs 10 0xb53232b1b2312130321021b5b253b13221303210))).map Grid.toRows)
private def box23832_7_gram1_run0 : Option (Grid 12) := box23832_7_gram1_run0Rows.map Grid.ofRows
private theorem box23832_7_gram1_run0_eq : (box23832_7_gram0_left.bind (run row23832Orientation.signs 10 0xb53232b1b2312130321021b5b253b13221303210)) = box23832_7_gram1_run0 := by decide +kernel

private theorem box23832_7_gram1_run : box23832_7_gram0_left.bind (run row23832Orientation.signs 10 0xb53232b1b2312130321021b5b253b13221303210) = box23832_7_gram1_run0 :=
  box23832_7_gram1_run0_eq

def box23832_7_gram1 : Tree 12 := .close 10 0xb53232b1b2312130321021b5b253b13221303210
private theorem box23832_7_gram1_checked : box23832_7_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_7_gram1_run (by decide +kernel)

private def box23832_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_7_gram0_right.bind (run row23832Orientation.signs 3 0xb08380b3b051))).map Grid.toRows)
private def box23832_7_gram2_run0 : Option (Grid 12) := box23832_7_gram2_run0Rows.map Grid.ofRows
private theorem box23832_7_gram2_run0_eq : (box23832_7_gram0_right.bind (run row23832Orientation.signs 3 0xb08380b3b051)) = box23832_7_gram2_run0 := by decide +kernel

private theorem box23832_7_gram2_run : box23832_7_gram0_right.bind (run row23832Orientation.signs 3 0xb08380b3b051) = box23832_7_gram2_run0 :=
  box23832_7_gram2_run0_eq

private def box23832_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_7_gram2_run0 0 0 1 11 (142308213184204) false).map Grid.toRows)
private def box23832_7_gram2_left : Option (Grid 12) := box23832_7_gram2_leftRows.map Grid.ofRows
private theorem box23832_7_gram2_left_eq : splitChild? row23832Orientation.signs box23832_7_gram2_run0 0 0 1 11 (142308213184204) false = box23832_7_gram2_left := by decide +kernel

private def box23832_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_7_gram2_run0 0 0 1 11 (142308213184204) true).map Grid.toRows)
private def box23832_7_gram2_right : Option (Grid 12) := box23832_7_gram2_rightRows.map Grid.ofRows
private theorem box23832_7_gram2_right_eq : splitChild? row23832Orientation.signs box23832_7_gram2_run0 0 0 1 11 (142308213184204) true = box23832_7_gram2_right := by decide +kernel

private def box23832_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_7_gram2_left.bind (run row23832Orientation.signs 12 0x21b5b2532130321021b5b253b6902130321021b554b1b051))).map Grid.toRows)
private def box23832_7_gram3_run0 : Option (Grid 12) := box23832_7_gram3_run0Rows.map Grid.ofRows
private theorem box23832_7_gram3_run0_eq : (box23832_7_gram2_left.bind (run row23832Orientation.signs 12 0x21b5b2532130321021b5b253b6902130321021b554b1b051)) = box23832_7_gram3_run0 := by decide +kernel

private theorem box23832_7_gram3_run : box23832_7_gram2_left.bind (run row23832Orientation.signs 12 0x21b5b2532130321021b5b253b6902130321021b554b1b051) = box23832_7_gram3_run0 :=
  box23832_7_gram3_run0_eq

private def box23832_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_7_gram3_run0 0 0 1 11 (130329240035875) false).map Grid.toRows)
private def box23832_7_gram3_left : Option (Grid 12) := box23832_7_gram3_leftRows.map Grid.ofRows
private theorem box23832_7_gram3_left_eq : splitChild? row23832Orientation.signs box23832_7_gram3_run0 0 0 1 11 (130329240035875) false = box23832_7_gram3_left := by decide +kernel

private def box23832_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_7_gram3_run0 0 0 1 11 (130329240035875) true).map Grid.toRows)
private def box23832_7_gram3_right : Option (Grid 12) := box23832_7_gram3_rightRows.map Grid.ofRows
private theorem box23832_7_gram3_right_eq : splitChild? row23832Orientation.signs box23832_7_gram3_run0 0 0 1 11 (130329240035875) true = box23832_7_gram3_right := by decide +kernel

private def box23832_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_7_gram3_left.bind (run row23832Orientation.signs 32 0x428784a674a6a87576a4a584a87482b3b253a56275328491a5416541423194b064b0b69074906490619091302130321085b953b997b876b873b874a6a27621b576a4709495b384b39083b253425365b260b2b73243b140519541502194b064b043b0b69076907490649091302130321073b891b521b5709490b380b3b25361b260b2b73240515341b031503194b0b69074902130321043b521b5738585b3b25354b153b143b150b1b0514051502121303210))).map Grid.toRows)
private def box23832_7_gram4_run0 : Option (Grid 12) := box23832_7_gram4_run0Rows.map Grid.ofRows
private theorem box23832_7_gram4_run0_eq : (box23832_7_gram3_left.bind (run row23832Orientation.signs 32 0x428784a674a6a87576a4a584a87482b3b253a56275328491a5416541423194b064b0b69074906490619091302130321085b953b997b876b873b874a6a27621b576a4709495b384b39083b253425365b260b2b73243b140519541502194b064b043b0b69076907490649091302130321073b891b521b5709490b380b3b25361b260b2b73240515341b031503194b0b69074902130321043b521b5738585b3b25354b153b143b150b1b0514051502121303210)) = box23832_7_gram4_run0 := by decide +kernel

private def box23832_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_7_gram4_run0.bind (run row23832Orientation.signs 32 0x428784a674a6a87576a4a584a87482b3b253a56275328491a5416541423194b064b0b69074906490619091302130321085b953b997b876b873b874a6a27621b576a4709495b384b39083b253425365b260b2b73243b140519541502194b064b043b0b69076907490649091302130321073b8))).map Grid.toRows)
private def box23832_7_gram4_run32 : Option (Grid 12) := box23832_7_gram4_run32Rows.map Grid.ofRows
private theorem box23832_7_gram4_run32_eq : (box23832_7_gram4_run0.bind (run row23832Orientation.signs 32 0x428784a674a6a87576a4a584a87482b3b253a56275328491a5416541423194b064b0b69074906490619091302130321085b953b997b876b873b874a6a27621b576a4709495b384b39083b253425365b260b2b73243b140519541502194b064b043b0b69076907490649091302130321073b8)) = box23832_7_gram4_run32 := by decide +kernel

private def box23832_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_7_gram4_run32.bind (run row23832Orientation.signs 25 0x428784a674a6a87576a4a584a87482b3b253a56275328491a5416541423194b064b0b69074906490619091302130321085b9))).map Grid.toRows)
private def box23832_7_gram4_run64 : Option (Grid 12) := box23832_7_gram4_run64Rows.map Grid.ofRows
private theorem box23832_7_gram4_run64_eq : (box23832_7_gram4_run32.bind (run row23832Orientation.signs 25 0x428784a674a6a87576a4a584a87482b3b253a56275328491a5416541423194b064b0b69074906490619091302130321085b9)) = box23832_7_gram4_run64 := by decide +kernel

private theorem box23832_7_gram4_run : box23832_7_gram3_left.bind (run row23832Orientation.signs 89 0x428784a674a6a87576a4a584a87482b3b253a56275328491a5416541423194b064b0b69074906490619091302130321085b953b997b876b873b874a6a27621b576a4709495b384b39083b253425365b260b2b73243b140519541502194b064b043b0b69076907490649091302130321073b891b521b5709490b380b3b25361b260b2b73240515341b031503194b0b69074902130321043b521b5738585b3b25354b153b143b150b1b0514051502121303210) = box23832_7_gram4_run64 :=
  run_from_eq row23832Orientation.signs 32 57 0x428784a674a6a87576a4a584a87482b3b253a56275328491a5416541423194b064b0b69074906490619091302130321085b953b997b876b873b874a6a27621b576a4709495b384b39083b253425365b260b2b73243b140519541502194b064b043b0b69076907490649091302130321073b891b521b5709490b380b3b25361b260b2b73240515341b031503194b0b69074902130321043b521b5738585b3b25354b153b143b150b1b0514051502121303210 box23832_7_gram4_run0_eq (run_from_eq row23832Orientation.signs 32 25 0x428784a674a6a87576a4a584a87482b3b253a56275328491a5416541423194b064b0b69074906490619091302130321085b953b997b876b873b874a6a27621b576a4709495b384b39083b253425365b260b2b73243b140519541502194b064b043b0b69076907490649091302130321073b8 box23832_7_gram4_run32_eq (box23832_7_gram4_run64_eq))

def box23832_7_gram4 : Tree 12 := .close 89 0x428784a674a6a87576a4a584a87482b3b253a56275328491a5416541423194b064b0b69074906490619091302130321085b953b997b876b873b874a6a27621b576a4709495b384b39083b253425365b260b2b73243b140519541502194b064b043b0b69076907490649091302130321073b891b521b5709490b380b3b25361b260b2b73240515341b031503194b0b69074902130321043b521b5738585b3b25354b153b143b150b1b0514051502121303210
private theorem box23832_7_gram4_checked : box23832_7_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box23832_7_gram4_run (by decide +kernel)

private def box23832_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_7_gram3_right.bind (run row23832Orientation.signs 32 0x428774a676a4425332b07490649076b864a774a676a4709482b3b783b25360b2b73294b064b032b0b69076907490649073b87385709494b384b390837453b25360b2b732845143514051534132b0b690738585b390b380b3b25360b254b153b143b150b1b051b0313210))).map Grid.toRows)
private def box23832_7_gram5_run0 : Option (Grid 12) := box23832_7_gram5_run0Rows.map Grid.ofRows
private theorem box23832_7_gram5_run0_eq : (box23832_7_gram3_right.bind (run row23832Orientation.signs 32 0x428774a676a4425332b07490649076b864a774a676a4709482b3b783b25360b2b73294b064b032b0b69076907490649073b87385709494b384b390837453b25360b2b732845143514051534132b0b690738585b390b380b3b25360b254b153b143b150b1b051b0313210)) = box23832_7_gram5_run0 := by decide +kernel

private def box23832_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_7_gram5_run0.bind (run row23832Orientation.signs 21 0x428774a676a4425332b07490649076b864a774a676a4709482b3b783b25360b2b73294b064b032b0b690))).map Grid.toRows)
private def box23832_7_gram5_run32 : Option (Grid 12) := box23832_7_gram5_run32Rows.map Grid.ofRows
private theorem box23832_7_gram5_run32_eq : (box23832_7_gram5_run0.bind (run row23832Orientation.signs 21 0x428774a676a4425332b07490649076b864a774a676a4709482b3b783b25360b2b73294b064b032b0b690)) = box23832_7_gram5_run32 := by decide +kernel

private theorem box23832_7_gram5_run : box23832_7_gram3_right.bind (run row23832Orientation.signs 53 0x428774a676a4425332b07490649076b864a774a676a4709482b3b783b25360b2b73294b064b032b0b69076907490649073b87385709494b384b390837453b25360b2b732845143514051534132b0b690738585b390b380b3b25360b254b153b143b150b1b051b0313210) = box23832_7_gram5_run32 :=
  run_from_eq row23832Orientation.signs 32 21 0x428774a676a4425332b07490649076b864a774a676a4709482b3b783b25360b2b73294b064b032b0b69076907490649073b87385709494b384b390837453b25360b2b732845143514051534132b0b690738585b390b380b3b25360b254b153b143b150b1b051b0313210 box23832_7_gram5_run0_eq (box23832_7_gram5_run32_eq)

def box23832_7_gram5 : Tree 12 := .close 53 0x428774a676a4425332b07490649076b864a774a676a4709482b3b783b25360b2b73294b064b032b0b69076907490649073b87385709494b384b390837453b25360b2b732845143514051534132b0b690738585b390b380b3b25360b254b153b143b150b1b051b0313210
private theorem box23832_7_gram5_checked : box23832_7_gram5.checkToFrom row23832Orientation.signs (fun _ => false) box23832_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box23832_7_gram5_run (by decide +kernel)

def box23832_7_gram3 : Tree 12 := .split 12 0x21b5b2532130321021b5b253b6902130321021b554b1b051 1 11 (130329240035875) box23832_7_gram4 box23832_7_gram5
private theorem box23832_7_gram3_checked : box23832_7_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box23832_7_gram3_run box23832_7_gram3_left_eq box23832_7_gram3_right_eq box23832_7_gram4_checked box23832_7_gram5_checked

private def box23832_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_7_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_7_gram6_run0 : Option (Grid 12) := box23832_7_gram6_run0Rows.map Grid.ofRows
private theorem box23832_7_gram6_run0_eq : (box23832_7_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_7_gram6_run0 := by decide +kernel

private theorem box23832_7_gram6_run : box23832_7_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_7_gram6_run0 :=
  box23832_7_gram6_run0_eq

def box23832_7_gram6 : Tree 12 := .close 1 0xb031
private theorem box23832_7_gram6_checked : box23832_7_gram6.checkToFrom row23832Orientation.signs (fun _ => false) box23832_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_7_gram6_run (by decide +kernel)

def box23832_7_gram2 : Tree 12 := .split 3 0xb08380b3b051 1 11 (142308213184204) box23832_7_gram3 box23832_7_gram6
private theorem box23832_7_gram2_checked : box23832_7_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_7_gram2_run box23832_7_gram2_left_eq box23832_7_gram2_right_eq box23832_7_gram3_checked box23832_7_gram6_checked

def box23832_7_gram0 : Tree 12 := .split 19 0x21303210b2532153321021538051502121303210215321303210b198b0932153614021303210 1 11 (118350266887546) box23832_7_gram1 box23832_7_gram2
private theorem box23832_7_gram0_checked : box23832_7_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_7_start = true :=
  Tree.checkToFrom_split_eq box23832_7_gram0_run box23832_7_gram0_left_eq box23832_7_gram0_right_eq box23832_7_gram1_checked box23832_7_gram2_checked

def box23832_7 : CoherenceTree 12 := .box box23832_7_gram0

theorem box23832_7_checked : box23832_7.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23832_7_gram0)
    box23832_7_start_eq box23832_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
