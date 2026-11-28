module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26719 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26719_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26719Pattern row26719Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box26719_5_start : Option (Grid 12) := box26719_5_startRows.map Grid.ofRows
private theorem box26719_5_start_eq : (some (angleStart row26719Pattern row26719Cuts (206743370393976, 207112806300908))) = box26719_5_start := by decide +kernel

private def box26719_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_5_start.bind (run row26719Orientation.signs 14 0x9184b083925382303210b384b49898b4904380437081804185312150))).map Grid.toRows)
private def box26719_5_gram0_run0 : Option (Grid 12) := box26719_5_gram0_run0Rows.map Grid.ofRows
private theorem box26719_5_gram0_run0_eq : (box26719_5_start.bind (run row26719Orientation.signs 14 0x9184b083925382303210b384b49898b4904380437081804185312150)) = box26719_5_gram0_run0 := by decide +kernel

private theorem box26719_5_gram0_run : box26719_5_start.bind (run row26719Orientation.signs 14 0x9184b083925382303210b384b49898b4904380437081804185312150) = box26719_5_gram0_run0 :=
  box26719_5_gram0_run0_eq

private def box26719_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_5_gram0_run0 0 0 4 7 (-99258638451531) false).map Grid.toRows)
private def box26719_5_gram0_left : Option (Grid 12) := box26719_5_gram0_leftRows.map Grid.ofRows
private theorem box26719_5_gram0_left_eq : splitChild? row26719Orientation.signs box26719_5_gram0_run0 0 0 4 7 (-99258638451531) false = box26719_5_gram0_left := by decide +kernel

private def box26719_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_5_gram0_run0 0 0 4 7 (-99258638451531) true).map Grid.toRows)
private def box26719_5_gram0_right : Option (Grid 12) := box26719_5_gram0_rightRows.map Grid.ofRows
private theorem box26719_5_gram0_right_eq : splitChild? row26719Orientation.signs box26719_5_gram0_run0 0 0 4 7 (-99258638451531) true = box26719_5_gram0_right := by decide +kernel

private def box26719_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_5_gram0_left.bind (run row26719Orientation.signs 21 0x324032104297928182413241423121808230321091743241748071802180827470814297719474808740))).map Grid.toRows)
private def box26719_5_gram1_run0 : Option (Grid 12) := box26719_5_gram1_run0Rows.map Grid.ofRows
private theorem box26719_5_gram1_run0_eq : (box26719_5_gram0_left.bind (run row26719Orientation.signs 21 0x324032104297928182413241423121808230321091743241748071802180827470814297719474808740)) = box26719_5_gram1_run0 := by decide +kernel

private theorem box26719_5_gram1_run : box26719_5_gram0_left.bind (run row26719Orientation.signs 21 0x324032104297928182413241423121808230321091743241748071802180827470814297719474808740) = box26719_5_gram1_run0 :=
  box26719_5_gram1_run0_eq

def box26719_5_gram1 : Tree 12 := .close 21 0x324032104297928182413241423121808230321091743241748071802180827470814297719474808740
private theorem box26719_5_gram1_checked : box26719_5_gram1.checkToFrom row26719Orientation.signs (fun _ => false) box26719_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box26719_5_gram1_run (by decide +kernel)

private theorem box26719_5_gram2_run : box26719_5_gram0_right.bind (run row26719Orientation.signs 0 0x0) = box26719_5_gram0_right :=
  run_from_zero row26719Orientation.signs 0 box26719_5_gram0_right

private def box26719_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_5_gram0_right 0 0 0 7 (96131880347836) false).map Grid.toRows)
private def box26719_5_gram2_left : Option (Grid 12) := box26719_5_gram2_leftRows.map Grid.ofRows
private theorem box26719_5_gram2_left_eq : splitChild? row26719Orientation.signs box26719_5_gram0_right 0 0 0 7 (96131880347836) false = box26719_5_gram2_left := by decide +kernel

private def box26719_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_5_gram0_right 0 0 0 7 (96131880347836) true).map Grid.toRows)
private def box26719_5_gram2_right : Option (Grid 12) := box26719_5_gram2_rightRows.map Grid.ofRows
private theorem box26719_5_gram2_right_eq : splitChild? row26719Orientation.signs box26719_5_gram0_right 0 0 0 7 (96131880347836) true = box26719_5_gram2_right := by decide +kernel

private def box26719_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_5_gram2_left.bind (run row26719Orientation.signs 32 0x80b5b094908298b1b08150818521b580b480b18091802180984085b782b790b4b083b1439072b152b532874087203210b287b175b384b1849253b0827082b352823187215321b580b4807180218082307120321085b7b287b593b08250818231852153215021328021808230321082b7218082708740))).map Grid.toRows)
private def box26719_5_gram3_run0 : Option (Grid 12) := box26719_5_gram3_run0Rows.map Grid.ofRows
private theorem box26719_5_gram3_run0_eq : (box26719_5_gram2_left.bind (run row26719Orientation.signs 32 0x80b5b094908298b1b08150818521b580b480b18091802180984085b782b790b4b083b1439072b152b532874087203210b287b175b384b1849253b0827082b352823187215321b580b4807180218082307120321085b7b287b593b08250818231852153215021328021808230321082b7218082708740)) = box26719_5_gram3_run0 := by decide +kernel

private def box26719_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_5_gram3_run0.bind (run row26719Orientation.signs 27 0x80b5b094908298b1b08150818521b580b480b18091802180984085b782b790b4b083b1439072b152b532874087203210b287b175b384))).map Grid.toRows)
private def box26719_5_gram3_run32 : Option (Grid 12) := box26719_5_gram3_run32Rows.map Grid.ofRows
private theorem box26719_5_gram3_run32_eq : (box26719_5_gram3_run0.bind (run row26719Orientation.signs 27 0x80b5b094908298b1b08150818521b580b480b18091802180984085b782b790b4b083b1439072b152b532874087203210b287b175b384)) = box26719_5_gram3_run32 := by decide +kernel

private theorem box26719_5_gram3_run : box26719_5_gram2_left.bind (run row26719Orientation.signs 59 0x80b5b094908298b1b08150818521b580b480b18091802180984085b782b790b4b083b1439072b152b532874087203210b287b175b384b1849253b0827082b352823187215321b580b4807180218082307120321085b7b287b593b08250818231852153215021328021808230321082b7218082708740) = box26719_5_gram3_run32 :=
  run_from_eq row26719Orientation.signs 32 27 0x80b5b094908298b1b08150818521b580b480b18091802180984085b782b790b4b083b1439072b152b532874087203210b287b175b384b1849253b0827082b352823187215321b580b4807180218082307120321085b7b287b593b08250818231852153215021328021808230321082b7218082708740 box26719_5_gram3_run0_eq (box26719_5_gram3_run32_eq)

def box26719_5_gram3 : Tree 12 := .close 59 0x80b5b094908298b1b08150818521b580b480b18091802180984085b782b790b4b083b1439072b152b532874087203210b287b175b384b1849253b0827082b352823187215321b580b4807180218082307120321085b7b287b593b08250818231852153215021328021808230321082b7218082708740
private theorem box26719_5_gram3_checked : box26719_5_gram3.checkToFrom row26719Orientation.signs (fun _ => false) box26719_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box26719_5_gram3_run (by decide +kernel)

private def box26719_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_5_gram2_right.bind (run row26719Orientation.signs 4 0xb9809840b0729072))).map Grid.toRows)
private def box26719_5_gram4_run0 : Option (Grid 12) := box26719_5_gram4_run0Rows.map Grid.ofRows
private theorem box26719_5_gram4_run0_eq : (box26719_5_gram2_right.bind (run row26719Orientation.signs 4 0xb9809840b0729072)) = box26719_5_gram4_run0 := by decide +kernel

private theorem box26719_5_gram4_run : box26719_5_gram2_right.bind (run row26719Orientation.signs 4 0xb9809840b0729072) = box26719_5_gram4_run0 :=
  box26719_5_gram4_run0_eq

def box26719_5_gram4 : Tree 12 := .close 4 0xb9809840b0729072
private theorem box26719_5_gram4_checked : box26719_5_gram4.checkToFrom row26719Orientation.signs (fun _ => false) box26719_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box26719_5_gram4_run (by decide +kernel)

def box26719_5_gram2 : Tree 12 := .split 0 0x0 0 7 (96131880347836) box26719_5_gram3 box26719_5_gram4
private theorem box26719_5_gram2_checked : box26719_5_gram2.checkToFrom row26719Orientation.signs (fun _ => false) box26719_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26719_5_gram2_run box26719_5_gram2_left_eq box26719_5_gram2_right_eq box26719_5_gram3_checked box26719_5_gram4_checked

def box26719_5_gram0 : Tree 12 := .split 14 0x9184b083925382303210b384b49898b4904380437081804185312150 4 7 (-99258638451531) box26719_5_gram1 box26719_5_gram2
private theorem box26719_5_gram0_checked : box26719_5_gram0.checkToFrom row26719Orientation.signs (fun _ => false) box26719_5_start = true :=
  Tree.checkToFrom_split_eq box26719_5_gram0_run box26719_5_gram0_left_eq box26719_5_gram0_right_eq box26719_5_gram1_checked box26719_5_gram2_checked

def box26719_5 : CoherenceTree 12 := .box box26719_5_gram0

theorem box26719_5_checked : box26719_5.withAngles row26719Pattern row26719Orientation.signs row26719Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26719Pattern) (s := row26719Orientation.signs) (cuts := row26719Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26719_5_gram0)
    box26719_5_start_eq box26719_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
