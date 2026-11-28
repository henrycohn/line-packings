module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27823 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27823_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27823Pattern row27823Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27823_0_start : Option (Grid 12) := box27823_0_startRows.map Grid.ofRows
private theorem box27823_0_start_eq : (some (angleStart row27823Pattern row27823Cuts (203787883138514, 204157319045446))) = box27823_0_start := by decide +kernel

private def box27823_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_start.bind (run row27823Orientation.signs 10 0x3210215050212150b1a892b5b352b15261529140))).map Grid.toRows)
private def box27823_0_gram0_run0 : Option (Grid 12) := box27823_0_gram0_run0Rows.map Grid.ofRows
private theorem box27823_0_gram0_run0_eq : (box27823_0_start.bind (run row27823Orientation.signs 10 0x3210215050212150b1a892b5b352b15261529140)) = box27823_0_gram0_run0 := by decide +kernel

private theorem box27823_0_gram0_run : box27823_0_start.bind (run row27823Orientation.signs 10 0x3210215050212150b1a892b5b352b15261529140) = box27823_0_gram0_run0 :=
  box27823_0_gram0_run0_eq

private def box27823_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram0_run0 0 0 3 11 (-101799899968147) false).map Grid.toRows)
private def box27823_0_gram0_left : Option (Grid 12) := box27823_0_gram0_leftRows.map Grid.ofRows
private theorem box27823_0_gram0_left_eq : splitChild? row27823Orientation.signs box27823_0_gram0_run0 0 0 3 11 (-101799899968147) false = box27823_0_gram0_left := by decide +kernel

private def box27823_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram0_run0 0 0 3 11 (-101799899968147) true).map Grid.toRows)
private def box27823_0_gram0_right : Option (Grid 12) := box27823_0_gram0_rightRows.map Grid.ofRows
private theorem box27823_0_gram0_right_eq : splitChild? row27823Orientation.signs box27823_0_gram0_run0 0 0 3 11 (-101799899968147) true = box27823_0_gram0_right := by decide +kernel

private def box27823_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram0_left.bind (run row27823Orientation.signs 5 0xa38743b973b8b183b753))).map Grid.toRows)
private def box27823_0_gram1_run0 : Option (Grid 12) := box27823_0_gram1_run0Rows.map Grid.ofRows
private theorem box27823_0_gram1_run0_eq : (box27823_0_gram0_left.bind (run row27823Orientation.signs 5 0xa38743b973b8b183b753)) = box27823_0_gram1_run0 := by decide +kernel

private theorem box27823_0_gram1_run : box27823_0_gram0_left.bind (run row27823Orientation.signs 5 0xa38743b973b8b183b753) = box27823_0_gram1_run0 :=
  box27823_0_gram1_run0_eq

private def box27823_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram1_run0 0 0 1 11 (89328871801601) false).map Grid.toRows)
private def box27823_0_gram1_left : Option (Grid 12) := box27823_0_gram1_leftRows.map Grid.ofRows
private theorem box27823_0_gram1_left_eq : splitChild? row27823Orientation.signs box27823_0_gram1_run0 0 0 1 11 (89328871801601) false = box27823_0_gram1_left := by decide +kernel

private def box27823_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram1_run0 0 0 1 11 (89328871801601) true).map Grid.toRows)
private def box27823_0_gram1_right : Option (Grid 12) := box27823_0_gram1_rightRows.map Grid.ofRows
private theorem box27823_0_gram1_right_eq : splitChild? row27823Orientation.signs box27823_0_gram1_run0 0 0 1 11 (89328871801601) true = box27823_0_gram1_right := by decide +kernel

private theorem box27823_0_gram2_run : box27823_0_gram1_left.bind (run row27823Orientation.signs 0 0x0) = box27823_0_gram1_left :=
  run_from_zero row27823Orientation.signs 0 box27823_0_gram1_left

private def box27823_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram1_left 0 0 3 11 (-145894910915265) false).map Grid.toRows)
private def box27823_0_gram2_left : Option (Grid 12) := box27823_0_gram2_leftRows.map Grid.ofRows
private theorem box27823_0_gram2_left_eq : splitChild? row27823Orientation.signs box27823_0_gram1_left 0 0 3 11 (-145894910915265) false = box27823_0_gram2_left := by decide +kernel

private def box27823_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram1_left 0 0 3 11 (-145894910915265) true).map Grid.toRows)
private def box27823_0_gram2_right : Option (Grid 12) := box27823_0_gram2_rightRows.map Grid.ofRows
private theorem box27823_0_gram2_right_eq : splitChild? row27823Orientation.signs box27823_0_gram1_left 0 0 3 11 (-145894910915265) true = box27823_0_gram2_right := by decide +kernel

private def box27823_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram2_left.bind (run row27823Orientation.signs 29 0x312032a7a394a953a253a387a57373b8a387a394a9b4b783b341b49073b8b783b083b073807373b8b783b341b431403143b973b8b493b75343b1))).map Grid.toRows)
private def box27823_0_gram3_run0 : Option (Grid 12) := box27823_0_gram3_run0Rows.map Grid.ofRows
private theorem box27823_0_gram3_run0_eq : (box27823_0_gram2_left.bind (run row27823Orientation.signs 29 0x312032a7a394a953a253a387a57373b8a387a394a9b4b783b341b49073b8b783b083b073807373b8b783b341b431403143b973b8b493b75343b1)) = box27823_0_gram3_run0 := by decide +kernel

private theorem box27823_0_gram3_run : box27823_0_gram2_left.bind (run row27823Orientation.signs 29 0x312032a7a394a953a253a387a57373b8a387a394a9b4b783b341b49073b8b783b083b073807373b8b783b341b431403143b973b8b493b75343b1) = box27823_0_gram3_run0 :=
  box27823_0_gram3_run0_eq

def box27823_0_gram3 : Tree 12 := .close 29 0x312032a7a394a953a253a387a57373b8a387a394a9b4b783b341b49073b8b783b083b073807373b8b783b341b431403143b973b8b493b75343b1
private theorem box27823_0_gram3_checked : box27823_0_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_0_gram3_run (by decide +kernel)

private theorem box27823_0_gram4_run : box27823_0_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_0_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_0_gram2_right

private def box27823_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram2_right 0 0 1 11 (53429842825013) false).map Grid.toRows)
private def box27823_0_gram4_left : Option (Grid 12) := box27823_0_gram4_leftRows.map Grid.ofRows
private theorem box27823_0_gram4_left_eq : splitChild? row27823Orientation.signs box27823_0_gram2_right 0 0 1 11 (53429842825013) false = box27823_0_gram4_left := by decide +kernel

private def box27823_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram2_right 0 0 1 11 (53429842825013) true).map Grid.toRows)
private def box27823_0_gram4_right : Option (Grid 12) := box27823_0_gram4_rightRows.map Grid.ofRows
private theorem box27823_0_gram4_right_eq : splitChild? row27823Orientation.signs box27823_0_gram2_right 0 0 1 11 (53429842825013) true = box27823_0_gram4_right := by decide +kernel

private def box27823_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram4_left.bind (run row27823Orientation.signs 8 0x425154909253b2515021321021b584b1))).map Grid.toRows)
private def box27823_0_gram5_run0 : Option (Grid 12) := box27823_0_gram5_run0Rows.map Grid.ofRows
private theorem box27823_0_gram5_run0_eq : (box27823_0_gram4_left.bind (run row27823Orientation.signs 8 0x425154909253b2515021321021b584b1)) = box27823_0_gram5_run0 := by decide +kernel

private theorem box27823_0_gram5_run : box27823_0_gram4_left.bind (run row27823Orientation.signs 8 0x425154909253b2515021321021b584b1) = box27823_0_gram5_run0 :=
  box27823_0_gram5_run0_eq

private def box27823_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram5_run0 0 0 3 11 (-123847405441706) false).map Grid.toRows)
private def box27823_0_gram5_left : Option (Grid 12) := box27823_0_gram5_leftRows.map Grid.ofRows
private theorem box27823_0_gram5_left_eq : splitChild? row27823Orientation.signs box27823_0_gram5_run0 0 0 3 11 (-123847405441706) false = box27823_0_gram5_left := by decide +kernel

private def box27823_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram5_run0 0 0 3 11 (-123847405441706) true).map Grid.toRows)
private def box27823_0_gram5_right : Option (Grid 12) := box27823_0_gram5_rightRows.map Grid.ofRows
private theorem box27823_0_gram5_right_eq : splitChild? row27823Orientation.signs box27823_0_gram5_run0 0 0 3 11 (-123847405441706) true = box27823_0_gram5_right := by decide +kernel

private def box27823_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram5_left.bind (run row27823Orientation.signs 8 0xb0838093975343b997b873b898b3b753))).map Grid.toRows)
private def box27823_0_gram6_run0 : Option (Grid 12) := box27823_0_gram6_run0Rows.map Grid.ofRows
private theorem box27823_0_gram6_run0_eq : (box27823_0_gram5_left.bind (run row27823Orientation.signs 8 0xb0838093975343b997b873b898b3b753)) = box27823_0_gram6_run0 := by decide +kernel

private theorem box27823_0_gram6_run : box27823_0_gram5_left.bind (run row27823Orientation.signs 8 0xb0838093975343b997b873b898b3b753) = box27823_0_gram6_run0 :=
  box27823_0_gram6_run0_eq

private def box27823_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram6_run0 0 0 1 11 (35480328336719) false).map Grid.toRows)
private def box27823_0_gram6_left : Option (Grid 12) := box27823_0_gram6_leftRows.map Grid.ofRows
private theorem box27823_0_gram6_left_eq : splitChild? row27823Orientation.signs box27823_0_gram6_run0 0 0 1 11 (35480328336719) false = box27823_0_gram6_left := by decide +kernel

private def box27823_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram6_run0 0 0 1 11 (35480328336719) true).map Grid.toRows)
private def box27823_0_gram6_right : Option (Grid 12) := box27823_0_gram6_rightRows.map Grid.ofRows
private theorem box27823_0_gram6_right_eq : splitChild? row27823Orientation.signs box27823_0_gram6_run0 0 0 1 11 (35480328336719) true = box27823_0_gram6_right := by decide +kernel

private def box27823_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram6_left.bind (run row27823Orientation.signs 17 0x42a7745343b142b1a281b25121b0b490749054905310709554b150b1b251b051b031))).map Grid.toRows)
private def box27823_0_gram7_run0 : Option (Grid 12) := box27823_0_gram7_run0Rows.map Grid.ofRows
private theorem box27823_0_gram7_run0_eq : (box27823_0_gram6_left.bind (run row27823Orientation.signs 17 0x42a7745343b142b1a281b25121b0b490749054905310709554b150b1b251b051b031)) = box27823_0_gram7_run0 := by decide +kernel

private theorem box27823_0_gram7_run : box27823_0_gram6_left.bind (run row27823Orientation.signs 17 0x42a7745343b142b1a281b25121b0b490749054905310709554b150b1b251b051b031) = box27823_0_gram7_run0 :=
  box27823_0_gram7_run0_eq

def box27823_0_gram7 : Tree 12 := .close 17 0x42a7745343b142b1a281b25121b0b490749054905310709554b150b1b251b051b031
private theorem box27823_0_gram7_checked : box27823_0_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_0_gram7_run (by decide +kernel)

private def box27823_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram6_right.bind (run row27823Orientation.signs 13 0x642042b660b44231b03164a8b4938493b08384b143b180b1b031))).map Grid.toRows)
private def box27823_0_gram8_run0 : Option (Grid 12) := box27823_0_gram8_run0Rows.map Grid.ofRows
private theorem box27823_0_gram8_run0_eq : (box27823_0_gram6_right.bind (run row27823Orientation.signs 13 0x642042b660b44231b03164a8b4938493b08384b143b180b1b031)) = box27823_0_gram8_run0 := by decide +kernel

private theorem box27823_0_gram8_run : box27823_0_gram6_right.bind (run row27823Orientation.signs 13 0x642042b660b44231b03164a8b4938493b08384b143b180b1b031) = box27823_0_gram8_run0 :=
  box27823_0_gram8_run0_eq

def box27823_0_gram8 : Tree 12 := .close 13 0x642042b660b44231b03164a8b4938493b08384b143b180b1b031
private theorem box27823_0_gram8_checked : box27823_0_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram8_run (by decide +kernel)

def box27823_0_gram6 : Tree 12 := .split 8 0xb0838093975343b997b873b898b3b753 1 11 (35480328336719) box27823_0_gram7 box27823_0_gram8
private theorem box27823_0_gram6_checked : box27823_0_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram6_run box27823_0_gram6_left_eq box27823_0_gram6_right_eq box27823_0_gram7_checked box27823_0_gram8_checked

private def box27823_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram5_right.bind (run row27823Orientation.signs 32 0xa094a953a062a352a5b160b1ba81a381a281b05161a8a184819391528490925380b132108193915282b161b021b0b0318193b083a19491b38493809391b898b3))).map Grid.toRows)
private def box27823_0_gram9_run0 : Option (Grid 12) := box27823_0_gram9_run0Rows.map Grid.ofRows
private theorem box27823_0_gram9_run0_eq : (box27823_0_gram5_right.bind (run row27823Orientation.signs 32 0xa094a953a062a352a5b160b1ba81a381a281b05161a8a184819391528490925380b132108193915282b161b021b0b0318193b083a19491b38493809391b898b3)) = box27823_0_gram9_run0 := by decide +kernel

private theorem box27823_0_gram9_run : box27823_0_gram5_right.bind (run row27823Orientation.signs 32 0xa094a953a062a352a5b160b1ba81a381a281b05161a8a184819391528490925380b132108193915282b161b021b0b0318193b083a19491b38493809391b898b3) = box27823_0_gram9_run0 :=
  box27823_0_gram9_run0_eq

def box27823_0_gram9 : Tree 12 := .close 32 0xa094a953a062a352a5b160b1ba81a381a281b05161a8a184819391528490925380b132108193915282b161b021b0b0318193b083a19491b38493809391b898b3
private theorem box27823_0_gram9_checked : box27823_0_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram9_run (by decide +kernel)

def box27823_0_gram5 : Tree 12 := .split 8 0x425154909253b2515021321021b584b1 3 11 (-123847405441706) box27823_0_gram6 box27823_0_gram9
private theorem box27823_0_gram5_checked : box27823_0_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram5_run box27823_0_gram5_left_eq box27823_0_gram5_right_eq box27823_0_gram6_checked box27823_0_gram9_checked

private def box27823_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram4_right.bind (run row27823Orientation.signs 4 0x84b143b1b041b031))).map Grid.toRows)
private def box27823_0_gram10_run0 : Option (Grid 12) := box27823_0_gram10_run0Rows.map Grid.ofRows
private theorem box27823_0_gram10_run0_eq : (box27823_0_gram4_right.bind (run row27823Orientation.signs 4 0x84b143b1b041b031)) = box27823_0_gram10_run0 := by decide +kernel

private theorem box27823_0_gram10_run : box27823_0_gram4_right.bind (run row27823Orientation.signs 4 0x84b143b1b041b031) = box27823_0_gram10_run0 :=
  box27823_0_gram10_run0_eq

private def box27823_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram10_run0 0 0 3 11 (-123847405441706) false).map Grid.toRows)
private def box27823_0_gram10_left : Option (Grid 12) := box27823_0_gram10_leftRows.map Grid.ofRows
private theorem box27823_0_gram10_left_eq : splitChild? row27823Orientation.signs box27823_0_gram10_run0 0 0 3 11 (-123847405441706) false = box27823_0_gram10_left := by decide +kernel

private def box27823_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram10_run0 0 0 3 11 (-123847405441706) true).map Grid.toRows)
private def box27823_0_gram10_right : Option (Grid 12) := box27823_0_gram10_rightRows.map Grid.ofRows
private theorem box27823_0_gram10_right_eq : splitChild? row27823Orientation.signs box27823_0_gram10_run0 0 0 3 11 (-123847405441706) true = box27823_0_gram10_right := by decide +kernel

private def box27823_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram10_left.bind (run row27823Orientation.signs 17 0x312032a7a394a981a2818295a1848593849343b973b892b698b391b3b753b25343b1))).map Grid.toRows)
private def box27823_0_gram11_run0 : Option (Grid 12) := box27823_0_gram11_run0Rows.map Grid.ofRows
private theorem box27823_0_gram11_run0_eq : (box27823_0_gram10_left.bind (run row27823Orientation.signs 17 0x312032a7a394a981a2818295a1848593849343b973b892b698b391b3b753b25343b1)) = box27823_0_gram11_run0 := by decide +kernel

private theorem box27823_0_gram11_run : box27823_0_gram10_left.bind (run row27823Orientation.signs 17 0x312032a7a394a981a2818295a1848593849343b973b892b698b391b3b753b25343b1) = box27823_0_gram11_run0 :=
  box27823_0_gram11_run0_eq

def box27823_0_gram11 : Tree 12 := .close 17 0x312032a7a394a981a2818295a1848593849343b973b892b698b391b3b753b25343b1
private theorem box27823_0_gram11_checked : box27823_0_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27823_0_gram11_run (by decide +kernel)

private def box27823_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram10_right.bind (run row27823Orientation.signs 23 0xb08380a6a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493))).map Grid.toRows)
private def box27823_0_gram12_run0 : Option (Grid 12) := box27823_0_gram12_run0Rows.map Grid.ofRows
private theorem box27823_0_gram12_run0_eq : (box27823_0_gram10_right.bind (run row27823Orientation.signs 23 0xb08380a6a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493)) = box27823_0_gram12_run0 := by decide +kernel

private theorem box27823_0_gram12_run : box27823_0_gram10_right.bind (run row27823Orientation.signs 23 0xb08380a6a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493) = box27823_0_gram12_run0 :=
  box27823_0_gram12_run0_eq

private def box27823_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram12_run0 0 0 1 11 (71379357313307) false).map Grid.toRows)
private def box27823_0_gram12_left : Option (Grid 12) := box27823_0_gram12_leftRows.map Grid.ofRows
private theorem box27823_0_gram12_left_eq : splitChild? row27823Orientation.signs box27823_0_gram12_run0 0 0 1 11 (71379357313307) false = box27823_0_gram12_left := by decide +kernel

private def box27823_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram12_run0 0 0 1 11 (71379357313307) true).map Grid.toRows)
private def box27823_0_gram12_right : Option (Grid 12) := box27823_0_gram12_rightRows.map Grid.ofRows
private theorem box27823_0_gram12_right_eq : splitChild? row27823Orientation.signs box27823_0_gram12_run0 0 0 1 11 (71379357313307) true = box27823_0_gram12_right := by decide +kernel

private def box27823_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram12_left.bind (run row27823Orientation.signs 7 0xa062a28121b0b2a660b4ba81b031))).map Grid.toRows)
private def box27823_0_gram13_run0 : Option (Grid 12) := box27823_0_gram13_run0Rows.map Grid.ofRows
private theorem box27823_0_gram13_run0_eq : (box27823_0_gram12_left.bind (run row27823Orientation.signs 7 0xa062a28121b0b2a660b4ba81b031)) = box27823_0_gram13_run0 := by decide +kernel

private theorem box27823_0_gram13_run : box27823_0_gram12_left.bind (run row27823Orientation.signs 7 0xa062a28121b0b2a660b4ba81b031) = box27823_0_gram13_run0 :=
  box27823_0_gram13_run0_eq

def box27823_0_gram13 : Tree 12 := .close 7 0xa062a28121b0b2a660b4ba81b031
private theorem box27823_0_gram13_checked : box27823_0_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27823_0_gram13_run (by decide +kernel)

private def box27823_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram12_right.bind (run row27823Orientation.signs 10 0xa0949083a06280a1a2814031a184849384b143b1))).map Grid.toRows)
private def box27823_0_gram14_run0 : Option (Grid 12) := box27823_0_gram14_run0Rows.map Grid.ofRows
private theorem box27823_0_gram14_run0_eq : (box27823_0_gram12_right.bind (run row27823Orientation.signs 10 0xa0949083a06280a1a2814031a184849384b143b1)) = box27823_0_gram14_run0 := by decide +kernel

private theorem box27823_0_gram14_run : box27823_0_gram12_right.bind (run row27823Orientation.signs 10 0xa0949083a06280a1a2814031a184849384b143b1) = box27823_0_gram14_run0 :=
  box27823_0_gram14_run0_eq

def box27823_0_gram14 : Tree 12 := .close 10 0xa0949083a06280a1a2814031a184849384b143b1
private theorem box27823_0_gram14_checked : box27823_0_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram14_run (by decide +kernel)

def box27823_0_gram12 : Tree 12 := .split 23 0xb08380a6a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493 1 11 (71379357313307) box27823_0_gram13 box27823_0_gram14
private theorem box27823_0_gram12_checked : box27823_0_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box27823_0_gram12_run box27823_0_gram12_left_eq box27823_0_gram12_right_eq box27823_0_gram13_checked box27823_0_gram14_checked

def box27823_0_gram10 : Tree 12 := .split 4 0x84b143b1b041b031 3 11 (-123847405441706) box27823_0_gram11 box27823_0_gram12
private theorem box27823_0_gram10_checked : box27823_0_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_0_gram10_run box27823_0_gram10_left_eq box27823_0_gram10_right_eq box27823_0_gram11_checked box27823_0_gram12_checked

def box27823_0_gram4 : Tree 12 := .split 0 0x0 1 11 (53429842825013) box27823_0_gram5 box27823_0_gram10
private theorem box27823_0_gram4_checked : box27823_0_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_0_gram4_run box27823_0_gram4_left_eq box27823_0_gram4_right_eq box27823_0_gram5_checked box27823_0_gram10_checked

def box27823_0_gram2 : Tree 12 := .split 0 0x0 3 11 (-145894910915265) box27823_0_gram3 box27823_0_gram4
private theorem box27823_0_gram2_checked : box27823_0_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram2_run box27823_0_gram2_left_eq box27823_0_gram2_right_eq box27823_0_gram3_checked box27823_0_gram4_checked

private def box27823_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram1_right.bind (run row27823Orientation.signs 32 0xa094a983a062a2312130a310321021a7a372a062a281321021a782a660b4a394a094a184849384b1a981a281a041a18498b3b4938493b19398b19140b310a1866184b041403164a871b58493914398b184b143b1b031))).map Grid.toRows)
private def box27823_0_gram15_run0 : Option (Grid 12) := box27823_0_gram15_run0Rows.map Grid.ofRows
private theorem box27823_0_gram15_run0_eq : (box27823_0_gram1_right.bind (run row27823Orientation.signs 32 0xa094a983a062a2312130a310321021a7a372a062a281321021a782a660b4a394a094a184849384b1a981a281a041a18498b3b4938493b19398b19140b310a1866184b041403164a871b58493914398b184b143b1b031)) = box27823_0_gram15_run0 := by decide +kernel

private def box27823_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram15_run0.bind (run row27823Orientation.signs 11 0xa094a983a062a2312130a310321021a7a372a062a281))).map Grid.toRows)
private def box27823_0_gram15_run32 : Option (Grid 12) := box27823_0_gram15_run32Rows.map Grid.ofRows
private theorem box27823_0_gram15_run32_eq : (box27823_0_gram15_run0.bind (run row27823Orientation.signs 11 0xa094a983a062a2312130a310321021a7a372a062a281)) = box27823_0_gram15_run32 := by decide +kernel

private theorem box27823_0_gram15_run : box27823_0_gram1_right.bind (run row27823Orientation.signs 43 0xa094a983a062a2312130a310321021a7a372a062a281321021a782a660b4a394a094a184849384b1a981a281a041a18498b3b4938493b19398b19140b310a1866184b041403164a871b58493914398b184b143b1b031) = box27823_0_gram15_run32 :=
  run_from_eq row27823Orientation.signs 32 11 0xa094a983a062a2312130a310321021a7a372a062a281321021a782a660b4a394a094a184849384b1a981a281a041a18498b3b4938493b19398b19140b310a1866184b041403164a871b58493914398b184b143b1b031 box27823_0_gram15_run0_eq (box27823_0_gram15_run32_eq)

def box27823_0_gram15 : Tree 12 := .close 43 0xa094a983a062a2312130a310321021a7a372a062a281321021a782a660b4a394a094a184849384b1a981a281a041a18498b3b4938493b19398b19140b310a1866184b041403164a871b58493914398b184b143b1b031
private theorem box27823_0_gram15_checked : box27823_0_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram15_run (by decide +kernel)

def box27823_0_gram1 : Tree 12 := .split 5 0xa38743b973b8b183b753 1 11 (89328871801601) box27823_0_gram2 box27823_0_gram15
private theorem box27823_0_gram1_checked : box27823_0_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram1_run box27823_0_gram1_left_eq box27823_0_gram1_right_eq box27823_0_gram2_checked box27823_0_gram15_checked

private def box27823_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093))).map Grid.toRows)
private def box27823_0_gram16_run0 : Option (Grid 12) := box27823_0_gram16_run0Rows.map Grid.ofRows
private theorem box27823_0_gram16_run0_eq : (box27823_0_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093)) = box27823_0_gram16_run0 := by decide +kernel

private theorem box27823_0_gram16_run : box27823_0_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093) = box27823_0_gram16_run0 :=
  box27823_0_gram16_run0_eq

private def box27823_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram16_run0 0 0 1 11 (103982187516350) false).map Grid.toRows)
private def box27823_0_gram16_left : Option (Grid 12) := box27823_0_gram16_leftRows.map Grid.ofRows
private theorem box27823_0_gram16_left_eq : splitChild? row27823Orientation.signs box27823_0_gram16_run0 0 0 1 11 (103982187516350) false = box27823_0_gram16_left := by decide +kernel

private def box27823_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram16_run0 0 0 1 11 (103982187516350) true).map Grid.toRows)
private def box27823_0_gram16_right : Option (Grid 12) := box27823_0_gram16_rightRows.map Grid.ofRows
private theorem box27823_0_gram16_right_eq : splitChild? row27823Orientation.signs box27823_0_gram16_run0 0 0 1 11 (103982187516350) true = box27823_0_gram16_right := by decide +kernel

private theorem box27823_0_gram17_run : box27823_0_gram16_left.bind (run row27823Orientation.signs 0 0x0) = box27823_0_gram16_left :=
  run_from_zero row27823Orientation.signs 0 box27823_0_gram16_left

private def box27823_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram16_left 0 0 3 11 (-57704889021029) false).map Grid.toRows)
private def box27823_0_gram17_left : Option (Grid 12) := box27823_0_gram17_leftRows.map Grid.ofRows
private theorem box27823_0_gram17_left_eq : splitChild? row27823Orientation.signs box27823_0_gram16_left 0 0 3 11 (-57704889021029) false = box27823_0_gram17_left := by decide +kernel

private def box27823_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram16_left 0 0 3 11 (-57704889021029) true).map Grid.toRows)
private def box27823_0_gram17_right : Option (Grid 12) := box27823_0_gram17_rightRows.map Grid.ofRows
private theorem box27823_0_gram17_right_eq : splitChild? row27823Orientation.signs box27823_0_gram16_left 0 0 3 11 (-57704889021029) true = box27823_0_gram17_right := by decide +kernel

private def box27823_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram17_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_0_gram18_run0 : Option (Grid 12) := box27823_0_gram18_run0Rows.map Grid.ofRows
private theorem box27823_0_gram18_run0_eq : (box27823_0_gram17_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_0_gram18_run0 := by decide +kernel

private theorem box27823_0_gram18_run : box27823_0_gram17_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_0_gram18_run0 :=
  box27823_0_gram18_run0_eq

private def box27823_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram18_run0 0 0 1 11 (60756500682388) false).map Grid.toRows)
private def box27823_0_gram18_left : Option (Grid 12) := box27823_0_gram18_leftRows.map Grid.ofRows
private theorem box27823_0_gram18_left_eq : splitChild? row27823Orientation.signs box27823_0_gram18_run0 0 0 1 11 (60756500682388) false = box27823_0_gram18_left := by decide +kernel

private def box27823_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram18_run0 0 0 1 11 (60756500682388) true).map Grid.toRows)
private def box27823_0_gram18_right : Option (Grid 12) := box27823_0_gram18_rightRows.map Grid.ofRows
private theorem box27823_0_gram18_right_eq : splitChild? row27823Orientation.signs box27823_0_gram18_run0 0 0 1 11 (60756500682388) true = box27823_0_gram18_right := by decide +kernel

private def box27823_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram18_left.bind (run row27823Orientation.signs 32 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b99683b152605232b150b1b251b231b031502121306320321063b99683b152605232b150b1b251b231b03121306320321032b1b25121303210b15232b1b2512130b2103210605232b150b1b251b03121303210b15232b1b25121b0b210b251b051b031))).map Grid.toRows)
private def box27823_0_gram19_run0 : Option (Grid 12) := box27823_0_gram19_run0Rows.map Grid.ofRows
private theorem box27823_0_gram19_run0_eq : (box27823_0_gram18_left.bind (run row27823Orientation.signs 32 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b99683b152605232b150b1b251b231b031502121306320321063b99683b152605232b150b1b251b231b03121306320321032b1b25121303210b15232b1b2512130b2103210605232b150b1b251b03121303210b15232b1b25121b0b210b251b051b031)) = box27823_0_gram19_run0 := by decide +kernel

private def box27823_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram19_run0.bind (run row27823Orientation.signs 32 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b99683b152605232b150b1b251b231b031502121306320321063b99683b152605232b1))).map Grid.toRows)
private def box27823_0_gram19_run32 : Option (Grid 12) := box27823_0_gram19_run32Rows.map Grid.ofRows
private theorem box27823_0_gram19_run32_eq : (box27823_0_gram19_run0.bind (run row27823Orientation.signs 32 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b99683b152605232b150b1b251b231b031502121306320321063b99683b152605232b1)) = box27823_0_gram19_run32 := by decide +kernel

private def box27823_0_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram19_run32.bind (run row27823Orientation.signs 32 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9))).map Grid.toRows)
private def box27823_0_gram19_run64 : Option (Grid 12) := box27823_0_gram19_run64Rows.map Grid.ofRows
private theorem box27823_0_gram19_run64_eq : (box27823_0_gram19_run32.bind (run row27823Orientation.signs 32 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9)) = box27823_0_gram19_run64 := by decide +kernel

private def box27823_0_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram19_run64.bind (run row27823Orientation.signs 16 0x63b9329550212130321092b632959653925365b2b251b2312130632053103210))).map Grid.toRows)
private def box27823_0_gram19_run96 : Option (Grid 12) := box27823_0_gram19_run96Rows.map Grid.ofRows
private theorem box27823_0_gram19_run96_eq : (box27823_0_gram19_run64.bind (run row27823Orientation.signs 16 0x63b9329550212130321092b632959653925365b2b251b2312130632053103210)) = box27823_0_gram19_run96 := by decide +kernel

private theorem box27823_0_gram19_run : box27823_0_gram18_left.bind (run row27823Orientation.signs 112 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b99683b152605232b150b1b251b231b031502121306320321063b99683b152605232b150b1b251b231b03121306320321032b1b25121303210b15232b1b2512130b2103210605232b150b1b251b03121303210b15232b1b25121b0b210b251b051b031) = box27823_0_gram19_run96 :=
  run_from_eq row27823Orientation.signs 32 80 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b99683b152605232b150b1b251b231b031502121306320321063b99683b152605232b150b1b251b231b03121306320321032b1b25121303210b15232b1b2512130b2103210605232b150b1b251b03121303210b15232b1b25121b0b210b251b051b031 box27823_0_gram19_run0_eq (run_from_eq row27823Orientation.signs 32 48 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b99683b152605232b150b1b251b231b031502121306320321063b99683b152605232b1 box27823_0_gram19_run32_eq (run_from_eq row27823Orientation.signs 32 16 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9 box27823_0_gram19_run64_eq (box27823_0_gram19_run96_eq)))

private def box27823_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram19_run96 0 0 3 11 (-79752394494588) false).map Grid.toRows)
private def box27823_0_gram19_left : Option (Grid 12) := box27823_0_gram19_leftRows.map Grid.ofRows
private theorem box27823_0_gram19_left_eq : splitChild? row27823Orientation.signs box27823_0_gram19_run96 0 0 3 11 (-79752394494588) false = box27823_0_gram19_left := by decide +kernel

private def box27823_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram19_run96 0 0 3 11 (-79752394494588) true).map Grid.toRows)
private def box27823_0_gram19_right : Option (Grid 12) := box27823_0_gram19_rightRows.map Grid.ofRows
private theorem box27823_0_gram19_right_eq : splitChild? row27823Orientation.signs box27823_0_gram19_run96 0 0 3 11 (-79752394494588) true = box27823_0_gram19_right := by decide +kernel

private def box27823_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram19_left.bind (run row27823Orientation.signs 32 0x913292312130321032b992b6965365b291526532b261b2319231532161b021306320321063b932b961a892b6a19491b381b39653925365b291b2b1529152605250b1b251b051b231b03150212130632053103210))).map Grid.toRows)
private def box27823_0_gram20_run0 : Option (Grid 12) := box27823_0_gram20_run0Rows.map Grid.ofRows
private theorem box27823_0_gram20_run0_eq : (box27823_0_gram19_left.bind (run row27823Orientation.signs 32 0x913292312130321032b992b6965365b291526532b261b2319231532161b021306320321063b932b961a892b6a19491b381b39653925365b291b2b1529152605250b1b251b051b231b03150212130632053103210)) = box27823_0_gram20_run0 := by decide +kernel

private def box27823_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram20_run0.bind (run row27823Orientation.signs 10 0x913292312130321032b992b6965365b291526532))).map Grid.toRows)
private def box27823_0_gram20_run32 : Option (Grid 12) := box27823_0_gram20_run32Rows.map Grid.ofRows
private theorem box27823_0_gram20_run32_eq : (box27823_0_gram20_run0.bind (run row27823Orientation.signs 10 0x913292312130321032b992b6965365b291526532)) = box27823_0_gram20_run32 := by decide +kernel

private theorem box27823_0_gram20_run : box27823_0_gram19_left.bind (run row27823Orientation.signs 42 0x913292312130321032b992b6965365b291526532b261b2319231532161b021306320321063b932b961a892b6a19491b381b39653925365b291b2b1529152605250b1b251b051b231b03150212130632053103210) = box27823_0_gram20_run32 :=
  run_from_eq row27823Orientation.signs 32 10 0x913292312130321032b992b6965365b291526532b261b2319231532161b021306320321063b932b961a892b6a19491b381b39653925365b291b2b1529152605250b1b251b051b231b03150212130632053103210 box27823_0_gram20_run0_eq (box27823_0_gram20_run32_eq)

def box27823_0_gram20 : Tree 12 := .close 42 0x913292312130321032b992b6965365b291526532b261b2319231532161b021306320321063b932b961a892b6a19491b381b39653925365b291b2b1529152605250b1b251b051b231b03150212130632053103210
private theorem box27823_0_gram20_checked : box27823_0_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27823_0_gram20_run (by decide +kernel)

private def box27823_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram19_right.bind (run row27823Orientation.signs 10 0x32b992b692b3965365b252b132b1b251b2312130))).map Grid.toRows)
private def box27823_0_gram21_run0 : Option (Grid 12) := box27823_0_gram21_run0Rows.map Grid.ofRows
private theorem box27823_0_gram21_run0_eq : (box27823_0_gram19_right.bind (run row27823Orientation.signs 10 0x32b992b692b3965365b252b132b1b251b2312130)) = box27823_0_gram21_run0 := by decide +kernel

private theorem box27823_0_gram21_run : box27823_0_gram19_right.bind (run row27823Orientation.signs 10 0x32b992b692b3965365b252b132b1b251b2312130) = box27823_0_gram21_run0 :=
  box27823_0_gram21_run0_eq

def box27823_0_gram21 : Tree 12 := .close 10 0x32b992b692b3965365b252b132b1b251b2312130
private theorem box27823_0_gram21_checked : box27823_0_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram21_run (by decide +kernel)

def box27823_0_gram19 : Tree 12 := .split 112 0x63b9329550212130321092b632959653925365b2b251b231213063205310321063b992b6965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b9965365b2b152605232b150b1b251b231b0315021213063205310321063b99683b152605232b150b1b251b231b031502121306320321063b99683b152605232b150b1b251b231b03121306320321032b1b25121303210b15232b1b2512130b2103210605232b150b1b251b03121303210b15232b1b25121b0b210b251b051b031 3 11 (-79752394494588) box27823_0_gram20 box27823_0_gram21
private theorem box27823_0_gram19_checked : box27823_0_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram19_run box27823_0_gram19_left_eq box27823_0_gram19_right_eq box27823_0_gram20_checked box27823_0_gram21_checked

private def box27823_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram18_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_0_gram22_run0 : Option (Grid 12) := box27823_0_gram22_run0Rows.map Grid.ofRows
private theorem box27823_0_gram22_run0_eq : (box27823_0_gram18_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_0_gram22_run0 := by decide +kernel

private theorem box27823_0_gram22_run : box27823_0_gram18_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_0_gram22_run0 :=
  box27823_0_gram22_run0_eq

private def box27823_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram22_run0 0 0 3 11 (-79752394494588) false).map Grid.toRows)
private def box27823_0_gram22_left : Option (Grid 12) := box27823_0_gram22_leftRows.map Grid.ofRows
private theorem box27823_0_gram22_left_eq : splitChild? row27823Orientation.signs box27823_0_gram22_run0 0 0 3 11 (-79752394494588) false = box27823_0_gram22_left := by decide +kernel

private def box27823_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram22_run0 0 0 3 11 (-79752394494588) true).map Grid.toRows)
private def box27823_0_gram22_right : Option (Grid 12) := box27823_0_gram22_rightRows.map Grid.ofRows
private theorem box27823_0_gram22_right_eq : splitChild? row27823Orientation.signs box27823_0_gram22_run0 0 0 3 11 (-79752394494588) true = box27823_0_gram22_right := by decide +kernel

private def box27823_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram22_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_0_gram23_run0 : Option (Grid 12) := box27823_0_gram23_run0Rows.map Grid.ofRows
private theorem box27823_0_gram23_run0_eq : (box27823_0_gram22_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_0_gram23_run0 := by decide +kernel

private theorem box27823_0_gram23_run : box27823_0_gram22_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_0_gram23_run0 :=
  box27823_0_gram23_run0_eq

private def box27823_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram23_run0 0 0 1 11 (82369344099369) false).map Grid.toRows)
private def box27823_0_gram23_left : Option (Grid 12) := box27823_0_gram23_leftRows.map Grid.ofRows
private theorem box27823_0_gram23_left_eq : splitChild? row27823Orientation.signs box27823_0_gram23_run0 0 0 1 11 (82369344099369) false = box27823_0_gram23_left := by decide +kernel

private def box27823_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram23_run0 0 0 1 11 (82369344099369) true).map Grid.toRows)
private def box27823_0_gram23_right : Option (Grid 12) := box27823_0_gram23_rightRows.map Grid.ofRows
private theorem box27823_0_gram23_right_eq : splitChild? row27823Orientation.signs box27823_0_gram23_run0 0 0 1 11 (82369344099369) true = box27823_0_gram23_right := by decide +kernel

private def box27823_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram23_left.bind (run row27823Orientation.signs 4 0xba8191b8849384b1))).map Grid.toRows)
private def box27823_0_gram24_run0 : Option (Grid 12) := box27823_0_gram24_run0Rows.map Grid.ofRows
private theorem box27823_0_gram24_run0_eq : (box27823_0_gram23_left.bind (run row27823Orientation.signs 4 0xba8191b8849384b1)) = box27823_0_gram24_run0 := by decide +kernel

private theorem box27823_0_gram24_run : box27823_0_gram23_left.bind (run row27823Orientation.signs 4 0xba8191b8849384b1) = box27823_0_gram24_run0 :=
  box27823_0_gram24_run0_eq

private def box27823_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram24_run0 0 0 3 11 (-90776147231368) false).map Grid.toRows)
private def box27823_0_gram24_left : Option (Grid 12) := box27823_0_gram24_leftRows.map Grid.ofRows
private theorem box27823_0_gram24_left_eq : splitChild? row27823Orientation.signs box27823_0_gram24_run0 0 0 3 11 (-90776147231368) false = box27823_0_gram24_left := by decide +kernel

private def box27823_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram24_run0 0 0 3 11 (-90776147231368) true).map Grid.toRows)
private def box27823_0_gram24_right : Option (Grid 12) := box27823_0_gram24_rightRows.map Grid.ofRows
private theorem box27823_0_gram24_right_eq : splitChild? row27823Orientation.signs box27823_0_gram24_run0 0 0 3 11 (-90776147231368) true = box27823_0_gram24_right := by decide +kernel

private def box27823_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram24_left.bind (run row27823Orientation.signs 19 0xa06260b1a281a0818261a041803161a8a18484938193439161b021b098b391b3b25343b1b031))).map Grid.toRows)
private def box27823_0_gram25_run0 : Option (Grid 12) := box27823_0_gram25_run0Rows.map Grid.ofRows
private theorem box27823_0_gram25_run0_eq : (box27823_0_gram24_left.bind (run row27823Orientation.signs 19 0xa06260b1a281a0818261a041803161a8a18484938193439161b021b098b391b3b25343b1b031)) = box27823_0_gram25_run0 := by decide +kernel

private theorem box27823_0_gram25_run : box27823_0_gram24_left.bind (run row27823Orientation.signs 19 0xa06260b1a281a0818261a041803161a8a18484938193439161b021b098b391b3b25343b1b031) = box27823_0_gram25_run0 :=
  box27823_0_gram25_run0_eq

def box27823_0_gram25 : Tree 12 := .close 19 0xa06260b1a281a0818261a041803161a8a18484938193439161b021b098b391b3b25343b1b031
private theorem box27823_0_gram25_checked : box27823_0_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box27823_0_gram25_run (by decide +kernel)

private def box27823_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram24_right.bind (run row27823Orientation.signs 15 0xb2a1ba61b26161b021b061a8a18481938490b21098b391b380b3b253b031))).map Grid.toRows)
private def box27823_0_gram26_run0 : Option (Grid 12) := box27823_0_gram26_run0Rows.map Grid.ofRows
private theorem box27823_0_gram26_run0_eq : (box27823_0_gram24_right.bind (run row27823Orientation.signs 15 0xb2a1ba61b26161b021b061a8a18481938490b21098b391b380b3b253b031)) = box27823_0_gram26_run0 := by decide +kernel

private theorem box27823_0_gram26_run : box27823_0_gram24_right.bind (run row27823Orientation.signs 15 0xb2a1ba61b26161b021b061a8a18481938490b21098b391b380b3b253b031) = box27823_0_gram26_run0 :=
  box27823_0_gram26_run0_eq

def box27823_0_gram26 : Tree 12 := .close 15 0xb2a1ba61b26161b021b061a8a18481938490b21098b391b380b3b253b031
private theorem box27823_0_gram26_checked : box27823_0_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram26_run (by decide +kernel)

def box27823_0_gram24 : Tree 12 := .split 4 0xba8191b8849384b1 3 11 (-90776147231368) box27823_0_gram25 box27823_0_gram26
private theorem box27823_0_gram24_checked : box27823_0_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram24_run box27823_0_gram24_left_eq box27823_0_gram24_right_eq box27823_0_gram25_checked box27823_0_gram26_checked

private def box27823_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram23_right.bind (run row27823Orientation.signs 26 0x60a882a6a062a28160a882a680a6a094a062a981a281a041a184a18660b46184215064a891b3b493849384b143b150b1b041b031))).map Grid.toRows)
private def box27823_0_gram27_run0 : Option (Grid 12) := box27823_0_gram27_run0Rows.map Grid.ofRows
private theorem box27823_0_gram27_run0_eq : (box27823_0_gram23_right.bind (run row27823Orientation.signs 26 0x60a882a6a062a28160a882a680a6a094a062a981a281a041a184a18660b46184215064a891b3b493849384b143b150b1b041b031)) = box27823_0_gram27_run0 := by decide +kernel

private theorem box27823_0_gram27_run : box27823_0_gram23_right.bind (run row27823Orientation.signs 26 0x60a882a6a062a28160a882a680a6a094a062a981a281a041a184a18660b46184215064a891b3b493849384b143b150b1b041b031) = box27823_0_gram27_run0 :=
  box27823_0_gram27_run0_eq

private def box27823_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram27_run0 0 0 3 11 (-90776147231368) false).map Grid.toRows)
private def box27823_0_gram27_left : Option (Grid 12) := box27823_0_gram27_leftRows.map Grid.ofRows
private theorem box27823_0_gram27_left_eq : splitChild? row27823Orientation.signs box27823_0_gram27_run0 0 0 3 11 (-90776147231368) false = box27823_0_gram27_left := by decide +kernel

private def box27823_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram27_run0 0 0 3 11 (-90776147231368) true).map Grid.toRows)
private def box27823_0_gram27_right : Option (Grid 12) := box27823_0_gram27_rightRows.map Grid.ofRows
private theorem box27823_0_gram27_right_eq : splitChild? row27823Orientation.signs box27823_0_gram27_run0 0 0 3 11 (-90776147231368) true = box27823_0_gram27_right := by decide +kernel

private def box27823_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram27_left.bind (run row27823Orientation.signs 17 0x913090a49083a06280a1a981a28160b4a18498b381b3b4938493a06243b1a281b031))).map Grid.toRows)
private def box27823_0_gram28_run0 : Option (Grid 12) := box27823_0_gram28_run0Rows.map Grid.ofRows
private theorem box27823_0_gram28_run0_eq : (box27823_0_gram27_left.bind (run row27823Orientation.signs 17 0x913090a49083a06280a1a981a28160b4a18498b381b3b4938493a06243b1a281b031)) = box27823_0_gram28_run0 := by decide +kernel

private theorem box27823_0_gram28_run : box27823_0_gram27_left.bind (run row27823Orientation.signs 17 0x913090a49083a06280a1a981a28160b4a18498b381b3b4938493a06243b1a281b031) = box27823_0_gram28_run0 :=
  box27823_0_gram28_run0_eq

def box27823_0_gram28 : Tree 12 := .close 17 0x913090a49083a06280a1a981a28160b4a18498b381b3b4938493a06243b1a281b031
private theorem box27823_0_gram28_checked : box27823_0_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box27823_0_gram28_run (by decide +kernel)

private def box27823_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram27_right.bind (run row27823Orientation.signs 8 0xa06260b1a28161b021b081b3b253b031))).map Grid.toRows)
private def box27823_0_gram29_run0 : Option (Grid 12) := box27823_0_gram29_run0Rows.map Grid.ofRows
private theorem box27823_0_gram29_run0_eq : (box27823_0_gram27_right.bind (run row27823Orientation.signs 8 0xa06260b1a28161b021b081b3b253b031)) = box27823_0_gram29_run0 := by decide +kernel

private theorem box27823_0_gram29_run : box27823_0_gram27_right.bind (run row27823Orientation.signs 8 0xa06260b1a28161b021b081b3b253b031) = box27823_0_gram29_run0 :=
  box27823_0_gram29_run0_eq

def box27823_0_gram29 : Tree 12 := .close 8 0xa06260b1a28161b021b081b3b253b031
private theorem box27823_0_gram29_checked : box27823_0_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram29_run (by decide +kernel)

def box27823_0_gram27 : Tree 12 := .split 26 0x60a882a6a062a28160a882a680a6a094a062a981a281a041a184a18660b46184215064a891b3b493849384b143b150b1b041b031 3 11 (-90776147231368) box27823_0_gram28 box27823_0_gram29
private theorem box27823_0_gram27_checked : box27823_0_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram23_right = true :=
  Tree.checkToFrom_split_eq box27823_0_gram27_run box27823_0_gram27_left_eq box27823_0_gram27_right_eq box27823_0_gram28_checked box27823_0_gram29_checked

def box27823_0_gram23 : Tree 12 := .split 1 0x98b3 1 11 (82369344099369) box27823_0_gram24 box27823_0_gram27
private theorem box27823_0_gram23_checked : box27823_0_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram23_run box27823_0_gram23_left_eq box27823_0_gram23_right_eq box27823_0_gram24_checked box27823_0_gram27_checked

private def box27823_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram22_right.bind (run row27823Orientation.signs 2 0x98b3b093))).map Grid.toRows)
private def box27823_0_gram30_run0 : Option (Grid 12) := box27823_0_gram30_run0Rows.map Grid.ofRows
private theorem box27823_0_gram30_run0_eq : (box27823_0_gram22_right.bind (run row27823Orientation.signs 2 0x98b3b093)) = box27823_0_gram30_run0 := by decide +kernel

private theorem box27823_0_gram30_run : box27823_0_gram22_right.bind (run row27823Orientation.signs 2 0x98b3b093) = box27823_0_gram30_run0 :=
  box27823_0_gram30_run0_eq

private def box27823_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram30_run0 0 0 1 11 (82369344099369) false).map Grid.toRows)
private def box27823_0_gram30_left : Option (Grid 12) := box27823_0_gram30_leftRows.map Grid.ofRows
private theorem box27823_0_gram30_left_eq : splitChild? row27823Orientation.signs box27823_0_gram30_run0 0 0 1 11 (82369344099369) false = box27823_0_gram30_left := by decide +kernel

private def box27823_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram30_run0 0 0 1 11 (82369344099369) true).map Grid.toRows)
private def box27823_0_gram30_right : Option (Grid 12) := box27823_0_gram30_rightRows.map Grid.ofRows
private theorem box27823_0_gram30_right_eq : splitChild? row27823Orientation.signs box27823_0_gram30_run0 0 0 1 11 (82369344099369) true = box27823_0_gram30_right := by decide +kernel

private def box27823_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram30_left.bind (run row27823Orientation.signs 10 0x502121b08193b25191b32150b21091b850b1b031))).map Grid.toRows)
private def box27823_0_gram31_run0 : Option (Grid 12) := box27823_0_gram31_run0Rows.map Grid.ofRows
private theorem box27823_0_gram31_run0_eq : (box27823_0_gram30_left.bind (run row27823Orientation.signs 10 0x502121b08193b25191b32150b21091b850b1b031)) = box27823_0_gram31_run0 := by decide +kernel

private theorem box27823_0_gram31_run : box27823_0_gram30_left.bind (run row27823Orientation.signs 10 0x502121b08193b25191b32150b21091b850b1b031) = box27823_0_gram31_run0 :=
  box27823_0_gram31_run0_eq

private def box27823_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram31_run0 0 0 3 11 (-68728641757809) false).map Grid.toRows)
private def box27823_0_gram31_left : Option (Grid 12) := box27823_0_gram31_leftRows.map Grid.ofRows
private theorem box27823_0_gram31_left_eq : splitChild? row27823Orientation.signs box27823_0_gram31_run0 0 0 3 11 (-68728641757809) false = box27823_0_gram31_left := by decide +kernel

private def box27823_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram31_run0 0 0 3 11 (-68728641757809) true).map Grid.toRows)
private def box27823_0_gram31_right : Option (Grid 12) := box27823_0_gram31_rightRows.map Grid.ofRows
private theorem box27823_0_gram31_right_eq : splitChild? row27823Orientation.signs box27823_0_gram31_run0 0 0 3 11 (-68728641757809) true = box27823_0_gram31_right := by decide +kernel

private def box27823_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram31_left.bind (run row27823Orientation.signs 27 0x312032b921a892b6a1848193925382b19681a281b261826161b021b0849061a8a19498b395b382b391b381b380b3b253905353b1b031))).map Grid.toRows)
private def box27823_0_gram32_run0 : Option (Grid 12) := box27823_0_gram32_run0Rows.map Grid.ofRows
private theorem box27823_0_gram32_run0_eq : (box27823_0_gram31_left.bind (run row27823Orientation.signs 27 0x312032b921a892b6a1848193925382b19681a281b261826161b021b0849061a8a19498b395b382b391b381b380b3b253905353b1b031)) = box27823_0_gram32_run0 := by decide +kernel

private theorem box27823_0_gram32_run : box27823_0_gram31_left.bind (run row27823Orientation.signs 27 0x312032b921a892b6a1848193925382b19681a281b261826161b021b0849061a8a19498b395b382b391b381b380b3b253905353b1b031) = box27823_0_gram32_run0 :=
  box27823_0_gram32_run0_eq

def box27823_0_gram32 : Tree 12 := .close 27 0x312032b921a892b6a1848193925382b19681a281b261826161b021b0849061a8a19498b395b382b391b381b380b3b253905353b1b031
private theorem box27823_0_gram32_checked : box27823_0_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box27823_0_gram32_run (by decide +kernel)

private def box27823_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram31_right.bind (run row27823Orientation.signs 16 0xa186a18461b2b26161b021b08490b21061a8a19491b380b3b25353b132b1b031))).map Grid.toRows)
private def box27823_0_gram33_run0 : Option (Grid 12) := box27823_0_gram33_run0Rows.map Grid.ofRows
private theorem box27823_0_gram33_run0_eq : (box27823_0_gram31_right.bind (run row27823Orientation.signs 16 0xa186a18461b2b26161b021b08490b21061a8a19491b380b3b25353b132b1b031)) = box27823_0_gram33_run0 := by decide +kernel

private theorem box27823_0_gram33_run : box27823_0_gram31_right.bind (run row27823Orientation.signs 16 0xa186a18461b2b26161b021b08490b21061a8a19491b380b3b25353b132b1b031) = box27823_0_gram33_run0 :=
  box27823_0_gram33_run0_eq

def box27823_0_gram33 : Tree 12 := .close 16 0xa186a18461b2b26161b021b08490b21061a8a19491b380b3b25353b132b1b031
private theorem box27823_0_gram33_checked : box27823_0_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram33_run (by decide +kernel)

def box27823_0_gram31 : Tree 12 := .split 10 0x502121b08193b25191b32150b21091b850b1b031 3 11 (-68728641757809) box27823_0_gram32 box27823_0_gram33
private theorem box27823_0_gram31_checked : box27823_0_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram31_run box27823_0_gram31_left_eq box27823_0_gram31_right_eq box27823_0_gram32_checked box27823_0_gram33_checked

private def box27823_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram30_right.bind (run row27823Orientation.signs 6 0x425121b05490b25384b1b031))).map Grid.toRows)
private def box27823_0_gram34_run0 : Option (Grid 12) := box27823_0_gram34_run0Rows.map Grid.ofRows
private theorem box27823_0_gram34_run0_eq : (box27823_0_gram30_right.bind (run row27823Orientation.signs 6 0x425121b05490b25384b1b031)) = box27823_0_gram34_run0 := by decide +kernel

private theorem box27823_0_gram34_run : box27823_0_gram30_right.bind (run row27823Orientation.signs 6 0x425121b05490b25384b1b031) = box27823_0_gram34_run0 :=
  box27823_0_gram34_run0_eq

private def box27823_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram34_run0 0 0 3 11 (-68728641757809) false).map Grid.toRows)
private def box27823_0_gram34_left : Option (Grid 12) := box27823_0_gram34_leftRows.map Grid.ofRows
private theorem box27823_0_gram34_left_eq : splitChild? row27823Orientation.signs box27823_0_gram34_run0 0 0 3 11 (-68728641757809) false = box27823_0_gram34_left := by decide +kernel

private def box27823_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram34_run0 0 0 3 11 (-68728641757809) true).map Grid.toRows)
private def box27823_0_gram34_right : Option (Grid 12) := box27823_0_gram34_rightRows.map Grid.ofRows
private theorem box27823_0_gram34_right_eq : splitChild? row27823Orientation.signs box27823_0_gram34_run0 0 0 3 11 (-68728641757809) true = box27823_0_gram34_right := by decide +kernel

private def box27823_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram34_left.bind (run row27823Orientation.signs 32 0x924092b642b690a4b2539253a06260b1a9819681a281b26182614231403161b0321064a861a8a194b49381934391a981903121b0849098b391b381b380b38493b25353b143b1b031))).map Grid.toRows)
private def box27823_0_gram35_run0 : Option (Grid 12) := box27823_0_gram35_run0Rows.map Grid.ofRows
private theorem box27823_0_gram35_run0_eq : (box27823_0_gram34_left.bind (run row27823Orientation.signs 32 0x924092b642b690a4b2539253a06260b1a9819681a281b26182614231403161b0321064a861a8a194b49381934391a981903121b0849098b391b381b380b38493b25353b143b1b031)) = box27823_0_gram35_run0 := by decide +kernel

private def box27823_0_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram35_run0.bind (run row27823Orientation.signs 4 0x924092b642b690a4))).map Grid.toRows)
private def box27823_0_gram35_run32 : Option (Grid 12) := box27823_0_gram35_run32Rows.map Grid.ofRows
private theorem box27823_0_gram35_run32_eq : (box27823_0_gram35_run0.bind (run row27823Orientation.signs 4 0x924092b642b690a4)) = box27823_0_gram35_run32 := by decide +kernel

private theorem box27823_0_gram35_run : box27823_0_gram34_left.bind (run row27823Orientation.signs 36 0x924092b642b690a4b2539253a06260b1a9819681a281b26182614231403161b0321064a861a8a194b49381934391a981903121b0849098b391b381b380b38493b25353b143b1b031) = box27823_0_gram35_run32 :=
  run_from_eq row27823Orientation.signs 32 4 0x924092b642b690a4b2539253a06260b1a9819681a281b26182614231403161b0321064a861a8a194b49381934391a981903121b0849098b391b381b380b38493b25353b143b1b031 box27823_0_gram35_run0_eq (box27823_0_gram35_run32_eq)

def box27823_0_gram35 : Tree 12 := .close 36 0x924092b642b690a4b2539253a06260b1a9819681a281b26182614231403161b0321064a861a8a194b49381934391a981903121b0849098b391b381b380b38493b25353b143b1b031
private theorem box27823_0_gram35_checked : box27823_0_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box27823_0_gram35_run (by decide +kernel)

private def box27823_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram34_right.bind (run row27823Orientation.signs 14 0xa06260b1a281a081a04161a8a184819321b0849098b391b380b3b031))).map Grid.toRows)
private def box27823_0_gram36_run0 : Option (Grid 12) := box27823_0_gram36_run0Rows.map Grid.ofRows
private theorem box27823_0_gram36_run0_eq : (box27823_0_gram34_right.bind (run row27823Orientation.signs 14 0xa06260b1a281a081a04161a8a184819321b0849098b391b380b3b031)) = box27823_0_gram36_run0 := by decide +kernel

private theorem box27823_0_gram36_run : box27823_0_gram34_right.bind (run row27823Orientation.signs 14 0xa06260b1a281a081a04161a8a184819321b0849098b391b380b3b031) = box27823_0_gram36_run0 :=
  box27823_0_gram36_run0_eq

def box27823_0_gram36 : Tree 12 := .close 14 0xa06260b1a281a081a04161a8a184819321b0849098b391b380b3b031
private theorem box27823_0_gram36_checked : box27823_0_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram36_run (by decide +kernel)

def box27823_0_gram34 : Tree 12 := .split 6 0x425121b05490b25384b1b031 3 11 (-68728641757809) box27823_0_gram35 box27823_0_gram36
private theorem box27823_0_gram34_checked : box27823_0_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box27823_0_gram34_run box27823_0_gram34_left_eq box27823_0_gram34_right_eq box27823_0_gram35_checked box27823_0_gram36_checked

def box27823_0_gram30 : Tree 12 := .split 2 0x98b3b093 1 11 (82369344099369) box27823_0_gram31 box27823_0_gram34
private theorem box27823_0_gram30_checked : box27823_0_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_0_gram30_run box27823_0_gram30_left_eq box27823_0_gram30_right_eq box27823_0_gram31_checked box27823_0_gram34_checked

def box27823_0_gram22 : Tree 12 := .split 1 0xb041 3 11 (-79752394494588) box27823_0_gram23 box27823_0_gram30
private theorem box27823_0_gram22_checked : box27823_0_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box27823_0_gram22_run box27823_0_gram22_left_eq box27823_0_gram22_right_eq box27823_0_gram23_checked box27823_0_gram30_checked

def box27823_0_gram18 : Tree 12 := .split 1 0x98b3 1 11 (60756500682388) box27823_0_gram19 box27823_0_gram22
private theorem box27823_0_gram18_checked : box27823_0_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram18_run box27823_0_gram18_left_eq box27823_0_gram18_right_eq box27823_0_gram19_checked box27823_0_gram22_checked

private def box27823_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram17_right.bind (run row27823Orientation.signs 2 0x93b898b3))).map Grid.toRows)
private def box27823_0_gram37_run0 : Option (Grid 12) := box27823_0_gram37_run0Rows.map Grid.ofRows
private theorem box27823_0_gram37_run0_eq : (box27823_0_gram17_right.bind (run row27823Orientation.signs 2 0x93b898b3)) = box27823_0_gram37_run0 := by decide +kernel

private theorem box27823_0_gram37_run : box27823_0_gram17_right.bind (run row27823Orientation.signs 2 0x93b898b3) = box27823_0_gram37_run0 :=
  box27823_0_gram37_run0_eq

def box27823_0_gram37 : Tree 12 := .close 2 0x93b898b3
private theorem box27823_0_gram37_checked : box27823_0_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram37_run (by decide +kernel)

def box27823_0_gram17 : Tree 12 := .split 0 0x0 3 11 (-57704889021029) box27823_0_gram18 box27823_0_gram37
private theorem box27823_0_gram17_checked : box27823_0_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram17_run box27823_0_gram17_left_eq box27823_0_gram17_right_eq box27823_0_gram18_checked box27823_0_gram37_checked

private def box27823_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram16_right.bind (run row27823Orientation.signs 3 0x71b5b781b041))).map Grid.toRows)
private def box27823_0_gram38_run0 : Option (Grid 12) := box27823_0_gram38_run0Rows.map Grid.ofRows
private theorem box27823_0_gram38_run0_eq : (box27823_0_gram16_right.bind (run row27823Orientation.signs 3 0x71b5b781b041)) = box27823_0_gram38_run0 := by decide +kernel

private theorem box27823_0_gram38_run : box27823_0_gram16_right.bind (run row27823Orientation.signs 3 0x71b5b781b041) = box27823_0_gram38_run0 :=
  box27823_0_gram38_run0_eq

private def box27823_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram38_run0 0 0 3 11 (-57704889021029) false).map Grid.toRows)
private def box27823_0_gram38_left : Option (Grid 12) := box27823_0_gram38_leftRows.map Grid.ofRows
private theorem box27823_0_gram38_left_eq : splitChild? row27823Orientation.signs box27823_0_gram38_run0 0 0 3 11 (-57704889021029) false = box27823_0_gram38_left := by decide +kernel

private def box27823_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram38_run0 0 0 3 11 (-57704889021029) true).map Grid.toRows)
private def box27823_0_gram38_right : Option (Grid 12) := box27823_0_gram38_rightRows.map Grid.ofRows
private theorem box27823_0_gram38_right_eq : splitChild? row27823Orientation.signs box27823_0_gram38_run0 0 0 3 11 (-57704889021029) true = box27823_0_gram38_right := by decide +kernel

private def box27823_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram38_left.bind (run row27823Orientation.signs 7 0x64a8849384b143b173b898b391b3))).map Grid.toRows)
private def box27823_0_gram39_run0 : Option (Grid 12) := box27823_0_gram39_run0Rows.map Grid.ofRows
private theorem box27823_0_gram39_run0_eq : (box27823_0_gram38_left.bind (run row27823Orientation.signs 7 0x64a8849384b143b173b898b391b3)) = box27823_0_gram39_run0 := by decide +kernel

private theorem box27823_0_gram39_run : box27823_0_gram38_left.bind (run row27823Orientation.signs 7 0x64a8849384b143b173b898b391b3) = box27823_0_gram39_run0 :=
  box27823_0_gram39_run0_eq

private def box27823_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram39_run0 0 0 1 11 (146503643373418) false).map Grid.toRows)
private def box27823_0_gram39_left : Option (Grid 12) := box27823_0_gram39_leftRows.map Grid.ofRows
private theorem box27823_0_gram39_left_eq : splitChild? row27823Orientation.signs box27823_0_gram39_run0 0 0 1 11 (146503643373418) false = box27823_0_gram39_left := by decide +kernel

private def box27823_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_0_gram39_run0 0 0 1 11 (146503643373418) true).map Grid.toRows)
private def box27823_0_gram39_right : Option (Grid 12) := box27823_0_gram39_rightRows.map Grid.ofRows
private theorem box27823_0_gram39_right_eq : splitChild? row27823Orientation.signs box27823_0_gram39_run0 0 0 1 11 (146503643373418) true = box27823_0_gram39_right := by decide +kernel

private def box27823_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram39_left.bind (run row27823Orientation.signs 32 0x312021a73294a1848493429343924352543292b642b6b2649683b283b253321063b921a742b682a69683b253a2539253a3726372a532a28142312130321021a7a253a372a2812130321021a782a6a281827142512130321021a7a2812130321021a7a394a9817681a28161a8a184b4815490215064a8a1866184849384b143b150b1b031))).map Grid.toRows)
private def box27823_0_gram40_run0 : Option (Grid 12) := box27823_0_gram40_run0Rows.map Grid.ofRows
private theorem box27823_0_gram40_run0_eq : (box27823_0_gram39_left.bind (run row27823Orientation.signs 32 0x312021a73294a1848493429343924352543292b642b6b2649683b283b253321063b921a742b682a69683b253a2539253a3726372a532a28142312130321021a7a253a372a2812130321021a782a6a281827142512130321021a7a2812130321021a7a394a9817681a28161a8a184b4815490215064a8a1866184849384b143b150b1b031)) = box27823_0_gram40_run0 := by decide +kernel

private def box27823_0_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram40_run0.bind (run row27823Orientation.signs 32 0x312021a73294a1848493429343924352543292b642b6b2649683b283b253321063b921a742b682a69683b253a2539253a3726372a532a28142312130321021a7a253a372))).map Grid.toRows)
private def box27823_0_gram40_run32 : Option (Grid 12) := box27823_0_gram40_run32Rows.map Grid.ofRows
private theorem box27823_0_gram40_run32_eq : (box27823_0_gram40_run0.bind (run row27823Orientation.signs 32 0x312021a73294a1848493429343924352543292b642b6b2649683b283b253321063b921a742b682a69683b253a2539253a3726372a532a28142312130321021a7a253a372)) = box27823_0_gram40_run32 := by decide +kernel

private def box27823_0_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram40_run32.bind (run row27823Orientation.signs 2 0x312021a7))).map Grid.toRows)
private def box27823_0_gram40_run64 : Option (Grid 12) := box27823_0_gram40_run64Rows.map Grid.ofRows
private theorem box27823_0_gram40_run64_eq : (box27823_0_gram40_run32.bind (run row27823Orientation.signs 2 0x312021a7)) = box27823_0_gram40_run64 := by decide +kernel

private theorem box27823_0_gram40_run : box27823_0_gram39_left.bind (run row27823Orientation.signs 66 0x312021a73294a1848493429343924352543292b642b6b2649683b283b253321063b921a742b682a69683b253a2539253a3726372a532a28142312130321021a7a253a372a2812130321021a782a6a281827142512130321021a7a2812130321021a7a394a9817681a28161a8a184b4815490215064a8a1866184849384b143b150b1b031) = box27823_0_gram40_run64 :=
  run_from_eq row27823Orientation.signs 32 34 0x312021a73294a1848493429343924352543292b642b6b2649683b283b253321063b921a742b682a69683b253a2539253a3726372a532a28142312130321021a7a253a372a2812130321021a782a6a281827142512130321021a7a2812130321021a7a394a9817681a28161a8a184b4815490215064a8a1866184849384b143b150b1b031 box27823_0_gram40_run0_eq (run_from_eq row27823Orientation.signs 32 2 0x312021a73294a1848493429343924352543292b642b6b2649683b283b253321063b921a742b682a69683b253a2539253a3726372a532a28142312130321021a7a253a372 box27823_0_gram40_run32_eq (box27823_0_gram40_run64_eq))

def box27823_0_gram40 : Tree 12 := .close 66 0x312021a73294a1848493429343924352543292b642b6b2649683b283b253321063b921a742b682a69683b253a2539253a3726372a532a28142312130321021a7a253a372a2812130321021a782a6a281827142512130321021a7a2812130321021a7a394a9817681a28161a8a184b4815490215064a8a1866184849384b143b150b1b031
private theorem box27823_0_gram40_checked : box27823_0_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box27823_0_gram40_run (by decide +kernel)

private def box27823_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram39_right.bind (run row27823Orientation.signs 2 0xb041b031))).map Grid.toRows)
private def box27823_0_gram41_run0 : Option (Grid 12) := box27823_0_gram41_run0Rows.map Grid.ofRows
private theorem box27823_0_gram41_run0_eq : (box27823_0_gram39_right.bind (run row27823Orientation.signs 2 0xb041b031)) = box27823_0_gram41_run0 := by decide +kernel

private theorem box27823_0_gram41_run : box27823_0_gram39_right.bind (run row27823Orientation.signs 2 0xb041b031) = box27823_0_gram41_run0 :=
  box27823_0_gram41_run0_eq

def box27823_0_gram41 : Tree 12 := .close 2 0xb041b031
private theorem box27823_0_gram41_checked : box27823_0_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram41_run (by decide +kernel)

def box27823_0_gram39 : Tree 12 := .split 7 0x64a8849384b143b173b898b391b3 1 11 (146503643373418) box27823_0_gram40 box27823_0_gram41
private theorem box27823_0_gram39_checked : box27823_0_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box27823_0_gram39_run box27823_0_gram39_left_eq box27823_0_gram39_right_eq box27823_0_gram40_checked box27823_0_gram41_checked

private def box27823_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_0_gram38_right.bind (run row27823Orientation.signs 2 0x93b898b3))).map Grid.toRows)
private def box27823_0_gram42_run0 : Option (Grid 12) := box27823_0_gram42_run0Rows.map Grid.ofRows
private theorem box27823_0_gram42_run0_eq : (box27823_0_gram38_right.bind (run row27823Orientation.signs 2 0x93b898b3)) = box27823_0_gram42_run0 := by decide +kernel

private theorem box27823_0_gram42_run : box27823_0_gram38_right.bind (run row27823Orientation.signs 2 0x93b898b3) = box27823_0_gram42_run0 :=
  box27823_0_gram42_run0_eq

def box27823_0_gram42 : Tree 12 := .close 2 0x93b898b3
private theorem box27823_0_gram42_checked : box27823_0_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box27823_0_gram42_run (by decide +kernel)

def box27823_0_gram38 : Tree 12 := .split 3 0x71b5b781b041 3 11 (-57704889021029) box27823_0_gram39 box27823_0_gram42
private theorem box27823_0_gram38_checked : box27823_0_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box27823_0_gram38_run box27823_0_gram38_left_eq box27823_0_gram38_right_eq box27823_0_gram39_checked box27823_0_gram42_checked

def box27823_0_gram16 : Tree 12 := .split 2 0x63b8b093 1 11 (103982187516350) box27823_0_gram17 box27823_0_gram38
private theorem box27823_0_gram16_checked : box27823_0_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_0_gram16_run box27823_0_gram16_left_eq box27823_0_gram16_right_eq box27823_0_gram17_checked box27823_0_gram38_checked

def box27823_0_gram0 : Tree 12 := .split 10 0x3210215050212150b1a892b5b352b15261529140 3 11 (-101799899968147) box27823_0_gram1 box27823_0_gram16
private theorem box27823_0_gram0_checked : box27823_0_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_0_start = true :=
  Tree.checkToFrom_split_eq box27823_0_gram0_run box27823_0_gram0_left_eq box27823_0_gram0_right_eq box27823_0_gram1_checked box27823_0_gram16_checked

def box27823_0 : CoherenceTree 12 := .box box27823_0_gram0

theorem box27823_0_checked : box27823_0.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27823_0_gram0)
    box27823_0_start_eq box27823_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
