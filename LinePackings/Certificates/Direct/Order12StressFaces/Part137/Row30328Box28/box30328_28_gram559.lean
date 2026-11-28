module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram535_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_28_gram559_run0 : Option (Grid 12) := box30328_28_gram559_run0Rows.map Grid.ofRows
private theorem box30328_28_gram559_run0_eq : (box30328_28_gram535_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_28_gram559_run0 := by decide +kernel

private theorem box30328_28_gram559_run : box30328_28_gram535_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_28_gram559_run0 :=
  box30328_28_gram559_run0_eq

private def box30328_28_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram559_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram559_left : Option (Grid 12) := box30328_28_gram559_leftRows.map Grid.ofRows
private theorem box30328_28_gram559_left_eq : splitChild? row30328Orientation.signs box30328_28_gram559_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram559_left := by decide +kernel

private def box30328_28_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram559_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram559_right : Option (Grid 12) := box30328_28_gram559_rightRows.map Grid.ofRows
private theorem box30328_28_gram559_right_eq : splitChild? row30328Orientation.signs box30328_28_gram559_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram559_right := by decide +kernel

private def box30328_28_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram559_left.bind (run row30328Orientation.signs 7 0x72b58073b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_28_gram560_run0 : Option (Grid 12) := box30328_28_gram560_run0Rows.map Grid.ofRows
private theorem box30328_28_gram560_run0_eq : (box30328_28_gram559_left.bind (run row30328Orientation.signs 7 0x72b58073b2a0a0b5b0a5ba75b075)) = box30328_28_gram560_run0 := by decide +kernel

private theorem box30328_28_gram560_run : box30328_28_gram559_left.bind (run row30328Orientation.signs 7 0x72b58073b2a0a0b5b0a5ba75b075) = box30328_28_gram560_run0 :=
  box30328_28_gram560_run0_eq

private def box30328_28_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram560_run0 0 0 0 5 (175326014752101) false).map Grid.toRows)
private def box30328_28_gram560_left : Option (Grid 12) := box30328_28_gram560_leftRows.map Grid.ofRows
private theorem box30328_28_gram560_left_eq : splitChild? row30328Orientation.signs box30328_28_gram560_run0 0 0 0 5 (175326014752101) false = box30328_28_gram560_left := by decide +kernel

private def box30328_28_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram560_run0 0 0 0 5 (175326014752101) true).map Grid.toRows)
private def box30328_28_gram560_right : Option (Grid 12) := box30328_28_gram560_rightRows.map Grid.ofRows
private theorem box30328_28_gram560_right_eq : splitChild? row30328Orientation.signs box30328_28_gram560_run0 0 0 0 5 (175326014752101) true = box30328_28_gram560_right := by decide +kernel

private def box30328_28_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram560_left.bind (run row30328Orientation.signs 10 0xb052b2a0a051a1b08230a0b56372b05232702150))).map Grid.toRows)
private def box30328_28_gram561_run0 : Option (Grid 12) := box30328_28_gram561_run0Rows.map Grid.ofRows
private theorem box30328_28_gram561_run0_eq : (box30328_28_gram560_left.bind (run row30328Orientation.signs 10 0xb052b2a0a051a1b08230a0b56372b05232702150)) = box30328_28_gram561_run0 := by decide +kernel

private theorem box30328_28_gram561_run : box30328_28_gram560_left.bind (run row30328Orientation.signs 10 0xb052b2a0a051a1b08230a0b56372b05232702150) = box30328_28_gram561_run0 :=
  box30328_28_gram561_run0_eq

private def box30328_28_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram561_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram561_left : Option (Grid 12) := box30328_28_gram561_leftRows.map Grid.ofRows
private theorem box30328_28_gram561_left_eq : splitChild? row30328Orientation.signs box30328_28_gram561_run0 0 0 0 7 (107688636678228) false = box30328_28_gram561_left := by decide +kernel

private def box30328_28_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram561_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram561_right : Option (Grid 12) := box30328_28_gram561_rightRows.map Grid.ofRows
private theorem box30328_28_gram561_right_eq : splitChild? row30328Orientation.signs box30328_28_gram561_run0 0 0 0 7 (107688636678228) true = box30328_28_gram561_right := by decide +kernel

private def box30328_28_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram561_left.bind (run row30328Orientation.signs 4 0xa8b7875372a05370))).map Grid.toRows)
private def box30328_28_gram562_run0 : Option (Grid 12) := box30328_28_gram562_run0Rows.map Grid.ofRows
private theorem box30328_28_gram562_run0_eq : (box30328_28_gram561_left.bind (run row30328Orientation.signs 4 0xa8b7875372a05370)) = box30328_28_gram562_run0 := by decide +kernel

private theorem box30328_28_gram562_run : box30328_28_gram561_left.bind (run row30328Orientation.signs 4 0xa8b7875372a05370) = box30328_28_gram562_run0 :=
  box30328_28_gram562_run0_eq

private def box30328_28_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram562_run0 0 0 5 7 (-158874691505272) false).map Grid.toRows)
private def box30328_28_gram562_left : Option (Grid 12) := box30328_28_gram562_leftRows.map Grid.ofRows
private theorem box30328_28_gram562_left_eq : splitChild? row30328Orientation.signs box30328_28_gram562_run0 0 0 5 7 (-158874691505272) false = box30328_28_gram562_left := by decide +kernel

private def box30328_28_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram562_run0 0 0 5 7 (-158874691505272) true).map Grid.toRows)
private def box30328_28_gram562_right : Option (Grid 12) := box30328_28_gram562_rightRows.map Grid.ofRows
private theorem box30328_28_gram562_right_eq : splitChild? row30328Orientation.signs box30328_28_gram562_run0 0 0 5 7 (-158874691505272) true = box30328_28_gram562_right := by decide +kernel

private def box30328_28_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram562_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram563_run0 : Option (Grid 12) := box30328_28_gram563_run0Rows.map Grid.ofRows
private theorem box30328_28_gram563_run0_eq : (box30328_28_gram562_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram563_run0 := by decide +kernel

private theorem box30328_28_gram563_run : box30328_28_gram562_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram563_run0 :=
  box30328_28_gram563_run0_eq

def box30328_28_gram563 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram563_checked : box30328_28_gram563.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram562_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram563_run (by decide +kernel)

private def box30328_28_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram562_right.bind (run row30328Orientation.signs 32 0x7063605263707630652063b86587867587656073605287326532873063b882b6b3a565a386738073875363708730b3105310321063b88673657280523170b31063b882b6b1a5b0a58673825331726072b052a051a1b0b2a072a063703270b31063b863a2a37231726072b052a051a1b071b086a0b2a082a072a0b310a2b5a0b5b1a5b0a5a67231726072b052a051a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758073a85387535370))).map Grid.toRows)
private def box30328_28_gram564_run0 : Option (Grid 12) := box30328_28_gram564_run0Rows.map Grid.ofRows
private theorem box30328_28_gram564_run0_eq : (box30328_28_gram562_right.bind (run row30328Orientation.signs 32 0x7063605263707630652063b86587867587656073605287326532873063b882b6b3a565a386738073875363708730b3105310321063b88673657280523170b31063b882b6b1a5b0a58673825331726072b052a051a1b0b2a072a063703270b31063b863a2a37231726072b052a051a1b071b086a0b2a082a072a0b310a2b5a0b5b1a5b0a5a67231726072b052a051a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758073a85387535370)) = box30328_28_gram564_run0 := by decide +kernel

private def box30328_28_gram564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram564_run0.bind (run row30328Orientation.signs 32 0x7063605263707630652063b86587867587656073605287326532873063b882b6b3a565a386738073875363708730b3105310321063b88673657280523170b31063b882b6b1a5b0a58673825331726072b052a051a1b0b2a072a063703270b31063b863a2a37231726072b052a051a1b071b0))).map Grid.toRows)
private def box30328_28_gram564_run32 : Option (Grid 12) := box30328_28_gram564_run32Rows.map Grid.ofRows
private theorem box30328_28_gram564_run32_eq : (box30328_28_gram564_run0.bind (run row30328Orientation.signs 32 0x7063605263707630652063b86587867587656073605287326532873063b882b6b3a565a386738073875363708730b3105310321063b88673657280523170b31063b882b6b1a5b0a58673825331726072b052a051a1b0b2a072a063703270b31063b863a2a37231726072b052a051a1b071b0)) = box30328_28_gram564_run32 := by decide +kernel

private def box30328_28_gram564_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram564_run32.bind (run row30328Orientation.signs 25 0x7063605263707630652063b86587867587656073605287326532873063b882b6b3a565a386738073875363708730b3105310))).map Grid.toRows)
private def box30328_28_gram564_run64 : Option (Grid 12) := box30328_28_gram564_run64Rows.map Grid.ofRows
private theorem box30328_28_gram564_run64_eq : (box30328_28_gram564_run32.bind (run row30328Orientation.signs 25 0x7063605263707630652063b86587867587656073605287326532873063b882b6b3a565a386738073875363708730b3105310)) = box30328_28_gram564_run64 := by decide +kernel

private theorem box30328_28_gram564_run : box30328_28_gram562_right.bind (run row30328Orientation.signs 89 0x7063605263707630652063b86587867587656073605287326532873063b882b6b3a565a386738073875363708730b3105310321063b88673657280523170b31063b882b6b1a5b0a58673825331726072b052a051a1b0b2a072a063703270b31063b863a2a37231726072b052a051a1b071b086a0b2a082a072a0b310a2b5a0b5b1a5b0a5a67231726072b052a051a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758073a85387535370) = box30328_28_gram564_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x7063605263707630652063b86587867587656073605287326532873063b882b6b3a565a386738073875363708730b3105310321063b88673657280523170b31063b882b6b1a5b0a58673825331726072b052a051a1b0b2a072a063703270b31063b863a2a37231726072b052a051a1b071b086a0b2a082a072a0b310a2b5a0b5b1a5b0a5a67231726072b052a051a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758073a85387535370 box30328_28_gram564_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x7063605263707630652063b86587867587656073605287326532873063b882b6b3a565a386738073875363708730b3105310321063b88673657280523170b31063b882b6b1a5b0a58673825331726072b052a051a1b0b2a072a063703270b31063b863a2a37231726072b052a051a1b071b0 box30328_28_gram564_run32_eq (box30328_28_gram564_run64_eq))

def box30328_28_gram564 : Tree 12 := .close 89 0x7063605263707630652063b86587867587656073605287326532873063b882b6b3a565a386738073875363708730b3105310321063b88673657280523170b31063b882b6b1a5b0a58673825331726072b052a051a1b0b2a072a063703270b31063b863a2a37231726072b052a051a1b071b086a0b2a082a072a0b310a2b5a0b5b1a5b0a5a67231726072b052a051a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758073a85387535370
private theorem box30328_28_gram564_checked : box30328_28_gram564.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram562_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram564_run (by decide +kernel)

def box30328_28_gram562 : Tree 12 := .split 4 0xa8b7875372a05370 5 7 (-158874691505272) box30328_28_gram563 box30328_28_gram564
private theorem box30328_28_gram562_checked : box30328_28_gram562.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram561_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram562_run box30328_28_gram562_left_eq box30328_28_gram562_right_eq box30328_28_gram563_checked box30328_28_gram564_checked

private def box30328_28_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram561_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram565_run0 : Option (Grid 12) := box30328_28_gram565_run0Rows.map Grid.ofRows
private theorem box30328_28_gram565_run0_eq : (box30328_28_gram561_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram565_run0 := by decide +kernel

private theorem box30328_28_gram565_run : box30328_28_gram561_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram565_run0 :=
  box30328_28_gram565_run0_eq

def box30328_28_gram565 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram565_checked : box30328_28_gram565.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram561_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram565_run (by decide +kernel)

def box30328_28_gram561 : Tree 12 := .split 10 0xb052b2a0a051a1b08230a0b56372b05232702150 0 7 (107688636678228) box30328_28_gram562 box30328_28_gram565
private theorem box30328_28_gram561_checked : box30328_28_gram561.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram560_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram561_run box30328_28_gram561_left_eq box30328_28_gram561_right_eq box30328_28_gram562_checked box30328_28_gram565_checked

private def box30328_28_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram560_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram566_run0 : Option (Grid 12) := box30328_28_gram566_run0Rows.map Grid.ofRows
private theorem box30328_28_gram566_run0_eq : (box30328_28_gram560_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram566_run0 := by decide +kernel

private theorem box30328_28_gram566_run : box30328_28_gram560_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram566_run0 :=
  box30328_28_gram566_run0_eq

def box30328_28_gram566 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram566_checked : box30328_28_gram566.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram560_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram566_run (by decide +kernel)

def box30328_28_gram560 : Tree 12 := .split 7 0x72b58073b2a0a0b5b0a5ba75b075 0 5 (175326014752101) box30328_28_gram561 box30328_28_gram566
private theorem box30328_28_gram560_checked : box30328_28_gram560.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram559_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram560_run box30328_28_gram560_left_eq box30328_28_gram560_right_eq box30328_28_gram561_checked box30328_28_gram566_checked

private def box30328_28_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram559_right.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_28_gram567_run0 : Option (Grid 12) := box30328_28_gram567_run0Rows.map Grid.ofRows
private theorem box30328_28_gram567_run0_eq : (box30328_28_gram559_right.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_28_gram567_run0 := by decide +kernel

private theorem box30328_28_gram567_run : box30328_28_gram559_right.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_28_gram567_run0 :=
  box30328_28_gram567_run0_eq

private def box30328_28_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram567_run0 0 0 0 5 (175326014752101) false).map Grid.toRows)
private def box30328_28_gram567_left : Option (Grid 12) := box30328_28_gram567_leftRows.map Grid.ofRows
private theorem box30328_28_gram567_left_eq : splitChild? row30328Orientation.signs box30328_28_gram567_run0 0 0 0 5 (175326014752101) false = box30328_28_gram567_left := by decide +kernel

private def box30328_28_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram567_run0 0 0 0 5 (175326014752101) true).map Grid.toRows)
private def box30328_28_gram567_right : Option (Grid 12) := box30328_28_gram567_rightRows.map Grid.ofRows
private theorem box30328_28_gram567_right_eq : splitChild? row30328Orientation.signs box30328_28_gram567_run0 0 0 0 5 (175326014752101) true = box30328_28_gram567_right := by decide +kernel

private def box30328_28_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram567_left.bind (run row30328Orientation.signs 11 0x72b5a0b5b0a5b052b2a072a0a0b5b0a5b052a0b52150))).map Grid.toRows)
private def box30328_28_gram568_run0 : Option (Grid 12) := box30328_28_gram568_run0Rows.map Grid.ofRows
private theorem box30328_28_gram568_run0_eq : (box30328_28_gram567_left.bind (run row30328Orientation.signs 11 0x72b5a0b5b0a5b052b2a072a0a0b5b0a5b052a0b52150)) = box30328_28_gram568_run0 := by decide +kernel

private theorem box30328_28_gram568_run : box30328_28_gram567_left.bind (run row30328Orientation.signs 11 0x72b5a0b5b0a5b052b2a072a0a0b5b0a5b052a0b52150) = box30328_28_gram568_run0 :=
  box30328_28_gram568_run0_eq

private def box30328_28_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram568_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram568_left : Option (Grid 12) := box30328_28_gram568_leftRows.map Grid.ofRows
private theorem box30328_28_gram568_left_eq : splitChild? row30328Orientation.signs box30328_28_gram568_run0 0 0 0 7 (107688636678228) false = box30328_28_gram568_left := by decide +kernel

private def box30328_28_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram568_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram568_right : Option (Grid 12) := box30328_28_gram568_rightRows.map Grid.ofRows
private theorem box30328_28_gram568_right_eq : splitChild? row30328Orientation.signs box30328_28_gram568_run0 0 0 0 7 (107688636678228) true = box30328_28_gram568_right := by decide +kernel

private def box30328_28_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram568_left.bind (run row30328Orientation.signs 9 0xb052b2a0a0b5a6726372b052b2a072a03270))).map Grid.toRows)
private def box30328_28_gram569_run0 : Option (Grid 12) := box30328_28_gram569_run0Rows.map Grid.ofRows
private theorem box30328_28_gram569_run0_eq : (box30328_28_gram568_left.bind (run row30328Orientation.signs 9 0xb052b2a0a0b5a6726372b052b2a072a03270)) = box30328_28_gram569_run0 := by decide +kernel

private theorem box30328_28_gram569_run : box30328_28_gram568_left.bind (run row30328Orientation.signs 9 0xb052b2a0a0b5a6726372b052b2a072a03270) = box30328_28_gram569_run0 :=
  box30328_28_gram569_run0_eq

private def box30328_28_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram569_run0 0 0 5 7 (-138766686591765) false).map Grid.toRows)
private def box30328_28_gram569_left : Option (Grid 12) := box30328_28_gram569_leftRows.map Grid.ofRows
private theorem box30328_28_gram569_left_eq : splitChild? row30328Orientation.signs box30328_28_gram569_run0 0 0 5 7 (-138766686591765) false = box30328_28_gram569_left := by decide +kernel

private def box30328_28_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram569_run0 0 0 5 7 (-138766686591765) true).map Grid.toRows)
private def box30328_28_gram569_right : Option (Grid 12) := box30328_28_gram569_rightRows.map Grid.ofRows
private theorem box30328_28_gram569_right_eq : splitChild? row30328Orientation.signs box30328_28_gram569_run0 0 0 5 7 (-138766686591765) true = box30328_28_gram569_right := by decide +kernel

private def box30328_28_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram569_left.bind (run row30328Orientation.signs 32 0x8073805282b6876586538253653263b865a38673827387536572a372b3105310321063b8b1a5b0a58673b052a05187b0a1b0b2a063703170b310b1a571a5807363a2317260723270a12071207210b3a7a2b572b5a0b571a5b05287b0a1b0b2a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram570_run0 : Option (Grid 12) := box30328_28_gram570_run0Rows.map Grid.ofRows
private theorem box30328_28_gram570_run0_eq : (box30328_28_gram569_left.bind (run row30328Orientation.signs 32 0x8073805282b6876586538253653263b865a38673827387536572a372b3105310321063b8b1a5b0a58673b052a05187b0a1b0b2a063703170b310b1a571a5807363a2317260723270a12071207210b3a7a2b572b5a0b571a5b05287b0a1b0b2a0a0b5b0a5ba75)) = box30328_28_gram570_run0 := by decide +kernel

private def box30328_28_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram570_run0.bind (run row30328Orientation.signs 19 0x8073805282b6876586538253653263b865a38673827387536572a372b3105310321063b8b1a5))).map Grid.toRows)
private def box30328_28_gram570_run32 : Option (Grid 12) := box30328_28_gram570_run32Rows.map Grid.ofRows
private theorem box30328_28_gram570_run32_eq : (box30328_28_gram570_run0.bind (run row30328Orientation.signs 19 0x8073805282b6876586538253653263b865a38673827387536572a372b3105310321063b8b1a5)) = box30328_28_gram570_run32 := by decide +kernel

private theorem box30328_28_gram570_run : box30328_28_gram569_left.bind (run row30328Orientation.signs 51 0x8073805282b6876586538253653263b865a38673827387536572a372b3105310321063b8b1a5b0a58673b052a05187b0a1b0b2a063703170b310b1a571a5807363a2317260723270a12071207210b3a7a2b572b5a0b571a5b05287b0a1b0b2a0a0b5b0a5ba75) = box30328_28_gram570_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x8073805282b6876586538253653263b865a38673827387536572a372b3105310321063b8b1a5b0a58673b052a05187b0a1b0b2a063703170b310b1a571a5807363a2317260723270a12071207210b3a7a2b572b5a0b571a5b05287b0a1b0b2a0a0b5b0a5ba75 box30328_28_gram570_run0_eq (box30328_28_gram570_run32_eq)

def box30328_28_gram570 : Tree 12 := .close 51 0x8073805282b6876586538253653263b865a38673827387536572a372b3105310321063b8b1a5b0a58673b052a05187b0a1b0b2a063703170b310b1a571a5807363a2317260723270a12071207210b3a7a2b572b5a0b571a5b05287b0a1b0b2a0a0b5b0a5ba75
private theorem box30328_28_gram570_checked : box30328_28_gram570.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram569_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram570_run (by decide +kernel)

private def box30328_28_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram569_right.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653282a06370b3105310321063b8a8b7a2b5b1a58675b275a17587656572a0726072b052a0513170b3107210a2b5b1a571a5a1723172327082307120721072b571a5b2758073b052a1b0b3a7b2a6a8b587b5a2b572b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram571_run0 : Option (Grid 12) := box30328_28_gram571_run0Rows.map Grid.ofRows
private theorem box30328_28_gram571_run0_eq : (box30328_28_gram569_right.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653282a06370b3105310321063b8a8b7a2b5b1a58675b275a17587656572a0726072b052a0513170b3107210a2b5b1a571a5a1723172327082307120721072b571a5b2758073b052a1b0b3a7b2a6a8b587b5a2b572b5a0b5b0a5ba75)) = box30328_28_gram571_run0 := by decide +kernel

private def box30328_28_gram571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram571_run0.bind (run row30328Orientation.signs 21 0x76535382653263b882b686538253653282a06370b3105310321063b8a8b7a2b5b1a58675b275a1758765))).map Grid.toRows)
private def box30328_28_gram571_run32 : Option (Grid 12) := box30328_28_gram571_run32Rows.map Grid.ofRows
private theorem box30328_28_gram571_run32_eq : (box30328_28_gram571_run0.bind (run row30328Orientation.signs 21 0x76535382653263b882b686538253653282a06370b3105310321063b8a8b7a2b5b1a58675b275a1758765)) = box30328_28_gram571_run32 := by decide +kernel

private theorem box30328_28_gram571_run : box30328_28_gram569_right.bind (run row30328Orientation.signs 53 0x76535382653263b882b686538253653282a06370b3105310321063b8a8b7a2b5b1a58675b275a17587656572a0726072b052a0513170b3107210a2b5b1a571a5a1723172327082307120721072b571a5b2758073b052a1b0b3a7b2a6a8b587b5a2b572b5a0b5b0a5ba75) = box30328_28_gram571_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x76535382653263b882b686538253653282a06370b3105310321063b8a8b7a2b5b1a58675b275a17587656572a0726072b052a0513170b3107210a2b5b1a571a5a1723172327082307120721072b571a5b2758073b052a1b0b3a7b2a6a8b587b5a2b572b5a0b5b0a5ba75 box30328_28_gram571_run0_eq (box30328_28_gram571_run32_eq)

def box30328_28_gram571 : Tree 12 := .close 53 0x76535382653263b882b686538253653282a06370b3105310321063b8a8b7a2b5b1a58675b275a17587656572a0726072b052a0513170b3107210a2b5b1a571a5a1723172327082307120721072b571a5b2758073b052a1b0b3a7b2a6a8b587b5a2b572b5a0b5b0a5ba75
private theorem box30328_28_gram571_checked : box30328_28_gram571.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram569_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram571_run (by decide +kernel)

def box30328_28_gram569 : Tree 12 := .split 9 0xb052b2a0a0b5a6726372b052b2a072a03270 5 7 (-138766686591765) box30328_28_gram570 box30328_28_gram571
private theorem box30328_28_gram569_checked : box30328_28_gram569.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram568_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram569_run box30328_28_gram569_left_eq box30328_28_gram569_right_eq box30328_28_gram570_checked box30328_28_gram571_checked

private def box30328_28_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram568_right.bind (run row30328Orientation.signs 32 0xa372317232a07130a372317272a032a063707130a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a0a2b5a0b5b1a571a5b0a5a372b052a1b0b2a072a032a0a370a2b572b5a0b5b052b2a0b0a5a0736372b052b2a03270))).map Grid.toRows)
private def box30328_28_gram572_run0 : Option (Grid 12) := box30328_28_gram572_run0Rows.map Grid.ofRows
private theorem box30328_28_gram572_run0_eq : (box30328_28_gram568_right.bind (run row30328Orientation.signs 32 0xa372317232a07130a372317272a032a063707130a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a0a2b5a0b5b1a571a5b0a5a372b052a1b0b2a072a032a0a370a2b572b5a0b5b052b2a0b0a5a0736372b052b2a03270)) = box30328_28_gram572_run0 := by decide +kernel

private def box30328_28_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram572_run0.bind (run row30328Orientation.signs 14 0xa372317232a07130a372317272a032a063707130a2b5a0b571a563a2))).map Grid.toRows)
private def box30328_28_gram572_run32 : Option (Grid 12) := box30328_28_gram572_run32Rows.map Grid.ofRows
private theorem box30328_28_gram572_run32_eq : (box30328_28_gram572_run0.bind (run row30328Orientation.signs 14 0xa372317232a07130a372317272a032a063707130a2b5a0b571a563a2)) = box30328_28_gram572_run32 := by decide +kernel

private theorem box30328_28_gram572_run : box30328_28_gram568_right.bind (run row30328Orientation.signs 46 0xa372317232a07130a372317272a032a063707130a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a0a2b5a0b5b1a571a5b0a5a372b052a1b0b2a072a032a0a370a2b572b5a0b5b052b2a0b0a5a0736372b052b2a03270) = box30328_28_gram572_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0xa372317232a07130a372317272a032a063707130a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a0a2b5a0b5b1a571a5b0a5a372b052a1b0b2a072a032a0a370a2b572b5a0b5b052b2a0b0a5a0736372b052b2a03270 box30328_28_gram572_run0_eq (box30328_28_gram572_run32_eq)

private def box30328_28_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram572_run32 0 0 5 7 (-138766686591765) false).map Grid.toRows)
private def box30328_28_gram572_left : Option (Grid 12) := box30328_28_gram572_leftRows.map Grid.ofRows
private theorem box30328_28_gram572_left_eq : splitChild? row30328Orientation.signs box30328_28_gram572_run32 0 0 5 7 (-138766686591765) false = box30328_28_gram572_left := by decide +kernel

private def box30328_28_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram572_run32 0 0 5 7 (-138766686591765) true).map Grid.toRows)
private def box30328_28_gram572_right : Option (Grid 12) := box30328_28_gram572_rightRows.map Grid.ofRows
private theorem box30328_28_gram572_right_eq : splitChild? row30328Orientation.signs box30328_28_gram572_run32 0 0 5 7 (-138766686591765) true = box30328_28_gram572_right := by decide +kernel

private def box30328_28_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram572_left.bind (run row30328Orientation.signs 32 0x8532327072607630852063b882b68675807360738253805260528732653287b032a08730b310531063b882b6a2b5a0b5b1a58673807382536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5b1a586738073a853a37231726072b05287b0a1b0b3a0b2a072a032a0713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b275867380738753a372b3a032a05370))).map Grid.toRows)
private def box30328_28_gram573_run0 : Option (Grid 12) := box30328_28_gram573_run0Rows.map Grid.ofRows
private theorem box30328_28_gram573_run0_eq : (box30328_28_gram572_left.bind (run row30328Orientation.signs 32 0x8532327072607630852063b882b68675807360738253805260528732653287b032a08730b310531063b882b6a2b5a0b5b1a58673807382536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5b1a586738073a853a37231726072b05287b0a1b0b3a0b2a072a032a0713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b275867380738753a372b3a032a05370)) = box30328_28_gram573_run0 := by decide +kernel

private def box30328_28_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram573_run0.bind (run row30328Orientation.signs 32 0x8532327072607630852063b882b68675807360738253805260528732653287b032a08730b310531063b882b6a2b5a0b5b1a58673807382536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5))).map Grid.toRows)
private def box30328_28_gram573_run32 : Option (Grid 12) := box30328_28_gram573_run32Rows.map Grid.ofRows
private theorem box30328_28_gram573_run32_eq : (box30328_28_gram573_run0.bind (run row30328Orientation.signs 32 0x8532327072607630852063b882b68675807360738253805260528732653287b032a08730b310531063b882b6a2b5a0b5b1a58673807382536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5)) = box30328_28_gram573_run32 := by decide +kernel

private def box30328_28_gram573_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram573_run32.bind (run row30328Orientation.signs 15 0x8532327072607630852063b882b686758073607382538052605287326532))).map Grid.toRows)
private def box30328_28_gram573_run64 : Option (Grid 12) := box30328_28_gram573_run64Rows.map Grid.ofRows
private theorem box30328_28_gram573_run64_eq : (box30328_28_gram573_run32.bind (run row30328Orientation.signs 15 0x8532327072607630852063b882b686758073607382538052605287326532)) = box30328_28_gram573_run64 := by decide +kernel

private theorem box30328_28_gram573_run : box30328_28_gram572_left.bind (run row30328Orientation.signs 79 0x8532327072607630852063b882b68675807360738253805260528732653287b032a08730b310531063b882b6a2b5a0b5b1a58673807382536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5b1a586738073a853a37231726072b05287b0a1b0b3a0b2a072a032a0713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b275867380738753a372b3a032a05370) = box30328_28_gram573_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x8532327072607630852063b882b68675807360738253805260528732653287b032a08730b310531063b882b6a2b5a0b5b1a58673807382536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5b1a586738073a853a37231726072b05287b0a1b0b3a0b2a072a032a0713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b275867380738753a372b3a032a05370 box30328_28_gram573_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x8532327072607630852063b882b68675807360738253805260528732653287b032a08730b310531063b882b6a2b5a0b5b1a58673807382536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5 box30328_28_gram573_run32_eq (box30328_28_gram573_run64_eq))

def box30328_28_gram573 : Tree 12 := .close 79 0x8532327072607630852063b882b68675807360738253805260528732653287b032a08730b310531063b882b6a2b5a0b5b1a58673807382536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5b1a586738073a853a37231726072b05287b0a1b0b3a0b2a072a032a0713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b275867380738753a372b3a032a05370
private theorem box30328_28_gram573_checked : box30328_28_gram573.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram572_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram573_run (by decide +kernel)

private def box30328_28_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram572_right.bind (run row30328Orientation.signs 32 0x7653538232a0652063b8a3b782b6a2b5607386538253653282a06370b3105310321063b8a8b782b68675b27580736572607287b031707130b310b3a772b5b1a571a5b0a5ba75317232a07130))).map Grid.toRows)
private def box30328_28_gram574_run0 : Option (Grid 12) := box30328_28_gram574_run0Rows.map Grid.ofRows
private theorem box30328_28_gram574_run0_eq : (box30328_28_gram572_right.bind (run row30328Orientation.signs 32 0x7653538232a0652063b8a3b782b6a2b5607386538253653282a06370b3105310321063b8a8b782b68675b27580736572607287b031707130b310b3a772b5b1a571a5b0a5ba75317232a07130)) = box30328_28_gram574_run0 := by decide +kernel

private def box30328_28_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram574_run0.bind (run row30328Orientation.signs 6 0x7653538232a0652063b8a3b7))).map Grid.toRows)
private def box30328_28_gram574_run32 : Option (Grid 12) := box30328_28_gram574_run32Rows.map Grid.ofRows
private theorem box30328_28_gram574_run32_eq : (box30328_28_gram574_run0.bind (run row30328Orientation.signs 6 0x7653538232a0652063b8a3b7)) = box30328_28_gram574_run32 := by decide +kernel

private theorem box30328_28_gram574_run : box30328_28_gram572_right.bind (run row30328Orientation.signs 38 0x7653538232a0652063b8a3b782b6a2b5607386538253653282a06370b3105310321063b8a8b782b68675b27580736572607287b031707130b310b3a772b5b1a571a5b0a5ba75317232a07130) = box30328_28_gram574_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x7653538232a0652063b8a3b782b6a2b5607386538253653282a06370b3105310321063b8a8b782b68675b27580736572607287b031707130b310b3a772b5b1a571a5b0a5ba75317232a07130 box30328_28_gram574_run0_eq (box30328_28_gram574_run32_eq)

def box30328_28_gram574 : Tree 12 := .close 38 0x7653538232a0652063b8a3b782b6a2b5607386538253653282a06370b3105310321063b8a8b782b68675b27580736572607287b031707130b310b3a772b5b1a571a5b0a5ba75317232a07130
private theorem box30328_28_gram574_checked : box30328_28_gram574.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram572_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram574_run (by decide +kernel)

def box30328_28_gram572 : Tree 12 := .split 46 0xa372317232a07130a372317272a032a063707130a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a0a2b5a0b5b1a571a5b0a5a372b052a1b0b2a072a032a0a370a2b572b5a0b5b052b2a0b0a5a0736372b052b2a03270 5 7 (-138766686591765) box30328_28_gram573 box30328_28_gram574
private theorem box30328_28_gram572_checked : box30328_28_gram572.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram568_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram572_run box30328_28_gram572_left_eq box30328_28_gram572_right_eq box30328_28_gram573_checked box30328_28_gram574_checked

def box30328_28_gram568 : Tree 12 := .split 11 0x72b5a0b5b0a5b052b2a072a0a0b5b0a5b052a0b52150 0 7 (107688636678228) box30328_28_gram569 box30328_28_gram572
private theorem box30328_28_gram568_checked : box30328_28_gram568.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram567_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram568_run box30328_28_gram568_left_eq box30328_28_gram568_right_eq box30328_28_gram569_checked box30328_28_gram572_checked

private def box30328_28_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram567_right.bind (run row30328Orientation.signs 32 0xa1b0b2a0a2b5b1a563a2b052a1b0b2a0a2b5a0b58073b05287b0b2a0a2b572b5a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_28_gram575_run0 : Option (Grid 12) := box30328_28_gram575_run0Rows.map Grid.ofRows
private theorem box30328_28_gram575_run0_eq : (box30328_28_gram567_right.bind (run row30328Orientation.signs 32 0xa1b0b2a0a2b5b1a563a2b052a1b0b2a0a2b5a0b58073b05287b0b2a0a2b572b5a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b0522150)) = box30328_28_gram575_run0 := by decide +kernel

private theorem box30328_28_gram575_run : box30328_28_gram567_right.bind (run row30328Orientation.signs 32 0xa1b0b2a0a2b5b1a563a2b052a1b0b2a0a2b5a0b58073b05287b0b2a0a2b572b5a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b0522150) = box30328_28_gram575_run0 :=
  box30328_28_gram575_run0_eq

private def box30328_28_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram575_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram575_left : Option (Grid 12) := box30328_28_gram575_leftRows.map Grid.ofRows
private theorem box30328_28_gram575_left_eq : splitChild? row30328Orientation.signs box30328_28_gram575_run0 0 0 0 7 (107688636678228) false = box30328_28_gram575_left := by decide +kernel

private def box30328_28_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram575_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram575_right : Option (Grid 12) := box30328_28_gram575_rightRows.map Grid.ofRows
private theorem box30328_28_gram575_right_eq : splitChild? row30328Orientation.signs box30328_28_gram575_run0 0 0 0 7 (107688636678228) true = box30328_28_gram575_right := by decide +kernel

private def box30328_28_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram575_left.bind (run row30328Orientation.signs 5 0xa37263703270607272a0))).map Grid.toRows)
private def box30328_28_gram576_run0 : Option (Grid 12) := box30328_28_gram576_run0Rows.map Grid.ofRows
private theorem box30328_28_gram576_run0_eq : (box30328_28_gram575_left.bind (run row30328Orientation.signs 5 0xa37263703270607272a0)) = box30328_28_gram576_run0 := by decide +kernel

private theorem box30328_28_gram576_run : box30328_28_gram575_left.bind (run row30328Orientation.signs 5 0xa37263703270607272a0) = box30328_28_gram576_run0 :=
  box30328_28_gram576_run0_eq

private def box30328_28_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram576_run0 0 0 5 7 (-138766686591765) false).map Grid.toRows)
private def box30328_28_gram576_left : Option (Grid 12) := box30328_28_gram576_leftRows.map Grid.ofRows
private theorem box30328_28_gram576_left_eq : splitChild? row30328Orientation.signs box30328_28_gram576_run0 0 0 5 7 (-138766686591765) false = box30328_28_gram576_left := by decide +kernel

private def box30328_28_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram576_run0 0 0 5 7 (-138766686591765) true).map Grid.toRows)
private def box30328_28_gram576_right : Option (Grid 12) := box30328_28_gram576_rightRows.map Grid.ofRows
private theorem box30328_28_gram576_right_eq : splitChild? row30328Orientation.signs box30328_28_gram576_run0 0 0 5 7 (-138766686591765) true = box30328_28_gram576_right := by decide +kernel

private def box30328_28_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram576_left.bind (run row30328Orientation.signs 32 0x70867685867587658073607380526052653282a06370873063b8a8b782b6b3a58765867380736073a853875365728052653282a063706520b3105310321063b882b6a2b5a0b5b1a586736072b0528052a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758673875353707150))).map Grid.toRows)
private def box30328_28_gram577_run0 : Option (Grid 12) := box30328_28_gram577_run0Rows.map Grid.ofRows
private theorem box30328_28_gram577_run0_eq : (box30328_28_gram576_left.bind (run row30328Orientation.signs 32 0x70867685867587658073607380526052653282a06370873063b8a8b782b6b3a58765867380736073a853875365728052653282a063706520b3105310321063b882b6a2b5a0b5b1a586736072b0528052a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758673875353707150)) = box30328_28_gram577_run0 := by decide +kernel

private def box30328_28_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram577_run0.bind (run row30328Orientation.signs 32 0x70867685867587658073607380526052653282a06370873063b8a8b782b6b3a58765867380736073a853875365728052653282a063706520b3105310321063b882b6a2b5a0b5b1a586736072b0528052a1b0b2a082a072a063703170b310))).map Grid.toRows)
private def box30328_28_gram577_run32 : Option (Grid 12) := box30328_28_gram577_run32Rows.map Grid.ofRows
private theorem box30328_28_gram577_run32_eq : (box30328_28_gram577_run0.bind (run row30328Orientation.signs 32 0x70867685867587658073607380526052653282a06370873063b8a8b782b6b3a58765867380736073a853875365728052653282a063706520b3105310321063b882b6a2b5a0b5b1a586736072b0528052a1b0b2a082a072a063703170b310)) = box30328_28_gram577_run32 := by decide +kernel

private def box30328_28_gram577_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram577_run32.bind (run row30328Orientation.signs 15 0x70867685867587658073607380526052653282a06370873063b8a8b782b6))).map Grid.toRows)
private def box30328_28_gram577_run64 : Option (Grid 12) := box30328_28_gram577_run64Rows.map Grid.ofRows
private theorem box30328_28_gram577_run64_eq : (box30328_28_gram577_run32.bind (run row30328Orientation.signs 15 0x70867685867587658073607380526052653282a06370873063b8a8b782b6)) = box30328_28_gram577_run64 := by decide +kernel

private theorem box30328_28_gram577_run : box30328_28_gram576_left.bind (run row30328Orientation.signs 79 0x70867685867587658073607380526052653282a06370873063b8a8b782b6b3a58765867380736073a853875365728052653282a063706520b3105310321063b882b6a2b5a0b5b1a586736072b0528052a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758673875353707150) = box30328_28_gram577_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x70867685867587658073607380526052653282a06370873063b8a8b782b6b3a58765867380736073a853875365728052653282a063706520b3105310321063b882b6a2b5a0b5b1a586736072b0528052a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758673875353707150 box30328_28_gram577_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x70867685867587658073607380526052653282a06370873063b8a8b782b6b3a58765867380736073a853875365728052653282a063706520b3105310321063b882b6a2b5a0b5b1a586736072b0528052a1b0b2a082a072a063703170b310 box30328_28_gram577_run32_eq (box30328_28_gram577_run64_eq))

def box30328_28_gram577 : Tree 12 := .close 79 0x70867685867587658073607380526052653282a06370873063b8a8b782b6b3a58765867380736073a853875365728052653282a063706520b3105310321063b882b6a2b5a0b5b1a586736072b0528052a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758673875353707150
private theorem box30328_28_gram577_checked : box30328_28_gram577.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram576_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram577_run (by decide +kernel)

private def box30328_28_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram576_right.bind (run row30328Orientation.signs 32 0x8752873232707260762082b660738653825365325310321063b8867382a063703170b31063b8a8b782b6b1a58673b3a26572a37231726072b05287b0a1b0b2a072a03270712065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275))).map Grid.toRows)
private def box30328_28_gram578_run0 : Option (Grid 12) := box30328_28_gram578_run0Rows.map Grid.ofRows
private theorem box30328_28_gram578_run0_eq : (box30328_28_gram576_right.bind (run row30328Orientation.signs 32 0x8752873232707260762082b660738653825365325310321063b8867382a063703170b31063b8a8b782b6b1a58673b3a26572a37231726072b05287b0a1b0b2a072a03270712065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275)) = box30328_28_gram578_run0 := by decide +kernel

private def box30328_28_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram578_run0.bind (run row30328Orientation.signs 13 0x8752873232707260762082b660738653825365325310321063b8))).map Grid.toRows)
private def box30328_28_gram578_run32 : Option (Grid 12) := box30328_28_gram578_run32Rows.map Grid.ofRows
private theorem box30328_28_gram578_run32_eq : (box30328_28_gram578_run0.bind (run row30328Orientation.signs 13 0x8752873232707260762082b660738653825365325310321063b8)) = box30328_28_gram578_run32 := by decide +kernel

private theorem box30328_28_gram578_run : box30328_28_gram576_right.bind (run row30328Orientation.signs 45 0x8752873232707260762082b660738653825365325310321063b8867382a063703170b31063b8a8b782b6b1a58673b3a26572a37231726072b05287b0a1b0b2a072a03270712065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275) = box30328_28_gram578_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x8752873232707260762082b660738653825365325310321063b8867382a063703170b31063b8a8b782b6b1a58673b3a26572a37231726072b05287b0a1b0b2a072a03270712065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275 box30328_28_gram578_run0_eq (box30328_28_gram578_run32_eq)

def box30328_28_gram578 : Tree 12 := .close 45 0x8752873232707260762082b660738653825365325310321063b8867382a063703170b31063b8a8b782b6b1a58673b3a26572a37231726072b05287b0a1b0b2a072a03270712065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275
private theorem box30328_28_gram578_checked : box30328_28_gram578.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram576_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram578_run (by decide +kernel)

def box30328_28_gram576 : Tree 12 := .split 5 0xa37263703270607272a0 5 7 (-138766686591765) box30328_28_gram577 box30328_28_gram578
private theorem box30328_28_gram576_checked : box30328_28_gram576.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram575_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram576_run box30328_28_gram576_left_eq box30328_28_gram576_right_eq box30328_28_gram577_checked box30328_28_gram578_checked

private def box30328_28_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram575_right.bind (run row30328Orientation.signs 32 0x8073805287b082a0a850852082b6a2b5b0a58073805287b0b2a082a08670873082b6a2b5a0b56072b052805286a0b2a082a072a0a8b782b6a2b5a0b580736072b05287b086a0b2a072a0a8b7a0b5b0a5a0738073a853a672607287b0a37053707250))).map Grid.toRows)
private def box30328_28_gram579_run0 : Option (Grid 12) := box30328_28_gram579_run0Rows.map Grid.ofRows
private theorem box30328_28_gram579_run0_eq : (box30328_28_gram575_right.bind (run row30328Orientation.signs 32 0x8073805287b082a0a850852082b6a2b5b0a58073805287b0b2a082a08670873082b6a2b5a0b56072b052805286a0b2a082a072a0a8b782b6a2b5a0b580736072b05287b086a0b2a072a0a8b7a0b5b0a5a0738073a853a672607287b0a37053707250)) = box30328_28_gram579_run0 := by decide +kernel

private def box30328_28_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram579_run0.bind (run row30328Orientation.signs 17 0x8073805287b082a0a850852082b6a2b5b0a58073805287b0b2a082a08670873082b6))).map Grid.toRows)
private def box30328_28_gram579_run32 : Option (Grid 12) := box30328_28_gram579_run32Rows.map Grid.ofRows
private theorem box30328_28_gram579_run32_eq : (box30328_28_gram579_run0.bind (run row30328Orientation.signs 17 0x8073805287b082a0a850852082b6a2b5b0a58073805287b0b2a082a08670873082b6)) = box30328_28_gram579_run32 := by decide +kernel

private theorem box30328_28_gram579_run : box30328_28_gram575_right.bind (run row30328Orientation.signs 49 0x8073805287b082a0a850852082b6a2b5b0a58073805287b0b2a082a08670873082b6a2b5a0b56072b052805286a0b2a082a072a0a8b782b6a2b5a0b580736072b05287b086a0b2a072a0a8b7a0b5b0a5a0738073a853a672607287b0a37053707250) = box30328_28_gram579_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x8073805287b082a0a850852082b6a2b5b0a58073805287b0b2a082a08670873082b6a2b5a0b56072b052805286a0b2a082a072a0a8b782b6a2b5a0b580736072b05287b086a0b2a072a0a8b7a0b5b0a5a0738073a853a672607287b0a37053707250 box30328_28_gram579_run0_eq (box30328_28_gram579_run32_eq)

def box30328_28_gram579 : Tree 12 := .close 49 0x8073805287b082a0a850852082b6a2b5b0a58073805287b0b2a082a08670873082b6a2b5a0b56072b052805286a0b2a082a072a0a8b782b6a2b5a0b580736072b05287b086a0b2a072a0a8b7a0b5b0a5a0738073a853a672607287b0a37053707250
private theorem box30328_28_gram579_checked : box30328_28_gram579.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram575_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram579_run (by decide +kernel)

def box30328_28_gram575 : Tree 12 := .split 32 0xa1b0b2a0a2b5b1a563a2b052a1b0b2a0a2b5a0b58073b05287b0b2a0a2b572b5a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b0522150 0 7 (107688636678228) box30328_28_gram576 box30328_28_gram579
private theorem box30328_28_gram575_checked : box30328_28_gram575.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram567_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram575_run box30328_28_gram575_left_eq box30328_28_gram575_right_eq box30328_28_gram576_checked box30328_28_gram579_checked

def box30328_28_gram567 : Tree 12 := .split 2 0xb2a5ba75 0 5 (175326014752101) box30328_28_gram568 box30328_28_gram575
private theorem box30328_28_gram567_checked : box30328_28_gram567.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram559_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram567_run box30328_28_gram567_left_eq box30328_28_gram567_right_eq box30328_28_gram568_checked box30328_28_gram575_checked

def box30328_28_gram559 : Tree 12 := .split 1 0xa073 5 7 (-148820689048518) box30328_28_gram560 box30328_28_gram567
theorem box30328_28_gram559_checked : box30328_28_gram559.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram535_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram559_run box30328_28_gram559_left_eq box30328_28_gram559_right_eq box30328_28_gram560_checked box30328_28_gram567_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
