module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27696_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27696_4_start : Option (Grid 12) := box27696_4_startRows.map Grid.ofRows
private theorem box27696_4_start_eq : (some (angleStart row27696Pattern row27696Cuts (205635062673177, 206004498580110))) = box27696_4_start := by decide +kernel

private def box27696_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_start.bind (run row27696Orientation.signs 12 0x321021303210b386a6957395618398638563756376818531))).map Grid.toRows)
private def box27696_4_gram0_run0 : Option (Grid 12) := box27696_4_gram0_run0Rows.map Grid.ofRows
private theorem box27696_4_gram0_run0_eq : (box27696_4_start.bind (run row27696Orientation.signs 12 0x321021303210b386a6957395618398638563756376818531)) = box27696_4_gram0_run0 := by decide +kernel

private theorem box27696_4_gram0_run : box27696_4_start.bind (run row27696Orientation.signs 12 0x321021303210b386a6957395618398638563756376818531) = box27696_4_gram0_run0 :=
  box27696_4_gram0_run0_eq

private def box27696_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram0_run0 0 0 7 11 (-112494026408898) false).map Grid.toRows)
private def box27696_4_gram0_left : Option (Grid 12) := box27696_4_gram0_leftRows.map Grid.ofRows
private theorem box27696_4_gram0_left_eq : splitChild? row27696Orientation.signs box27696_4_gram0_run0 0 0 7 11 (-112494026408898) false = box27696_4_gram0_left := by decide +kernel

private def box27696_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram0_run0 0 0 7 11 (-112494026408898) true).map Grid.toRows)
private def box27696_4_gram0_right : Option (Grid 12) := box27696_4_gram0_rightRows.map Grid.ofRows
private theorem box27696_4_gram0_right_eq : splitChild? row27696Orientation.signs box27696_4_gram0_run0 0 0 7 11 (-112494026408898) true = box27696_4_gram0_right := by decide +kernel

private def box27696_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram0_left.bind (run row27696Orientation.signs 16 0x96b79753765375ba73b8b397b796b593975375ba73b8b365b593b397b79676b2))).map Grid.toRows)
private def box27696_4_gram1_run0 : Option (Grid 12) := box27696_4_gram1_run0Rows.map Grid.ofRows
private theorem box27696_4_gram1_run0_eq : (box27696_4_gram0_left.bind (run row27696Orientation.signs 16 0x96b79753765375ba73b8b397b796b593975375ba73b8b365b593b397b79676b2)) = box27696_4_gram1_run0 := by decide +kernel

private theorem box27696_4_gram1_run : box27696_4_gram0_left.bind (run row27696Orientation.signs 16 0x96b79753765375ba73b8b397b796b593975375ba73b8b365b593b397b79676b2) = box27696_4_gram1_run0 :=
  box27696_4_gram1_run0_eq

def box27696_4_gram1 : Tree 12 := .close 16 0x96b79753765375ba73b8b397b796b593975375ba73b8b365b593b397b79676b2
private theorem box27696_4_gram1_checked : box27696_4_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box27696_4_gram1_run (by decide +kernel)

private def box27696_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram0_right.bind (run row27696Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box27696_4_gram2_run0 : Option (Grid 12) := box27696_4_gram2_run0Rows.map Grid.ofRows
private theorem box27696_4_gram2_run0_eq : (box27696_4_gram0_right.bind (run row27696Orientation.signs 1 0xa8b7)) = box27696_4_gram2_run0 := by decide +kernel

private theorem box27696_4_gram2_run : box27696_4_gram0_right.bind (run row27696Orientation.signs 1 0xa8b7) = box27696_4_gram2_run0 :=
  box27696_4_gram2_run0_eq

private def box27696_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram2_run0 0 0 6 7 (100337879047748) false).map Grid.toRows)
private def box27696_4_gram2_left : Option (Grid 12) := box27696_4_gram2_leftRows.map Grid.ofRows
private theorem box27696_4_gram2_left_eq : splitChild? row27696Orientation.signs box27696_4_gram2_run0 0 0 6 7 (100337879047748) false = box27696_4_gram2_left := by decide +kernel

private def box27696_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram2_run0 0 0 6 7 (100337879047748) true).map Grid.toRows)
private def box27696_4_gram2_right : Option (Grid 12) := box27696_4_gram2_rightRows.map Grid.ofRows
private theorem box27696_4_gram2_right_eq : splitChild? row27696Orientation.signs box27696_4_gram2_run0 0 0 6 7 (100337879047748) true = box27696_4_gram2_right := by decide +kernel

private def box27696_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram2_left.bind (run row27696Orientation.signs 1 0x7386))).map Grid.toRows)
private def box27696_4_gram3_run0 : Option (Grid 12) := box27696_4_gram3_run0Rows.map Grid.ofRows
private theorem box27696_4_gram3_run0_eq : (box27696_4_gram2_left.bind (run row27696Orientation.signs 1 0x7386)) = box27696_4_gram3_run0 := by decide +kernel

private theorem box27696_4_gram3_run : box27696_4_gram2_left.bind (run row27696Orientation.signs 1 0x7386) = box27696_4_gram3_run0 :=
  box27696_4_gram3_run0_eq

private def box27696_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram3_run0 0 0 7 11 (-65738790323292) false).map Grid.toRows)
private def box27696_4_gram3_left : Option (Grid 12) := box27696_4_gram3_leftRows.map Grid.ofRows
private theorem box27696_4_gram3_left_eq : splitChild? row27696Orientation.signs box27696_4_gram3_run0 0 0 7 11 (-65738790323292) false = box27696_4_gram3_left := by decide +kernel

private def box27696_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram3_run0 0 0 7 11 (-65738790323292) true).map Grid.toRows)
private def box27696_4_gram3_right : Option (Grid 12) := box27696_4_gram3_rightRows.map Grid.ofRows
private theorem box27696_4_gram3_right_eq : splitChild? row27696Orientation.signs box27696_4_gram3_run0 0 0 7 11 (-65738790323292) true = box27696_4_gram3_right := by decide +kernel

private theorem box27696_4_gram4_run : box27696_4_gram3_left.bind (run row27696Orientation.signs 0 0x0) = box27696_4_gram3_left :=
  run_from_zero row27696Orientation.signs 0 box27696_4_gram3_left

private def box27696_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram3_left 0 0 6 7 (59660716642717) false).map Grid.toRows)
private def box27696_4_gram4_left : Option (Grid 12) := box27696_4_gram4_leftRows.map Grid.ofRows
private theorem box27696_4_gram4_left_eq : splitChild? row27696Orientation.signs box27696_4_gram3_left 0 0 6 7 (59660716642717) false = box27696_4_gram4_left := by decide +kernel

private def box27696_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram3_left 0 0 6 7 (59660716642717) true).map Grid.toRows)
private def box27696_4_gram4_right : Option (Grid 12) := box27696_4_gram4_rightRows.map Grid.ofRows
private theorem box27696_4_gram4_right_eq : splitChild? row27696Orientation.signs box27696_4_gram3_left 0 0 6 7 (59660716642717) true = box27696_4_gram4_right := by decide +kernel

private def box27696_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram4_left.bind (run row27696Orientation.signs 29 0xa37676a563a57385a675a365736575a3a673a65385baa3b8b5a75376a865a365a673a65385ba75bab5a7a395a365b5937563a3b8a6877386b376))).map Grid.toRows)
private def box27696_4_gram5_run0 : Option (Grid 12) := box27696_4_gram5_run0Rows.map Grid.ofRows
private theorem box27696_4_gram5_run0_eq : (box27696_4_gram4_left.bind (run row27696Orientation.signs 29 0xa37676a563a57385a675a365736575a3a673a65385baa3b8b5a75376a865a365a673a65385ba75bab5a7a395a365b5937563a3b8a6877386b376)) = box27696_4_gram5_run0 := by decide +kernel

private theorem box27696_4_gram5_run : box27696_4_gram4_left.bind (run row27696Orientation.signs 29 0xa37676a563a57385a675a365736575a3a673a65385baa3b8b5a75376a865a365a673a65385ba75bab5a7a395a365b5937563a3b8a6877386b376) = box27696_4_gram5_run0 :=
  box27696_4_gram5_run0_eq

def box27696_4_gram5 : Tree 12 := .close 29 0xa37676a563a57385a675a365736575a3a673a65385baa3b8b5a75376a865a365a673a65385ba75bab5a7a395a365b5937563a3b8a6877386b376
private theorem box27696_4_gram5_checked : box27696_4_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27696_4_gram5_run (by decide +kernel)

private def box27696_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram4_right.bind (run row27696Orientation.signs 26 0x85baa89598532130321085baa895985385baa8959853213085ba75ba3276a895b593985373b8b365b59385bab365b593b365b576))).map Grid.toRows)
private def box27696_4_gram6_run0 : Option (Grid 12) := box27696_4_gram6_run0Rows.map Grid.ofRows
private theorem box27696_4_gram6_run0_eq : (box27696_4_gram4_right.bind (run row27696Orientation.signs 26 0x85baa89598532130321085baa895985385baa8959853213085ba75ba3276a895b593985373b8b365b59385bab365b593b365b576)) = box27696_4_gram6_run0 := by decide +kernel

private theorem box27696_4_gram6_run : box27696_4_gram4_right.bind (run row27696Orientation.signs 26 0x85baa89598532130321085baa895985385baa8959853213085ba75ba3276a895b593985373b8b365b59385bab365b593b365b576) = box27696_4_gram6_run0 :=
  box27696_4_gram6_run0_eq

private def box27696_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram6_run0 0 0 7 11 (-89116408366095) false).map Grid.toRows)
private def box27696_4_gram6_left : Option (Grid 12) := box27696_4_gram6_leftRows.map Grid.ofRows
private theorem box27696_4_gram6_left_eq : splitChild? row27696Orientation.signs box27696_4_gram6_run0 0 0 7 11 (-89116408366095) false = box27696_4_gram6_left := by decide +kernel

private def box27696_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram6_run0 0 0 7 11 (-89116408366095) true).map Grid.toRows)
private def box27696_4_gram6_right : Option (Grid 12) := box27696_4_gram6_rightRows.map Grid.ofRows
private theorem box27696_4_gram6_right_eq : splitChild? row27696Orientation.signs box27696_4_gram6_run0 0 0 7 11 (-89116408366095) true = box27696_4_gram6_right := by decide +kernel

private def box27696_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram6_left.bind (run row27696Orientation.signs 32 0x735232a05230321075ba53a932a9a287528792a6b596a9869586a3868276a895a395a095638576a395a3a673a07385637563a9539853a653865382615031213075ba63b985a953a973b8b3a8a386327698a5a895a3956185a36550739853a65370626031321085baa3b873b8a8b7a6b782b7a8956185985321303210))).map Grid.toRows)
private def box27696_4_gram7_run0 : Option (Grid 12) := box27696_4_gram7_run0Rows.map Grid.ofRows
private theorem box27696_4_gram7_run0_eq : (box27696_4_gram6_left.bind (run row27696Orientation.signs 32 0x735232a05230321075ba53a932a9a287528792a6b596a9869586a3868276a895a395a095638576a395a3a673a07385637563a9539853a653865382615031213075ba63b985a953a973b8b3a8a386327698a5a895a3956185a36550739853a65370626031321085baa3b873b8a8b7a6b782b7a8956185985321303210)) = box27696_4_gram7_run0 := by decide +kernel

private def box27696_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram7_run0.bind (run row27696Orientation.signs 30 0x735232a05230321075ba53a932a9a287528792a6b596a9869586a3868276a895a395a095638576a395a3a673a07385637563a9539853a65386538261))).map Grid.toRows)
private def box27696_4_gram7_run32 : Option (Grid 12) := box27696_4_gram7_run32Rows.map Grid.ofRows
private theorem box27696_4_gram7_run32_eq : (box27696_4_gram7_run0.bind (run row27696Orientation.signs 30 0x735232a05230321075ba53a932a9a287528792a6b596a9869586a3868276a895a395a095638576a395a3a673a07385637563a9539853a65386538261)) = box27696_4_gram7_run32 := by decide +kernel

private theorem box27696_4_gram7_run : box27696_4_gram6_left.bind (run row27696Orientation.signs 62 0x735232a05230321075ba53a932a9a287528792a6b596a9869586a3868276a895a395a095638576a395a3a673a07385637563a9539853a653865382615031213075ba63b985a953a973b8b3a8a386327698a5a895a3956185a36550739853a65370626031321085baa3b873b8a8b7a6b782b7a8956185985321303210) = box27696_4_gram7_run32 :=
  run_from_eq row27696Orientation.signs 32 30 0x735232a05230321075ba53a932a9a287528792a6b596a9869586a3868276a895a395a095638576a395a3a673a07385637563a9539853a653865382615031213075ba63b985a953a973b8b3a8a386327698a5a895a3956185a36550739853a65370626031321085baa3b873b8a8b7a6b782b7a8956185985321303210 box27696_4_gram7_run0_eq (box27696_4_gram7_run32_eq)

def box27696_4_gram7 : Tree 12 := .close 62 0x735232a05230321075ba53a932a9a287528792a6b596a9869586a3868276a895a395a095638576a395a3a673a07385637563a9539853a653865382615031213075ba63b985a953a973b8b3a8a386327698a5a895a3956185a36550739853a65370626031321085baa3b873b8a8b7a6b782b7a8956185985321303210
private theorem box27696_4_gram7_checked : box27696_4_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27696_4_gram7_run (by decide +kernel)

private def box27696_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram6_right.bind (run row27696Orientation.signs 32 0x321021303210a4b7a49021303210a0983276738575a3a0728051a287a095a05182b75073706282616031a186a39573859185618570949853a65385baa3b8a8b7a6b797b6))).map Grid.toRows)
private def box27696_4_gram8_run0 : Option (Grid 12) := box27696_4_gram8_run0Rows.map Grid.ofRows
private theorem box27696_4_gram8_run0_eq : (box27696_4_gram6_right.bind (run row27696Orientation.signs 32 0x321021303210a4b7a49021303210a0983276738575a3a0728051a287a095a05182b75073706282616031a186a39573859185618570949853a65385baa3b8a8b7a6b797b6)) = box27696_4_gram8_run0 := by decide +kernel

private def box27696_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram8_run0.bind (run row27696Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box27696_4_gram8_run32 : Option (Grid 12) := box27696_4_gram8_run32Rows.map Grid.ofRows
private theorem box27696_4_gram8_run32_eq : (box27696_4_gram8_run0.bind (run row27696Orientation.signs 2 0x32102130)) = box27696_4_gram8_run32 := by decide +kernel

private theorem box27696_4_gram8_run : box27696_4_gram6_right.bind (run row27696Orientation.signs 34 0x321021303210a4b7a49021303210a0983276738575a3a0728051a287a095a05182b75073706282616031a186a39573859185618570949853a65385baa3b8a8b7a6b797b6) = box27696_4_gram8_run32 :=
  run_from_eq row27696Orientation.signs 32 2 0x321021303210a4b7a49021303210a0983276738575a3a0728051a287a095a05182b75073706282616031a186a39573859185618570949853a65385baa3b8a8b7a6b797b6 box27696_4_gram8_run0_eq (box27696_4_gram8_run32_eq)

private def box27696_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram8_run32 0 0 6 7 (79999297845232) false).map Grid.toRows)
private def box27696_4_gram8_left : Option (Grid 12) := box27696_4_gram8_leftRows.map Grid.ofRows
private theorem box27696_4_gram8_left_eq : splitChild? row27696Orientation.signs box27696_4_gram8_run32 0 0 6 7 (79999297845232) false = box27696_4_gram8_left := by decide +kernel

private def box27696_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_4_gram8_run32 0 0 6 7 (79999297845232) true).map Grid.toRows)
private def box27696_4_gram8_right : Option (Grid 12) := box27696_4_gram8_rightRows.map Grid.ofRows
private theorem box27696_4_gram8_right_eq : splitChild? row27696Orientation.signs box27696_4_gram8_run32 0 0 6 7 (79999297845232) true = box27696_4_gram8_right := by decide +kernel

private def box27696_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram8_left.bind (run row27696Orientation.signs 8 0x1063607260316185709485ba97b6b576))).map Grid.toRows)
private def box27696_4_gram9_run0 : Option (Grid 12) := box27696_4_gram9_run0Rows.map Grid.ofRows
private theorem box27696_4_gram9_run0_eq : (box27696_4_gram8_left.bind (run row27696Orientation.signs 8 0x1063607260316185709485ba97b6b576)) = box27696_4_gram9_run0 := by decide +kernel

private theorem box27696_4_gram9_run : box27696_4_gram8_left.bind (run row27696Orientation.signs 8 0x1063607260316185709485ba97b6b576) = box27696_4_gram9_run0 :=
  box27696_4_gram9_run0_eq

def box27696_4_gram9 : Tree 12 := .close 8 0x1063607260316185709485ba97b6b576
private theorem box27696_4_gram9_checked : box27696_4_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27696_4_gram9_run (by decide +kernel)

private def box27696_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram8_right.bind (run row27696Orientation.signs 29 0x9052529150919571905152315031532197402130321052a932a9927691a5719571947094a1749174716292a09740213097b63276a073a0727062))).map Grid.toRows)
private def box27696_4_gram10_run0 : Option (Grid 12) := box27696_4_gram10_run0Rows.map Grid.ofRows
private theorem box27696_4_gram10_run0_eq : (box27696_4_gram8_right.bind (run row27696Orientation.signs 29 0x9052529150919571905152315031532197402130321052a932a9927691a5719571947094a1749174716292a09740213097b63276a073a0727062)) = box27696_4_gram10_run0 := by decide +kernel

private theorem box27696_4_gram10_run : box27696_4_gram8_right.bind (run row27696Orientation.signs 29 0x9052529150919571905152315031532197402130321052a932a9927691a5719571947094a1749174716292a09740213097b63276a073a0727062) = box27696_4_gram10_run0 :=
  box27696_4_gram10_run0_eq

def box27696_4_gram10 : Tree 12 := .close 29 0x9052529150919571905152315031532197402130321052a932a9927691a5719571947094a1749174716292a09740213097b63276a073a0727062
private theorem box27696_4_gram10_checked : box27696_4_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27696_4_gram10_run (by decide +kernel)

def box27696_4_gram8 : Tree 12 := .split 34 0x321021303210a4b7a49021303210a0983276738575a3a0728051a287a095a05182b75073706282616031a186a39573859185618570949853a65385baa3b8a8b7a6b797b6 6 7 (79999297845232) box27696_4_gram9 box27696_4_gram10
private theorem box27696_4_gram8_checked : box27696_4_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27696_4_gram8_run box27696_4_gram8_left_eq box27696_4_gram8_right_eq box27696_4_gram9_checked box27696_4_gram10_checked

def box27696_4_gram6 : Tree 12 := .split 26 0x85baa89598532130321085baa895985385baa8959853213085ba75ba3276a895b593985373b8b365b59385bab365b593b365b576 7 11 (-89116408366095) box27696_4_gram7 box27696_4_gram8
private theorem box27696_4_gram6_checked : box27696_4_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_4_gram6_run box27696_4_gram6_left_eq box27696_4_gram6_right_eq box27696_4_gram7_checked box27696_4_gram8_checked

def box27696_4_gram4 : Tree 12 := .split 0 0x0 6 7 (59660716642717) box27696_4_gram5 box27696_4_gram6
private theorem box27696_4_gram4_checked : box27696_4_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box27696_4_gram4_run box27696_4_gram4_left_eq box27696_4_gram4_right_eq box27696_4_gram5_checked box27696_4_gram6_checked

private def box27696_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram3_right.bind (run row27696Orientation.signs 32 0x423143212130321032a942b743a7a28792a6439521b4b18492a3a673a65354812130a3b8b7a8a8b7a4b782b742b732b784a743a7a287b176738561857194b18475a3b1939183985385bab7a8a8b7a4b782b7b5a6a395a65382baa4b8a3b8b7a8a8b797b6b376))).map Grid.toRows)
private def box27696_4_gram11_run0 : Option (Grid 12) := box27696_4_gram11_run0Rows.map Grid.ofRows
private theorem box27696_4_gram11_run0_eq : (box27696_4_gram3_right.bind (run row27696Orientation.signs 32 0x423143212130321032a942b743a7a28792a6439521b4b18492a3a673a65354812130a3b8b7a8a8b7a4b782b742b732b784a743a7a287b176738561857194b18475a3b1939183985385bab7a8a8b7a4b782b7b5a6a395a65382baa4b8a3b8b7a8a8b797b6b376)) = box27696_4_gram11_run0 := by decide +kernel

private def box27696_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram11_run0.bind (run row27696Orientation.signs 19 0x423143212130321032a942b743a7a28792a6439521b4b18492a3a673a65354812130a3b8b7a8))).map Grid.toRows)
private def box27696_4_gram11_run32 : Option (Grid 12) := box27696_4_gram11_run32Rows.map Grid.ofRows
private theorem box27696_4_gram11_run32_eq : (box27696_4_gram11_run0.bind (run row27696Orientation.signs 19 0x423143212130321032a942b743a7a28792a6439521b4b18492a3a673a65354812130a3b8b7a8)) = box27696_4_gram11_run32 := by decide +kernel

private theorem box27696_4_gram11_run : box27696_4_gram3_right.bind (run row27696Orientation.signs 51 0x423143212130321032a942b743a7a28792a6439521b4b18492a3a673a65354812130a3b8b7a8a8b7a4b782b742b732b784a743a7a287b176738561857194b18475a3b1939183985385bab7a8a8b7a4b782b7b5a6a395a65382baa4b8a3b8b7a8a8b797b6b376) = box27696_4_gram11_run32 :=
  run_from_eq row27696Orientation.signs 32 19 0x423143212130321032a942b743a7a28792a6439521b4b18492a3a673a65354812130a3b8b7a8a8b7a4b782b742b732b784a743a7a287b176738561857194b18475a3b1939183985385bab7a8a8b7a4b782b7b5a6a395a65382baa4b8a3b8b7a8a8b797b6b376 box27696_4_gram11_run0_eq (box27696_4_gram11_run32_eq)

def box27696_4_gram11 : Tree 12 := .close 51 0x423143212130321032a942b743a7a28792a6439521b4b18492a3a673a65354812130a3b8b7a8a8b7a4b782b742b732b784a743a7a287b176738561857194b18475a3b1939183985385bab7a8a8b7a4b782b7b5a6a395a65382baa4b8a3b8b7a8a8b797b6b376
private theorem box27696_4_gram11_checked : box27696_4_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27696_4_gram11_run (by decide +kernel)

def box27696_4_gram3 : Tree 12 := .split 1 0x7386 7 11 (-65738790323292) box27696_4_gram4 box27696_4_gram11
private theorem box27696_4_gram3_checked : box27696_4_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27696_4_gram3_run box27696_4_gram3_left_eq box27696_4_gram3_right_eq box27696_4_gram4_checked box27696_4_gram11_checked

private def box27696_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram2_right.bind (run row27696Orientation.signs 32 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a097402130321032a99276a0957685608350737062a051805160319740213085ba32a9a3b8a0975097a1869276768573856185a863a653a072706273616031974085baa3b8618597a3a863a6537062603185baa3b86185b365b593a863a65385baa3b8a895a395b365a365b5939853a65385baa3b8b365b593b3657186b5767563a672))).map Grid.toRows)
private def box27696_4_gram12_run0 : Option (Grid 12) := box27696_4_gram12_run0Rows.map Grid.ofRows
private theorem box27696_4_gram12_run0_eq : (box27696_4_gram2_right.bind (run row27696Orientation.signs 32 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a097402130321032a99276a0957685608350737062a051805160319740213085ba32a9a3b8a0975097a1869276768573856185a863a653a072706273616031974085baa3b8618597a3a863a6537062603185baa3b86185b365b593a863a65385baa3b8a895a395b365a365b5939853a65385baa3b8b365b593b3657186b5767563a672)) = box27696_4_gram12_run0 := by decide +kernel

private def box27696_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram12_run0.bind (run row27696Orientation.signs 32 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a097402130321032a99276a0957685608350737062a051805160319740213085ba32a9a3b8a0975097a1869276768573856185a863a653a072706273616031974085ba))).map Grid.toRows)
private def box27696_4_gram12_run32 : Option (Grid 12) := box27696_4_gram12_run32Rows.map Grid.ofRows
private theorem box27696_4_gram12_run32_eq : (box27696_4_gram12_run0.bind (run row27696Orientation.signs 32 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a097402130321032a99276a0957685608350737062a051805160319740213085ba32a9a3b8a0975097a1869276768573856185a863a653a072706273616031974085ba)) = box27696_4_gram12_run32 := by decide +kernel

private def box27696_4_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram12_run32.bind (run row27696Orientation.signs 32 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a09740))).map Grid.toRows)
private def box27696_4_gram12_run64 : Option (Grid 12) := box27696_4_gram12_run64Rows.map Grid.ofRows
private theorem box27696_4_gram12_run64_eq : (box27696_4_gram12_run32.bind (run row27696Orientation.signs 32 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a09740)) = box27696_4_gram12_run64 := by decide +kernel

private def box27696_4_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_4_gram12_run64.bind (run row27696Orientation.signs 10 0x9163637261722130321032b9b396b296927691a5))).map Grid.toRows)
private def box27696_4_gram12_run96 : Option (Grid 12) := box27696_4_gram12_run96Rows.map Grid.ofRows
private theorem box27696_4_gram12_run96_eq : (box27696_4_gram12_run64.bind (run row27696Orientation.signs 10 0x9163637261722130321032b9b396b296927691a5)) = box27696_4_gram12_run96 := by decide +kernel

private theorem box27696_4_gram12_run : box27696_4_gram2_right.bind (run row27696Orientation.signs 106 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a097402130321032a99276a0957685608350737062a051805160319740213085ba32a9a3b8a0975097a1869276768573856185a863a653a072706273616031974085baa3b8618597a3a863a6537062603185baa3b86185b365b593a863a65385baa3b8a895a395b365a365b5939853a65385baa3b8b365b593b3657186b5767563a672) = box27696_4_gram12_run96 :=
  run_from_eq row27696Orientation.signs 32 74 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a097402130321032a99276a0957685608350737062a051805160319740213085ba32a9a3b8a0975097a1869276768573856185a863a653a072706273616031974085baa3b8618597a3a863a6537062603185baa3b86185b365b593a863a65385baa3b8a895a395b365a365b5939853a65385baa3b8b365b593b3657186b5767563a672 box27696_4_gram12_run0_eq (run_from_eq row27696Orientation.signs 32 42 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a097402130321032a99276a0957685608350737062a051805160319740213085ba32a9a3b8a0975097a1869276768573856185a863a653a072706273616031974085ba box27696_4_gram12_run32_eq (run_from_eq row27696Orientation.signs 32 10 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a09740 box27696_4_gram12_run64_eq (box27696_4_gram12_run96_eq)))

def box27696_4_gram12 : Tree 12 := .close 106 0x9163637261722130321032b9b396b296927691a5a174917492a36372716276327681a49097402130321032a970a9927671627062768197402130321032a960a9a3b8a0979276a863a65397627162706292a097402130321032a99276a0957685608350737062a051805160319740213085ba32a9a3b8a0975097a1869276768573856185a863a653a072706273616031974085baa3b8618597a3a863a6537062603185baa3b86185b365b593a863a65385baa3b8a895a395b365a365b5939853a65385baa3b8b365b593b3657186b5767563a672
private theorem box27696_4_gram12_checked : box27696_4_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27696_4_gram12_run (by decide +kernel)

def box27696_4_gram2 : Tree 12 := .split 1 0xa8b7 6 7 (100337879047748) box27696_4_gram3 box27696_4_gram12
private theorem box27696_4_gram2_checked : box27696_4_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_4_gram2_run box27696_4_gram2_left_eq box27696_4_gram2_right_eq box27696_4_gram3_checked box27696_4_gram12_checked

def box27696_4_gram0 : Tree 12 := .split 12 0x321021303210b386a6957395618398638563756376818531 7 11 (-112494026408898) box27696_4_gram1 box27696_4_gram2
private theorem box27696_4_gram0_checked : box27696_4_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_4_start = true :=
  Tree.checkToFrom_split_eq box27696_4_gram0_run box27696_4_gram0_left_eq box27696_4_gram0_right_eq box27696_4_gram1_checked box27696_4_gram2_checked

def box27696_4 : CoherenceTree 12 := .box box27696_4_gram0

theorem box27696_4_checked : box27696_4.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27696_4_gram0)
    box27696_4_start_eq box27696_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
