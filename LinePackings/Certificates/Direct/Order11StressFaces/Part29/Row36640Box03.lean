module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36640 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36640_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36640Pattern row36640Cuts (195507329128337, 195937194194333)))).map Grid.toRows)
private def box36640_3_start : Option (Grid 11) := box36640_3_startRows.map Grid.ofRows
private theorem box36640_3_start_eq : (some (angleStart row36640Pattern row36640Cuts (195507329128337, 195937194194333))) = box36640_3_start := by decide +kernel

private def box36640_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_start.bind (run row36640Orientation.signs 7 0x87939387879375a993879642a461))).map Grid.toRows)
private def box36640_3_gram0_run0 : Option (Grid 11) := box36640_3_gram0_run0Rows.map Grid.ofRows
private theorem box36640_3_gram0_run0_eq : (box36640_3_start.bind (run row36640Orientation.signs 7 0x87939387879375a993879642a461)) = box36640_3_gram0_run0 := by decide +kernel

private theorem box36640_3_gram0_run : box36640_3_start.bind (run row36640Orientation.signs 7 0x87939387879375a993879642a461) = box36640_3_gram0_run0 :=
  box36640_3_gram0_run0_eq

private def box36640_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram0_run0 0 0 4 5 (100828925908278) false).map Grid.toRows)
private def box36640_3_gram0_left : Option (Grid 11) := box36640_3_gram0_leftRows.map Grid.ofRows
private theorem box36640_3_gram0_left_eq : splitChild? row36640Orientation.signs box36640_3_gram0_run0 0 0 4 5 (100828925908278) false = box36640_3_gram0_left := by decide +kernel

private def box36640_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram0_run0 0 0 4 5 (100828925908278) true).map Grid.toRows)
private def box36640_3_gram0_right : Option (Grid 11) := box36640_3_gram0_rightRows.map Grid.ofRows
private theorem box36640_3_gram0_right_eq : splitChild? row36640Orientation.signs box36640_3_gram0_run0 0 0 4 5 (100828925908278) true = box36640_3_gram0_right := by decide +kernel

private def box36640_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram0_left.bind (run row36640Orientation.signs 4 0x3210312021949154))).map Grid.toRows)
private def box36640_3_gram1_run0 : Option (Grid 11) := box36640_3_gram1_run0Rows.map Grid.ofRows
private theorem box36640_3_gram1_run0_eq : (box36640_3_gram0_left.bind (run row36640Orientation.signs 4 0x3210312021949154)) = box36640_3_gram1_run0 := by decide +kernel

private theorem box36640_3_gram1_run : box36640_3_gram0_left.bind (run row36640Orientation.signs 4 0x3210312021949154) = box36640_3_gram1_run0 :=
  box36640_3_gram1_run0_eq

private def box36640_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram1_run0 0 0 5 6 (100828925908278) false).map Grid.toRows)
private def box36640_3_gram1_left : Option (Grid 11) := box36640_3_gram1_leftRows.map Grid.ofRows
private theorem box36640_3_gram1_left_eq : splitChild? row36640Orientation.signs box36640_3_gram1_run0 0 0 5 6 (100828925908278) false = box36640_3_gram1_left := by decide +kernel

private def box36640_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram1_run0 0 0 5 6 (100828925908278) true).map Grid.toRows)
private def box36640_3_gram1_right : Option (Grid 11) := box36640_3_gram1_rightRows.map Grid.ofRows
private theorem box36640_3_gram1_right_eq : splitChild? row36640Orientation.signs box36640_3_gram1_run0 0 0 5 6 (100828925908278) true = box36640_3_gram1_right := by decide +kernel

private def box36640_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram1_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_3_gram2_run0 : Option (Grid 11) := box36640_3_gram2_run0Rows.map Grid.ofRows
private theorem box36640_3_gram2_run0_eq : (box36640_3_gram1_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_3_gram2_run0 := by decide +kernel

private theorem box36640_3_gram2_run : box36640_3_gram1_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_3_gram2_run0 :=
  box36640_3_gram2_run0_eq

private def box36640_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram2_run0 0 0 4 5 (53274791765251) false).map Grid.toRows)
private def box36640_3_gram2_left : Option (Grid 11) := box36640_3_gram2_leftRows.map Grid.ofRows
private theorem box36640_3_gram2_left_eq : splitChild? row36640Orientation.signs box36640_3_gram2_run0 0 0 4 5 (53274791765251) false = box36640_3_gram2_left := by decide +kernel

private def box36640_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram2_run0 0 0 4 5 (53274791765251) true).map Grid.toRows)
private def box36640_3_gram2_right : Option (Grid 11) := box36640_3_gram2_rightRows.map Grid.ofRows
private theorem box36640_3_gram2_right_eq : splitChild? row36640Orientation.signs box36640_3_gram2_run0 0 0 4 5 (53274791765251) true = box36640_3_gram2_right := by decide +kernel

private def box36640_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram2_left.bind (run row36640Orientation.signs 7 0x965190515021719521949154a452))).map Grid.toRows)
private def box36640_3_gram3_run0 : Option (Grid 11) := box36640_3_gram3_run0Rows.map Grid.ofRows
private theorem box36640_3_gram3_run0_eq : (box36640_3_gram2_left.bind (run row36640Orientation.signs 7 0x965190515021719521949154a452)) = box36640_3_gram3_run0 := by decide +kernel

private theorem box36640_3_gram3_run : box36640_3_gram2_left.bind (run row36640Orientation.signs 7 0x965190515021719521949154a452) = box36640_3_gram3_run0 :=
  box36640_3_gram3_run0_eq

private def box36640_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram3_run0 0 0 5 6 (53274791765251) false).map Grid.toRows)
private def box36640_3_gram3_left : Option (Grid 11) := box36640_3_gram3_leftRows.map Grid.ofRows
private theorem box36640_3_gram3_left_eq : splitChild? row36640Orientation.signs box36640_3_gram3_run0 0 0 5 6 (53274791765251) false = box36640_3_gram3_left := by decide +kernel

private def box36640_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram3_run0 0 0 5 6 (53274791765251) true).map Grid.toRows)
private def box36640_3_gram3_right : Option (Grid 11) := box36640_3_gram3_rightRows.map Grid.ofRows
private theorem box36640_3_gram3_right_eq : splitChild? row36640Orientation.signs box36640_3_gram3_run0 0 0 5 6 (53274791765251) true = box36640_3_gram3_right := by decide +kernel

private def box36640_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram3_left.bind (run row36640Orientation.signs 8 0x10a7a097a08370838073a092809290a170a1a371312087a982a971a93298a964a062a45282a9a39882a6a265a96460529651))).map Grid.toRows)
private def box36640_3_gram4_run0 : Option (Grid 11) := box36640_3_gram4_run0Rows.map Grid.ofRows
private theorem box36640_3_gram4_run0_eq : (box36640_3_gram3_left.bind (run row36640Orientation.signs 8 0x10a7a097a08370838073a092809290a170a1a371312087a982a971a93298a964a062a45282a9a39882a6a265a96460529651)) = box36640_3_gram4_run0 := by decide +kernel

private def box36640_3_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram4_run0.bind (run row36640Orientation.signs 8 0x10a7a097a08370838073a092809290a170a1a371312087a982a971a93298a964a062))).map Grid.toRows)
private def box36640_3_gram4_run8 : Option (Grid 11) := box36640_3_gram4_run8Rows.map Grid.ofRows
private theorem box36640_3_gram4_run8_eq : (box36640_3_gram4_run0.bind (run row36640Orientation.signs 8 0x10a7a097a08370838073a092809290a170a1a371312087a982a971a93298a964a062)) = box36640_3_gram4_run8 := by decide +kernel

private def box36640_3_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram4_run8.bind (run row36640Orientation.signs 8 0x10a7a097a08370838073a092809290a170a1))).map Grid.toRows)
private def box36640_3_gram4_run16 : Option (Grid 11) := box36640_3_gram4_run16Rows.map Grid.ofRows
private theorem box36640_3_gram4_run16_eq : (box36640_3_gram4_run8.bind (run row36640Orientation.signs 8 0x10a7a097a08370838073a092809290a170a1)) = box36640_3_gram4_run16 := by decide +kernel

private def box36640_3_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram4_run16.bind (run row36640Orientation.signs 1 0x10a7))).map Grid.toRows)
private def box36640_3_gram4_run24 : Option (Grid 11) := box36640_3_gram4_run24Rows.map Grid.ofRows
private theorem box36640_3_gram4_run24_eq : (box36640_3_gram4_run16.bind (run row36640Orientation.signs 1 0x10a7)) = box36640_3_gram4_run24 := by decide +kernel

private theorem box36640_3_gram4_run : box36640_3_gram3_left.bind (run row36640Orientation.signs 25 0x10a7a097a08370838073a092809290a170a1a371312087a982a971a93298a964a062a45282a9a39882a6a265a96460529651) = box36640_3_gram4_run24 :=
  run_from_eq row36640Orientation.signs 8 17 0x10a7a097a08370838073a092809290a170a1a371312087a982a971a93298a964a062a45282a9a39882a6a265a96460529651 box36640_3_gram4_run0_eq (run_from_eq row36640Orientation.signs 8 9 0x10a7a097a08370838073a092809290a170a1a371312087a982a971a93298a964a062 box36640_3_gram4_run8_eq (run_from_eq row36640Orientation.signs 8 1 0x10a7a097a08370838073a092809290a170a1 box36640_3_gram4_run16_eq (box36640_3_gram4_run24_eq)))

def box36640_3_gram4 : Tree 11 := .close 25 0x10a7a097a08370838073a092809290a170a1a371312087a982a971a93298a964a062a45282a9a39882a6a265a96460529651
private theorem box36640_3_gram4_checked : box36640_3_gram4.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram4_run (by decide +kernel)

private theorem box36640_3_gram5_run : box36640_3_gram3_right.bind (run row36640Orientation.signs 0 0x0) = box36640_3_gram3_right :=
  run_from_zero row36640Orientation.signs 0 box36640_3_gram3_right

private def box36640_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram3_right 0 0 4 5 (29497724693737) false).map Grid.toRows)
private def box36640_3_gram5_left : Option (Grid 11) := box36640_3_gram5_leftRows.map Grid.ofRows
private theorem box36640_3_gram5_left_eq : splitChild? row36640Orientation.signs box36640_3_gram3_right 0 0 4 5 (29497724693737) false = box36640_3_gram5_left := by decide +kernel

private def box36640_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram3_right 0 0 4 5 (29497724693737) true).map Grid.toRows)
private def box36640_3_gram5_right : Option (Grid 11) := box36640_3_gram5_rightRows.map Grid.ofRows
private theorem box36640_3_gram5_right_eq : splitChild? row36640Orientation.signs box36640_3_gram3_right 0 0 4 5 (29497724693737) true = box36640_3_gram5_right := by decide +kernel

private def box36640_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram5_left.bind (run row36640Orientation.signs 1 0x9541))).map Grid.toRows)
private def box36640_3_gram6_run0 : Option (Grid 11) := box36640_3_gram6_run0Rows.map Grid.ofRows
private theorem box36640_3_gram6_run0_eq : (box36640_3_gram5_left.bind (run row36640Orientation.signs 1 0x9541)) = box36640_3_gram6_run0 := by decide +kernel

private theorem box36640_3_gram6_run : box36640_3_gram5_left.bind (run row36640Orientation.signs 1 0x9541) = box36640_3_gram6_run0 :=
  box36640_3_gram6_run0_eq

def box36640_3_gram6 : Tree 11 := .close 1 0x9541
private theorem box36640_3_gram6_checked : box36640_3_gram6.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram6_run (by decide +kernel)

private def box36640_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram5_right.bind (run row36640Orientation.signs 8 0x827332109041312072a9a398a964605240515021a46561949654925491542154))).map Grid.toRows)
private def box36640_3_gram7_run0 : Option (Grid 11) := box36640_3_gram7_run0Rows.map Grid.ofRows
private theorem box36640_3_gram7_run0_eq : (box36640_3_gram5_right.bind (run row36640Orientation.signs 8 0x827332109041312072a9a398a964605240515021a46561949654925491542154)) = box36640_3_gram7_run0 := by decide +kernel

private def box36640_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram7_run0.bind (run row36640Orientation.signs 8 0x827332109041312072a9a398a9646052))).map Grid.toRows)
private def box36640_3_gram7_run8 : Option (Grid 11) := box36640_3_gram7_run8Rows.map Grid.ofRows
private theorem box36640_3_gram7_run8_eq : (box36640_3_gram7_run0.bind (run row36640Orientation.signs 8 0x827332109041312072a9a398a9646052)) = box36640_3_gram7_run8 := by decide +kernel

private theorem box36640_3_gram7_run : box36640_3_gram5_right.bind (run row36640Orientation.signs 16 0x827332109041312072a9a398a964605240515021a46561949654925491542154) = box36640_3_gram7_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0x827332109041312072a9a398a964605240515021a46561949654925491542154 box36640_3_gram7_run0_eq (box36640_3_gram7_run8_eq)

private def box36640_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram7_run8 0 0 5 6 (77051858836764) false).map Grid.toRows)
private def box36640_3_gram7_left : Option (Grid 11) := box36640_3_gram7_leftRows.map Grid.ofRows
private theorem box36640_3_gram7_left_eq : splitChild? row36640Orientation.signs box36640_3_gram7_run8 0 0 5 6 (77051858836764) false = box36640_3_gram7_left := by decide +kernel

private def box36640_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram7_run8 0 0 5 6 (77051858836764) true).map Grid.toRows)
private def box36640_3_gram7_right : Option (Grid 11) := box36640_3_gram7_rightRows.map Grid.ofRows
private theorem box36640_3_gram7_right_eq : splitChild? row36640Orientation.signs box36640_3_gram7_run8 0 0 5 6 (77051858836764) true = box36640_3_gram7_right := by decide +kernel

private def box36640_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram7_left.bind (run row36640Orientation.signs 8 0xa71071a9a09890a7a9647083a0928092a05187a982a982a6a465a265a9649654))).map Grid.toRows)
private def box36640_3_gram8_run0 : Option (Grid 11) := box36640_3_gram8_run0Rows.map Grid.ofRows
private theorem box36640_3_gram8_run0_eq : (box36640_3_gram7_left.bind (run row36640Orientation.signs 8 0xa71071a9a09890a7a9647083a0928092a05187a982a982a6a465a265a9649654)) = box36640_3_gram8_run0 := by decide +kernel

private def box36640_3_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram8_run0.bind (run row36640Orientation.signs 8 0xa71071a9a09890a7a9647083a0928092))).map Grid.toRows)
private def box36640_3_gram8_run8 : Option (Grid 11) := box36640_3_gram8_run8Rows.map Grid.ofRows
private theorem box36640_3_gram8_run8_eq : (box36640_3_gram8_run0.bind (run row36640Orientation.signs 8 0xa71071a9a09890a7a9647083a0928092)) = box36640_3_gram8_run8 := by decide +kernel

private theorem box36640_3_gram8_run : box36640_3_gram7_left.bind (run row36640Orientation.signs 16 0xa71071a9a09890a7a9647083a0928092a05187a982a982a6a465a265a9649654) = box36640_3_gram8_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0xa71071a9a09890a7a9647083a0928092a05187a982a982a6a465a265a9649654 box36640_3_gram8_run0_eq (box36640_3_gram8_run8_eq)

def box36640_3_gram8 : Tree 11 := .close 16 0xa71071a9a09890a7a9647083a0928092a05187a982a982a6a465a265a9649654
private theorem box36640_3_gram8_checked : box36640_3_gram8.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram8_run (by decide +kernel)

private def box36640_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram7_right.bind (run row36640Orientation.signs 8 0x982082a990a7a9649254a08390837083a3928092a961a761a46190519641502182a971a982a642a621a6a465a265a165619496546152a0525061))).map Grid.toRows)
private def box36640_3_gram9_run0 : Option (Grid 11) := box36640_3_gram9_run0Rows.map Grid.ofRows
private theorem box36640_3_gram9_run0_eq : (box36640_3_gram7_right.bind (run row36640Orientation.signs 8 0x982082a990a7a9649254a08390837083a3928092a961a761a46190519641502182a971a982a642a621a6a465a265a165619496546152a0525061)) = box36640_3_gram9_run0 := by decide +kernel

private def box36640_3_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram9_run0.bind (run row36640Orientation.signs 8 0x982082a990a7a9649254a08390837083a3928092a961a761a46190519641502182a971a982a642a621a6))).map Grid.toRows)
private def box36640_3_gram9_run8 : Option (Grid 11) := box36640_3_gram9_run8Rows.map Grid.ofRows
private theorem box36640_3_gram9_run8_eq : (box36640_3_gram9_run0.bind (run row36640Orientation.signs 8 0x982082a990a7a9649254a08390837083a3928092a961a761a46190519641502182a971a982a642a621a6)) = box36640_3_gram9_run8 := by decide +kernel

private def box36640_3_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram9_run8.bind (run row36640Orientation.signs 8 0x982082a990a7a9649254a08390837083a3928092a961a761a461))).map Grid.toRows)
private def box36640_3_gram9_run16 : Option (Grid 11) := box36640_3_gram9_run16Rows.map Grid.ofRows
private theorem box36640_3_gram9_run16_eq : (box36640_3_gram9_run8.bind (run row36640Orientation.signs 8 0x982082a990a7a9649254a08390837083a3928092a961a761a461)) = box36640_3_gram9_run16 := by decide +kernel

private def box36640_3_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram9_run16.bind (run row36640Orientation.signs 5 0x982082a990a7a9649254))).map Grid.toRows)
private def box36640_3_gram9_run24 : Option (Grid 11) := box36640_3_gram9_run24Rows.map Grid.ofRows
private theorem box36640_3_gram9_run24_eq : (box36640_3_gram9_run16.bind (run row36640Orientation.signs 5 0x982082a990a7a9649254)) = box36640_3_gram9_run24 := by decide +kernel

private theorem box36640_3_gram9_run : box36640_3_gram7_right.bind (run row36640Orientation.signs 29 0x982082a990a7a9649254a08390837083a3928092a961a761a46190519641502182a971a982a642a621a6a465a265a165619496546152a0525061) = box36640_3_gram9_run24 :=
  run_from_eq row36640Orientation.signs 8 21 0x982082a990a7a9649254a08390837083a3928092a961a761a46190519641502182a971a982a642a621a6a465a265a165619496546152a0525061 box36640_3_gram9_run0_eq (run_from_eq row36640Orientation.signs 8 13 0x982082a990a7a9649254a08390837083a3928092a961a761a46190519641502182a971a982a642a621a6 box36640_3_gram9_run8_eq (run_from_eq row36640Orientation.signs 8 5 0x982082a990a7a9649254a08390837083a3928092a961a761a461 box36640_3_gram9_run16_eq (box36640_3_gram9_run24_eq)))

def box36640_3_gram9 : Tree 11 := .close 29 0x982082a990a7a9649254a08390837083a3928092a961a761a46190519641502182a971a982a642a621a6a465a265a165619496546152a0525061
private theorem box36640_3_gram9_checked : box36640_3_gram9.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram9_run (by decide +kernel)

def box36640_3_gram7 : Tree 11 := .split 16 0x827332109041312072a9a398a964605240515021a46561949654925491542154 5 6 (77051858836764) box36640_3_gram8 box36640_3_gram9
private theorem box36640_3_gram7_checked : box36640_3_gram7.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram7_run box36640_3_gram7_left_eq box36640_3_gram7_right_eq box36640_3_gram8_checked box36640_3_gram9_checked

def box36640_3_gram5 : Tree 11 := .split 0 0x0 4 5 (29497724693737) box36640_3_gram6 box36640_3_gram7
private theorem box36640_3_gram5_checked : box36640_3_gram5.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram5_run box36640_3_gram5_left_eq box36640_3_gram5_right_eq box36640_3_gram6_checked box36640_3_gram7_checked

def box36640_3_gram3 : Tree 11 := .split 7 0x965190515021719521949154a452 5 6 (53274791765251) box36640_3_gram4 box36640_3_gram5
private theorem box36640_3_gram3_checked : box36640_3_gram3.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram3_run box36640_3_gram3_left_eq box36640_3_gram3_right_eq box36640_3_gram4_checked box36640_3_gram5_checked

private theorem box36640_3_gram10_run : box36640_3_gram2_right.bind (run row36640Orientation.signs 0 0x0) = box36640_3_gram2_right :=
  run_from_zero row36640Orientation.signs 0 box36640_3_gram2_right

private def box36640_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram2_right 0 0 5 6 (53274791765251) false).map Grid.toRows)
private def box36640_3_gram10_left : Option (Grid 11) := box36640_3_gram10_leftRows.map Grid.ofRows
private theorem box36640_3_gram10_left_eq : splitChild? row36640Orientation.signs box36640_3_gram2_right 0 0 5 6 (53274791765251) false = box36640_3_gram10_left := by decide +kernel

private def box36640_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram2_right 0 0 5 6 (53274791765251) true).map Grid.toRows)
private def box36640_3_gram10_right : Option (Grid 11) := box36640_3_gram10_rightRows.map Grid.ofRows
private theorem box36640_3_gram10_right_eq : splitChild? row36640Orientation.signs box36640_3_gram2_right 0 0 5 6 (53274791765251) true = box36640_3_gram10_right := by decide +kernel

private def box36640_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram10_left.bind (run row36640Orientation.signs 7 0x3120a0626052502121a6a2659651))).map Grid.toRows)
private def box36640_3_gram11_run0 : Option (Grid 11) := box36640_3_gram11_run0Rows.map Grid.ofRows
private theorem box36640_3_gram11_run0_eq : (box36640_3_gram10_left.bind (run row36640Orientation.signs 7 0x3120a0626052502121a6a2659651)) = box36640_3_gram11_run0 := by decide +kernel

private theorem box36640_3_gram11_run : box36640_3_gram10_left.bind (run row36640Orientation.signs 7 0x3120a0626052502121a6a2659651) = box36640_3_gram11_run0 :=
  box36640_3_gram11_run0_eq

private def box36640_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram11_run0 0 0 4 5 (77051858836764) false).map Grid.toRows)
private def box36640_3_gram11_left : Option (Grid 11) := box36640_3_gram11_leftRows.map Grid.ofRows
private theorem box36640_3_gram11_left_eq : splitChild? row36640Orientation.signs box36640_3_gram11_run0 0 0 4 5 (77051858836764) false = box36640_3_gram11_left := by decide +kernel

private def box36640_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram11_run0 0 0 4 5 (77051858836764) true).map Grid.toRows)
private def box36640_3_gram11_right : Option (Grid 11) := box36640_3_gram11_rightRows.map Grid.ofRows
private theorem box36640_3_gram11_right_eq : splitChild? row36640Orientation.signs box36640_3_gram11_run0 0 0 4 5 (77051858836764) true = box36640_3_gram11_right := by decide +kernel

private def box36640_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram11_left.bind (run row36640Orientation.signs 8 0x209890a770838073809290a170a1904187a982a971a9a96496549154a45242514051))).map Grid.toRows)
private def box36640_3_gram12_run0 : Option (Grid 11) := box36640_3_gram12_run0Rows.map Grid.ofRows
private theorem box36640_3_gram12_run0_eq : (box36640_3_gram11_left.bind (run row36640Orientation.signs 8 0x209890a770838073809290a170a1904187a982a971a9a96496549154a45242514051)) = box36640_3_gram12_run0 := by decide +kernel

private def box36640_3_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram12_run0.bind (run row36640Orientation.signs 8 0x209890a770838073809290a170a1904187a9))).map Grid.toRows)
private def box36640_3_gram12_run8 : Option (Grid 11) := box36640_3_gram12_run8Rows.map Grid.ofRows
private theorem box36640_3_gram12_run8_eq : (box36640_3_gram12_run0.bind (run row36640Orientation.signs 8 0x209890a770838073809290a170a1904187a9)) = box36640_3_gram12_run8 := by decide +kernel

private def box36640_3_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram12_run8.bind (run row36640Orientation.signs 1 0x2098))).map Grid.toRows)
private def box36640_3_gram12_run16 : Option (Grid 11) := box36640_3_gram12_run16Rows.map Grid.ofRows
private theorem box36640_3_gram12_run16_eq : (box36640_3_gram12_run8.bind (run row36640Orientation.signs 1 0x2098)) = box36640_3_gram12_run16 := by decide +kernel

private theorem box36640_3_gram12_run : box36640_3_gram11_left.bind (run row36640Orientation.signs 17 0x209890a770838073809290a170a1904187a982a971a9a96496549154a45242514051) = box36640_3_gram12_run16 :=
  run_from_eq row36640Orientation.signs 8 9 0x209890a770838073809290a170a1904187a982a971a9a96496549154a45242514051 box36640_3_gram12_run0_eq (run_from_eq row36640Orientation.signs 8 1 0x209890a770838073809290a170a1904187a9 box36640_3_gram12_run8_eq (box36640_3_gram12_run16_eq))

def box36640_3_gram12 : Tree 11 := .close 17 0x209890a770838073809290a170a1904187a982a971a9a96496549154a45242514051
private theorem box36640_3_gram12_checked : box36640_3_gram12.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram12_run (by decide +kernel)

private def box36640_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram11_right.bind (run row36640Orientation.signs 8 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041502171303120321071a9a39821a6a16571946194a96496549154a45240524251))).map Grid.toRows)
private def box36640_3_gram13_run0 : Option (Grid 11) := box36640_3_gram13_run0Rows.map Grid.ofRows
private theorem box36640_3_gram13_run0_eq : (box36640_3_gram11_right.bind (run row36640Orientation.signs 8 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041502171303120321071a9a39821a6a16571946194a96496549154a45240524251)) = box36640_3_gram13_run0 := by decide +kernel

private def box36640_3_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram13_run0.bind (run row36640Orientation.signs 8 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041502171303120321071a9a39821a6a165))).map Grid.toRows)
private def box36640_3_gram13_run8 : Option (Grid 11) := box36640_3_gram13_run8Rows.map Grid.ofRows
private theorem box36640_3_gram13_run8_eq : (box36640_3_gram13_run0.bind (run row36640Orientation.signs 8 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041502171303120321071a9a39821a6a165)) = box36640_3_gram13_run8 := by decide +kernel

private def box36640_3_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram13_run8.bind (run row36640Orientation.signs 8 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041))).map Grid.toRows)
private def box36640_3_gram13_run16 : Option (Grid 11) := box36640_3_gram13_run16Rows.map Grid.ofRows
private theorem box36640_3_gram13_run16_eq : (box36640_3_gram13_run8.bind (run row36640Orientation.signs 8 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041)) = box36640_3_gram13_run16 := by decide +kernel

private def box36640_3_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram13_run16.bind (run row36640Orientation.signs 8 0x96a1a9719671a76171a071a9a09890a7a16590738073))).map Grid.toRows)
private def box36640_3_gram13_run24 : Option (Grid 11) := box36640_3_gram13_run24Rows.map Grid.ofRows
private theorem box36640_3_gram13_run24_eq : (box36640_3_gram13_run16.bind (run row36640Orientation.signs 8 0x96a1a9719671a76171a071a9a09890a7a16590738073)) = box36640_3_gram13_run24 := by decide +kernel

private def box36640_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram13_run24.bind (run row36640Orientation.signs 3 0x96a1a9719671))).map Grid.toRows)
private def box36640_3_gram13_run32 : Option (Grid 11) := box36640_3_gram13_run32Rows.map Grid.ofRows
private theorem box36640_3_gram13_run32_eq : (box36640_3_gram13_run24.bind (run row36640Orientation.signs 3 0x96a1a9719671)) = box36640_3_gram13_run32 := by decide +kernel

private theorem box36640_3_gram13_run : box36640_3_gram11_right.bind (run row36640Orientation.signs 35 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041502171303120321071a9a39821a6a16571946194a96496549154a45240524251) = box36640_3_gram13_run32 :=
  run_from_eq row36640Orientation.signs 8 27 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041502171303120321071a9a39821a6a16571946194a96496549154a45240524251 box36640_3_gram13_run0_eq (run_from_eq row36640Orientation.signs 8 19 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041502171303120321071a9a39821a6a165 box36640_3_gram13_run8_eq (run_from_eq row36640Orientation.signs 8 11 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041 box36640_3_gram13_run16_eq (run_from_eq row36640Orientation.signs 8 3 0x96a1a9719671a76171a071a9a09890a7a16590738073 box36640_3_gram13_run24_eq (box36640_3_gram13_run32_eq))))

def box36640_3_gram13 : Tree 11 := .close 35 0x96a1a9719671a76171a071a9a09890a7a16590738073a062605265a193a190a170a1a9619041502171303120321071a9a39821a6a16571946194a96496549154a45240524251
private theorem box36640_3_gram13_checked : box36640_3_gram13.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram13_run (by decide +kernel)

def box36640_3_gram11 : Tree 11 := .split 7 0x3120a0626052502121a6a2659651 4 5 (77051858836764) box36640_3_gram12 box36640_3_gram13
private theorem box36640_3_gram11_checked : box36640_3_gram11.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram11_run box36640_3_gram11_left_eq box36640_3_gram11_right_eq box36640_3_gram12_checked box36640_3_gram13_checked

private theorem box36640_3_gram14_run : box36640_3_gram10_right.bind (run row36640Orientation.signs 0 0x0) = box36640_3_gram10_right :=
  run_from_zero row36640Orientation.signs 0 box36640_3_gram10_right

private def box36640_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram10_right 0 0 4 5 (77051858836764) false).map Grid.toRows)
private def box36640_3_gram14_left : Option (Grid 11) := box36640_3_gram14_leftRows.map Grid.ofRows
private theorem box36640_3_gram14_left_eq : splitChild? row36640Orientation.signs box36640_3_gram10_right 0 0 4 5 (77051858836764) false = box36640_3_gram14_left := by decide +kernel

private def box36640_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram10_right 0 0 4 5 (77051858836764) true).map Grid.toRows)
private def box36640_3_gram14_right : Option (Grid 11) := box36640_3_gram14_rightRows.map Grid.ofRows
private theorem box36640_3_gram14_right_eq : splitChild? row36640Orientation.signs box36640_3_gram10_right 0 0 4 5 (77051858836764) true = box36640_3_gram14_right := by decide +kernel

private def box36640_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram14_left.bind (run row36640Orientation.signs 8 0x3210312032107194619496549651312091542154a4524251))).map Grid.toRows)
private def box36640_3_gram15_run0 : Option (Grid 11) := box36640_3_gram15_run0Rows.map Grid.ofRows
private theorem box36640_3_gram15_run0_eq : (box36640_3_gram14_left.bind (run row36640Orientation.signs 8 0x3210312032107194619496549651312091542154a4524251)) = box36640_3_gram15_run0 := by decide +kernel

private def box36640_3_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram15_run0.bind (run row36640Orientation.signs 4 0x3210312032107194))).map Grid.toRows)
private def box36640_3_gram15_run8 : Option (Grid 11) := box36640_3_gram15_run8Rows.map Grid.ofRows
private theorem box36640_3_gram15_run8_eq : (box36640_3_gram15_run0.bind (run row36640Orientation.signs 4 0x3210312032107194)) = box36640_3_gram15_run8 := by decide +kernel

private theorem box36640_3_gram15_run : box36640_3_gram14_left.bind (run row36640Orientation.signs 12 0x3210312032107194619496549651312091542154a4524251) = box36640_3_gram15_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x3210312032107194619496549651312091542154a4524251 box36640_3_gram15_run0_eq (box36640_3_gram15_run8_eq)

private def box36640_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram15_run8 0 0 5 6 (77051858836764) false).map Grid.toRows)
private def box36640_3_gram15_left : Option (Grid 11) := box36640_3_gram15_leftRows.map Grid.ofRows
private theorem box36640_3_gram15_left_eq : splitChild? row36640Orientation.signs box36640_3_gram15_run8 0 0 5 6 (77051858836764) false = box36640_3_gram15_left := by decide +kernel

private def box36640_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram15_run8 0 0 5 6 (77051858836764) true).map Grid.toRows)
private def box36640_3_gram15_right : Option (Grid 11) := box36640_3_gram15_rightRows.map Grid.ofRows
private theorem box36640_3_gram15_right_eq : splitChild? row36640Orientation.signs box36640_3_gram15_run8 0 0 5 6 (77051858836764) true = box36640_3_gram15_right := by decide +kernel

private def box36640_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram15_left.bind (run row36640Orientation.signs 8 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a982a971a9a3989387a964a062605290516051502182a6a465a265216596546152))).map Grid.toRows)
private def box36640_3_gram16_run0 : Option (Grid 11) := box36640_3_gram16_run0Rows.map Grid.ofRows
private theorem box36640_3_gram16_run0_eq : (box36640_3_gram15_left.bind (run row36640Orientation.signs 8 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a982a971a9a3989387a964a062605290516051502182a6a465a265216596546152)) = box36640_3_gram16_run0 := by decide +kernel

private def box36640_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram16_run0.bind (run row36640Orientation.signs 8 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a982a971a9a3989387a964a06260529051))).map Grid.toRows)
private def box36640_3_gram16_run8 : Option (Grid 11) := box36640_3_gram16_run8Rows.map Grid.ofRows
private theorem box36640_3_gram16_run8_eq : (box36640_3_gram16_run0.bind (run row36640Orientation.signs 8 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a982a971a9a3989387a964a06260529051)) = box36640_3_gram16_run8 := by decide +kernel

private def box36640_3_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram16_run8.bind (run row36640Orientation.signs 8 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a9))).map Grid.toRows)
private def box36640_3_gram16_run16 : Option (Grid 11) := box36640_3_gram16_run16Rows.map Grid.ofRows
private theorem box36640_3_gram16_run16_eq : (box36640_3_gram16_run8.bind (run row36640Orientation.signs 8 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a9)) = box36640_3_gram16_run16 := by decide +kernel

private def box36640_3_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram16_run16.bind (run row36640Orientation.signs 8 0xa761a73171a03120321032a931a9a398a09890a7938787937083))).map Grid.toRows)
private def box36640_3_gram16_run24 : Option (Grid 11) := box36640_3_gram16_run24Rows.map Grid.ofRows
private theorem box36640_3_gram16_run24_eq : (box36640_3_gram16_run16.bind (run row36640Orientation.signs 8 0xa761a73171a03120321032a931a9a398a09890a7938787937083)) = box36640_3_gram16_run24 := by decide +kernel

private def box36640_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram16_run24.bind (run row36640Orientation.signs 5 0xa761a73171a031203210))).map Grid.toRows)
private def box36640_3_gram16_run32 : Option (Grid 11) := box36640_3_gram16_run32Rows.map Grid.ofRows
private theorem box36640_3_gram16_run32_eq : (box36640_3_gram16_run24.bind (run row36640Orientation.signs 5 0xa761a73171a031203210)) = box36640_3_gram16_run32 := by decide +kernel

private theorem box36640_3_gram16_run : box36640_3_gram15_left.bind (run row36640Orientation.signs 37 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a982a971a9a3989387a964a062605290516051502182a6a465a265216596546152) = box36640_3_gram16_run32 :=
  run_from_eq row36640Orientation.signs 8 29 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a982a971a9a3989387a964a062605290516051502182a6a465a265216596546152 box36640_3_gram16_run0_eq (run_from_eq row36640Orientation.signs 8 21 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a982a971a9a3989387a964a06260529051 box36640_3_gram16_run8_eq (run_from_eq row36640Orientation.signs 8 13 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a9 box36640_3_gram16_run16_eq (run_from_eq row36640Orientation.signs 8 5 0xa761a73171a03120321032a931a9a398a09890a7938787937083 box36640_3_gram16_run24_eq (box36640_3_gram16_run32_eq))))

def box36640_3_gram16 : Tree 11 := .close 37 0xa761a73171a03120321032a931a9a398a09890a7938787937083a073907380738092938290a170a187a982a971a9a3989387a964a062605290516051502182a6a465a265216596546152
private theorem box36640_3_gram16_checked : box36640_3_gram16.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram16_run (by decide +kernel)

private def box36640_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram15_right.bind (run row36640Orientation.signs 8 0x6154546261526542546142a6a465a265619461529651))).map Grid.toRows)
private def box36640_3_gram17_run0 : Option (Grid 11) := box36640_3_gram17_run0Rows.map Grid.ofRows
private theorem box36640_3_gram17_run0_eq : (box36640_3_gram15_right.bind (run row36640Orientation.signs 8 0x6154546261526542546142a6a465a265619461529651)) = box36640_3_gram17_run0 := by decide +kernel

private def box36640_3_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram17_run0.bind (run row36640Orientation.signs 3 0x615454626152))).map Grid.toRows)
private def box36640_3_gram17_run8 : Option (Grid 11) := box36640_3_gram17_run8Rows.map Grid.ofRows
private theorem box36640_3_gram17_run8_eq : (box36640_3_gram17_run0.bind (run row36640Orientation.signs 3 0x615454626152)) = box36640_3_gram17_run8 := by decide +kernel

private theorem box36640_3_gram17_run : box36640_3_gram15_right.bind (run row36640Orientation.signs 11 0x6154546261526542546142a6a465a265619461529651) = box36640_3_gram17_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x6154546261526542546142a6a465a265619461529651 box36640_3_gram17_run0_eq (box36640_3_gram17_run8_eq)

def box36640_3_gram17 : Tree 11 := .close 11 0x6154546261526542546142a6a465a265619461529651
private theorem box36640_3_gram17_checked : box36640_3_gram17.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram17_run (by decide +kernel)

def box36640_3_gram15 : Tree 11 := .split 12 0x3210312032107194619496549651312091542154a4524251 5 6 (77051858836764) box36640_3_gram16 box36640_3_gram17
private theorem box36640_3_gram15_checked : box36640_3_gram15.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram15_run box36640_3_gram15_left_eq box36640_3_gram15_right_eq box36640_3_gram16_checked box36640_3_gram17_checked

private def box36640_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram14_right.bind (run row36640Orientation.signs 6 0x321031208254915421544251))).map Grid.toRows)
private def box36640_3_gram18_run0 : Option (Grid 11) := box36640_3_gram18_run0Rows.map Grid.ofRows
private theorem box36640_3_gram18_run0_eq : (box36640_3_gram14_right.bind (run row36640Orientation.signs 6 0x321031208254915421544251)) = box36640_3_gram18_run0 := by decide +kernel

private theorem box36640_3_gram18_run : box36640_3_gram14_right.bind (run row36640Orientation.signs 6 0x321031208254915421544251) = box36640_3_gram18_run0 :=
  box36640_3_gram18_run0_eq

private def box36640_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram18_run0 0 0 5 6 (77051858836764) false).map Grid.toRows)
private def box36640_3_gram18_left : Option (Grid 11) := box36640_3_gram18_leftRows.map Grid.ofRows
private theorem box36640_3_gram18_left_eq : splitChild? row36640Orientation.signs box36640_3_gram18_run0 0 0 5 6 (77051858836764) false = box36640_3_gram18_left := by decide +kernel

private def box36640_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram18_run0 0 0 5 6 (77051858836764) true).map Grid.toRows)
private def box36640_3_gram18_right : Option (Grid 11) := box36640_3_gram18_rightRows.map Grid.ofRows
private theorem box36640_3_gram18_right_eq : splitChild? row36640Orientation.signs box36640_3_gram18_run0 0 0 5 6 (77051858836764) true = box36640_3_gram18_right := by decide +kernel

private def box36640_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram18_left.bind (run row36640Orientation.signs 8 0x6152654165216194965121656194965461529651))).map Grid.toRows)
private def box36640_3_gram19_run0 : Option (Grid 11) := box36640_3_gram19_run0Rows.map Grid.ofRows
private theorem box36640_3_gram19_run0_eq : (box36640_3_gram18_left.bind (run row36640Orientation.signs 8 0x6152654165216194965121656194965461529651)) = box36640_3_gram19_run0 := by decide +kernel

private def box36640_3_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram19_run0.bind (run row36640Orientation.signs 2 0x61526541))).map Grid.toRows)
private def box36640_3_gram19_run8 : Option (Grid 11) := box36640_3_gram19_run8Rows.map Grid.ofRows
private theorem box36640_3_gram19_run8_eq : (box36640_3_gram19_run0.bind (run row36640Orientation.signs 2 0x61526541)) = box36640_3_gram19_run8 := by decide +kernel

private theorem box36640_3_gram19_run : box36640_3_gram18_left.bind (run row36640Orientation.signs 10 0x6152654165216194965121656194965461529651) = box36640_3_gram19_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x6152654165216194965121656194965461529651 box36640_3_gram19_run0_eq (box36640_3_gram19_run8_eq)

def box36640_3_gram19 : Tree 11 := .close 10 0x6152654165216194965121656194965461529651
private theorem box36640_3_gram19_checked : box36640_3_gram19.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram19_run (by decide +kernel)

private def box36640_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram18_right.bind (run row36640Orientation.signs 8 0x3210329631969642637193619251425196413160639742a621a6a465a16571946194965491549382a45260525461502182a621a67465a265716561949654865461529651))).map Grid.toRows)
private def box36640_3_gram20_run0 : Option (Grid 11) := box36640_3_gram20_run0Rows.map Grid.ofRows
private theorem box36640_3_gram20_run0_eq : (box36640_3_gram18_right.bind (run row36640Orientation.signs 8 0x3210329631969642637193619251425196413160639742a621a6a465a16571946194965491549382a45260525461502182a621a67465a265716561949654865461529651)) = box36640_3_gram20_run0 := by decide +kernel

private def box36640_3_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram20_run0.bind (run row36640Orientation.signs 8 0x3210329631969642637193619251425196413160639742a621a6a465a16571946194965491549382a45260525461502182a621a6))).map Grid.toRows)
private def box36640_3_gram20_run8 : Option (Grid 11) := box36640_3_gram20_run8Rows.map Grid.ofRows
private theorem box36640_3_gram20_run8_eq : (box36640_3_gram20_run0.bind (run row36640Orientation.signs 8 0x3210329631969642637193619251425196413160639742a621a6a465a16571946194965491549382a45260525461502182a621a6)) = box36640_3_gram20_run8 := by decide +kernel

private def box36640_3_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram20_run8.bind (run row36640Orientation.signs 8 0x3210329631969642637193619251425196413160639742a621a6a465a165719461949654))).map Grid.toRows)
private def box36640_3_gram20_run16 : Option (Grid 11) := box36640_3_gram20_run16Rows.map Grid.ofRows
private theorem box36640_3_gram20_run16_eq : (box36640_3_gram20_run8.bind (run row36640Orientation.signs 8 0x3210329631969642637193619251425196413160639742a621a6a465a165719461949654)) = box36640_3_gram20_run16 := by decide +kernel

private def box36640_3_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram20_run16.bind (run row36640Orientation.signs 8 0x3210329631969642637193619251425196413160))).map Grid.toRows)
private def box36640_3_gram20_run24 : Option (Grid 11) := box36640_3_gram20_run24Rows.map Grid.ofRows
private theorem box36640_3_gram20_run24_eq : (box36640_3_gram20_run16.bind (run row36640Orientation.signs 8 0x3210329631969642637193619251425196413160)) = box36640_3_gram20_run24 := by decide +kernel

private def box36640_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram20_run24.bind (run row36640Orientation.signs 2 0x32103296))).map Grid.toRows)
private def box36640_3_gram20_run32 : Option (Grid 11) := box36640_3_gram20_run32Rows.map Grid.ofRows
private theorem box36640_3_gram20_run32_eq : (box36640_3_gram20_run24.bind (run row36640Orientation.signs 2 0x32103296)) = box36640_3_gram20_run32 := by decide +kernel

private theorem box36640_3_gram20_run : box36640_3_gram18_right.bind (run row36640Orientation.signs 34 0x3210329631969642637193619251425196413160639742a621a6a465a16571946194965491549382a45260525461502182a621a67465a265716561949654865461529651) = box36640_3_gram20_run32 :=
  run_from_eq row36640Orientation.signs 8 26 0x3210329631969642637193619251425196413160639742a621a6a465a16571946194965491549382a45260525461502182a621a67465a265716561949654865461529651 box36640_3_gram20_run0_eq (run_from_eq row36640Orientation.signs 8 18 0x3210329631969642637193619251425196413160639742a621a6a465a16571946194965491549382a45260525461502182a621a6 box36640_3_gram20_run8_eq (run_from_eq row36640Orientation.signs 8 10 0x3210329631969642637193619251425196413160639742a621a6a465a165719461949654 box36640_3_gram20_run16_eq (run_from_eq row36640Orientation.signs 8 2 0x3210329631969642637193619251425196413160 box36640_3_gram20_run24_eq (box36640_3_gram20_run32_eq))))

def box36640_3_gram20 : Tree 11 := .close 34 0x3210329631969642637193619251425196413160639742a621a6a465a16571946194965491549382a45260525461502182a621a67465a265716561949654865461529651
private theorem box36640_3_gram20_checked : box36640_3_gram20.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram20_run (by decide +kernel)

def box36640_3_gram18 : Tree 11 := .split 6 0x321031208254915421544251 5 6 (77051858836764) box36640_3_gram19 box36640_3_gram20
private theorem box36640_3_gram18_checked : box36640_3_gram18.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram18_run box36640_3_gram18_left_eq box36640_3_gram18_right_eq box36640_3_gram19_checked box36640_3_gram20_checked

def box36640_3_gram14 : Tree 11 := .split 0 0x0 4 5 (77051858836764) box36640_3_gram15 box36640_3_gram18
private theorem box36640_3_gram14_checked : box36640_3_gram14.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram14_run box36640_3_gram14_left_eq box36640_3_gram14_right_eq box36640_3_gram15_checked box36640_3_gram18_checked

def box36640_3_gram10 : Tree 11 := .split 0 0x0 5 6 (53274791765251) box36640_3_gram11 box36640_3_gram14
private theorem box36640_3_gram10_checked : box36640_3_gram10.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram10_run box36640_3_gram10_left_eq box36640_3_gram10_right_eq box36640_3_gram11_checked box36640_3_gram14_checked

def box36640_3_gram2 : Tree 11 := .split 1 0xa265 4 5 (53274791765251) box36640_3_gram3 box36640_3_gram10
private theorem box36640_3_gram2_checked : box36640_3_gram2.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram2_run box36640_3_gram2_left_eq box36640_3_gram2_right_eq box36640_3_gram3_checked box36640_3_gram10_checked

private theorem box36640_3_gram21_run : box36640_3_gram1_right.bind (run row36640Orientation.signs 0 0x0) = box36640_3_gram1_right :=
  run_from_zero row36640Orientation.signs 0 box36640_3_gram1_right

private def box36640_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram1_right 0 0 5 6 (148383060051305) false).map Grid.toRows)
private def box36640_3_gram21_left : Option (Grid 11) := box36640_3_gram21_leftRows.map Grid.ofRows
private theorem box36640_3_gram21_left_eq : splitChild? row36640Orientation.signs box36640_3_gram1_right 0 0 5 6 (148383060051305) false = box36640_3_gram21_left := by decide +kernel

private def box36640_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram1_right 0 0 5 6 (148383060051305) true).map Grid.toRows)
private def box36640_3_gram21_right : Option (Grid 11) := box36640_3_gram21_rightRows.map Grid.ofRows
private theorem box36640_3_gram21_right_eq : splitChild? row36640Orientation.signs box36640_3_gram1_right 0 0 5 6 (148383060051305) true = box36640_3_gram21_right := by decide +kernel

private def box36640_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram21_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_3_gram22_run0 : Option (Grid 11) := box36640_3_gram22_run0Rows.map Grid.ofRows
private theorem box36640_3_gram22_run0_eq : (box36640_3_gram21_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_3_gram22_run0 := by decide +kernel

private theorem box36640_3_gram22_run : box36640_3_gram21_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_3_gram22_run0 :=
  box36640_3_gram22_run0_eq

private def box36640_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram22_run0 0 0 4 5 (53274791765251) false).map Grid.toRows)
private def box36640_3_gram22_left : Option (Grid 11) := box36640_3_gram22_leftRows.map Grid.ofRows
private theorem box36640_3_gram22_left_eq : splitChild? row36640Orientation.signs box36640_3_gram22_run0 0 0 4 5 (53274791765251) false = box36640_3_gram22_left := by decide +kernel

private def box36640_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram22_run0 0 0 4 5 (53274791765251) true).map Grid.toRows)
private def box36640_3_gram22_right : Option (Grid 11) := box36640_3_gram22_rightRows.map Grid.ofRows
private theorem box36640_3_gram22_right_eq : splitChild? row36640Orientation.signs box36640_3_gram22_run0 0 0 4 5 (53274791765251) true = box36640_3_gram22_right := by decide +kernel

private def box36640_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram22_left.bind (run row36640Orientation.signs 1 0xa452))).map Grid.toRows)
private def box36640_3_gram23_run0 : Option (Grid 11) := box36640_3_gram23_run0Rows.map Grid.ofRows
private theorem box36640_3_gram23_run0_eq : (box36640_3_gram22_left.bind (run row36640Orientation.signs 1 0xa452)) = box36640_3_gram23_run0 := by decide +kernel

private theorem box36640_3_gram23_run : box36640_3_gram22_left.bind (run row36640Orientation.signs 1 0xa452) = box36640_3_gram23_run0 :=
  box36640_3_gram23_run0_eq

private def box36640_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram23_run0 0 0 4 5 (29497724693737) false).map Grid.toRows)
private def box36640_3_gram23_left : Option (Grid 11) := box36640_3_gram23_leftRows.map Grid.ofRows
private theorem box36640_3_gram23_left_eq : splitChild? row36640Orientation.signs box36640_3_gram23_run0 0 0 4 5 (29497724693737) false = box36640_3_gram23_left := by decide +kernel

private def box36640_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram23_run0 0 0 4 5 (29497724693737) true).map Grid.toRows)
private def box36640_3_gram23_right : Option (Grid 11) := box36640_3_gram23_rightRows.map Grid.ofRows
private theorem box36640_3_gram23_right_eq : splitChild? row36640Orientation.signs box36640_3_gram23_run0 0 0 4 5 (29497724693737) true = box36640_3_gram23_right := by decide +kernel

private def box36640_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram23_left.bind (run row36640Orientation.signs 1 0x9541))).map Grid.toRows)
private def box36640_3_gram24_run0 : Option (Grid 11) := box36640_3_gram24_run0Rows.map Grid.ofRows
private theorem box36640_3_gram24_run0_eq : (box36640_3_gram23_left.bind (run row36640Orientation.signs 1 0x9541)) = box36640_3_gram24_run0 := by decide +kernel

private theorem box36640_3_gram24_run : box36640_3_gram23_left.bind (run row36640Orientation.signs 1 0x9541) = box36640_3_gram24_run0 :=
  box36640_3_gram24_run0_eq

def box36640_3_gram24 : Tree 11 := .close 1 0x9541
private theorem box36640_3_gram24_checked : box36640_3_gram24.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram24_run (by decide +kernel)

private def box36640_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram23_right.bind (run row36640Orientation.signs 8 0x8273321031203210904131207294719440515021746586949654925491542154))).map Grid.toRows)
private def box36640_3_gram25_run0 : Option (Grid 11) := box36640_3_gram25_run0Rows.map Grid.ofRows
private theorem box36640_3_gram25_run0_eq : (box36640_3_gram23_right.bind (run row36640Orientation.signs 8 0x8273321031203210904131207294719440515021746586949654925491542154)) = box36640_3_gram25_run0 := by decide +kernel

private def box36640_3_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram25_run0.bind (run row36640Orientation.signs 8 0x82733210312032109041312072947194))).map Grid.toRows)
private def box36640_3_gram25_run8 : Option (Grid 11) := box36640_3_gram25_run8Rows.map Grid.ofRows
private theorem box36640_3_gram25_run8_eq : (box36640_3_gram25_run0.bind (run row36640Orientation.signs 8 0x82733210312032109041312072947194)) = box36640_3_gram25_run8 := by decide +kernel

private theorem box36640_3_gram25_run : box36640_3_gram23_right.bind (run row36640Orientation.signs 16 0x8273321031203210904131207294719440515021746586949654925491542154) = box36640_3_gram25_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0x8273321031203210904131207294719440515021746586949654925491542154 box36640_3_gram25_run0_eq (box36640_3_gram25_run8_eq)

private def box36640_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram25_run8 0 0 5 6 (124605992979791) false).map Grid.toRows)
private def box36640_3_gram25_left : Option (Grid 11) := box36640_3_gram25_leftRows.map Grid.ofRows
private theorem box36640_3_gram25_left_eq : splitChild? row36640Orientation.signs box36640_3_gram25_run8 0 0 5 6 (124605992979791) false = box36640_3_gram25_left := by decide +kernel

private def box36640_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram25_run8 0 0 5 6 (124605992979791) true).map Grid.toRows)
private def box36640_3_gram25_right : Option (Grid 11) := box36640_3_gram25_rightRows.map Grid.ofRows
private theorem box36640_3_gram25_right_eq : splitChild? row36640Orientation.signs box36640_3_gram25_run8 0 0 5 6 (124605992979791) true = box36640_3_gram25_right := by decide +kernel

private def box36640_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram25_left.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761a061906182a642a67196a465a265a1657165619496546152a052605250619651))).map Grid.toRows)
private def box36640_3_gram26_run0 : Option (Grid 11) := box36640_3_gram26_run0Rows.map Grid.ofRows
private theorem box36640_3_gram26_run0_eq : (box36640_3_gram25_left.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761a061906182a642a67196a465a265a1657165619496546152a052605250619651)) = box36640_3_gram26_run0 := by decide +kernel

private def box36640_3_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram26_run0.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761a061906182a642a67196a465a265a165))).map Grid.toRows)
private def box36640_3_gram26_run8 : Option (Grid 11) := box36640_3_gram26_run8Rows.map Grid.ofRows
private theorem box36640_3_gram26_run8_eq : (box36640_3_gram26_run0.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761a061906182a642a67196a465a265a165)) = box36640_3_gram26_run8 := by decide +kernel

private def box36640_3_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram26_run8.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761))).map Grid.toRows)
private def box36640_3_gram26_run16 : Option (Grid 11) := box36640_3_gram26_run16Rows.map Grid.ofRows
private theorem box36640_3_gram26_run16_eq : (box36640_3_gram26_run8.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761)) = box36640_3_gram26_run16 := by decide +kernel

private def box36640_3_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram26_run16.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a0839083))).map Grid.toRows)
private def box36640_3_gram26_run24 : Option (Grid 11) := box36640_3_gram26_run24Rows.map Grid.ofRows
private theorem box36640_3_gram26_run24_eq : (box36640_3_gram26_run16.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a0839083)) = box36640_3_gram26_run24 := by decide +kernel

private def box36640_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram26_run24.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a9))).map Grid.toRows)
private def box36640_3_gram26_run32 : Option (Grid 11) := box36640_3_gram26_run32Rows.map Grid.ofRows
private theorem box36640_3_gram26_run32_eq : (box36640_3_gram26_run24.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a9)) = box36640_3_gram26_run32 := by decide +kernel

private def box36640_3_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram26_run32.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a1))).map Grid.toRows)
private def box36640_3_gram26_run40 : Option (Grid 11) := box36640_3_gram26_run40Rows.map Grid.ofRows
private theorem box36640_3_gram26_run40_eq : (box36640_3_gram26_run32.bind (run row36640Orientation.signs 8 0xa087a09587939083708380738092a98250629842934290a170a1)) = box36640_3_gram26_run40 := by decide +kernel

private def box36640_3_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram26_run40.bind (run row36640Orientation.signs 5 0xa087a095879390837083))).map Grid.toRows)
private def box36640_3_gram26_run48 : Option (Grid 11) := box36640_3_gram26_run48Rows.map Grid.ofRows
private theorem box36640_3_gram26_run48_eq : (box36640_3_gram26_run40.bind (run row36640Orientation.signs 5 0xa087a095879390837083)) = box36640_3_gram26_run48 := by decide +kernel

private theorem box36640_3_gram26_run : box36640_3_gram25_left.bind (run row36640Orientation.signs 53 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761a061906182a642a67196a465a265a1657165619496546152a052605250619651) = box36640_3_gram26_run48 :=
  run_from_eq row36640Orientation.signs 8 45 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761a061906182a642a67196a465a265a1657165619496546152a052605250619651 box36640_3_gram26_run0_eq (run_from_eq row36640Orientation.signs 8 37 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761a061906182a642a67196a465a265a165 box36640_3_gram26_run8_eq (run_from_eq row36640Orientation.signs 8 29 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761 box36640_3_gram26_run16_eq (run_from_eq row36640Orientation.signs 8 21 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a0839083 box36640_3_gram26_run24_eq (run_from_eq row36640Orientation.signs 8 13 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a9 box36640_3_gram26_run32_eq (run_from_eq row36640Orientation.signs 8 5 0xa087a09587939083708380738092a98250629842934290a170a1 box36640_3_gram26_run40_eq (box36640_3_gram26_run48_eq))))))

def box36640_3_gram26 : Tree 11 := .close 53 0xa087a09587939083708380738092a98250629842934290a170a160a1a761a02171a0829082a971a970a943a8a3989387a964925487a3a083908370838273a3928092a952a94272a1a761a061906182a642a67196a465a265a1657165619496546152a052605250619651
private theorem box36640_3_gram26_checked : box36640_3_gram26.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram26_run (by decide +kernel)

private def box36640_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram25_right.bind (run row36640Orientation.signs 8 0x21a0a120a083a392a09280929382a95282a982a6a975a2657564a052))).map Grid.toRows)
private def box36640_3_gram27_run0 : Option (Grid 11) := box36640_3_gram27_run0Rows.map Grid.ofRows
private theorem box36640_3_gram27_run0_eq : (box36640_3_gram25_right.bind (run row36640Orientation.signs 8 0x21a0a120a083a392a09280929382a95282a982a6a975a2657564a052)) = box36640_3_gram27_run0 := by decide +kernel

private def box36640_3_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram27_run0.bind (run row36640Orientation.signs 6 0x21a0a120a083a392a0928092))).map Grid.toRows)
private def box36640_3_gram27_run8 : Option (Grid 11) := box36640_3_gram27_run8Rows.map Grid.ofRows
private theorem box36640_3_gram27_run8_eq : (box36640_3_gram27_run0.bind (run row36640Orientation.signs 6 0x21a0a120a083a392a0928092)) = box36640_3_gram27_run8 := by decide +kernel

private theorem box36640_3_gram27_run : box36640_3_gram25_right.bind (run row36640Orientation.signs 14 0x21a0a120a083a392a09280929382a95282a982a6a975a2657564a052) = box36640_3_gram27_run8 :=
  run_from_eq row36640Orientation.signs 8 6 0x21a0a120a083a392a09280929382a95282a982a6a975a2657564a052 box36640_3_gram27_run0_eq (box36640_3_gram27_run8_eq)

def box36640_3_gram27 : Tree 11 := .close 14 0x21a0a120a083a392a09280929382a95282a982a6a975a2657564a052
private theorem box36640_3_gram27_checked : box36640_3_gram27.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram27_run (by decide +kernel)

def box36640_3_gram25 : Tree 11 := .split 16 0x8273321031203210904131207294719440515021746586949654925491542154 5 6 (124605992979791) box36640_3_gram26 box36640_3_gram27
private theorem box36640_3_gram25_checked : box36640_3_gram25.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram25_run box36640_3_gram25_left_eq box36640_3_gram25_right_eq box36640_3_gram26_checked box36640_3_gram27_checked

def box36640_3_gram23 : Tree 11 := .split 1 0xa452 4 5 (29497724693737) box36640_3_gram24 box36640_3_gram25
private theorem box36640_3_gram23_checked : box36640_3_gram23.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram23_run box36640_3_gram23_left_eq box36640_3_gram23_right_eq box36640_3_gram24_checked box36640_3_gram25_checked

private theorem box36640_3_gram28_run : box36640_3_gram22_right.bind (run row36640Orientation.signs 0 0x0) = box36640_3_gram22_right :=
  run_from_zero row36640Orientation.signs 0 box36640_3_gram22_right

private def box36640_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram22_right 0 0 4 5 (77051858836764) false).map Grid.toRows)
private def box36640_3_gram28_left : Option (Grid 11) := box36640_3_gram28_leftRows.map Grid.ofRows
private theorem box36640_3_gram28_left_eq : splitChild? row36640Orientation.signs box36640_3_gram22_right 0 0 4 5 (77051858836764) false = box36640_3_gram28_left := by decide +kernel

private def box36640_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram22_right 0 0 4 5 (77051858836764) true).map Grid.toRows)
private def box36640_3_gram28_right : Option (Grid 11) := box36640_3_gram28_rightRows.map Grid.ofRows
private theorem box36640_3_gram28_right_eq : splitChild? row36640Orientation.signs box36640_3_gram22_right 0 0 4 5 (77051858836764) true = box36640_3_gram28_right := by decide +kernel

private def box36640_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram28_left.bind (run row36640Orientation.signs 8 0x32103120321082733120321031203210729471949051502131207465915421544251))).map Grid.toRows)
private def box36640_3_gram29_run0 : Option (Grid 11) := box36640_3_gram29_run0Rows.map Grid.ofRows
private theorem box36640_3_gram29_run0_eq : (box36640_3_gram28_left.bind (run row36640Orientation.signs 8 0x32103120321082733120321031203210729471949051502131207465915421544251)) = box36640_3_gram29_run0 := by decide +kernel

private def box36640_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram29_run0.bind (run row36640Orientation.signs 8 0x321031203210827331203210312032107294))).map Grid.toRows)
private def box36640_3_gram29_run8 : Option (Grid 11) := box36640_3_gram29_run8Rows.map Grid.ofRows
private theorem box36640_3_gram29_run8_eq : (box36640_3_gram29_run0.bind (run row36640Orientation.signs 8 0x321031203210827331203210312032107294)) = box36640_3_gram29_run8 := by decide +kernel

private def box36640_3_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram29_run8.bind (run row36640Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36640_3_gram29_run16 : Option (Grid 11) := box36640_3_gram29_run16Rows.map Grid.ofRows
private theorem box36640_3_gram29_run16_eq : (box36640_3_gram29_run8.bind (run row36640Orientation.signs 1 0x3210)) = box36640_3_gram29_run16 := by decide +kernel

private theorem box36640_3_gram29_run : box36640_3_gram28_left.bind (run row36640Orientation.signs 17 0x32103120321082733120321031203210729471949051502131207465915421544251) = box36640_3_gram29_run16 :=
  run_from_eq row36640Orientation.signs 8 9 0x32103120321082733120321031203210729471949051502131207465915421544251 box36640_3_gram29_run0_eq (run_from_eq row36640Orientation.signs 8 1 0x321031203210827331203210312032107294 box36640_3_gram29_run8_eq (box36640_3_gram29_run16_eq))

private def box36640_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram29_run16 0 0 5 6 (124605992979791) false).map Grid.toRows)
private def box36640_3_gram29_left : Option (Grid 11) := box36640_3_gram29_leftRows.map Grid.ofRows
private theorem box36640_3_gram29_left_eq : splitChild? row36640Orientation.signs box36640_3_gram29_run16 0 0 5 6 (124605992979791) false = box36640_3_gram29_left := by decide +kernel

private def box36640_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram29_run16 0 0 5 6 (124605992979791) true).map Grid.toRows)
private def box36640_3_gram29_right : Option (Grid 11) := box36640_3_gram29_rightRows.map Grid.ofRows
private theorem box36640_3_gram29_right_eq : splitChild? row36640Orientation.signs box36640_3_gram29_run16 0 0 5 6 (124605992979791) true = box36640_3_gram29_right := by decide +kernel

private def box36640_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram29_left.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a465865487a3a392a952a452506196514051a975a265a165615475626152a05260525061))).map Grid.toRows)
private def box36640_3_gram30_run0 : Option (Grid 11) := box36640_3_gram30_run0Rows.map Grid.ofRows
private theorem box36640_3_gram30_run0_eq : (box36640_3_gram29_left.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a465865487a3a392a952a452506196514051a975a265a165615475626152a05260525061)) = box36640_3_gram30_run0 := by decide +kernel

private def box36640_3_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram30_run0.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a465865487a3a392a952a452506196514051a975))).map Grid.toRows)
private def box36640_3_gram30_run8 : Option (Grid 11) := box36640_3_gram30_run8Rows.map Grid.ofRows
private theorem box36640_3_gram30_run8_eq : (box36640_3_gram30_run0.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a465865487a3a392a952a452506196514051a975)) = box36640_3_gram30_run8 := by decide +kernel

private def box36640_3_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram30_run8.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a4658654))).map Grid.toRows)
private def box36640_3_gram30_run16 : Option (Grid 11) := box36640_3_gram30_run16Rows.map Grid.ofRows
private theorem box36640_3_gram30_run16_eq : (box36640_3_gram30_run8.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a4658654)) = box36640_3_gram30_run16 := by decide +kernel

private def box36640_3_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram30_run16.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a342))).map Grid.toRows)
private def box36640_3_gram30_run24 : Option (Grid 11) := box36640_3_gram30_run24Rows.map Grid.ofRows
private theorem box36640_3_gram30_run24_eq : (box36640_3_gram30_run16.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a342)) = box36640_3_gram30_run24 := by decide +kernel

private def box36640_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram30_run24.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a7))).map Grid.toRows)
private def box36640_3_gram30_run32 : Option (Grid 11) := box36640_3_gram30_run32Rows.map Grid.ofRows
private theorem box36640_3_gram30_run32_eq : (box36640_3_gram30_run24.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a7)) = box36640_3_gram30_run32 := by decide +kernel

private def box36640_3_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram30_run32.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342))).map Grid.toRows)
private def box36640_3_gram30_run40 : Option (Grid 11) := box36640_3_gram30_run40Rows.map Grid.ofRows
private theorem box36640_3_gram30_run40_eq : (box36640_3_gram30_run32.bind (run row36640Orientation.signs 8 0x21a02130329882a7329431948793a083827380929342)) = box36640_3_gram30_run40 := by decide +kernel

private def box36640_3_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram30_run40.bind (run row36640Orientation.signs 3 0x21a021303298))).map Grid.toRows)
private def box36640_3_gram30_run48 : Option (Grid 11) := box36640_3_gram30_run48Rows.map Grid.ofRows
private theorem box36640_3_gram30_run48_eq : (box36640_3_gram30_run40.bind (run row36640Orientation.signs 3 0x21a021303298)) = box36640_3_gram30_run48 := by decide +kernel

private theorem box36640_3_gram30_run : box36640_3_gram29_left.bind (run row36640Orientation.signs 51 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a465865487a3a392a952a452506196514051a975a265a165615475626152a05260525061) = box36640_3_gram30_run48 :=
  run_from_eq row36640Orientation.signs 8 43 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a465865487a3a392a952a452506196514051a975a265a165615475626152a05260525061 box36640_3_gram30_run0_eq (run_from_eq row36640Orientation.signs 8 35 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a465865487a3a392a952a452506196514051a975 box36640_3_gram30_run8_eq (run_from_eq row36640Orientation.signs 8 27 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a4658654 box36640_3_gram30_run16_eq (run_from_eq row36640Orientation.signs 8 19 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a342 box36640_3_gram30_run24_eq (run_from_eq row36640Orientation.signs 8 11 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a7 box36640_3_gram30_run32_eq (run_from_eq row36640Orientation.signs 8 3 0x21a02130329882a7329431948793a083827380929342 box36640_3_gram30_run40_eq (box36640_3_gram30_run48_eq))))))

def box36640_3_gram30 : Tree 11 := .close 51 0x21a02130329882a7329431948793a083827380929342a3618041a021316043a8729882a781a76397a38793872154879382736052a3429342904143a8938782a642a6a465865487a3a392a952a452506196514051a975a265a165615475626152a05260525061
private theorem box36640_3_gram30_checked : box36640_3_gram30.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram30_run (by decide +kernel)

private def box36640_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram29_right.bind (run row36640Orientation.signs 8 0x542121a0a120a210a083a39280929382a9619061a02182a68096a975a26596548654a052605275615061))).map Grid.toRows)
private def box36640_3_gram31_run0 : Option (Grid 11) := box36640_3_gram31_run0Rows.map Grid.ofRows
private theorem box36640_3_gram31_run0_eq : (box36640_3_gram29_right.bind (run row36640Orientation.signs 8 0x542121a0a120a210a083a39280929382a9619061a02182a68096a975a26596548654a052605275615061)) = box36640_3_gram31_run0 := by decide +kernel

private def box36640_3_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram31_run0.bind (run row36640Orientation.signs 8 0x542121a0a120a210a083a39280929382a9619061a02182a68096))).map Grid.toRows)
private def box36640_3_gram31_run8 : Option (Grid 11) := box36640_3_gram31_run8Rows.map Grid.ofRows
private theorem box36640_3_gram31_run8_eq : (box36640_3_gram31_run0.bind (run row36640Orientation.signs 8 0x542121a0a120a210a083a39280929382a9619061a02182a68096)) = box36640_3_gram31_run8 := by decide +kernel

private def box36640_3_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram31_run8.bind (run row36640Orientation.signs 5 0x542121a0a120a210a083))).map Grid.toRows)
private def box36640_3_gram31_run16 : Option (Grid 11) := box36640_3_gram31_run16Rows.map Grid.ofRows
private theorem box36640_3_gram31_run16_eq : (box36640_3_gram31_run8.bind (run row36640Orientation.signs 5 0x542121a0a120a210a083)) = box36640_3_gram31_run16 := by decide +kernel

private theorem box36640_3_gram31_run : box36640_3_gram29_right.bind (run row36640Orientation.signs 21 0x542121a0a120a210a083a39280929382a9619061a02182a68096a975a26596548654a052605275615061) = box36640_3_gram31_run16 :=
  run_from_eq row36640Orientation.signs 8 13 0x542121a0a120a210a083a39280929382a9619061a02182a68096a975a26596548654a052605275615061 box36640_3_gram31_run0_eq (run_from_eq row36640Orientation.signs 8 5 0x542121a0a120a210a083a39280929382a9619061a02182a68096 box36640_3_gram31_run8_eq (box36640_3_gram31_run16_eq))

def box36640_3_gram31 : Tree 11 := .close 21 0x542121a0a120a210a083a39280929382a9619061a02182a68096a975a26596548654a052605275615061
private theorem box36640_3_gram31_checked : box36640_3_gram31.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram31_run (by decide +kernel)

def box36640_3_gram29 : Tree 11 := .split 17 0x32103120321082733120321031203210729471949051502131207465915421544251 5 6 (124605992979791) box36640_3_gram30 box36640_3_gram31
private theorem box36640_3_gram29_checked : box36640_3_gram29.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram29_run box36640_3_gram29_left_eq box36640_3_gram29_right_eq box36640_3_gram30_checked box36640_3_gram31_checked

private def box36640_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram28_right.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a682a686a5729471948654825485413120321085a681a674652194865491544251))).map Grid.toRows)
private def box36640_3_gram32_run0 : Option (Grid 11) := box36640_3_gram32_run0Rows.map Grid.ofRows
private theorem box36640_3_gram32_run0_eq : (box36640_3_gram28_right.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a682a686a5729471948654825485413120321085a681a674652194865491544251)) = box36640_3_gram32_run0 := by decide +kernel

private def box36640_3_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram32_run0.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a682a686a5729471948654825485413120))).map Grid.toRows)
private def box36640_3_gram32_run8 : Option (Grid 11) := box36640_3_gram32_run8Rows.map Grid.ofRows
private theorem box36640_3_gram32_run8_eq : (box36640_3_gram32_run0.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a682a686a5729471948654825485413120)) = box36640_3_gram32_run8 := by decide +kernel

private def box36640_3_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram32_run8.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a6))).map Grid.toRows)
private def box36640_3_gram32_run16 : Option (Grid 11) := box36640_3_gram32_run16Rows.map Grid.ofRows
private theorem box36640_3_gram32_run16_eq : (box36640_3_gram32_run8.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a6)) = box36640_3_gram32_run16 := by decide +kernel

private def box36640_3_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram32_run16.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5))).map Grid.toRows)
private def box36640_3_gram32_run24 : Option (Grid 11) := box36640_3_gram32_run24Rows.map Grid.ofRows
private theorem box36640_3_gram32_run24_eq : (box36640_3_gram32_run16.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5)) = box36640_3_gram32_run24 := by decide +kernel

private def box36640_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram32_run24.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a5))).map Grid.toRows)
private def box36640_3_gram32_run32 : Option (Grid 11) := box36640_3_gram32_run32Rows.map Grid.ofRows
private theorem box36640_3_gram32_run32_eq : (box36640_3_gram32_run24.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a5)) = box36640_3_gram32_run32 := by decide +kernel

private def box36640_3_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram32_run32.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a6))).map Grid.toRows)
private def box36640_3_gram32_run40 : Option (Grid 11) := box36640_3_gram32_run40Rows.map Grid.ofRows
private theorem box36640_3_gram32_run40_eq : (box36640_3_gram32_run32.bind (run row36640Orientation.signs 8 0x6397938786a561848793938296a1938785a682a6)) = box36640_3_gram32_run40 := by decide +kernel

private def box36640_3_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram32_run40.bind (run row36640Orientation.signs 2 0x63979387))).map Grid.toRows)
private def box36640_3_gram32_run48 : Option (Grid 11) := box36640_3_gram32_run48Rows.map Grid.ofRows
private theorem box36640_3_gram32_run48_eq : (box36640_3_gram32_run40.bind (run row36640Orientation.signs 2 0x63979387)) = box36640_3_gram32_run48 := by decide +kernel

private theorem box36640_3_gram32_run : box36640_3_gram28_right.bind (run row36640Orientation.signs 50 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a682a686a5729471948654825485413120321085a681a674652194865491544251) = box36640_3_gram32_run48 :=
  run_from_eq row36640Orientation.signs 8 42 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a682a686a5729471948654825485413120321085a681a674652194865491544251 box36640_3_gram32_run0_eq (run_from_eq row36640Orientation.signs 8 34 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a682a686a5729471948654825485413120 box36640_3_gram32_run8_eq (run_from_eq row36640Orientation.signs 8 26 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a6 box36640_3_gram32_run16_eq (run_from_eq row36640Orientation.signs 8 18 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5 box36640_3_gram32_run24_eq (run_from_eq row36640Orientation.signs 8 10 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a5 box36640_3_gram32_run32_eq (run_from_eq row36640Orientation.signs 8 2 0x6397938786a561848793938296a1938785a682a6 box36640_3_gram32_run40_eq (box36640_3_gram32_run48_eq))))))

private def box36640_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram32_run48 0 0 5 6 (124605992979791) false).map Grid.toRows)
private def box36640_3_gram32_left : Option (Grid 11) := box36640_3_gram32_leftRows.map Grid.ofRows
private theorem box36640_3_gram32_left_eq : splitChild? row36640Orientation.signs box36640_3_gram32_run48 0 0 5 6 (124605992979791) false = box36640_3_gram32_left := by decide +kernel

private def box36640_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram32_run48 0 0 5 6 (124605992979791) true).map Grid.toRows)
private def box36640_3_gram32_right : Option (Grid 11) := box36640_3_gram32_rightRows.map Grid.ofRows
private theorem box36640_3_gram32_right_eq : splitChild? row36640Orientation.signs box36640_3_gram32_run48 0 0 5 6 (124605992979791) true = box36640_3_gram32_right := by decide +kernel

private def box36640_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram32_left.bind (run row36640Orientation.signs 8 0x3210329893873195827387535341316053987298639793879685879393826052506143a885a682a686a5a475a26575626152a3717561))).map Grid.toRows)
private def box36640_3_gram33_run0 : Option (Grid 11) := box36640_3_gram33_run0Rows.map Grid.ofRows
private theorem box36640_3_gram33_run0_eq : (box36640_3_gram32_left.bind (run row36640Orientation.signs 8 0x3210329893873195827387535341316053987298639793879685879393826052506143a885a682a686a5a475a26575626152a3717561)) = box36640_3_gram33_run0 := by decide +kernel

private def box36640_3_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram33_run0.bind (run row36640Orientation.signs 8 0x3210329893873195827387535341316053987298639793879685879393826052506143a885a6))).map Grid.toRows)
private def box36640_3_gram33_run8 : Option (Grid 11) := box36640_3_gram33_run8Rows.map Grid.ofRows
private theorem box36640_3_gram33_run8_eq : (box36640_3_gram33_run0.bind (run row36640Orientation.signs 8 0x3210329893873195827387535341316053987298639793879685879393826052506143a885a6)) = box36640_3_gram33_run8 := by decide +kernel

private def box36640_3_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram33_run8.bind (run row36640Orientation.signs 8 0x32103298938731958273875353413160539872986397))).map Grid.toRows)
private def box36640_3_gram33_run16 : Option (Grid 11) := box36640_3_gram33_run16Rows.map Grid.ofRows
private theorem box36640_3_gram33_run16_eq : (box36640_3_gram33_run8.bind (run row36640Orientation.signs 8 0x32103298938731958273875353413160539872986397)) = box36640_3_gram33_run16 := by decide +kernel

private def box36640_3_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram33_run16.bind (run row36640Orientation.signs 3 0x321032989387))).map Grid.toRows)
private def box36640_3_gram33_run24 : Option (Grid 11) := box36640_3_gram33_run24Rows.map Grid.ofRows
private theorem box36640_3_gram33_run24_eq : (box36640_3_gram33_run16.bind (run row36640Orientation.signs 3 0x321032989387)) = box36640_3_gram33_run24 := by decide +kernel

private theorem box36640_3_gram33_run : box36640_3_gram32_left.bind (run row36640Orientation.signs 27 0x3210329893873195827387535341316053987298639793879685879393826052506143a885a682a686a5a475a26575626152a3717561) = box36640_3_gram33_run24 :=
  run_from_eq row36640Orientation.signs 8 19 0x3210329893873195827387535341316053987298639793879685879393826052506143a885a682a686a5a475a26575626152a3717561 box36640_3_gram33_run0_eq (run_from_eq row36640Orientation.signs 8 11 0x3210329893873195827387535341316053987298639793879685879393826052506143a885a6 box36640_3_gram33_run8_eq (run_from_eq row36640Orientation.signs 8 3 0x32103298938731958273875353413160539872986397 box36640_3_gram33_run16_eq (box36640_3_gram33_run24_eq)))

def box36640_3_gram33 : Tree 11 := .close 27 0x3210329893873195827387535341316053987298639793879685879393826052506143a885a682a686a5a475a26575626152a3717561
private theorem box36640_3_gram33_checked : box36640_3_gram33.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram33_run (by decide +kernel)

private def box36640_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram32_right.bind (run row36640Orientation.signs 8 0x52313160632032105398938785a6319686a5618487648564965486546354536260525061))).map Grid.toRows)
private def box36640_3_gram34_run0 : Option (Grid 11) := box36640_3_gram34_run0Rows.map Grid.ofRows
private theorem box36640_3_gram34_run0_eq : (box36640_3_gram32_right.bind (run row36640Orientation.signs 8 0x52313160632032105398938785a6319686a5618487648564965486546354536260525061)) = box36640_3_gram34_run0 := by decide +kernel

private def box36640_3_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram34_run0.bind (run row36640Orientation.signs 8 0x52313160632032105398938785a6319686a56184))).map Grid.toRows)
private def box36640_3_gram34_run8 : Option (Grid 11) := box36640_3_gram34_run8Rows.map Grid.ofRows
private theorem box36640_3_gram34_run8_eq : (box36640_3_gram34_run0.bind (run row36640Orientation.signs 8 0x52313160632032105398938785a6319686a56184)) = box36640_3_gram34_run8 := by decide +kernel

private def box36640_3_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram34_run8.bind (run row36640Orientation.signs 2 0x52313160))).map Grid.toRows)
private def box36640_3_gram34_run16 : Option (Grid 11) := box36640_3_gram34_run16Rows.map Grid.ofRows
private theorem box36640_3_gram34_run16_eq : (box36640_3_gram34_run8.bind (run row36640Orientation.signs 2 0x52313160)) = box36640_3_gram34_run16 := by decide +kernel

private theorem box36640_3_gram34_run : box36640_3_gram32_right.bind (run row36640Orientation.signs 18 0x52313160632032105398938785a6319686a5618487648564965486546354536260525061) = box36640_3_gram34_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0x52313160632032105398938785a6319686a5618487648564965486546354536260525061 box36640_3_gram34_run0_eq (run_from_eq row36640Orientation.signs 8 2 0x52313160632032105398938785a6319686a56184 box36640_3_gram34_run8_eq (box36640_3_gram34_run16_eq))

def box36640_3_gram34 : Tree 11 := .close 18 0x52313160632032105398938785a6319686a5618487648564965486546354536260525061
private theorem box36640_3_gram34_checked : box36640_3_gram34.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram34_run (by decide +kernel)

def box36640_3_gram32 : Tree 11 := .split 50 0x6397938786a561848793938296a1938785a682a686a5a98561848273321085a681a686a58793938231203210938785a682a686a5827385a686a5879393823120321085a682a686a5729471948654825485413120321085a681a674652194865491544251 5 6 (124605992979791) box36640_3_gram33 box36640_3_gram34
private theorem box36640_3_gram32_checked : box36640_3_gram32.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram32_run box36640_3_gram32_left_eq box36640_3_gram32_right_eq box36640_3_gram33_checked box36640_3_gram34_checked

def box36640_3_gram28 : Tree 11 := .split 0 0x0 4 5 (77051858836764) box36640_3_gram29 box36640_3_gram32
private theorem box36640_3_gram28_checked : box36640_3_gram28.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram28_run box36640_3_gram28_left_eq box36640_3_gram28_right_eq box36640_3_gram29_checked box36640_3_gram32_checked

def box36640_3_gram22 : Tree 11 := .split 1 0xa265 4 5 (53274791765251) box36640_3_gram23 box36640_3_gram28
private theorem box36640_3_gram22_checked : box36640_3_gram22.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram22_run box36640_3_gram22_left_eq box36640_3_gram22_right_eq box36640_3_gram23_checked box36640_3_gram28_checked

private def box36640_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram21_right.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062a05260529042a9619061905140517496a975a265716586945062965260525061))).map Grid.toRows)
private def box36640_3_gram35_run0 : Option (Grid 11) := box36640_3_gram35_run0Rows.map Grid.ofRows
private theorem box36640_3_gram35_run0_eq : (box36640_3_gram21_right.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062a05260529042a9619061905140517496a975a265716586945062965260525061)) = box36640_3_gram35_run0 := by decide +kernel

private def box36640_3_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram35_run0.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062a05260529042a9619061905140517496))).map Grid.toRows)
private def box36640_3_gram35_run8 : Option (Grid 11) := box36640_3_gram35_run8Rows.map Grid.ofRows
private theorem box36640_3_gram35_run8_eq : (box36640_3_gram35_run0.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062a05260529042a9619061905140517496)) = box36640_3_gram35_run8 := by decide +kernel

private def box36640_3_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram35_run8.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062))).map Grid.toRows)
private def box36640_3_gram35_run16 : Option (Grid 11) := box36640_3_gram35_run16Rows.map Grid.ofRows
private theorem box36640_3_gram35_run16_eq : (box36640_3_gram35_run8.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062)) = box36640_3_gram35_run16 := by decide +kernel

private def box36640_3_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram35_run16.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061))).map Grid.toRows)
private def box36640_3_gram35_run24 : Option (Grid 11) := box36640_3_gram35_run24Rows.map Grid.ofRows
private theorem box36640_3_gram35_run24_eq : (box36640_3_gram35_run16.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061)) = box36640_3_gram35_run24 := by decide +kernel

private def box36640_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram35_run24.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096))).map Grid.toRows)
private def box36640_3_gram35_run32 : Option (Grid 11) := box36640_3_gram35_run32Rows.map Grid.ofRows
private theorem box36640_3_gram35_run32_eq : (box36640_3_gram35_run24.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096)) = box36640_3_gram35_run32 := by decide +kernel

private def box36640_3_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram35_run32.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175))).map Grid.toRows)
private def box36640_3_gram35_run40 : Option (Grid 11) := box36640_3_gram35_run40Rows.map Grid.ofRows
private theorem box36640_3_gram35_run40_eq : (box36640_3_gram35_run32.bind (run row36640Orientation.signs 8 0xa210a083807370a1a371a76131a03160312063a7809686a5a175)) = box36640_3_gram35_run40 := by decide +kernel

private def box36640_3_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram35_run40.bind (run row36640Orientation.signs 5 0xa210a083807370a1a371))).map Grid.toRows)
private def box36640_3_gram35_run48 : Option (Grid 11) := box36640_3_gram35_run48Rows.map Grid.ofRows
private theorem box36640_3_gram35_run48_eq : (box36640_3_gram35_run40.bind (run row36640Orientation.signs 5 0xa210a083807370a1a371)) = box36640_3_gram35_run48 := by decide +kernel

private theorem box36640_3_gram35_run : box36640_3_gram21_right.bind (run row36640Orientation.signs 53 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062a05260529042a9619061905140517496a975a265716586945062965260525061) = box36640_3_gram35_run48 :=
  run_from_eq row36640Orientation.signs 8 45 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062a05260529042a9619061905140517496a975a265716586945062965260525061 box36640_3_gram35_run0_eq (run_from_eq row36640Orientation.signs 8 37 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062a05260529042a9619061905140517496 box36640_3_gram35_run8_eq (run_from_eq row36640Orientation.signs 8 29 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062 box36640_3_gram35_run16_eq (run_from_eq row36640Orientation.signs 8 21 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061 box36640_3_gram35_run24_eq (run_from_eq row36640Orientation.signs 8 13 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096 box36640_3_gram35_run32_eq (run_from_eq row36640Orientation.signs 8 5 0xa210a083807370a1a371a76131a03160312063a7809686a5a175 box36640_3_gram35_run40_eq (box36640_3_gram35_run48_eq))))))

def box36640_3_gram35 : Tree 11 := .close 53 0xa210a083807370a1a371a76131a03160312063a7809686a5a175a0839083a392a761a06185a793a78096a975a1759083a3926052a76175619061326093a793878096719487a3a3925062a05260529042a9619061905140517496a975a265716586945062965260525061
private theorem box36640_3_gram35_checked : box36640_3_gram35.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram35_run (by decide +kernel)

def box36640_3_gram21 : Tree 11 := .split 0 0x0 5 6 (148383060051305) box36640_3_gram22 box36640_3_gram35
private theorem box36640_3_gram21_checked : box36640_3_gram21.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram21_run box36640_3_gram21_left_eq box36640_3_gram21_right_eq box36640_3_gram22_checked box36640_3_gram35_checked

def box36640_3_gram1 : Tree 11 := .split 4 0x3210312021949154 5 6 (100828925908278) box36640_3_gram2 box36640_3_gram21
private theorem box36640_3_gram1_checked : box36640_3_gram1.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram1_run box36640_3_gram1_left_eq box36640_3_gram1_right_eq box36640_3_gram2_checked box36640_3_gram21_checked

private def box36640_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram0_right.bind (run row36640Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36640_3_gram36_run0 : Option (Grid 11) := box36640_3_gram36_run0Rows.map Grid.ofRows
private theorem box36640_3_gram36_run0_eq : (box36640_3_gram0_right.bind (run row36640Orientation.signs 1 0x6542)) = box36640_3_gram36_run0 := by decide +kernel

private theorem box36640_3_gram36_run : box36640_3_gram0_right.bind (run row36640Orientation.signs 1 0x6542) = box36640_3_gram36_run0 :=
  box36640_3_gram36_run0_eq

private def box36640_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram36_run0 0 0 5 6 (79515367019127) false).map Grid.toRows)
private def box36640_3_gram36_left : Option (Grid 11) := box36640_3_gram36_leftRows.map Grid.ofRows
private theorem box36640_3_gram36_left_eq : splitChild? row36640Orientation.signs box36640_3_gram36_run0 0 0 5 6 (79515367019127) false = box36640_3_gram36_left := by decide +kernel

private def box36640_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram36_run0 0 0 5 6 (79515367019127) true).map Grid.toRows)
private def box36640_3_gram36_right : Option (Grid 11) := box36640_3_gram36_rightRows.map Grid.ofRows
private theorem box36640_3_gram36_right_eq : splitChild? row36640Orientation.signs box36640_3_gram36_run0 0 0 5 6 (79515367019127) true = box36640_3_gram36_right := by decide +kernel

private def box36640_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram36_left.bind (run row36640Orientation.signs 3 0x502121a6a265))).map Grid.toRows)
private def box36640_3_gram37_run0 : Option (Grid 11) := box36640_3_gram37_run0Rows.map Grid.ofRows
private theorem box36640_3_gram37_run0_eq : (box36640_3_gram36_left.bind (run row36640Orientation.signs 3 0x502121a6a265)) = box36640_3_gram37_run0 := by decide +kernel

private theorem box36640_3_gram37_run : box36640_3_gram36_left.bind (run row36640Orientation.signs 3 0x502121a6a265) = box36640_3_gram37_run0 :=
  box36640_3_gram37_run0_eq

private def box36640_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram37_run0 0 0 4 5 (148383060051305) false).map Grid.toRows)
private def box36640_3_gram37_left : Option (Grid 11) := box36640_3_gram37_leftRows.map Grid.ofRows
private theorem box36640_3_gram37_left_eq : splitChild? row36640Orientation.signs box36640_3_gram37_run0 0 0 4 5 (148383060051305) false = box36640_3_gram37_left := by decide +kernel

private def box36640_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram37_run0 0 0 4 5 (148383060051305) true).map Grid.toRows)
private def box36640_3_gram37_right : Option (Grid 11) := box36640_3_gram37_rightRows.map Grid.ofRows
private theorem box36640_3_gram37_right_eq : splitChild? row36640Orientation.signs box36640_3_gram37_run0 0 0 4 5 (148383060051305) true = box36640_3_gram37_right := by decide +kernel

private def box36640_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram37_left.bind (run row36640Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36640_3_gram38_run0 : Option (Grid 11) := box36640_3_gram38_run0Rows.map Grid.ofRows
private theorem box36640_3_gram38_run0_eq : (box36640_3_gram37_left.bind (run row36640Orientation.signs 1 0x9154)) = box36640_3_gram38_run0 := by decide +kernel

private theorem box36640_3_gram38_run : box36640_3_gram37_left.bind (run row36640Orientation.signs 1 0x9154) = box36640_3_gram38_run0 :=
  box36640_3_gram38_run0_eq

private def box36640_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram38_run0 0 0 5 6 (42618012320675) false).map Grid.toRows)
private def box36640_3_gram38_left : Option (Grid 11) := box36640_3_gram38_leftRows.map Grid.ofRows
private theorem box36640_3_gram38_left_eq : splitChild? row36640Orientation.signs box36640_3_gram38_run0 0 0 5 6 (42618012320675) false = box36640_3_gram38_left := by decide +kernel

private def box36640_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram38_run0 0 0 5 6 (42618012320675) true).map Grid.toRows)
private def box36640_3_gram38_right : Option (Grid 11) := box36640_3_gram38_rightRows.map Grid.ofRows
private theorem box36640_3_gram38_right_eq : splitChild? row36640Orientation.signs box36640_3_gram38_run0 0 0 5 6 (42618012320675) true = box36640_3_gram38_right := by decide +kernel

private def box36640_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram38_left.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071303120321071a9a9657194a062605270a1502171303120719574652165965465a2a06260529651321075a661a5a265))).map Grid.toRows)
private def box36640_3_gram39_run0 : Option (Grid 11) := box36640_3_gram39_run0Rows.map Grid.ofRows
private theorem box36640_3_gram39_run0_eq : (box36640_3_gram38_left.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071303120321071a9a9657194a062605270a1502171303120719574652165965465a2a06260529651321075a661a5a265)) = box36640_3_gram39_run0 := by decide +kernel

private def box36640_3_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram39_run0.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071303120321071a9a9657194a062605270a15021713031207195746521659654))).map Grid.toRows)
private def box36640_3_gram39_run8 : Option (Grid 11) := box36640_3_gram39_run8Rows.map Grid.ofRows
private theorem box36640_3_gram39_run8_eq : (box36640_3_gram39_run0.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071303120321071a9a9657194a062605270a15021713031207195746521659654)) = box36640_3_gram39_run8 := by decide +kernel

private def box36640_3_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram39_run8.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071303120321071a9a9657194a0626052))).map Grid.toRows)
private def box36640_3_gram39_run16 : Option (Grid 11) := box36640_3_gram39_run16Rows.map Grid.ofRows
private theorem box36640_3_gram39_run16_eq : (box36640_3_gram39_run8.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071303120321071a9a9657194a0626052)) = box36640_3_gram39_run16 := by decide +kernel

private def box36640_3_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram39_run16.bind (run row36640Orientation.signs 5 0xa795a971a761756171a0))).map Grid.toRows)
private def box36640_3_gram39_run24 : Option (Grid 11) := box36640_3_gram39_run24Rows.map Grid.ofRows
private theorem box36640_3_gram39_run24_eq : (box36640_3_gram39_run16.bind (run row36640Orientation.signs 5 0xa795a971a761756171a0)) = box36640_3_gram39_run24 := by decide +kernel

private theorem box36640_3_gram39_run : box36640_3_gram38_left.bind (run row36640Orientation.signs 29 0xa795a971a761756171a071303120321071a9a9657194a062605270a1502171303120719574652165965465a2a06260529651321075a661a5a265) = box36640_3_gram39_run24 :=
  run_from_eq row36640Orientation.signs 8 21 0xa795a971a761756171a071303120321071a9a9657194a062605270a1502171303120719574652165965465a2a06260529651321075a661a5a265 box36640_3_gram39_run0_eq (run_from_eq row36640Orientation.signs 8 13 0xa795a971a761756171a071303120321071a9a9657194a062605270a15021713031207195746521659654 box36640_3_gram39_run8_eq (run_from_eq row36640Orientation.signs 8 5 0xa795a971a761756171a071303120321071a9a9657194a0626052 box36640_3_gram39_run16_eq (box36640_3_gram39_run24_eq)))

def box36640_3_gram39 : Tree 11 := .close 29 0xa795a971a761756171a071303120321071a9a9657194a062605270a1502171303120719574652165965465a2a06260529651321075a661a5a265
private theorem box36640_3_gram39_checked : box36640_3_gram39.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram39_run (by decide +kernel)

private def box36640_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram38_right.bind (run row36640Orientation.signs 7 0x3210312032109051312074652165))).map Grid.toRows)
private def box36640_3_gram40_run0 : Option (Grid 11) := box36640_3_gram40_run0Rows.map Grid.ofRows
private theorem box36640_3_gram40_run0_eq : (box36640_3_gram38_right.bind (run row36640Orientation.signs 7 0x3210312032109051312074652165)) = box36640_3_gram40_run0 := by decide +kernel

private theorem box36640_3_gram40_run : box36640_3_gram38_right.bind (run row36640Orientation.signs 7 0x3210312032109051312074652165) = box36640_3_gram40_run0 :=
  box36640_3_gram40_run0_eq

private def box36640_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram40_run0 0 0 4 5 (124605992979791) false).map Grid.toRows)
private def box36640_3_gram40_left : Option (Grid 11) := box36640_3_gram40_leftRows.map Grid.ofRows
private theorem box36640_3_gram40_left_eq : splitChild? row36640Orientation.signs box36640_3_gram40_run0 0 0 4 5 (124605992979791) false = box36640_3_gram40_left := by decide +kernel

private def box36640_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram40_run0 0 0 4 5 (124605992979791) true).map Grid.toRows)
private def box36640_3_gram40_right : Option (Grid 11) := box36640_3_gram40_rightRows.map Grid.ofRows
private theorem box36640_3_gram40_right_eq : splitChild? row36640Orientation.signs box36640_3_gram40_run0 0 0 4 5 (124605992979791) true = box36640_3_gram40_right := by decide +kernel

private def box36640_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram40_left.bind (run row36640Orientation.signs 8 0x7194619496547183965181a686548254915450424251))).map Grid.toRows)
private def box36640_3_gram41_run0 : Option (Grid 11) := box36640_3_gram41_run0Rows.map Grid.ofRows
private theorem box36640_3_gram41_run0_eq : (box36640_3_gram40_left.bind (run row36640Orientation.signs 8 0x7194619496547183965181a686548254915450424251)) = box36640_3_gram41_run0 := by decide +kernel

private def box36640_3_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram41_run0.bind (run row36640Orientation.signs 3 0x719461949654))).map Grid.toRows)
private def box36640_3_gram41_run8 : Option (Grid 11) := box36640_3_gram41_run8Rows.map Grid.ofRows
private theorem box36640_3_gram41_run8_eq : (box36640_3_gram41_run0.bind (run row36640Orientation.signs 3 0x719461949654)) = box36640_3_gram41_run8 := by decide +kernel

private theorem box36640_3_gram41_run : box36640_3_gram40_left.bind (run row36640Orientation.signs 11 0x7194619496547183965181a686548254915450424251) = box36640_3_gram41_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x7194619496547183965181a686548254915450424251 box36640_3_gram41_run0_eq (box36640_3_gram41_run8_eq)

private def box36640_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram41_run8 0 0 5 6 (61066689669901) false).map Grid.toRows)
private def box36640_3_gram41_left : Option (Grid 11) := box36640_3_gram41_leftRows.map Grid.ofRows
private theorem box36640_3_gram41_left_eq : splitChild? row36640Orientation.signs box36640_3_gram41_run8 0 0 5 6 (61066689669901) false = box36640_3_gram41_left := by decide +kernel

private def box36640_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram41_run8 0 0 5 6 (61066689669901) true).map Grid.toRows)
private def box36640_3_gram41_right : Option (Grid 11) := box36640_3_gram41_rightRows.map Grid.ofRows
private theorem box36640_3_gram41_right_eq : splitChild? row36640Orientation.signs box36640_3_gram41_run8 0 0 5 6 (61066689669901) true = box36640_3_gram41_right := by decide +kernel

private def box36640_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram41_left.bind (run row36640Orientation.signs 8 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3a062a3719651a45160514051502171a9a965a2654265a1652165619496546152))).map Grid.toRows)
private def box36640_3_gram42_run0 : Option (Grid 11) := box36640_3_gram42_run0Rows.map Grid.ofRows
private theorem box36640_3_gram42_run0_eq : (box36640_3_gram41_left.bind (run row36640Orientation.signs 8 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3a062a3719651a45160514051502171a9a965a2654265a1652165619496546152)) = box36640_3_gram42_run0 := by decide +kernel

private def box36640_3_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram42_run0.bind (run row36640Orientation.signs 8 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3a062a3719651a45160514051502171a9))).map Grid.toRows)
private def box36640_3_gram42_run8 : Option (Grid 11) := box36640_3_gram42_run8Rows.map Grid.ofRows
private theorem box36640_3_gram42_run8_eq : (box36640_3_gram42_run0.bind (run row36640Orientation.signs 8 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3a062a3719651a45160514051502171a9)) = box36640_3_gram42_run8 := by decide +kernel

private def box36640_3_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram42_run8.bind (run row36640Orientation.signs 8 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3))).map Grid.toRows)
private def box36640_3_gram42_run16 : Option (Grid 11) := box36640_3_gram42_run16Rows.map Grid.ofRows
private theorem box36640_3_gram42_run16_eq : (box36640_3_gram42_run8.bind (run row36640Orientation.signs 8 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3)) = box36640_3_gram42_run16 := by decide +kernel

private def box36640_3_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram42_run16.bind (run row36640Orientation.signs 8 0x109550949073934270a14051902150213240))).map Grid.toRows)
private def box36640_3_gram42_run24 : Option (Grid 11) := box36640_3_gram42_run24Rows.map Grid.ofRows
private theorem box36640_3_gram42_run24_eq : (box36640_3_gram42_run16.bind (run row36640Orientation.signs 8 0x109550949073934270a14051902150213240)) = box36640_3_gram42_run24 := by decide +kernel

private def box36640_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram42_run24.bind (run row36640Orientation.signs 1 0x1095))).map Grid.toRows)
private def box36640_3_gram42_run32 : Option (Grid 11) := box36640_3_gram42_run32Rows.map Grid.ofRows
private theorem box36640_3_gram42_run32_eq : (box36640_3_gram42_run24.bind (run row36640Orientation.signs 1 0x1095)) = box36640_3_gram42_run32 := by decide +kernel

private theorem box36640_3_gram42_run : box36640_3_gram41_left.bind (run row36640Orientation.signs 33 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3a062a3719651a45160514051502171a9a965a2654265a1652165619496546152) = box36640_3_gram42_run32 :=
  run_from_eq row36640Orientation.signs 8 25 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3a062a3719651a45160514051502171a9a965a2654265a1652165619496546152 box36640_3_gram42_run0_eq (run_from_eq row36640Orientation.signs 8 17 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3a062a3719651a45160514051502171a9 box36640_3_gram42_run8_eq (run_from_eq row36640Orientation.signs 8 9 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3 box36640_3_gram42_run16_eq (run_from_eq row36640Orientation.signs 8 1 0x109550949073934270a14051902150213240 box36640_3_gram42_run24_eq (box36640_3_gram42_run32_eq))))

def box36640_3_gram42 : Tree 11 := .close 33 0x109550949073934270a1405190215021324043a8938742a6a46521656194925487a3a062a3719651a45160514051502171a9a965a2654265a1652165619496546152
private theorem box36640_3_gram42_checked : box36640_3_gram42.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram42_run (by decide +kernel)

private def box36640_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram41_right.bind (run row36640Orientation.signs 8 0x9210907370a19361964163977194705471839382a06260527561965140519021502182a681a671967465a2652165965486546152))).map Grid.toRows)
private def box36640_3_gram43_run0 : Option (Grid 11) := box36640_3_gram43_run0Rows.map Grid.ofRows
private theorem box36640_3_gram43_run0_eq : (box36640_3_gram41_right.bind (run row36640Orientation.signs 8 0x9210907370a19361964163977194705471839382a06260527561965140519021502182a681a671967465a2652165965486546152)) = box36640_3_gram43_run0 := by decide +kernel

private def box36640_3_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram43_run0.bind (run row36640Orientation.signs 8 0x9210907370a19361964163977194705471839382a06260527561965140519021502182a6))).map Grid.toRows)
private def box36640_3_gram43_run8 : Option (Grid 11) := box36640_3_gram43_run8Rows.map Grid.ofRows
private theorem box36640_3_gram43_run8_eq : (box36640_3_gram43_run0.bind (run row36640Orientation.signs 8 0x9210907370a19361964163977194705471839382a06260527561965140519021502182a6)) = box36640_3_gram43_run8 := by decide +kernel

private def box36640_3_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram43_run8.bind (run row36640Orientation.signs 8 0x9210907370a19361964163977194705471839382))).map Grid.toRows)
private def box36640_3_gram43_run16 : Option (Grid 11) := box36640_3_gram43_run16Rows.map Grid.ofRows
private theorem box36640_3_gram43_run16_eq : (box36640_3_gram43_run8.bind (run row36640Orientation.signs 8 0x9210907370a19361964163977194705471839382)) = box36640_3_gram43_run16 := by decide +kernel

private def box36640_3_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram43_run16.bind (run row36640Orientation.signs 2 0x92109073))).map Grid.toRows)
private def box36640_3_gram43_run24 : Option (Grid 11) := box36640_3_gram43_run24Rows.map Grid.ofRows
private theorem box36640_3_gram43_run24_eq : (box36640_3_gram43_run16.bind (run row36640Orientation.signs 2 0x92109073)) = box36640_3_gram43_run24 := by decide +kernel

private theorem box36640_3_gram43_run : box36640_3_gram41_right.bind (run row36640Orientation.signs 26 0x9210907370a19361964163977194705471839382a06260527561965140519021502182a681a671967465a2652165965486546152) = box36640_3_gram43_run24 :=
  run_from_eq row36640Orientation.signs 8 18 0x9210907370a19361964163977194705471839382a06260527561965140519021502182a681a671967465a2652165965486546152 box36640_3_gram43_run0_eq (run_from_eq row36640Orientation.signs 8 10 0x9210907370a19361964163977194705471839382a06260527561965140519021502182a6 box36640_3_gram43_run8_eq (run_from_eq row36640Orientation.signs 8 2 0x9210907370a19361964163977194705471839382 box36640_3_gram43_run16_eq (box36640_3_gram43_run24_eq)))

def box36640_3_gram43 : Tree 11 := .close 26 0x9210907370a19361964163977194705471839382a06260527561965140519021502182a681a671967465a2652165965486546152
private theorem box36640_3_gram43_checked : box36640_3_gram43.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram43_run (by decide +kernel)

def box36640_3_gram41 : Tree 11 := .split 11 0x7194619496547183965181a686548254915450424251 5 6 (61066689669901) box36640_3_gram42 box36640_3_gram43
private theorem box36640_3_gram41_checked : box36640_3_gram41.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram41_run box36640_3_gram41_left_eq box36640_3_gram41_right_eq box36640_3_gram42_checked box36640_3_gram43_checked

private def box36640_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram40_right.bind (run row36640Orientation.signs 8 0x9832329192313120321031a93298a38793878793984293a1a3918291a371a951932171303120329882a6a98571948564865482549154))).map Grid.toRows)
private def box36640_3_gram44_run0 : Option (Grid 11) := box36640_3_gram44_run0Rows.map Grid.ofRows
private theorem box36640_3_gram44_run0_eq : (box36640_3_gram40_right.bind (run row36640Orientation.signs 8 0x9832329192313120321031a93298a38793878793984293a1a3918291a371a951932171303120329882a6a98571948564865482549154)) = box36640_3_gram44_run0 := by decide +kernel

private def box36640_3_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram44_run0.bind (run row36640Orientation.signs 8 0x9832329192313120321031a93298a38793878793984293a1a3918291a371a951932171303120))).map Grid.toRows)
private def box36640_3_gram44_run8 : Option (Grid 11) := box36640_3_gram44_run8Rows.map Grid.ofRows
private theorem box36640_3_gram44_run8_eq : (box36640_3_gram44_run0.bind (run row36640Orientation.signs 8 0x9832329192313120321031a93298a38793878793984293a1a3918291a371a951932171303120)) = box36640_3_gram44_run8 := by decide +kernel

private def box36640_3_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram44_run8.bind (run row36640Orientation.signs 8 0x9832329192313120321031a93298a387938787939842))).map Grid.toRows)
private def box36640_3_gram44_run16 : Option (Grid 11) := box36640_3_gram44_run16Rows.map Grid.ofRows
private theorem box36640_3_gram44_run16_eq : (box36640_3_gram44_run8.bind (run row36640Orientation.signs 8 0x9832329192313120321031a93298a387938787939842)) = box36640_3_gram44_run16 := by decide +kernel

private def box36640_3_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram44_run16.bind (run row36640Orientation.signs 3 0x983232919231))).map Grid.toRows)
private def box36640_3_gram44_run24 : Option (Grid 11) := box36640_3_gram44_run24Rows.map Grid.ofRows
private theorem box36640_3_gram44_run24_eq : (box36640_3_gram44_run16.bind (run row36640Orientation.signs 3 0x983232919231)) = box36640_3_gram44_run24 := by decide +kernel

private theorem box36640_3_gram44_run : box36640_3_gram40_right.bind (run row36640Orientation.signs 27 0x9832329192313120321031a93298a38793878793984293a1a3918291a371a951932171303120329882a6a98571948564865482549154) = box36640_3_gram44_run24 :=
  run_from_eq row36640Orientation.signs 8 19 0x9832329192313120321031a93298a38793878793984293a1a3918291a371a951932171303120329882a6a98571948564865482549154 box36640_3_gram44_run0_eq (run_from_eq row36640Orientation.signs 8 11 0x9832329192313120321031a93298a38793878793984293a1a3918291a371a951932171303120 box36640_3_gram44_run8_eq (run_from_eq row36640Orientation.signs 8 3 0x9832329192313120321031a93298a387938787939842 box36640_3_gram44_run16_eq (box36640_3_gram44_run24_eq)))

def box36640_3_gram44 : Tree 11 := .close 27 0x9832329192313120321031a93298a38793878793984293a1a3918291a371a951932171303120329882a6a98571948564865482549154
private theorem box36640_3_gram44_checked : box36640_3_gram44.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram44_run (by decide +kernel)

def box36640_3_gram40 : Tree 11 := .split 7 0x3210312032109051312074652165 4 5 (124605992979791) box36640_3_gram41 box36640_3_gram44
private theorem box36640_3_gram40_checked : box36640_3_gram40.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram40_run box36640_3_gram40_left_eq box36640_3_gram40_right_eq box36640_3_gram41_checked box36640_3_gram44_checked

def box36640_3_gram38 : Tree 11 := .split 1 0x9154 5 6 (42618012320675) box36640_3_gram39 box36640_3_gram40
private theorem box36640_3_gram38_checked : box36640_3_gram38.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram38_run box36640_3_gram38_left_eq box36640_3_gram38_right_eq box36640_3_gram39_checked box36640_3_gram40_checked

private def box36640_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram37_right.bind (run row36640Orientation.signs 8 0x413043203120321032989387928598428542405182a686a482545042a451))).map Grid.toRows)
private def box36640_3_gram45_run0 : Option (Grid 11) := box36640_3_gram45_run0Rows.map Grid.ofRows
private theorem box36640_3_gram45_run0_eq : (box36640_3_gram37_right.bind (run row36640Orientation.signs 8 0x413043203120321032989387928598428542405182a686a482545042a451)) = box36640_3_gram45_run0 := by decide +kernel

private def box36640_3_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram45_run0.bind (run row36640Orientation.signs 7 0x4130432031203210329893879285))).map Grid.toRows)
private def box36640_3_gram45_run8 : Option (Grid 11) := box36640_3_gram45_run8Rows.map Grid.ofRows
private theorem box36640_3_gram45_run8_eq : (box36640_3_gram45_run0.bind (run row36640Orientation.signs 7 0x4130432031203210329893879285)) = box36640_3_gram45_run8 := by decide +kernel

private theorem box36640_3_gram45_run : box36640_3_gram37_right.bind (run row36640Orientation.signs 15 0x413043203120321032989387928598428542405182a686a482545042a451) = box36640_3_gram45_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x413043203120321032989387928598428542405182a686a482545042a451 box36640_3_gram45_run0_eq (box36640_3_gram45_run8_eq)

def box36640_3_gram45 : Tree 11 := .close 15 0x413043203120321032989387928598428542405182a686a482545042a451
private theorem box36640_3_gram45_checked : box36640_3_gram45.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram45_run (by decide +kernel)

def box36640_3_gram37 : Tree 11 := .split 3 0x502121a6a265 4 5 (148383060051305) box36640_3_gram38 box36640_3_gram45
private theorem box36640_3_gram37_checked : box36640_3_gram37.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram37_run box36640_3_gram37_left_eq box36640_3_gram37_right_eq box36640_3_gram38_checked box36640_3_gram45_checked

private def box36640_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram36_right.bind (run row36640Orientation.signs 1 0x7465))).map Grid.toRows)
private def box36640_3_gram46_run0 : Option (Grid 11) := box36640_3_gram46_run0Rows.map Grid.ofRows
private theorem box36640_3_gram46_run0_eq : (box36640_3_gram36_right.bind (run row36640Orientation.signs 1 0x7465)) = box36640_3_gram46_run0 := by decide +kernel

private theorem box36640_3_gram46_run : box36640_3_gram36_right.bind (run row36640Orientation.signs 1 0x7465) = box36640_3_gram46_run0 :=
  box36640_3_gram46_run0_eq

private def box36640_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram46_run0 0 0 5 6 (116412721717578) false).map Grid.toRows)
private def box36640_3_gram46_left : Option (Grid 11) := box36640_3_gram46_leftRows.map Grid.ofRows
private theorem box36640_3_gram46_left_eq : splitChild? row36640Orientation.signs box36640_3_gram46_run0 0 0 5 6 (116412721717578) false = box36640_3_gram46_left := by decide +kernel

private def box36640_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram46_run0 0 0 5 6 (116412721717578) true).map Grid.toRows)
private def box36640_3_gram46_right : Option (Grid 11) := box36640_3_gram46_rightRows.map Grid.ofRows
private theorem box36640_3_gram46_right_eq : splitChild? row36640Orientation.signs box36640_3_gram46_run0 0 0 5 6 (116412721717578) true = box36640_3_gram46_right := by decide +kernel

private def box36640_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram46_left.bind (run row36640Orientation.signs 8 0x321081a6865454613120321021653120321021a6a265))).map Grid.toRows)
private def box36640_3_gram47_run0 : Option (Grid 11) := box36640_3_gram47_run0Rows.map Grid.ofRows
private theorem box36640_3_gram47_run0_eq : (box36640_3_gram46_left.bind (run row36640Orientation.signs 8 0x321081a6865454613120321021653120321021a6a265)) = box36640_3_gram47_run0 := by decide +kernel

private def box36640_3_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram47_run0.bind (run row36640Orientation.signs 3 0x321081a68654))).map Grid.toRows)
private def box36640_3_gram47_run8 : Option (Grid 11) := box36640_3_gram47_run8Rows.map Grid.ofRows
private theorem box36640_3_gram47_run8_eq : (box36640_3_gram47_run0.bind (run row36640Orientation.signs 3 0x321081a68654)) = box36640_3_gram47_run8 := by decide +kernel

private theorem box36640_3_gram47_run : box36640_3_gram46_left.bind (run row36640Orientation.signs 11 0x321081a6865454613120321021653120321021a6a265) = box36640_3_gram47_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x321081a6865454613120321021653120321021a6a265 box36640_3_gram47_run0_eq (box36640_3_gram47_run8_eq)

private def box36640_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram47_run8 0 0 4 5 (134912922252807) false).map Grid.toRows)
private def box36640_3_gram47_left : Option (Grid 11) := box36640_3_gram47_leftRows.map Grid.ofRows
private theorem box36640_3_gram47_left_eq : splitChild? row36640Orientation.signs box36640_3_gram47_run8 0 0 4 5 (134912922252807) false = box36640_3_gram47_left := by decide +kernel

private def box36640_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram47_run8 0 0 4 5 (134912922252807) true).map Grid.toRows)
private def box36640_3_gram47_right : Option (Grid 11) := box36640_3_gram47_rightRows.map Grid.ofRows
private theorem box36640_3_gram47_right_eq : splitChild? row36640Orientation.signs box36640_3_gram47_run8 0 0 4 5 (134912922252807) true = box36640_3_gram47_right := by decide +kernel

private def box36640_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram47_left.bind (run row36640Orientation.signs 8 0x534143a89382a37171838273938787a3a371759472947194718396a182a681a6a9757465759496548654915442518541))).map Grid.toRows)
private def box36640_3_gram48_run0 : Option (Grid 11) := box36640_3_gram48_run0Rows.map Grid.ofRows
private theorem box36640_3_gram48_run0_eq : (box36640_3_gram47_left.bind (run row36640Orientation.signs 8 0x534143a89382a37171838273938787a3a371759472947194718396a182a681a6a9757465759496548654915442518541)) = box36640_3_gram48_run0 := by decide +kernel

private def box36640_3_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram48_run0.bind (run row36640Orientation.signs 8 0x534143a89382a37171838273938787a3a371759472947194718396a182a681a6))).map Grid.toRows)
private def box36640_3_gram48_run8 : Option (Grid 11) := box36640_3_gram48_run8Rows.map Grid.ofRows
private theorem box36640_3_gram48_run8_eq : (box36640_3_gram48_run0.bind (run row36640Orientation.signs 8 0x534143a89382a37171838273938787a3a371759472947194718396a182a681a6)) = box36640_3_gram48_run8 := by decide +kernel

private def box36640_3_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram48_run8.bind (run row36640Orientation.signs 8 0x534143a89382a37171838273938787a3))).map Grid.toRows)
private def box36640_3_gram48_run16 : Option (Grid 11) := box36640_3_gram48_run16Rows.map Grid.ofRows
private theorem box36640_3_gram48_run16_eq : (box36640_3_gram48_run8.bind (run row36640Orientation.signs 8 0x534143a89382a37171838273938787a3)) = box36640_3_gram48_run16 := by decide +kernel

private theorem box36640_3_gram48_run : box36640_3_gram47_left.bind (run row36640Orientation.signs 24 0x534143a89382a37171838273938787a3a371759472947194718396a182a681a6a9757465759496548654915442518541) = box36640_3_gram48_run16 :=
  run_from_eq row36640Orientation.signs 8 16 0x534143a89382a37171838273938787a3a371759472947194718396a182a681a6a9757465759496548654915442518541 box36640_3_gram48_run0_eq (run_from_eq row36640Orientation.signs 8 8 0x534143a89382a37171838273938787a3a371759472947194718396a182a681a6 box36640_3_gram48_run8_eq (box36640_3_gram48_run16_eq))

private def box36640_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram48_run16 0 0 5 6 (97964044368352) false).map Grid.toRows)
private def box36640_3_gram48_left : Option (Grid 11) := box36640_3_gram48_leftRows.map Grid.ofRows
private theorem box36640_3_gram48_left_eq : splitChild? row36640Orientation.signs box36640_3_gram48_run16 0 0 5 6 (97964044368352) false = box36640_3_gram48_left := by decide +kernel

private def box36640_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_3_gram48_run16 0 0 5 6 (97964044368352) true).map Grid.toRows)
private def box36640_3_gram48_right : Option (Grid 11) := box36640_3_gram48_rightRows.map Grid.ofRows
private theorem box36640_3_gram48_right_eq : splitChild? row36640Orientation.signs box36640_3_gram48_run16 0 0 5 6 (97964044368352) true = box36640_3_gram48_right := by decide +kernel

private def box36640_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram48_left.bind (run row36640Orientation.signs 8 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542534131203210539885a682a681a642767495a9757465a265a165216575626152))).map Grid.toRows)
private def box36640_3_gram49_run0 : Option (Grid 11) := box36640_3_gram49_run0Rows.map Grid.ofRows
private theorem box36640_3_gram49_run0_eq : (box36640_3_gram48_left.bind (run row36640Orientation.signs 8 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542534131203210539885a682a681a642767495a9757465a265a165216575626152)) = box36640_3_gram49_run0 := by decide +kernel

private def box36640_3_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram49_run0.bind (run row36640Orientation.signs 8 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542534131203210539885a682a681a64276))).map Grid.toRows)
private def box36640_3_gram49_run8 : Option (Grid 11) := box36640_3_gram49_run8Rows.map Grid.ofRows
private theorem box36640_3_gram49_run8_eq : (box36640_3_gram49_run0.bind (run row36640Orientation.signs 8 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542534131203210539885a682a681a64276)) = box36640_3_gram49_run8 := by decide +kernel

private def box36640_3_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram49_run8.bind (run row36640Orientation.signs 8 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542))).map Grid.toRows)
private def box36640_3_gram49_run16 : Option (Grid 11) := box36640_3_gram49_run16Rows.map Grid.ofRows
private theorem box36640_3_gram49_run16_eq : (box36640_3_gram49_run8.bind (run row36640Orientation.signs 8 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542)) = box36640_3_gram49_run16 := by decide +kernel

private def box36640_3_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram49_run16.bind (run row36640Orientation.signs 8 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a9757594))).map Grid.toRows)
private def box36640_3_gram49_run24 : Option (Grid 11) := box36640_3_gram49_run24Rows.map Grid.ofRows
private theorem box36640_3_gram49_run24_eq : (box36640_3_gram49_run16.bind (run row36640Orientation.signs 8 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a9757594)) = box36640_3_gram49_run24 := by decide +kernel

private def box36640_3_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram49_run24.bind (run row36640Orientation.signs 8 0x321032989387319632a48273875343825362a45296a163713120))).map Grid.toRows)
private def box36640_3_gram49_run32 : Option (Grid 11) := box36640_3_gram49_run32Rows.map Grid.ofRows
private theorem box36640_3_gram49_run32_eq : (box36640_3_gram49_run24.bind (run row36640Orientation.signs 8 0x321032989387319632a48273875343825362a45296a163713120)) = box36640_3_gram49_run32 := by decide +kernel

private def box36640_3_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram49_run32.bind (run row36640Orientation.signs 5 0x321032989387319632a4))).map Grid.toRows)
private def box36640_3_gram49_run40 : Option (Grid 11) := box36640_3_gram49_run40Rows.map Grid.ofRows
private theorem box36640_3_gram49_run40_eq : (box36640_3_gram49_run32.bind (run row36640Orientation.signs 5 0x321032989387319632a4)) = box36640_3_gram49_run40 := by decide +kernel

private theorem box36640_3_gram49_run : box36640_3_gram48_left.bind (run row36640Orientation.signs 45 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542534131203210539885a682a681a642767495a9757465a265a165216575626152) = box36640_3_gram49_run40 :=
  run_from_eq row36640Orientation.signs 8 37 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542534131203210539885a682a681a642767495a9757465a265a165216575626152 box36640_3_gram49_run0_eq (run_from_eq row36640Orientation.signs 8 29 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542534131203210539885a682a681a64276 box36640_3_gram49_run8_eq (run_from_eq row36640Orientation.signs 8 21 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542 box36640_3_gram49_run16_eq (run_from_eq row36640Orientation.signs 8 13 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a9757594 box36640_3_gram49_run24_eq (run_from_eq row36640Orientation.signs 8 5 0x321032989387319632a48273875343825362a45296a163713120 box36640_3_gram49_run32_eq (box36640_3_gram49_run40_eq)))))

def box36640_3_gram49 : Tree 11 := .close 45 0x321032989387319632a48273875343825362a45296a163713120321043a853986397a3879387a975759472947194879371838753a49293828542534131203210539885a682a681a642767495a9757465a265a165216575626152
private theorem box36640_3_gram49_checked : box36640_3_gram49.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box36640_3_gram49_run (by decide +kernel)

private def box36640_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram48_right.bind (run row36640Orientation.signs 8 0x91757165759471949154758354636392439293825362963263713120321063a885a631964276749574657165216596548654635475626152))).map Grid.toRows)
private def box36640_3_gram50_run0 : Option (Grid 11) := box36640_3_gram50_run0Rows.map Grid.ofRows
private theorem box36640_3_gram50_run0_eq : (box36640_3_gram48_right.bind (run row36640Orientation.signs 8 0x91757165759471949154758354636392439293825362963263713120321063a885a631964276749574657165216596548654635475626152)) = box36640_3_gram50_run0 := by decide +kernel

private def box36640_3_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram50_run0.bind (run row36640Orientation.signs 8 0x91757165759471949154758354636392439293825362963263713120321063a885a6319642767495))).map Grid.toRows)
private def box36640_3_gram50_run8 : Option (Grid 11) := box36640_3_gram50_run8Rows.map Grid.ofRows
private theorem box36640_3_gram50_run8_eq : (box36640_3_gram50_run0.bind (run row36640Orientation.signs 8 0x91757165759471949154758354636392439293825362963263713120321063a885a6319642767495)) = box36640_3_gram50_run8 := by decide +kernel

private def box36640_3_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram50_run8.bind (run row36640Orientation.signs 8 0x917571657594719491547583546363924392938253629632))).map Grid.toRows)
private def box36640_3_gram50_run16 : Option (Grid 11) := box36640_3_gram50_run16Rows.map Grid.ofRows
private theorem box36640_3_gram50_run16_eq : (box36640_3_gram50_run8.bind (run row36640Orientation.signs 8 0x917571657594719491547583546363924392938253629632)) = box36640_3_gram50_run16 := by decide +kernel

private def box36640_3_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram50_run16.bind (run row36640Orientation.signs 4 0x9175716575947194))).map Grid.toRows)
private def box36640_3_gram50_run24 : Option (Grid 11) := box36640_3_gram50_run24Rows.map Grid.ofRows
private theorem box36640_3_gram50_run24_eq : (box36640_3_gram50_run16.bind (run row36640Orientation.signs 4 0x9175716575947194)) = box36640_3_gram50_run24 := by decide +kernel

private theorem box36640_3_gram50_run : box36640_3_gram48_right.bind (run row36640Orientation.signs 28 0x91757165759471949154758354636392439293825362963263713120321063a885a631964276749574657165216596548654635475626152) = box36640_3_gram50_run24 :=
  run_from_eq row36640Orientation.signs 8 20 0x91757165759471949154758354636392439293825362963263713120321063a885a631964276749574657165216596548654635475626152 box36640_3_gram50_run0_eq (run_from_eq row36640Orientation.signs 8 12 0x91757165759471949154758354636392439293825362963263713120321063a885a6319642767495 box36640_3_gram50_run8_eq (run_from_eq row36640Orientation.signs 8 4 0x917571657594719491547583546363924392938253629632 box36640_3_gram50_run16_eq (box36640_3_gram50_run24_eq)))

def box36640_3_gram50 : Tree 11 := .close 28 0x91757165759471949154758354636392439293825362963263713120321063a885a631964276749574657165216596548654635475626152
private theorem box36640_3_gram50_checked : box36640_3_gram50.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram50_run (by decide +kernel)

def box36640_3_gram48 : Tree 11 := .split 24 0x534143a89382a37171838273938787a3a371759472947194718396a182a681a6a9757465759496548654915442518541 5 6 (97964044368352) box36640_3_gram49 box36640_3_gram50
private theorem box36640_3_gram48_checked : box36640_3_gram48.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram47_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram48_run box36640_3_gram48_left_eq box36640_3_gram48_right_eq box36640_3_gram49_checked box36640_3_gram50_checked

private def box36640_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram47_right.bind (run row36640Orientation.signs 8 0x32103298938782a63196968563858564965486549154))).map Grid.toRows)
private def box36640_3_gram51_run0 : Option (Grid 11) := box36640_3_gram51_run0Rows.map Grid.ofRows
private theorem box36640_3_gram51_run0_eq : (box36640_3_gram47_right.bind (run row36640Orientation.signs 8 0x32103298938782a63196968563858564965486549154)) = box36640_3_gram51_run0 := by decide +kernel

private def box36640_3_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram51_run0.bind (run row36640Orientation.signs 3 0x321032989387))).map Grid.toRows)
private def box36640_3_gram51_run8 : Option (Grid 11) := box36640_3_gram51_run8Rows.map Grid.ofRows
private theorem box36640_3_gram51_run8_eq : (box36640_3_gram51_run0.bind (run row36640Orientation.signs 3 0x321032989387)) = box36640_3_gram51_run8 := by decide +kernel

private theorem box36640_3_gram51_run : box36640_3_gram47_right.bind (run row36640Orientation.signs 11 0x32103298938782a63196968563858564965486549154) = box36640_3_gram51_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x32103298938782a63196968563858564965486549154 box36640_3_gram51_run0_eq (box36640_3_gram51_run8_eq)

def box36640_3_gram51 : Tree 11 := .close 11 0x32103298938782a63196968563858564965486549154
private theorem box36640_3_gram51_checked : box36640_3_gram51.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram51_run (by decide +kernel)

def box36640_3_gram47 : Tree 11 := .split 11 0x321081a6865454613120321021653120321021a6a265 4 5 (134912922252807) box36640_3_gram48 box36640_3_gram51
private theorem box36640_3_gram47_checked : box36640_3_gram47.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box36640_3_gram47_run box36640_3_gram47_left_eq box36640_3_gram47_right_eq box36640_3_gram48_checked box36640_3_gram51_checked

private def box36640_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram46_right.bind (run row36640Orientation.signs 8 0x2130329882a721a7938782a6879682963196a265716571946194638491649654865491545461))).map Grid.toRows)
private def box36640_3_gram52_run0 : Option (Grid 11) := box36640_3_gram52_run0Rows.map Grid.ofRows
private theorem box36640_3_gram52_run0_eq : (box36640_3_gram46_right.bind (run row36640Orientation.signs 8 0x2130329882a721a7938782a6879682963196a265716571946194638491649654865491545461)) = box36640_3_gram52_run0 := by decide +kernel

private def box36640_3_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram52_run0.bind (run row36640Orientation.signs 8 0x2130329882a721a7938782a6879682963196a2657165))).map Grid.toRows)
private def box36640_3_gram52_run8 : Option (Grid 11) := box36640_3_gram52_run8Rows.map Grid.ofRows
private theorem box36640_3_gram52_run8_eq : (box36640_3_gram52_run0.bind (run row36640Orientation.signs 8 0x2130329882a721a7938782a6879682963196a2657165)) = box36640_3_gram52_run8 := by decide +kernel

private def box36640_3_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_3_gram52_run8.bind (run row36640Orientation.signs 3 0x2130329882a7))).map Grid.toRows)
private def box36640_3_gram52_run16 : Option (Grid 11) := box36640_3_gram52_run16Rows.map Grid.ofRows
private theorem box36640_3_gram52_run16_eq : (box36640_3_gram52_run8.bind (run row36640Orientation.signs 3 0x2130329882a7)) = box36640_3_gram52_run16 := by decide +kernel

private theorem box36640_3_gram52_run : box36640_3_gram46_right.bind (run row36640Orientation.signs 19 0x2130329882a721a7938782a6879682963196a265716571946194638491649654865491545461) = box36640_3_gram52_run16 :=
  run_from_eq row36640Orientation.signs 8 11 0x2130329882a721a7938782a6879682963196a265716571946194638491649654865491545461 box36640_3_gram52_run0_eq (run_from_eq row36640Orientation.signs 8 3 0x2130329882a721a7938782a6879682963196a2657165 box36640_3_gram52_run8_eq (box36640_3_gram52_run16_eq))

def box36640_3_gram52 : Tree 11 := .close 19 0x2130329882a721a7938782a6879682963196a265716571946194638491649654865491545461
private theorem box36640_3_gram52_checked : box36640_3_gram52.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box36640_3_gram52_run (by decide +kernel)

def box36640_3_gram46 : Tree 11 := .split 1 0x7465 5 6 (116412721717578) box36640_3_gram47 box36640_3_gram52
private theorem box36640_3_gram46_checked : box36640_3_gram46.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram46_run box36640_3_gram46_left_eq box36640_3_gram46_right_eq box36640_3_gram47_checked box36640_3_gram52_checked

def box36640_3_gram36 : Tree 11 := .split 1 0x6542 5 6 (79515367019127) box36640_3_gram37 box36640_3_gram46
private theorem box36640_3_gram36_checked : box36640_3_gram36.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box36640_3_gram36_run box36640_3_gram36_left_eq box36640_3_gram36_right_eq box36640_3_gram37_checked box36640_3_gram46_checked

def box36640_3_gram0 : Tree 11 := .split 7 0x87939387879375a993879642a461 4 5 (100828925908278) box36640_3_gram1 box36640_3_gram36
private theorem box36640_3_gram0_checked : box36640_3_gram0.checkToFrom row36640Orientation.signs (fun _ => false) box36640_3_start = true :=
  Tree.checkToFrom_split_eq box36640_3_gram0_run box36640_3_gram0_left_eq box36640_3_gram0_right_eq box36640_3_gram1_checked box36640_3_gram36_checked

def box36640_3 : CoherenceTree 11 := .box box36640_3_gram0

theorem box36640_3_checked : box36640_3.withAngles row36640Pattern row36640Orientation.signs row36640Cuts
    (fun _ _ => false) (195507329128337, 195937194194333) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36640Pattern) (s := row36640Orientation.signs) (cuts := row36640Cuts)
    (finish := (fun _ _ => false)) (b := (195507329128337, 195937194194333)) (t := box36640_3_gram0)
    box36640_3_start_eq box36640_3_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
