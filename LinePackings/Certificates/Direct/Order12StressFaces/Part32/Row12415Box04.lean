module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12415_4_start : Option (Grid 12) := box12415_4_startRows.map Grid.ofRows
private theorem box12415_4_start_eq : (some (angleStart row12415Pattern row12415Cuts (205265626766245, 205635062673177))) = box12415_4_start := by decide +kernel

private def box12415_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_start.bind (run row12415Orientation.signs 9 0xb4a9ba94ba644381b4a9ba64b4a992a761a4))).map Grid.toRows)
private def box12415_4_gram0_run0 : Option (Grid 12) := box12415_4_gram0_run0Rows.map Grid.ofRows
private theorem box12415_4_gram0_run0_eq : (box12415_4_start.bind (run row12415Orientation.signs 9 0xb4a9ba94ba644381b4a9ba64b4a992a761a4)) = box12415_4_gram0_run0 := by decide +kernel

private theorem box12415_4_gram0_run : box12415_4_start.bind (run row12415Orientation.signs 9 0xb4a9ba94ba644381b4a9ba64b4a992a761a4) = box12415_4_gram0_run0 :=
  box12415_4_gram0_run0_eq

private def box12415_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram0_run0 0 0 3 5 (-111770001300544) false).map Grid.toRows)
private def box12415_4_gram0_left : Option (Grid 12) := box12415_4_gram0_leftRows.map Grid.ofRows
private theorem box12415_4_gram0_left_eq : splitChild? row12415Orientation.signs box12415_4_gram0_run0 0 0 3 5 (-111770001300544) false = box12415_4_gram0_left := by decide +kernel

private def box12415_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram0_run0 0 0 3 5 (-111770001300544) true).map Grid.toRows)
private def box12415_4_gram0_right : Option (Grid 12) := box12415_4_gram0_rightRows.map Grid.ofRows
private theorem box12415_4_gram0_right_eq : splitChild? row12415Orientation.signs box12415_4_gram0_run0 0 0 3 5 (-111770001300544) true = box12415_4_gram0_right := by decide +kernel

private def box12415_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram0_left.bind (run row12415Orientation.signs 32 0xa8b9987598b45132876176a1618086b460848143432040314320b4a9ba94ba6432414031213043206120b4a986b4ba94608432414031214021304320b4a9408686b4ba94ba6476a23241403121304320b4a9ba94ba64a2413241403121304320b4a9ba94ba643241403121304320b4a9ba94ba649354425340313270))).map Grid.toRows)
private def box12415_4_gram1_run0 : Option (Grid 12) := box12415_4_gram1_run0Rows.map Grid.ofRows
private theorem box12415_4_gram1_run0_eq : (box12415_4_gram0_left.bind (run row12415Orientation.signs 32 0xa8b9987598b45132876176a1618086b460848143432040314320b4a9ba94ba6432414031213043206120b4a986b4ba94608432414031214021304320b4a9408686b4ba94ba6476a23241403121304320b4a9ba94ba64a2413241403121304320b4a9ba94ba643241403121304320b4a9ba94ba649354425340313270)) = box12415_4_gram1_run0 := by decide +kernel

private def box12415_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram1_run0.bind (run row12415Orientation.signs 30 0xa8b9987598b45132876176a1618086b460848143432040314320b4a9ba94ba6432414031213043206120b4a986b4ba94608432414031214021304320))).map Grid.toRows)
private def box12415_4_gram1_run32 : Option (Grid 12) := box12415_4_gram1_run32Rows.map Grid.ofRows
private theorem box12415_4_gram1_run32_eq : (box12415_4_gram1_run0.bind (run row12415Orientation.signs 30 0xa8b9987598b45132876176a1618086b460848143432040314320b4a9ba94ba6432414031213043206120b4a986b4ba94608432414031214021304320)) = box12415_4_gram1_run32 := by decide +kernel

private theorem box12415_4_gram1_run : box12415_4_gram0_left.bind (run row12415Orientation.signs 62 0xa8b9987598b45132876176a1618086b460848143432040314320b4a9ba94ba6432414031213043206120b4a986b4ba94608432414031214021304320b4a9408686b4ba94ba6476a23241403121304320b4a9ba94ba64a2413241403121304320b4a9ba94ba643241403121304320b4a9ba94ba649354425340313270) = box12415_4_gram1_run32 :=
  run_from_eq row12415Orientation.signs 32 30 0xa8b9987598b45132876176a1618086b460848143432040314320b4a9ba94ba6432414031213043206120b4a986b4ba94608432414031214021304320b4a9408686b4ba94ba6476a23241403121304320b4a9ba94ba64a2413241403121304320b4a9ba94ba643241403121304320b4a9ba94ba649354425340313270 box12415_4_gram1_run0_eq (box12415_4_gram1_run32_eq)

private def box12415_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram1_run32 0 0 1 5 (70071380850693) false).map Grid.toRows)
private def box12415_4_gram1_left : Option (Grid 12) := box12415_4_gram1_leftRows.map Grid.ofRows
private theorem box12415_4_gram1_left_eq : splitChild? row12415Orientation.signs box12415_4_gram1_run32 0 0 1 5 (70071380850693) false = box12415_4_gram1_left := by decide +kernel

private def box12415_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram1_run32 0 0 1 5 (70071380850693) true).map Grid.toRows)
private def box12415_4_gram1_right : Option (Grid 12) := box12415_4_gram1_rightRows.map Grid.ofRows
private theorem box12415_4_gram1_right_eq : splitChild? row12415Orientation.signs box12415_4_gram1_run32 0 0 1 5 (70071380850693) true = box12415_4_gram1_right := by decide +kernel

private def box12415_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram1_left.bind (run row12415Orientation.signs 11 0x5398538787a5a895a8759875937595a453a4a571a541))).map Grid.toRows)
private def box12415_4_gram2_run0 : Option (Grid 12) := box12415_4_gram2_run0Rows.map Grid.ofRows
private theorem box12415_4_gram2_run0_eq : (box12415_4_gram1_left.bind (run row12415Orientation.signs 11 0x5398538787a5a895a8759875937595a453a4a571a541)) = box12415_4_gram2_run0 := by decide +kernel

private theorem box12415_4_gram2_run : box12415_4_gram1_left.bind (run row12415Orientation.signs 11 0x5398538787a5a895a8759875937595a453a4a571a541) = box12415_4_gram2_run0 :=
  box12415_4_gram2_run0_eq

def box12415_4_gram2 : Tree 12 := .close 11 0x5398538787a5a895a8759875937595a453a4a571a541
private theorem box12415_4_gram2_checked : box12415_4_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box12415_4_gram2_run (by decide +kernel)

private def box12415_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram1_right.bind (run row12415Orientation.signs 14 0x864363a2a372637276a172a1a271a261432121306120321021534251))).map Grid.toRows)
private def box12415_4_gram3_run0 : Option (Grid 12) := box12415_4_gram3_run0Rows.map Grid.ofRows
private theorem box12415_4_gram3_run0_eq : (box12415_4_gram1_right.bind (run row12415Orientation.signs 14 0x864363a2a372637276a172a1a271a261432121306120321021534251)) = box12415_4_gram3_run0 := by decide +kernel

private theorem box12415_4_gram3_run : box12415_4_gram1_right.bind (run row12415Orientation.signs 14 0x864363a2a372637276a172a1a271a261432121306120321021534251) = box12415_4_gram3_run0 :=
  box12415_4_gram3_run0_eq

def box12415_4_gram3 : Tree 12 := .close 14 0x864363a2a372637276a172a1a271a261432121306120321021534251
private theorem box12415_4_gram3_checked : box12415_4_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12415_4_gram3_run (by decide +kernel)

def box12415_4_gram1 : Tree 12 := .split 62 0xa8b9987598b45132876176a1618086b460848143432040314320b4a9ba94ba6432414031213043206120b4a986b4ba94608432414031214021304320b4a9408686b4ba94ba6476a23241403121304320b4a9ba94ba64a2413241403121304320b4a9ba94ba643241403121304320b4a9ba94ba649354425340313270 1 5 (70071380850693) box12415_4_gram2 box12415_4_gram3
private theorem box12415_4_gram1_checked : box12415_4_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12415_4_gram1_run box12415_4_gram1_left_eq box12415_4_gram1_right_eq box12415_4_gram2_checked box12415_4_gram3_checked

private def box12415_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram0_right.bind (run row12415Orientation.signs 32 0xb4a9408686b4ba94ba64403132704310b4a9408686b4ba94708140314310b4a9408686b4ba94ba64814340314310b4a9408686b4ba94ba644031b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba648753))).map Grid.toRows)
private def box12415_4_gram4_run0 : Option (Grid 12) := box12415_4_gram4_run0Rows.map Grid.ofRows
private theorem box12415_4_gram4_run0_eq : (box12415_4_gram0_right.bind (run row12415Orientation.signs 32 0xb4a9408686b4ba94ba64403132704310b4a9408686b4ba94708140314310b4a9408686b4ba94ba64814340314310b4a9408686b4ba94ba644031b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba648753)) = box12415_4_gram4_run0 := by decide +kernel

private def box12415_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram4_run0.bind (run row12415Orientation.signs 10 0xb4a9408686b4ba94ba64403132704310b4a94086))).map Grid.toRows)
private def box12415_4_gram4_run32 : Option (Grid 12) := box12415_4_gram4_run32Rows.map Grid.ofRows
private theorem box12415_4_gram4_run32_eq : (box12415_4_gram4_run0.bind (run row12415Orientation.signs 10 0xb4a9408686b4ba94ba64403132704310b4a94086)) = box12415_4_gram4_run32 := by decide +kernel

private theorem box12415_4_gram4_run : box12415_4_gram0_right.bind (run row12415Orientation.signs 42 0xb4a9408686b4ba94ba64403132704310b4a9408686b4ba94708140314310b4a9408686b4ba94ba64814340314310b4a9408686b4ba94ba644031b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba648753) = box12415_4_gram4_run32 :=
  run_from_eq row12415Orientation.signs 32 10 0xb4a9408686b4ba94ba64403132704310b4a9408686b4ba94708140314310b4a9408686b4ba94ba64814340314310b4a9408686b4ba94ba644031b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba648753 box12415_4_gram4_run0_eq (box12415_4_gram4_run32_eq)

private def box12415_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram4_run32 0 0 1 5 (114320198851862) false).map Grid.toRows)
private def box12415_4_gram4_left : Option (Grid 12) := box12415_4_gram4_leftRows.map Grid.ofRows
private theorem box12415_4_gram4_left_eq : splitChild? row12415Orientation.signs box12415_4_gram4_run32 0 0 1 5 (114320198851862) false = box12415_4_gram4_left := by decide +kernel

private def box12415_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram4_run32 0 0 1 5 (114320198851862) true).map Grid.toRows)
private def box12415_4_gram4_right : Option (Grid 12) := box12415_4_gram4_rightRows.map Grid.ofRows
private theorem box12415_4_gram4_right_eq : splitChild? row12415Orientation.signs box12415_4_gram4_run32 0 0 1 5 (114320198851862) true = box12415_4_gram4_right := by decide +kernel

private def box12415_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram4_left.bind (run row12415Orientation.signs 7 0x6320608470812130a8758143a541))).map Grid.toRows)
private def box12415_4_gram5_run0 : Option (Grid 12) := box12415_4_gram5_run0Rows.map Grid.ofRows
private theorem box12415_4_gram5_run0_eq : (box12415_4_gram4_left.bind (run row12415Orientation.signs 7 0x6320608470812130a8758143a541)) = box12415_4_gram5_run0 := by decide +kernel

private theorem box12415_4_gram5_run : box12415_4_gram4_left.bind (run row12415Orientation.signs 7 0x6320608470812130a8758143a541) = box12415_4_gram5_run0 :=
  box12415_4_gram5_run0_eq

private def box12415_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram5_run0 0 0 3 5 (-64837470614227) false).map Grid.toRows)
private def box12415_4_gram5_left : Option (Grid 12) := box12415_4_gram5_leftRows.map Grid.ofRows
private theorem box12415_4_gram5_left_eq : splitChild? row12415Orientation.signs box12415_4_gram5_run0 0 0 3 5 (-64837470614227) false = box12415_4_gram5_left := by decide +kernel

private def box12415_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram5_run0 0 0 3 5 (-64837470614227) true).map Grid.toRows)
private def box12415_4_gram5_right : Option (Grid 12) := box12415_4_gram5_rightRows.map Grid.ofRows
private theorem box12415_4_gram5_right_eq : splitChild? row12415Orientation.signs box12415_4_gram5_run0 0 0 3 5 (-64837470614227) true = box12415_4_gram5_right := by decide +kernel

private theorem box12415_4_gram6_run : box12415_4_gram5_left.bind (run row12415Orientation.signs 0 0x0) = box12415_4_gram5_left :=
  run_from_zero row12415Orientation.signs 0 box12415_4_gram5_left

private def box12415_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram5_left 0 0 1 5 (68662766941204) false).map Grid.toRows)
private def box12415_4_gram6_left : Option (Grid 12) := box12415_4_gram6_leftRows.map Grid.ofRows
private theorem box12415_4_gram6_left_eq : splitChild? row12415Orientation.signs box12415_4_gram5_left 0 0 1 5 (68662766941204) false = box12415_4_gram6_left := by decide +kernel

private def box12415_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram5_left 0 0 1 5 (68662766941204) true).map Grid.toRows)
private def box12415_4_gram6_right : Option (Grid 12) := box12415_4_gram6_rightRows.map Grid.ofRows
private theorem box12415_4_gram6_right_eq : splitChild? row12415Orientation.signs box12415_4_gram5_left 0 0 1 5 (68662766941204) true = box12415_4_gram6_right := by decide +kernel

private def box12415_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram6_left.bind (run row12415Orientation.signs 2 0xa154a571))).map Grid.toRows)
private def box12415_4_gram7_run0 : Option (Grid 12) := box12415_4_gram7_run0Rows.map Grid.ofRows
private theorem box12415_4_gram7_run0_eq : (box12415_4_gram6_left.bind (run row12415Orientation.signs 2 0xa154a571)) = box12415_4_gram7_run0 := by decide +kernel

private theorem box12415_4_gram7_run : box12415_4_gram6_left.bind (run row12415Orientation.signs 2 0xa154a571) = box12415_4_gram7_run0 :=
  box12415_4_gram7_run0_eq

def box12415_4_gram7 : Tree 12 := .close 2 0xa154a571
private theorem box12415_4_gram7_checked : box12415_4_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box12415_4_gram7_run (by decide +kernel)

private theorem box12415_4_gram8_run : box12415_4_gram6_right.bind (run row12415Orientation.signs 0 0x0) = box12415_4_gram6_right :=
  run_from_zero row12415Orientation.signs 0 box12415_4_gram6_right

private def box12415_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram6_right 0 0 3 5 (-88303735957386) false).map Grid.toRows)
private def box12415_4_gram8_left : Option (Grid 12) := box12415_4_gram8_leftRows.map Grid.ofRows
private theorem box12415_4_gram8_left_eq : splitChild? row12415Orientation.signs box12415_4_gram6_right 0 0 3 5 (-88303735957386) false = box12415_4_gram8_left := by decide +kernel

private def box12415_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram6_right 0 0 3 5 (-88303735957386) true).map Grid.toRows)
private def box12415_4_gram8_right : Option (Grid 12) := box12415_4_gram8_rightRows.map Grid.ofRows
private theorem box12415_4_gram8_right_eq : splitChild? row12415Orientation.signs box12415_4_gram6_right 0 0 3 5 (-88303735957386) true = box12415_4_gram8_right := by decide +kernel

private def box12415_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram8_left.bind (run row12415Orientation.signs 32 0xa18787a6718681767685a8b486b4ba948143617276a1a87165212130612043103210b4a961a8408681767285826586b4ba84658476a17681a8718271a861213061203210a8b984b9a875987587532153))).map Grid.toRows)
private def box12415_4_gram9_run0 : Option (Grid 12) := box12415_4_gram9_run0Rows.map Grid.ofRows
private theorem box12415_4_gram9_run0_eq : (box12415_4_gram8_left.bind (run row12415Orientation.signs 32 0xa18787a6718681767685a8b486b4ba948143617276a1a87165212130612043103210b4a961a8408681767285826586b4ba84658476a17681a8718271a861213061203210a8b984b9a875987587532153)) = box12415_4_gram9_run0 := by decide +kernel

private def box12415_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram9_run0.bind (run row12415Orientation.signs 8 0xa18787a6718681767685a8b486b4ba94))).map Grid.toRows)
private def box12415_4_gram9_run32 : Option (Grid 12) := box12415_4_gram9_run32Rows.map Grid.ofRows
private theorem box12415_4_gram9_run32_eq : (box12415_4_gram9_run0.bind (run row12415Orientation.signs 8 0xa18787a6718681767685a8b486b4ba94)) = box12415_4_gram9_run32 := by decide +kernel

private theorem box12415_4_gram9_run : box12415_4_gram8_left.bind (run row12415Orientation.signs 40 0xa18787a6718681767685a8b486b4ba948143617276a1a87165212130612043103210b4a961a8408681767285826586b4ba84658476a17681a8718271a861213061203210a8b984b9a875987587532153) = box12415_4_gram9_run32 :=
  run_from_eq row12415Orientation.signs 32 8 0xa18787a6718681767685a8b486b4ba948143617276a1a87165212130612043103210b4a961a8408681767285826586b4ba84658476a17681a8718271a861213061203210a8b984b9a875987587532153 box12415_4_gram9_run0_eq (box12415_4_gram9_run32_eq)

def box12415_4_gram9 : Tree 12 := .close 40 0xa18787a6718681767685a8b486b4ba948143617276a1a87165212130612043103210b4a961a8408681767285826586b4ba84658476a17681a8718271a861213061203210a8b984b9a875987587532153
private theorem box12415_4_gram9_checked : box12415_4_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box12415_4_gram9_run (by decide +kernel)

private def box12415_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram8_right.bind (run row12415Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12415_4_gram10_run0 : Option (Grid 12) := box12415_4_gram10_run0Rows.map Grid.ofRows
private theorem box12415_4_gram10_run0_eq : (box12415_4_gram8_right.bind (run row12415Orientation.signs 1 0x8753)) = box12415_4_gram10_run0 := by decide +kernel

private theorem box12415_4_gram10_run : box12415_4_gram8_right.bind (run row12415Orientation.signs 1 0x8753) = box12415_4_gram10_run0 :=
  box12415_4_gram10_run0_eq

private def box12415_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram10_run0 0 0 1 5 (91491482896533) false).map Grid.toRows)
private def box12415_4_gram10_left : Option (Grid 12) := box12415_4_gram10_leftRows.map Grid.ofRows
private theorem box12415_4_gram10_left_eq : splitChild? row12415Orientation.signs box12415_4_gram10_run0 0 0 1 5 (91491482896533) false = box12415_4_gram10_left := by decide +kernel

private def box12415_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram10_run0 0 0 1 5 (91491482896533) true).map Grid.toRows)
private def box12415_4_gram10_right : Option (Grid 12) := box12415_4_gram10_rightRows.map Grid.ofRows
private theorem box12415_4_gram10_right_eq : splitChild? row12415Orientation.signs box12415_4_gram10_run0 0 0 1 5 (91491482896533) true = box12415_4_gram10_right := by decide +kernel

private def box12415_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram10_left.bind (run row12415Orientation.signs 31 0x605265a150a1a5716180613061a8a086a87586b46384a0846084a15471838153a571a5414031431084b9a8759875817595a4a1547153a5714051a5415031))).map Grid.toRows)
private def box12415_4_gram11_run0 : Option (Grid 12) := box12415_4_gram11_run0Rows.map Grid.ofRows
private theorem box12415_4_gram11_run0_eq : (box12415_4_gram10_left.bind (run row12415Orientation.signs 31 0x605265a150a1a5716180613061a8a086a87586b46384a0846084a15471838153a571a5414031431084b9a8759875817595a4a1547153a5714051a5415031)) = box12415_4_gram11_run0 := by decide +kernel

private theorem box12415_4_gram11_run : box12415_4_gram10_left.bind (run row12415Orientation.signs 31 0x605265a150a1a5716180613061a8a086a87586b46384a0846084a15471838153a571a5414031431084b9a8759875817595a4a1547153a5714051a5415031) = box12415_4_gram11_run0 :=
  box12415_4_gram11_run0_eq

def box12415_4_gram11 : Tree 12 := .close 31 0x605265a150a1a5716180613061a8a086a87586b46384a0846084a15471838153a571a5414031431084b9a8759875817595a4a1547153a5714051a5415031
private theorem box12415_4_gram11_checked : box12415_4_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box12415_4_gram11_run (by decide +kernel)

private def box12415_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram10_right.bind (run row12415Orientation.signs 29 0x605260424251654140314321502121306120321042b62154b2432130321042b6b384b2434251432121303210b384425143212130321021534251))).map Grid.toRows)
private def box12415_4_gram12_run0 : Option (Grid 12) := box12415_4_gram12_run0Rows.map Grid.ofRows
private theorem box12415_4_gram12_run0_eq : (box12415_4_gram10_right.bind (run row12415Orientation.signs 29 0x605260424251654140314321502121306120321042b62154b2432130321042b6b384b2434251432121303210b384425143212130321021534251)) = box12415_4_gram12_run0 := by decide +kernel

private theorem box12415_4_gram12_run : box12415_4_gram10_right.bind (run row12415Orientation.signs 29 0x605260424251654140314321502121306120321042b62154b2432130321042b6b384b2434251432121303210b384425143212130321021534251) = box12415_4_gram12_run0 :=
  box12415_4_gram12_run0_eq

def box12415_4_gram12 : Tree 12 := .close 29 0x605260424251654140314321502121306120321042b62154b2432130321042b6b384b2434251432121303210b384425143212130321021534251
private theorem box12415_4_gram12_checked : box12415_4_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box12415_4_gram12_run (by decide +kernel)

def box12415_4_gram10 : Tree 12 := .split 1 0x8753 1 5 (91491482896533) box12415_4_gram11 box12415_4_gram12
private theorem box12415_4_gram10_checked : box12415_4_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box12415_4_gram10_run box12415_4_gram10_left_eq box12415_4_gram10_right_eq box12415_4_gram11_checked box12415_4_gram12_checked

def box12415_4_gram8 : Tree 12 := .split 0 0x0 3 5 (-88303735957386) box12415_4_gram9 box12415_4_gram10
private theorem box12415_4_gram8_checked : box12415_4_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box12415_4_gram8_run box12415_4_gram8_left_eq box12415_4_gram8_right_eq box12415_4_gram9_checked box12415_4_gram10_checked

def box12415_4_gram6 : Tree 12 := .split 0 0x0 1 5 (68662766941204) box12415_4_gram7 box12415_4_gram8
private theorem box12415_4_gram6_checked : box12415_4_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box12415_4_gram6_run box12415_4_gram6_left_eq box12415_4_gram6_right_eq box12415_4_gram7_checked box12415_4_gram8_checked

private def box12415_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram5_right.bind (run row12415Orientation.signs 18 0x538787535387875353878753538787535387875353878753538787535387875353878753))).map Grid.toRows)
private def box12415_4_gram13_run0 : Option (Grid 12) := box12415_4_gram13_run0Rows.map Grid.ofRows
private theorem box12415_4_gram13_run0_eq : (box12415_4_gram5_right.bind (run row12415Orientation.signs 18 0x538787535387875353878753538787535387875353878753538787535387875353878753)) = box12415_4_gram13_run0 := by decide +kernel

private theorem box12415_4_gram13_run : box12415_4_gram5_right.bind (run row12415Orientation.signs 18 0x538787535387875353878753538787535387875353878753538787535387875353878753) = box12415_4_gram13_run0 :=
  box12415_4_gram13_run0_eq

private def box12415_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram13_run0 0 0 1 5 (70872270336689) false).map Grid.toRows)
private def box12415_4_gram13_left : Option (Grid 12) := box12415_4_gram13_leftRows.map Grid.ofRows
private theorem box12415_4_gram13_left_eq : splitChild? row12415Orientation.signs box12415_4_gram13_run0 0 0 1 5 (70872270336689) false = box12415_4_gram13_left := by decide +kernel

private def box12415_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_4_gram13_run0 0 0 1 5 (70872270336689) true).map Grid.toRows)
private def box12415_4_gram13_right : Option (Grid 12) := box12415_4_gram13_rightRows.map Grid.ofRows
private theorem box12415_4_gram13_right_eq : splitChild? row12415Orientation.signs box12415_4_gram13_run0 0 0 1 5 (70872270336689) true = box12415_4_gram13_right := by decide +kernel

private def box12415_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram13_left.bind (run row12415Orientation.signs 5 0x31a5a37551a4a571a541))).map Grid.toRows)
private def box12415_4_gram14_run0 : Option (Grid 12) := box12415_4_gram14_run0Rows.map Grid.ofRows
private theorem box12415_4_gram14_run0_eq : (box12415_4_gram13_left.bind (run row12415Orientation.signs 5 0x31a5a37551a4a571a541)) = box12415_4_gram14_run0 := by decide +kernel

private theorem box12415_4_gram14_run : box12415_4_gram13_left.bind (run row12415Orientation.signs 5 0x31a5a37551a4a571a541) = box12415_4_gram14_run0 :=
  box12415_4_gram14_run0_eq

def box12415_4_gram14 : Tree 12 := .close 5 0x31a5a37551a4a571a541
private theorem box12415_4_gram14_checked : box12415_4_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box12415_4_gram14_run (by decide +kernel)

private def box12415_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram13_right.bind (run row12415Orientation.signs 32 0x92b8b29892b682b6b2a682a6b286a2769875a8b498b486b495a4ba94ba8476a1a871a571a27192718271a54176216180213061203210a8b9b4a961a8219792a6a276987598b486b495a4ba94ba84a1547183814376a24381a871a571a2719271a5418031213096bab4a9a276ba84a1547183815381434381a871a5713270538781758753715370535031))).map Grid.toRows)
private def box12415_4_gram15_run0 : Option (Grid 12) := box12415_4_gram15_run0Rows.map Grid.ofRows
private theorem box12415_4_gram15_run0_eq : (box12415_4_gram13_right.bind (run row12415Orientation.signs 32 0x92b8b29892b682b6b2a682a6b286a2769875a8b498b486b495a4ba94ba8476a1a871a571a27192718271a54176216180213061203210a8b9b4a961a8219792a6a276987598b486b495a4ba94ba84a1547183814376a24381a871a571a2719271a5418031213096bab4a9a276ba84a1547183815381434381a871a5713270538781758753715370535031)) = box12415_4_gram15_run0 := by decide +kernel

private def box12415_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram15_run0.bind (run row12415Orientation.signs 32 0x92b8b29892b682b6b2a682a6b286a2769875a8b498b486b495a4ba94ba8476a1a871a571a27192718271a54176216180213061203210a8b9b4a961a8219792a6a276987598b486b495a4))).map Grid.toRows)
private def box12415_4_gram15_run32 : Option (Grid 12) := box12415_4_gram15_run32Rows.map Grid.ofRows
private theorem box12415_4_gram15_run32_eq : (box12415_4_gram15_run0.bind (run row12415Orientation.signs 32 0x92b8b29892b682b6b2a682a6b286a2769875a8b498b486b495a4ba94ba8476a1a871a571a27192718271a54176216180213061203210a8b9b4a961a8219792a6a276987598b486b495a4)) = box12415_4_gram15_run32 := by decide +kernel

private def box12415_4_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram15_run32.bind (run row12415Orientation.signs 5 0x92b8b29892b682b6b2a6))).map Grid.toRows)
private def box12415_4_gram15_run64 : Option (Grid 12) := box12415_4_gram15_run64Rows.map Grid.ofRows
private theorem box12415_4_gram15_run64_eq : (box12415_4_gram15_run32.bind (run row12415Orientation.signs 5 0x92b8b29892b682b6b2a6)) = box12415_4_gram15_run64 := by decide +kernel

private theorem box12415_4_gram15_run : box12415_4_gram13_right.bind (run row12415Orientation.signs 69 0x92b8b29892b682b6b2a682a6b286a2769875a8b498b486b495a4ba94ba8476a1a871a571a27192718271a54176216180213061203210a8b9b4a961a8219792a6a276987598b486b495a4ba94ba84a1547183814376a24381a871a571a2719271a5418031213096bab4a9a276ba84a1547183815381434381a871a5713270538781758753715370535031) = box12415_4_gram15_run64 :=
  run_from_eq row12415Orientation.signs 32 37 0x92b8b29892b682b6b2a682a6b286a2769875a8b498b486b495a4ba94ba8476a1a871a571a27192718271a54176216180213061203210a8b9b4a961a8219792a6a276987598b486b495a4ba94ba84a1547183814376a24381a871a571a2719271a5418031213096bab4a9a276ba84a1547183815381434381a871a5713270538781758753715370535031 box12415_4_gram15_run0_eq (run_from_eq row12415Orientation.signs 32 5 0x92b8b29892b682b6b2a682a6b286a2769875a8b498b486b495a4ba94ba8476a1a871a571a27192718271a54176216180213061203210a8b9b4a961a8219792a6a276987598b486b495a4 box12415_4_gram15_run32_eq (box12415_4_gram15_run64_eq))

def box12415_4_gram15 : Tree 12 := .close 69 0x92b8b29892b682b6b2a682a6b286a2769875a8b498b486b495a4ba94ba8476a1a871a571a27192718271a54176216180213061203210a8b9b4a961a8219792a6a276987598b486b495a4ba94ba84a1547183814376a24381a871a571a2719271a5418031213096bab4a9a276ba84a1547183815381434381a871a5713270538781758753715370535031
private theorem box12415_4_gram15_checked : box12415_4_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box12415_4_gram15_run (by decide +kernel)

def box12415_4_gram13 : Tree 12 := .split 18 0x538787535387875353878753538787535387875353878753538787535387875353878753 1 5 (70872270336689) box12415_4_gram14 box12415_4_gram15
private theorem box12415_4_gram13_checked : box12415_4_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box12415_4_gram13_run box12415_4_gram13_left_eq box12415_4_gram13_right_eq box12415_4_gram14_checked box12415_4_gram15_checked

def box12415_4_gram5 : Tree 12 := .split 7 0x6320608470812130a8758143a541 3 5 (-64837470614227) box12415_4_gram6 box12415_4_gram13
private theorem box12415_4_gram5_checked : box12415_4_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box12415_4_gram5_run box12415_4_gram5_left_eq box12415_4_gram5_right_eq box12415_4_gram6_checked box12415_4_gram13_checked

private def box12415_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram4_right.bind (run row12415Orientation.signs 32 0x21544263637276a16321432121306120321042b6b2866384215482736372517287614251432121306120321042b6b2862154517276a142a1827121306120321042b6b28660842154517282712130321042b6b286814382712130431032104086217586b48143403121304310))).map Grid.toRows)
private def box12415_4_gram16_run0 : Option (Grid 12) := box12415_4_gram16_run0Rows.map Grid.ofRows
private theorem box12415_4_gram16_run0_eq : (box12415_4_gram4_right.bind (run row12415Orientation.signs 32 0x21544263637276a16321432121306120321042b6b2866384215482736372517287614251432121306120321042b6b2862154517276a142a1827121306120321042b6b28660842154517282712130321042b6b286814382712130431032104086217586b48143403121304310)) = box12415_4_gram16_run0 := by decide +kernel

private def box12415_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_4_gram16_run0.bind (run row12415Orientation.signs 22 0x21544263637276a16321432121306120321042b6b28663842154827363725172876142514321213061203210))).map Grid.toRows)
private def box12415_4_gram16_run32 : Option (Grid 12) := box12415_4_gram16_run32Rows.map Grid.ofRows
private theorem box12415_4_gram16_run32_eq : (box12415_4_gram16_run0.bind (run row12415Orientation.signs 22 0x21544263637276a16321432121306120321042b6b28663842154827363725172876142514321213061203210)) = box12415_4_gram16_run32 := by decide +kernel

private theorem box12415_4_gram16_run : box12415_4_gram4_right.bind (run row12415Orientation.signs 54 0x21544263637276a16321432121306120321042b6b2866384215482736372517287614251432121306120321042b6b2862154517276a142a1827121306120321042b6b28660842154517282712130321042b6b286814382712130431032104086217586b48143403121304310) = box12415_4_gram16_run32 :=
  run_from_eq row12415Orientation.signs 32 22 0x21544263637276a16321432121306120321042b6b2866384215482736372517287614251432121306120321042b6b2862154517276a142a1827121306120321042b6b28660842154517282712130321042b6b286814382712130431032104086217586b48143403121304310 box12415_4_gram16_run0_eq (box12415_4_gram16_run32_eq)

def box12415_4_gram16 : Tree 12 := .close 54 0x21544263637276a16321432121306120321042b6b2866384215482736372517287614251432121306120321042b6b2862154517276a142a1827121306120321042b6b28660842154517282712130321042b6b286814382712130431032104086217586b48143403121304310
private theorem box12415_4_gram16_checked : box12415_4_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box12415_4_gram16_run (by decide +kernel)

def box12415_4_gram4 : Tree 12 := .split 42 0xb4a9408686b4ba94ba64403132704310b4a9408686b4ba94708140314310b4a9408686b4ba94ba64814340314310b4a9408686b4ba94ba644031b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba648753 1 5 (114320198851862) box12415_4_gram5 box12415_4_gram16
private theorem box12415_4_gram4_checked : box12415_4_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_4_gram4_run box12415_4_gram4_left_eq box12415_4_gram4_right_eq box12415_4_gram5_checked box12415_4_gram16_checked

def box12415_4_gram0 : Tree 12 := .split 9 0xb4a9ba94ba644381b4a9ba64b4a992a761a4 3 5 (-111770001300544) box12415_4_gram1 box12415_4_gram4
private theorem box12415_4_gram0_checked : box12415_4_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_4_start = true :=
  Tree.checkToFrom_split_eq box12415_4_gram0_run box12415_4_gram0_left_eq box12415_4_gram0_right_eq box12415_4_gram1_checked box12415_4_gram4_checked

def box12415_4 : CoherenceTree 12 := .box box12415_4_gram0

theorem box12415_4_checked : box12415_4.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12415_4_gram0)
    box12415_4_start_eq box12415_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
