module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds

/-! # Gram checks for row 22008 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22008_12_gram2_run : box22008_12_gram1_left.bind (run row22008Orientation.signs 0 0x0) = box22008_12_gram1_left :=
  run_from_zero row22008Orientation.signs 0 box22008_12_gram1_left

private def box22008_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram1_left 0 0 1 11 (69972093702129) false).map Grid.toRows)
private def box22008_12_gram2_left : Option (Grid 12) := box22008_12_gram2_leftRows.map Grid.ofRows
private theorem box22008_12_gram2_left_eq : splitChild? row22008Orientation.signs box22008_12_gram1_left 0 0 1 11 (69972093702129) false = box22008_12_gram2_left := by decide +kernel

private def box22008_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram1_left 0 0 1 11 (69972093702129) true).map Grid.toRows)
private def box22008_12_gram2_right : Option (Grid 12) := box22008_12_gram2_rightRows.map Grid.ofRows
private theorem box22008_12_gram2_right_eq : splitChild? row22008Orientation.signs box22008_12_gram1_left 0 0 1 11 (69972093702129) true = box22008_12_gram2_right := by decide +kernel

private theorem box22008_12_gram3_run : box22008_12_gram2_left.bind (run row22008Orientation.signs 0 0x0) = box22008_12_gram2_left :=
  run_from_zero row22008Orientation.signs 0 box22008_12_gram2_left

private def box22008_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram2_left 0 0 3 11 (-171265732903882) false).map Grid.toRows)
private def box22008_12_gram3_left : Option (Grid 12) := box22008_12_gram3_leftRows.map Grid.ofRows
private theorem box22008_12_gram3_left_eq : splitChild? row22008Orientation.signs box22008_12_gram2_left 0 0 3 11 (-171265732903882) false = box22008_12_gram3_left := by decide +kernel

private def box22008_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram2_left 0 0 3 11 (-171265732903882) true).map Grid.toRows)
private def box22008_12_gram3_right : Option (Grid 12) := box22008_12_gram3_rightRows.map Grid.ofRows
private theorem box22008_12_gram3_right_eq : splitChild? row22008Orientation.signs box22008_12_gram2_left 0 0 3 11 (-171265732903882) true = box22008_12_gram3_right := by decide +kernel

private def box22008_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram3_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_12_gram4_run0 : Option (Grid 12) := box22008_12_gram4_run0Rows.map Grid.ofRows
private theorem box22008_12_gram4_run0_eq : (box22008_12_gram3_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_12_gram4_run0 := by decide +kernel

private theorem box22008_12_gram4_run : box22008_12_gram3_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_12_gram4_run0 :=
  box22008_12_gram4_run0_eq

def box22008_12_gram4 : Tree 12 := .close 1 0xb031
private theorem box22008_12_gram4_checked : box22008_12_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram4_run (by decide +kernel)

private def box22008_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram3_right.bind (run row22008Orientation.signs 1 0xa5b3))).map Grid.toRows)
private def box22008_12_gram5_run0 : Option (Grid 12) := box22008_12_gram5_run0Rows.map Grid.ofRows
private theorem box22008_12_gram5_run0_eq : (box22008_12_gram3_right.bind (run row22008Orientation.signs 1 0xa5b3)) = box22008_12_gram5_run0 := by decide +kernel

private theorem box22008_12_gram5_run : box22008_12_gram3_right.bind (run row22008Orientation.signs 1 0xa5b3) = box22008_12_gram5_run0 :=
  box22008_12_gram5_run0_eq

private def box22008_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram5_run0 0 0 1 11 (49375227980419) false).map Grid.toRows)
private def box22008_12_gram5_left : Option (Grid 12) := box22008_12_gram5_leftRows.map Grid.ofRows
private theorem box22008_12_gram5_left_eq : splitChild? row22008Orientation.signs box22008_12_gram5_run0 0 0 1 11 (49375227980419) false = box22008_12_gram5_left := by decide +kernel

private def box22008_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram5_run0 0 0 1 11 (49375227980419) true).map Grid.toRows)
private def box22008_12_gram5_right : Option (Grid 12) := box22008_12_gram5_rightRows.map Grid.ofRows
private theorem box22008_12_gram5_right_eq : splitChild? row22008Orientation.signs box22008_12_gram5_run0 0 0 1 11 (49375227980419) true = box22008_12_gram5_right := by decide +kernel

private def box22008_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram5_left.bind (run row22008Orientation.signs 2 0xa1b571b5))).map Grid.toRows)
private def box22008_12_gram6_run0 : Option (Grid 12) := box22008_12_gram6_run0Rows.map Grid.ofRows
private theorem box22008_12_gram6_run0_eq : (box22008_12_gram5_left.bind (run row22008Orientation.signs 2 0xa1b571b5)) = box22008_12_gram6_run0 := by decide +kernel

private theorem box22008_12_gram6_run : box22008_12_gram5_left.bind (run row22008Orientation.signs 2 0xa1b571b5) = box22008_12_gram6_run0 :=
  box22008_12_gram6_run0_eq

private def box22008_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram6_run0 0 0 3 11 (-152233888484570) false).map Grid.toRows)
private def box22008_12_gram6_left : Option (Grid 12) := box22008_12_gram6_leftRows.map Grid.ofRows
private theorem box22008_12_gram6_left_eq : splitChild? row22008Orientation.signs box22008_12_gram6_run0 0 0 3 11 (-152233888484570) false = box22008_12_gram6_left := by decide +kernel

private def box22008_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram6_run0 0 0 3 11 (-152233888484570) true).map Grid.toRows)
private def box22008_12_gram6_right : Option (Grid 12) := box22008_12_gram6_rightRows.map Grid.ofRows
private theorem box22008_12_gram6_right_eq : splitChild? row22008Orientation.signs box22008_12_gram6_run0 0 0 3 11 (-152233888484570) true = box22008_12_gram6_right := by decide +kernel

private def box22008_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram6_left.bind (run row22008Orientation.signs 11 0x21533210a9b898a321303210a3b843b898b3215353b1))).map Grid.toRows)
private def box22008_12_gram7_run0 : Option (Grid 12) := box22008_12_gram7_run0Rows.map Grid.ofRows
private theorem box22008_12_gram7_run0_eq : (box22008_12_gram6_left.bind (run row22008Orientation.signs 11 0x21533210a9b898a321303210a3b843b898b3215353b1)) = box22008_12_gram7_run0 := by decide +kernel

private theorem box22008_12_gram7_run : box22008_12_gram6_left.bind (run row22008Orientation.signs 11 0x21533210a9b898a321303210a3b843b898b3215353b1) = box22008_12_gram7_run0 :=
  box22008_12_gram7_run0_eq

private def box22008_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram7_run0 0 0 1 11 (39076795119564) false).map Grid.toRows)
private def box22008_12_gram7_left : Option (Grid 12) := box22008_12_gram7_leftRows.map Grid.ofRows
private theorem box22008_12_gram7_left_eq : splitChild? row22008Orientation.signs box22008_12_gram7_run0 0 0 1 11 (39076795119564) false = box22008_12_gram7_left := by decide +kernel

private def box22008_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram7_run0 0 0 1 11 (39076795119564) true).map Grid.toRows)
private def box22008_12_gram7_right : Option (Grid 12) := box22008_12_gram7_rightRows.map Grid.ofRows
private theorem box22008_12_gram7_right_eq : splitChild? row22008Orientation.signs box22008_12_gram7_run0 0 0 1 11 (39076795119564) true = box22008_12_gram7_right := by decide +kernel

private def box22008_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram7_left.bind (run row22008Orientation.signs 32 0x906490a3a0b140b194b0b4a0b4909460a0b390a3b083b052a0b1b251b051a051405180315031502121303210a1b8a1b581b52153543254b153b180b1b051b03121303210))).map Grid.toRows)
private def box22008_12_gram8_run0 : Option (Grid 12) := box22008_12_gram8_run0Rows.map Grid.ofRows
private theorem box22008_12_gram8_run0_eq : (box22008_12_gram7_left.bind (run row22008Orientation.signs 32 0x906490a3a0b140b194b0b4a0b4909460a0b390a3b083b052a0b1b251b051a051405180315031502121303210a1b8a1b581b52153543254b153b180b1b051b03121303210)) = box22008_12_gram8_run0 := by decide +kernel

private def box22008_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram8_run0.bind (run row22008Orientation.signs 2 0x906490a3))).map Grid.toRows)
private def box22008_12_gram8_run32 : Option (Grid 12) := box22008_12_gram8_run32Rows.map Grid.ofRows
private theorem box22008_12_gram8_run32_eq : (box22008_12_gram8_run0.bind (run row22008Orientation.signs 2 0x906490a3)) = box22008_12_gram8_run32 := by decide +kernel

private theorem box22008_12_gram8_run : box22008_12_gram7_left.bind (run row22008Orientation.signs 34 0x906490a3a0b140b194b0b4a0b4909460a0b390a3b083b052a0b1b251b051a051405180315031502121303210a1b8a1b581b52153543254b153b180b1b051b03121303210) = box22008_12_gram8_run32 :=
  run_from_eq row22008Orientation.signs 32 2 0x906490a3a0b140b194b0b4a0b4909460a0b390a3b083b052a0b1b251b051a051405180315031502121303210a1b8a1b581b52153543254b153b180b1b051b03121303210 box22008_12_gram8_run0_eq (box22008_12_gram8_run32_eq)

def box22008_12_gram8 : Tree 12 := .close 34 0x906490a3a0b140b194b0b4a0b4909460a0b390a3b083b052a0b1b251b051a051405180315031502121303210a1b8a1b581b52153543254b153b180b1b051b03121303210
private theorem box22008_12_gram8_checked : box22008_12_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram8_run (by decide +kernel)

private def box22008_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram7_right.bind (run row22008Orientation.signs 24 0xb1a4b4909460a1b890a38193a0b1b051a051405150315421502121303210a1b8a5b391b3215354b153b1b03121303210))).map Grid.toRows)
private def box22008_12_gram9_run0 : Option (Grid 12) := box22008_12_gram9_run0Rows.map Grid.ofRows
private theorem box22008_12_gram9_run0_eq : (box22008_12_gram7_right.bind (run row22008Orientation.signs 24 0xb1a4b4909460a1b890a38193a0b1b051a051405150315421502121303210a1b8a5b391b3215354b153b1b03121303210)) = box22008_12_gram9_run0 := by decide +kernel

private theorem box22008_12_gram9_run : box22008_12_gram7_right.bind (run row22008Orientation.signs 24 0xb1a4b4909460a1b890a38193a0b1b051a051405150315421502121303210a1b8a5b391b3215354b153b1b03121303210) = box22008_12_gram9_run0 :=
  box22008_12_gram9_run0_eq

def box22008_12_gram9 : Tree 12 := .close 24 0xb1a4b4909460a1b890a38193a0b1b051a051405150315421502121303210a1b8a5b391b3215354b153b1b03121303210
private theorem box22008_12_gram9_checked : box22008_12_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram9_run (by decide +kernel)

def box22008_12_gram7 : Tree 12 := .split 11 0x21533210a9b898a321303210a3b843b898b3215353b1 1 11 (39076795119564) box22008_12_gram8 box22008_12_gram9
private theorem box22008_12_gram7_checked : box22008_12_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram7_run box22008_12_gram7_left_eq box22008_12_gram7_right_eq box22008_12_gram8_checked box22008_12_gram9_checked

private def box22008_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083))).map Grid.toRows)
private def box22008_12_gram10_run0 : Option (Grid 12) := box22008_12_gram10_run0Rows.map Grid.ofRows
private theorem box22008_12_gram10_run0_eq : (box22008_12_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083)) = box22008_12_gram10_run0 := by decide +kernel

private theorem box22008_12_gram10_run : box22008_12_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083) = box22008_12_gram10_run0 :=
  box22008_12_gram10_run0_eq

private def box22008_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram10_run0 0 0 1 11 (39076795119564) false).map Grid.toRows)
private def box22008_12_gram10_left : Option (Grid 12) := box22008_12_gram10_leftRows.map Grid.ofRows
private theorem box22008_12_gram10_left_eq : splitChild? row22008Orientation.signs box22008_12_gram10_run0 0 0 1 11 (39076795119564) false = box22008_12_gram10_left := by decide +kernel

private def box22008_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram10_run0 0 0 1 11 (39076795119564) true).map Grid.toRows)
private def box22008_12_gram10_right : Option (Grid 12) := box22008_12_gram10_rightRows.map Grid.ofRows
private theorem box22008_12_gram10_right_eq : splitChild? row22008Orientation.signs box22008_12_gram10_run0 0 0 1 11 (39076795119564) true = box22008_12_gram10_right := by decide +kernel

private def box22008_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram10_left.bind (run row22008Orientation.signs 22 0xa194a164a19391b061b094a0b690a690946090a39183b083a083a0b140b1b4a18031a1b8a1b581b580b1b031))).map Grid.toRows)
private def box22008_12_gram11_run0 : Option (Grid 12) := box22008_12_gram11_run0Rows.map Grid.ofRows
private theorem box22008_12_gram11_run0_eq : (box22008_12_gram10_left.bind (run row22008Orientation.signs 22 0xa194a164a19391b061b094a0b690a690946090a39183b083a083a0b140b1b4a18031a1b8a1b581b580b1b031)) = box22008_12_gram11_run0 := by decide +kernel

private theorem box22008_12_gram11_run : box22008_12_gram10_left.bind (run row22008Orientation.signs 22 0xa194a164a19391b061b094a0b690a690946090a39183b083a083a0b140b1b4a18031a1b8a1b581b580b1b031) = box22008_12_gram11_run0 :=
  box22008_12_gram11_run0_eq

def box22008_12_gram11 : Tree 12 := .close 22 0xa194a164a19391b061b094a0b690a690946090a39183b083a083a0b140b1b4a18031a1b8a1b581b580b1b031
private theorem box22008_12_gram11_checked : box22008_12_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram11_run (by decide +kernel)

private def box22008_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram10_right.bind (run row22008Orientation.signs 11 0xa0517420a2b5a5b170b1b4a17120a1b854b1b251b031))).map Grid.toRows)
private def box22008_12_gram12_run0 : Option (Grid 12) := box22008_12_gram12_run0Rows.map Grid.ofRows
private theorem box22008_12_gram12_run0_eq : (box22008_12_gram10_right.bind (run row22008Orientation.signs 11 0xa0517420a2b5a5b170b1b4a17120a1b854b1b251b031)) = box22008_12_gram12_run0 := by decide +kernel

private theorem box22008_12_gram12_run : box22008_12_gram10_right.bind (run row22008Orientation.signs 11 0xa0517420a2b5a5b170b1b4a17120a1b854b1b251b031) = box22008_12_gram12_run0 :=
  box22008_12_gram12_run0_eq

private def box22008_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram12_run0 0 0 3 11 (-142717966274914) false).map Grid.toRows)
private def box22008_12_gram12_left : Option (Grid 12) := box22008_12_gram12_leftRows.map Grid.ofRows
private theorem box22008_12_gram12_left_eq : splitChild? row22008Orientation.signs box22008_12_gram12_run0 0 0 3 11 (-142717966274914) false = box22008_12_gram12_left := by decide +kernel

private def box22008_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram12_run0 0 0 3 11 (-142717966274914) true).map Grid.toRows)
private def box22008_12_gram12_right : Option (Grid 12) := box22008_12_gram12_rightRows.map Grid.ofRows
private theorem box22008_12_gram12_right_eq : splitChild? row22008Orientation.signs box22008_12_gram12_run0 0 0 3 11 (-142717966274914) true = box22008_12_gram12_right := by decide +kernel

private def box22008_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram12_left.bind (run row22008Orientation.signs 32 0x3120219691a461a4a16492a3a25361b094a0b690a69094603210a094a064a2b390a32153a0b1b251405194a0a690946021303210547690a3a193215365b1a0b14051502161b0b690213074203210a1b85476a9b3a0b3a19381939183a0839083215370b1405150313210a9b8a3b898b391b380b3b083215353b180b1b031))).map Grid.toRows)
private def box22008_12_gram13_run0 : Option (Grid 12) := box22008_12_gram13_run0Rows.map Grid.ofRows
private theorem box22008_12_gram13_run0_eq : (box22008_12_gram12_left.bind (run row22008Orientation.signs 32 0x3120219691a461a4a16492a3a25361b094a0b690a69094603210a094a064a2b390a32153a0b1b251405194a0a690946021303210547690a3a193215365b1a0b14051502161b0b690213074203210a1b85476a9b3a0b3a19381939183a0839083215370b1405150313210a9b8a3b898b391b380b3b083215353b180b1b031)) = box22008_12_gram13_run0 := by decide +kernel

private def box22008_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram13_run0.bind (run row22008Orientation.signs 31 0x3120219691a461a4a16492a3a25361b094a0b690a69094603210a094a064a2b390a32153a0b1b251405194a0a690946021303210547690a3a193215365b1))).map Grid.toRows)
private def box22008_12_gram13_run32 : Option (Grid 12) := box22008_12_gram13_run32Rows.map Grid.ofRows
private theorem box22008_12_gram13_run32_eq : (box22008_12_gram13_run0.bind (run row22008Orientation.signs 31 0x3120219691a461a4a16492a3a25361b094a0b690a69094603210a094a064a2b390a32153a0b1b251405194a0a690946021303210547690a3a193215365b1)) = box22008_12_gram13_run32 := by decide +kernel

private theorem box22008_12_gram13_run : box22008_12_gram12_left.bind (run row22008Orientation.signs 63 0x3120219691a461a4a16492a3a25361b094a0b690a69094603210a094a064a2b390a32153a0b1b251405194a0a690946021303210547690a3a193215365b1a0b14051502161b0b690213074203210a1b85476a9b3a0b3a19381939183a0839083215370b1405150313210a9b8a3b898b391b380b3b083215353b180b1b031) = box22008_12_gram13_run32 :=
  run_from_eq row22008Orientation.signs 32 31 0x3120219691a461a4a16492a3a25361b094a0b690a69094603210a094a064a2b390a32153a0b1b251405194a0a690946021303210547690a3a193215365b1a0b14051502161b0b690213074203210a1b85476a9b3a0b3a19381939183a0839083215370b1405150313210a9b8a3b898b391b380b3b083215353b180b1b031 box22008_12_gram13_run0_eq (box22008_12_gram13_run32_eq)

def box22008_12_gram13 : Tree 12 := .close 63 0x3120219691a461a4a16492a3a25361b094a0b690a69094603210a094a064a2b390a32153a0b1b251405194a0a690946021303210547690a3a193215365b1a0b14051502161b0b690213074203210a1b85476a9b3a0b3a19381939183a0839083215370b1405150313210a9b8a3b898b391b380b3b083215353b180b1b031
private theorem box22008_12_gram13_checked : box22008_12_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram13_run (by decide +kernel)

private def box22008_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram12_right.bind (run row22008Orientation.signs 26 0xa094a064a04343b140b14391b4a094a0a6909460a64091b3a0b3908380b140b1b4a0a690a9b8a3b891b898b381b3a0b3a0b1b031))).map Grid.toRows)
private def box22008_12_gram14_run0 : Option (Grid 12) := box22008_12_gram14_run0Rows.map Grid.ofRows
private theorem box22008_12_gram14_run0_eq : (box22008_12_gram12_right.bind (run row22008Orientation.signs 26 0xa094a064a04343b140b14391b4a094a0a6909460a64091b3a0b3908380b140b1b4a0a690a9b8a3b891b898b381b3a0b3a0b1b031)) = box22008_12_gram14_run0 := by decide +kernel

private theorem box22008_12_gram14_run : box22008_12_gram12_right.bind (run row22008Orientation.signs 26 0xa094a064a04343b140b14391b4a094a0a6909460a64091b3a0b3908380b140b1b4a0a690a9b8a3b891b898b381b3a0b3a0b1b031) = box22008_12_gram14_run0 :=
  box22008_12_gram14_run0_eq

def box22008_12_gram14 : Tree 12 := .close 26 0xa094a064a04343b140b14391b4a094a0a6909460a64091b3a0b3908380b140b1b4a0a690a9b8a3b891b898b381b3a0b3a0b1b031
private theorem box22008_12_gram14_checked : box22008_12_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram14_run (by decide +kernel)

def box22008_12_gram12 : Tree 12 := .split 11 0xa0517420a2b5a5b170b1b4a17120a1b854b1b251b031 3 11 (-142717966274914) box22008_12_gram13 box22008_12_gram14
private theorem box22008_12_gram12_checked : box22008_12_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram12_run box22008_12_gram12_left_eq box22008_12_gram12_right_eq box22008_12_gram13_checked box22008_12_gram14_checked

def box22008_12_gram10 : Tree 12 := .split 4 0xa9b8a3b898b3b083 1 11 (39076795119564) box22008_12_gram11 box22008_12_gram12
private theorem box22008_12_gram10_checked : box22008_12_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram10_run box22008_12_gram10_left_eq box22008_12_gram10_right_eq box22008_12_gram11_checked box22008_12_gram12_checked

def box22008_12_gram6 : Tree 12 := .split 2 0xa1b571b5 3 11 (-152233888484570) box22008_12_gram7 box22008_12_gram10
private theorem box22008_12_gram6_checked : box22008_12_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram6_run box22008_12_gram6_left_eq box22008_12_gram6_right_eq box22008_12_gram7_checked box22008_12_gram10_checked

private def box22008_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251))).map Grid.toRows)
private def box22008_12_gram15_run0 : Option (Grid 12) := box22008_12_gram15_run0Rows.map Grid.ofRows
private theorem box22008_12_gram15_run0_eq : (box22008_12_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251)) = box22008_12_gram15_run0 := by decide +kernel

private theorem box22008_12_gram15_run : box22008_12_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251) = box22008_12_gram15_run0 :=
  box22008_12_gram15_run0_eq

private def box22008_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram15_run0 0 0 3 11 (-152233888484570) false).map Grid.toRows)
private def box22008_12_gram15_left : Option (Grid 12) := box22008_12_gram15_leftRows.map Grid.ofRows
private theorem box22008_12_gram15_left_eq : splitChild? row22008Orientation.signs box22008_12_gram15_run0 0 0 3 11 (-152233888484570) false = box22008_12_gram15_left := by decide +kernel

private def box22008_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram15_run0 0 0 3 11 (-152233888484570) true).map Grid.toRows)
private def box22008_12_gram15_right : Option (Grid 12) := box22008_12_gram15_rightRows.map Grid.ofRows
private theorem box22008_12_gram15_right_eq : splitChild? row22008Orientation.signs box22008_12_gram15_run0 0 0 3 11 (-152233888484570) true = box22008_12_gram15_right := by decide +kernel

private def box22008_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram15_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_12_gram16_run0 : Option (Grid 12) := box22008_12_gram16_run0Rows.map Grid.ofRows
private theorem box22008_12_gram16_run0_eq : (box22008_12_gram15_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_12_gram16_run0 := by decide +kernel

private theorem box22008_12_gram16_run : box22008_12_gram15_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_12_gram16_run0 :=
  box22008_12_gram16_run0_eq

def box22008_12_gram16 : Tree 12 := .close 1 0xb031
private theorem box22008_12_gram16_checked : box22008_12_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram16_run (by decide +kernel)

private def box22008_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram15_right.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3))).map Grid.toRows)
private def box22008_12_gram17_run0 : Option (Grid 12) := box22008_12_gram17_run0Rows.map Grid.ofRows
private theorem box22008_12_gram17_run0_eq : (box22008_12_gram15_right.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3)) = box22008_12_gram17_run0 := by decide +kernel

private theorem box22008_12_gram17_run : box22008_12_gram15_right.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3) = box22008_12_gram17_run0 :=
  box22008_12_gram17_run0_eq

private def box22008_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram17_run0 0 0 1 11 (59673660841274) false).map Grid.toRows)
private def box22008_12_gram17_left : Option (Grid 12) := box22008_12_gram17_leftRows.map Grid.ofRows
private theorem box22008_12_gram17_left_eq : splitChild? row22008Orientation.signs box22008_12_gram17_run0 0 0 1 11 (59673660841274) false = box22008_12_gram17_left := by decide +kernel

private def box22008_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram17_run0 0 0 1 11 (59673660841274) true).map Grid.toRows)
private def box22008_12_gram17_right : Option (Grid 12) := box22008_12_gram17_rightRows.map Grid.ofRows
private theorem box22008_12_gram17_right_eq : splitChild? row22008Orientation.signs box22008_12_gram17_run0 0 0 1 11 (59673660841274) true = box22008_12_gram17_right := by decide +kernel

private def box22008_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram17_left.bind (run row22008Orientation.signs 2 0x80b1b031))).map Grid.toRows)
private def box22008_12_gram18_run0 : Option (Grid 12) := box22008_12_gram18_run0Rows.map Grid.ofRows
private theorem box22008_12_gram18_run0_eq : (box22008_12_gram17_left.bind (run row22008Orientation.signs 2 0x80b1b031)) = box22008_12_gram18_run0 := by decide +kernel

private theorem box22008_12_gram18_run : box22008_12_gram17_left.bind (run row22008Orientation.signs 2 0x80b1b031) = box22008_12_gram18_run0 :=
  box22008_12_gram18_run0_eq

private def box22008_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram18_run0 0 0 3 11 (-142717966274914) false).map Grid.toRows)
private def box22008_12_gram18_left : Option (Grid 12) := box22008_12_gram18_leftRows.map Grid.ofRows
private theorem box22008_12_gram18_left_eq : splitChild? row22008Orientation.signs box22008_12_gram18_run0 0 0 3 11 (-142717966274914) false = box22008_12_gram18_left := by decide +kernel

private def box22008_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram18_run0 0 0 3 11 (-142717966274914) true).map Grid.toRows)
private def box22008_12_gram18_right : Option (Grid 12) := box22008_12_gram18_rightRows.map Grid.ofRows
private theorem box22008_12_gram18_right_eq : splitChild? row22008Orientation.signs box22008_12_gram18_run0 0 0 3 11 (-142717966274914) true = box22008_12_gram18_right := by decide +kernel

private def box22008_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram18_left.bind (run row22008Orientation.signs 32 0x7261619021307120321070a971b6219691a461a4a194a16492a390a3a253b690a69061909460a1b87185a9b3a5b3a2b3a0b390a381939183a08340b1b251b4a0b46021303210a9b8a3b8a098a9b398b391b3a0b380b3b083215353b180b1b031))).map Grid.toRows)
private def box22008_12_gram19_run0 : Option (Grid 12) := box22008_12_gram19_run0Rows.map Grid.ofRows
private theorem box22008_12_gram19_run0_eq : (box22008_12_gram18_left.bind (run row22008Orientation.signs 32 0x7261619021307120321070a971b6219691a461a4a194a16492a390a3a253b690a69061909460a1b87185a9b3a5b3a2b3a0b390a381939183a08340b1b251b4a0b46021303210a9b8a3b8a098a9b398b391b3a0b380b3b083215353b180b1b031)) = box22008_12_gram19_run0 := by decide +kernel

private def box22008_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram19_run0.bind (run row22008Orientation.signs 16 0x7261619021307120321070a971b6219691a461a4a194a16492a390a3a253b690))).map Grid.toRows)
private def box22008_12_gram19_run32 : Option (Grid 12) := box22008_12_gram19_run32Rows.map Grid.ofRows
private theorem box22008_12_gram19_run32_eq : (box22008_12_gram19_run0.bind (run row22008Orientation.signs 16 0x7261619021307120321070a971b6219691a461a4a194a16492a390a3a253b690)) = box22008_12_gram19_run32 := by decide +kernel

private theorem box22008_12_gram19_run : box22008_12_gram18_left.bind (run row22008Orientation.signs 48 0x7261619021307120321070a971b6219691a461a4a194a16492a390a3a253b690a69061909460a1b87185a9b3a5b3a2b3a0b390a381939183a08340b1b251b4a0b46021303210a9b8a3b8a098a9b398b391b3a0b380b3b083215353b180b1b031) = box22008_12_gram19_run32 :=
  run_from_eq row22008Orientation.signs 32 16 0x7261619021307120321070a971b6219691a461a4a194a16492a390a3a253b690a69061909460a1b87185a9b3a5b3a2b3a0b390a381939183a08340b1b251b4a0b46021303210a9b8a3b8a098a9b398b391b3a0b380b3b083215353b180b1b031 box22008_12_gram19_run0_eq (box22008_12_gram19_run32_eq)

def box22008_12_gram19 : Tree 12 := .close 48 0x7261619021307120321070a971b6219691a461a4a194a16492a390a3a253b690a69061909460a1b87185a9b3a5b3a2b3a0b390a381939183a08340b1b251b4a0b46021303210a9b8a3b8a098a9b398b391b3a0b380b3b083215353b180b1b031
private theorem box22008_12_gram19_checked : box22008_12_gram19.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram19_run (by decide +kernel)

private def box22008_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram18_right.bind (run row22008Orientation.signs 10 0xa19381939183b083a083a9b8a3b898b380b3b083))).map Grid.toRows)
private def box22008_12_gram20_run0 : Option (Grid 12) := box22008_12_gram20_run0Rows.map Grid.ofRows
private theorem box22008_12_gram20_run0_eq : (box22008_12_gram18_right.bind (run row22008Orientation.signs 10 0xa19381939183b083a083a9b8a3b898b380b3b083)) = box22008_12_gram20_run0 := by decide +kernel

private theorem box22008_12_gram20_run : box22008_12_gram18_right.bind (run row22008Orientation.signs 10 0xa19381939183b083a083a9b8a3b898b380b3b083) = box22008_12_gram20_run0 :=
  box22008_12_gram20_run0_eq

private def box22008_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram20_run0 0 0 1 11 (54524444410846) false).map Grid.toRows)
private def box22008_12_gram20_left : Option (Grid 12) := box22008_12_gram20_leftRows.map Grid.ofRows
private theorem box22008_12_gram20_left_eq : splitChild? row22008Orientation.signs box22008_12_gram20_run0 0 0 1 11 (54524444410846) false = box22008_12_gram20_left := by decide +kernel

private def box22008_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram20_run0 0 0 1 11 (54524444410846) true).map Grid.toRows)
private def box22008_12_gram20_right : Option (Grid 12) := box22008_12_gram20_rightRows.map Grid.ofRows
private theorem box22008_12_gram20_right_eq : splitChild? row22008Orientation.signs box22008_12_gram20_run0 0 0 1 11 (54524444410846) true = box22008_12_gram20_right := by decide +kernel

private def box22008_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram20_left.bind (run row22008Orientation.signs 18 0xa09490a340b1b4a094a0b4609460a06490a340b1b4a0b690a690a0b390a3a0b1b4a1b031))).map Grid.toRows)
private def box22008_12_gram21_run0 : Option (Grid 12) := box22008_12_gram21_run0Rows.map Grid.ofRows
private theorem box22008_12_gram21_run0_eq : (box22008_12_gram20_left.bind (run row22008Orientation.signs 18 0xa09490a340b1b4a094a0b4609460a06490a340b1b4a0b690a690a0b390a3a0b1b4a1b031)) = box22008_12_gram21_run0 := by decide +kernel

private theorem box22008_12_gram21_run : box22008_12_gram20_left.bind (run row22008Orientation.signs 18 0xa09490a340b1b4a094a0b4609460a06490a340b1b4a0b690a690a0b390a3a0b1b4a1b031) = box22008_12_gram21_run0 :=
  box22008_12_gram21_run0_eq

def box22008_12_gram21 : Tree 12 := .close 18 0xa09490a340b1b4a094a0b4609460a06490a340b1b4a0b690a690a0b390a3a0b1b4a1b031
private theorem box22008_12_gram21_checked : box22008_12_gram21.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram21_run (by decide +kernel)

private def box22008_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram20_right.bind (run row22008Orientation.signs 32 0x716221307120321071b6219691a461a4a194a16492a3a253a5b170b194a0a690946091602130321071b6219661a4a094a16492a390a3a253a5b140b1b4a161b0b690a69094603210a1b8a0b3819390832153a0b140b1b4a1a1b871b8a1b391b380b353b1b031))).map Grid.toRows)
private def box22008_12_gram22_run0 : Option (Grid 12) := box22008_12_gram22_run0Rows.map Grid.ofRows
private theorem box22008_12_gram22_run0_eq : (box22008_12_gram20_right.bind (run row22008Orientation.signs 32 0x716221307120321071b6219691a461a4a194a16492a3a253a5b170b194a0a690946091602130321071b6219661a4a094a16492a390a3a253a5b140b1b4a161b0b690a69094603210a1b8a0b3819390832153a0b140b1b4a1a1b871b8a1b391b380b353b1b031)) = box22008_12_gram22_run0 := by decide +kernel

private def box22008_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram22_run0.bind (run row22008Orientation.signs 19 0x716221307120321071b6219691a461a4a194a16492a3a253a5b170b194a0a690946091602130))).map Grid.toRows)
private def box22008_12_gram22_run32 : Option (Grid 12) := box22008_12_gram22_run32Rows.map Grid.ofRows
private theorem box22008_12_gram22_run32_eq : (box22008_12_gram22_run0.bind (run row22008Orientation.signs 19 0x716221307120321071b6219691a461a4a194a16492a3a253a5b170b194a0a690946091602130)) = box22008_12_gram22_run32 := by decide +kernel

private theorem box22008_12_gram22_run : box22008_12_gram20_right.bind (run row22008Orientation.signs 51 0x716221307120321071b6219691a461a4a194a16492a3a253a5b170b194a0a690946091602130321071b6219661a4a094a16492a390a3a253a5b140b1b4a161b0b690a69094603210a1b8a0b3819390832153a0b140b1b4a1a1b871b8a1b391b380b353b1b031) = box22008_12_gram22_run32 :=
  run_from_eq row22008Orientation.signs 32 19 0x716221307120321071b6219691a461a4a194a16492a3a253a5b170b194a0a690946091602130321071b6219661a4a094a16492a390a3a253a5b140b1b4a161b0b690a69094603210a1b8a0b3819390832153a0b140b1b4a1a1b871b8a1b391b380b353b1b031 box22008_12_gram22_run0_eq (box22008_12_gram22_run32_eq)

def box22008_12_gram22 : Tree 12 := .close 51 0x716221307120321071b6219691a461a4a194a16492a3a253a5b170b194a0a690946091602130321071b6219661a4a094a16492a390a3a253a5b140b1b4a161b0b690a69094603210a1b8a0b3819390832153a0b140b1b4a1a1b871b8a1b391b380b353b1b031
private theorem box22008_12_gram22_checked : box22008_12_gram22.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram22_run (by decide +kernel)

def box22008_12_gram20 : Tree 12 := .split 10 0xa19381939183b083a083a9b8a3b898b380b3b083 1 11 (54524444410846) box22008_12_gram21 box22008_12_gram22
private theorem box22008_12_gram20_checked : box22008_12_gram20.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram20_run box22008_12_gram20_left_eq box22008_12_gram20_right_eq box22008_12_gram21_checked box22008_12_gram22_checked

def box22008_12_gram18 : Tree 12 := .split 2 0x80b1b031 3 11 (-142717966274914) box22008_12_gram19 box22008_12_gram20
private theorem box22008_12_gram18_checked : box22008_12_gram18.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram18_run box22008_12_gram18_left_eq box22008_12_gram18_right_eq box22008_12_gram19_checked box22008_12_gram20_checked

private def box22008_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram17_right.bind (run row22008Orientation.signs 9 0xa08321532130321080b3215353b180b1b031))).map Grid.toRows)
private def box22008_12_gram23_run0 : Option (Grid 12) := box22008_12_gram23_run0Rows.map Grid.ofRows
private theorem box22008_12_gram23_run0_eq : (box22008_12_gram17_right.bind (run row22008Orientation.signs 9 0xa08321532130321080b3215353b180b1b031)) = box22008_12_gram23_run0 := by decide +kernel

private theorem box22008_12_gram23_run : box22008_12_gram17_right.bind (run row22008Orientation.signs 9 0xa08321532130321080b3215353b180b1b031) = box22008_12_gram23_run0 :=
  box22008_12_gram23_run0_eq

private def box22008_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram23_run0 0 0 3 11 (-142717966274914) false).map Grid.toRows)
private def box22008_12_gram23_left : Option (Grid 12) := box22008_12_gram23_leftRows.map Grid.ofRows
private theorem box22008_12_gram23_left_eq : splitChild? row22008Orientation.signs box22008_12_gram23_run0 0 0 3 11 (-142717966274914) false = box22008_12_gram23_left := by decide +kernel

private def box22008_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram23_run0 0 0 3 11 (-142717966274914) true).map Grid.toRows)
private def box22008_12_gram23_right : Option (Grid 12) := box22008_12_gram23_rightRows.map Grid.ofRows
private theorem box22008_12_gram23_right_eq : splitChild? row22008Orientation.signs box22008_12_gram23_run0 0 0 3 11 (-142717966274914) true = box22008_12_gram23_right := by decide +kernel

private def box22008_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram23_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_12_gram24_run0 : Option (Grid 12) := box22008_12_gram24_run0Rows.map Grid.ofRows
private theorem box22008_12_gram24_run0_eq : (box22008_12_gram23_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_12_gram24_run0 := by decide +kernel

private theorem box22008_12_gram24_run : box22008_12_gram23_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_12_gram24_run0 :=
  box22008_12_gram24_run0_eq

def box22008_12_gram24 : Tree 12 := .close 1 0xb031
private theorem box22008_12_gram24_checked : box22008_12_gram24.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram24_run (by decide +kernel)

private def box22008_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram23_right.bind (run row22008Orientation.signs 32 0x421042962196409694a392a3a24343a24091a2314321916021303210219691a461a4a194a164a2b392a3a253a5b1b25194a0a690946021303210219661a4a094a16492a390a3a253a5b14391409194a0a690619094603210a1b8a5b3a2b3a0b3a193819391839083a9b8a3b898b391b380b3b0832153b25121303210))).map Grid.toRows)
private def box22008_12_gram25_run0 : Option (Grid 12) := box22008_12_gram25_run0Rows.map Grid.ofRows
private theorem box22008_12_gram25_run0_eq : (box22008_12_gram23_right.bind (run row22008Orientation.signs 32 0x421042962196409694a392a3a24343a24091a2314321916021303210219691a461a4a194a164a2b392a3a253a5b1b25194a0a690946021303210219661a4a094a16492a390a3a253a5b14391409194a0a690619094603210a1b8a5b3a2b3a0b3a193819391839083a9b8a3b898b391b380b3b0832153b25121303210)) = box22008_12_gram25_run0 := by decide +kernel

private def box22008_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram25_run0.bind (run row22008Orientation.signs 30 0x421042962196409694a392a3a24343a24091a2314321916021303210219691a461a4a194a164a2b392a3a253a5b1b25194a0a6909460213032102196))).map Grid.toRows)
private def box22008_12_gram25_run32 : Option (Grid 12) := box22008_12_gram25_run32Rows.map Grid.ofRows
private theorem box22008_12_gram25_run32_eq : (box22008_12_gram25_run0.bind (run row22008Orientation.signs 30 0x421042962196409694a392a3a24343a24091a2314321916021303210219691a461a4a194a164a2b392a3a253a5b1b25194a0a6909460213032102196)) = box22008_12_gram25_run32 := by decide +kernel

private theorem box22008_12_gram25_run : box22008_12_gram23_right.bind (run row22008Orientation.signs 62 0x421042962196409694a392a3a24343a24091a2314321916021303210219691a461a4a194a164a2b392a3a253a5b1b25194a0a690946021303210219661a4a094a16492a390a3a253a5b14391409194a0a690619094603210a1b8a5b3a2b3a0b3a193819391839083a9b8a3b898b391b380b3b0832153b25121303210) = box22008_12_gram25_run32 :=
  run_from_eq row22008Orientation.signs 32 30 0x421042962196409694a392a3a24343a24091a2314321916021303210219691a461a4a194a164a2b392a3a253a5b1b25194a0a690946021303210219661a4a094a16492a390a3a253a5b14391409194a0a690619094603210a1b8a5b3a2b3a0b3a193819391839083a9b8a3b898b391b380b3b0832153b25121303210 box22008_12_gram25_run0_eq (box22008_12_gram25_run32_eq)

def box22008_12_gram25 : Tree 12 := .close 62 0x421042962196409694a392a3a24343a24091a2314321916021303210219691a461a4a194a164a2b392a3a253a5b1b25194a0a690946021303210219661a4a094a16492a390a3a253a5b14391409194a0a690619094603210a1b8a5b3a2b3a0b3a193819391839083a9b8a3b898b391b380b3b0832153b25121303210
private theorem box22008_12_gram25_checked : box22008_12_gram25.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram25_run (by decide +kernel)

def box22008_12_gram23 : Tree 12 := .split 9 0xa08321532130321080b3215353b180b1b031 3 11 (-142717966274914) box22008_12_gram24 box22008_12_gram25
private theorem box22008_12_gram23_checked : box22008_12_gram23.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram23_run box22008_12_gram23_left_eq box22008_12_gram23_right_eq box22008_12_gram24_checked box22008_12_gram25_checked

def box22008_12_gram17 : Tree 12 := .split 5 0xb0838091a3b898b391b3 1 11 (59673660841274) box22008_12_gram18 box22008_12_gram23
private theorem box22008_12_gram17_checked : box22008_12_gram17.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram17_run box22008_12_gram17_left_eq box22008_12_gram17_right_eq box22008_12_gram18_checked box22008_12_gram23_checked

def box22008_12_gram15 : Tree 12 := .split 2 0xa2b5b251 3 11 (-152233888484570) box22008_12_gram16 box22008_12_gram17
private theorem box22008_12_gram15_checked : box22008_12_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram15_run box22008_12_gram15_left_eq box22008_12_gram15_right_eq box22008_12_gram16_checked box22008_12_gram17_checked

def box22008_12_gram5 : Tree 12 := .split 1 0xa5b3 1 11 (49375227980419) box22008_12_gram6 box22008_12_gram15
private theorem box22008_12_gram5_checked : box22008_12_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram5_run box22008_12_gram5_left_eq box22008_12_gram5_right_eq box22008_12_gram6_checked box22008_12_gram15_checked

def box22008_12_gram3 : Tree 12 := .split 0 0x0 3 11 (-171265732903882) box22008_12_gram4 box22008_12_gram5
private theorem box22008_12_gram3_checked : box22008_12_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram3_run box22008_12_gram3_left_eq box22008_12_gram3_right_eq box22008_12_gram4_checked box22008_12_gram5_checked

private def box22008_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram2_right.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_12_gram26_run0 : Option (Grid 12) := box22008_12_gram26_run0Rows.map Grid.ofRows
private theorem box22008_12_gram26_run0_eq : (box22008_12_gram2_right.bind (run row22008Orientation.signs 1 0xb031)) = box22008_12_gram26_run0 := by decide +kernel

private theorem box22008_12_gram26_run : box22008_12_gram2_right.bind (run row22008Orientation.signs 1 0xb031) = box22008_12_gram26_run0 :=
  box22008_12_gram26_run0_eq

def box22008_12_gram26 : Tree 12 := .close 1 0xb031
private theorem box22008_12_gram26_checked : box22008_12_gram26.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram26_run (by decide +kernel)

def box22008_12_gram2 : Tree 12 := .split 0 0x0 1 11 (69972093702129) box22008_12_gram3 box22008_12_gram26
theorem box22008_12_gram2_checked : box22008_12_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram2_run box22008_12_gram2_left_eq box22008_12_gram2_right_eq box22008_12_gram3_checked box22008_12_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
