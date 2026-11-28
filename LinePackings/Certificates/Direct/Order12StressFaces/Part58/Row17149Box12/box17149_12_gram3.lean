module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box12.Bounds

/-! # Gram checks for row 17149 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17149_12_gram3_run : box17149_12_gram1_right.bind (run row17149Orientation.signs 0 0x0) = box17149_12_gram1_right :=
  run_from_zero row17149Orientation.signs 0 box17149_12_gram1_right

private def box17149_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram1_right 0 0 4 5 (72088758595503) false).map Grid.toRows)
private def box17149_12_gram3_left : Option (Grid 12) := box17149_12_gram3_leftRows.map Grid.ofRows
private theorem box17149_12_gram3_left_eq : splitChild? row17149Orientation.signs box17149_12_gram1_right 0 0 4 5 (72088758595503) false = box17149_12_gram3_left := by decide +kernel

private def box17149_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram1_right 0 0 4 5 (72088758595503) true).map Grid.toRows)
private def box17149_12_gram3_right : Option (Grid 12) := box17149_12_gram3_rightRows.map Grid.ofRows
private theorem box17149_12_gram3_right_eq : splitChild? row17149Orientation.signs box17149_12_gram1_right 0 0 4 5 (72088758595503) true = box17149_12_gram3_right := by decide +kernel

private theorem box17149_12_gram4_run : box17149_12_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_12_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_12_gram3_left

private def box17149_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram3_left 0 0 5 6 (163952108589839) false).map Grid.toRows)
private def box17149_12_gram4_left : Option (Grid 12) := box17149_12_gram4_leftRows.map Grid.ofRows
private theorem box17149_12_gram4_left_eq : splitChild? row17149Orientation.signs box17149_12_gram3_left 0 0 5 6 (163952108589839) false = box17149_12_gram4_left := by decide +kernel

private def box17149_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram3_left 0 0 5 6 (163952108589839) true).map Grid.toRows)
private def box17149_12_gram4_right : Option (Grid 12) := box17149_12_gram4_rightRows.map Grid.ofRows
private theorem box17149_12_gram4_right_eq : splitChild? row17149Orientation.signs box17149_12_gram3_left 0 0 5 6 (163952108589839) true = box17149_12_gram4_right := by decide +kernel

private def box17149_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram4_left.bind (run row17149Orientation.signs 1 0x5096))).map Grid.toRows)
private def box17149_12_gram5_run0 : Option (Grid 12) := box17149_12_gram5_run0Rows.map Grid.ofRows
private theorem box17149_12_gram5_run0_eq : (box17149_12_gram4_left.bind (run row17149Orientation.signs 1 0x5096)) = box17149_12_gram5_run0 := by decide +kernel

private theorem box17149_12_gram5_run : box17149_12_gram4_left.bind (run row17149Orientation.signs 1 0x5096) = box17149_12_gram5_run0 :=
  box17149_12_gram5_run0_eq

private def box17149_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram5_run0 0 0 4 5 (49338460039980) false).map Grid.toRows)
private def box17149_12_gram5_left : Option (Grid 12) := box17149_12_gram5_leftRows.map Grid.ofRows
private theorem box17149_12_gram5_left_eq : splitChild? row17149Orientation.signs box17149_12_gram5_run0 0 0 4 5 (49338460039980) false = box17149_12_gram5_left := by decide +kernel

private def box17149_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram5_run0 0 0 4 5 (49338460039980) true).map Grid.toRows)
private def box17149_12_gram5_right : Option (Grid 12) := box17149_12_gram5_rightRows.map Grid.ofRows
private theorem box17149_12_gram5_right_eq : splitChild? row17149Orientation.signs box17149_12_gram5_run0 0 0 4 5 (49338460039980) true = box17149_12_gram5_right := by decide +kernel

private theorem box17149_12_gram6_run : box17149_12_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_12_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_12_gram5_left

private def box17149_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram5_left 0 0 5 6 (144088004474312) false).map Grid.toRows)
private def box17149_12_gram6_left : Option (Grid 12) := box17149_12_gram6_leftRows.map Grid.ofRows
private theorem box17149_12_gram6_left_eq : splitChild? row17149Orientation.signs box17149_12_gram5_left 0 0 5 6 (144088004474312) false = box17149_12_gram6_left := by decide +kernel

private def box17149_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram5_left 0 0 5 6 (144088004474312) true).map Grid.toRows)
private def box17149_12_gram6_right : Option (Grid 12) := box17149_12_gram6_rightRows.map Grid.ofRows
private theorem box17149_12_gram6_right_eq : splitChild? row17149Orientation.signs box17149_12_gram5_left 0 0 5 6 (144088004474312) true = box17149_12_gram6_right := by decide +kernel

private def box17149_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram6_left.bind (run row17149Orientation.signs 10 0x74a6706576a4a56274a6a2965096926550627652))).map Grid.toRows)
private def box17149_12_gram7_run0 : Option (Grid 12) := box17149_12_gram7_run0Rows.map Grid.ofRows
private theorem box17149_12_gram7_run0_eq : (box17149_12_gram6_left.bind (run row17149Orientation.signs 10 0x74a6706576a4a56274a6a2965096926550627652)) = box17149_12_gram7_run0 := by decide +kernel

private theorem box17149_12_gram7_run : box17149_12_gram6_left.bind (run row17149Orientation.signs 10 0x74a6706576a4a56274a6a2965096926550627652) = box17149_12_gram7_run0 :=
  box17149_12_gram7_run0_eq

private def box17149_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram7_run0 0 0 4 5 (37963310762219) false).map Grid.toRows)
private def box17149_12_gram7_left : Option (Grid 12) := box17149_12_gram7_leftRows.map Grid.ofRows
private theorem box17149_12_gram7_left_eq : splitChild? row17149Orientation.signs box17149_12_gram7_run0 0 0 4 5 (37963310762219) false = box17149_12_gram7_left := by decide +kernel

private def box17149_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram7_run0 0 0 4 5 (37963310762219) true).map Grid.toRows)
private def box17149_12_gram7_right : Option (Grid 12) := box17149_12_gram7_rightRows.map Grid.ofRows
private theorem box17149_12_gram7_right_eq : splitChild? row17149Orientation.signs box17149_12_gram7_run0 0 0 4 5 (37963310762219) true = box17149_12_gram7_right := by decide +kernel

private def box17149_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram7_left.bind (run row17149Orientation.signs 32 0x7420428774a676a476548271403121407120431082a774a6a2767065a8b476a4ba547654715484b240727542514240212140429674a59465706571b476a4a564b754b254b15440729452514240212140))).map Grid.toRows)
private def box17149_12_gram8_run0 : Option (Grid 12) := box17149_12_gram8_run0Rows.map Grid.ofRows
private theorem box17149_12_gram8_run0_eq : (box17149_12_gram7_left.bind (run row17149Orientation.signs 32 0x7420428774a676a476548271403121407120431082a774a6a2767065a8b476a4ba547654715484b240727542514240212140429674a59465706571b476a4a564b754b254b15440729452514240212140)) = box17149_12_gram8_run0 := by decide +kernel

private def box17149_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram8_run0.bind (run row17149Orientation.signs 8 0x7420428774a676a47654827140312140))).map Grid.toRows)
private def box17149_12_gram8_run32 : Option (Grid 12) := box17149_12_gram8_run32Rows.map Grid.ofRows
private theorem box17149_12_gram8_run32_eq : (box17149_12_gram8_run0.bind (run row17149Orientation.signs 8 0x7420428774a676a47654827140312140)) = box17149_12_gram8_run32 := by decide +kernel

private theorem box17149_12_gram8_run : box17149_12_gram7_left.bind (run row17149Orientation.signs 40 0x7420428774a676a476548271403121407120431082a774a6a2767065a8b476a4ba547654715484b240727542514240212140429674a59465706571b476a4a564b754b254b15440729452514240212140) = box17149_12_gram8_run32 :=
  run_from_eq row17149Orientation.signs 32 8 0x7420428774a676a476548271403121407120431082a774a6a2767065a8b476a4ba547654715484b240727542514240212140429674a59465706571b476a4a564b754b254b15440729452514240212140 box17149_12_gram8_run0_eq (box17149_12_gram8_run32_eq)

def box17149_12_gram8 : Tree 12 := .close 40 0x7420428774a676a476548271403121407120431082a774a6a2767065a8b476a4ba547654715484b240727542514240212140429674a59465706571b476a4a564b754b254b15440729452514240212140
private theorem box17149_12_gram8_checked : box17149_12_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box17149_12_gram8_run (by decide +kernel)

private def box17149_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram7_right.bind (run row17149Orientation.signs 2 0x40212140))).map Grid.toRows)
private def box17149_12_gram9_run0 : Option (Grid 12) := box17149_12_gram9_run0Rows.map Grid.ofRows
private theorem box17149_12_gram9_run0_eq : (box17149_12_gram7_right.bind (run row17149Orientation.signs 2 0x40212140)) = box17149_12_gram9_run0 := by decide +kernel

private theorem box17149_12_gram9_run : box17149_12_gram7_right.bind (run row17149Orientation.signs 2 0x40212140) = box17149_12_gram9_run0 :=
  box17149_12_gram9_run0_eq

private def box17149_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram9_run0 0 0 5 6 (134155952416548) false).map Grid.toRows)
private def box17149_12_gram9_left : Option (Grid 12) := box17149_12_gram9_leftRows.map Grid.ofRows
private theorem box17149_12_gram9_left_eq : splitChild? row17149Orientation.signs box17149_12_gram9_run0 0 0 5 6 (134155952416548) false = box17149_12_gram9_left := by decide +kernel

private def box17149_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram9_run0 0 0 5 6 (134155952416548) true).map Grid.toRows)
private def box17149_12_gram9_right : Option (Grid 12) := box17149_12_gram9_rightRows.map Grid.ofRows
private theorem box17149_12_gram9_right_eq : splitChild? row17149Orientation.signs box17149_12_gram9_run0 0 0 5 6 (134155952416548) true = box17149_12_gram9_right := by decide +kernel

private def box17149_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram9_left.bind (run row17149Orientation.signs 21 0x4075746576a450747542704250424031431074a64296946576a476544072945274a5926542657065a564))).map Grid.toRows)
private def box17149_12_gram10_run0 : Option (Grid 12) := box17149_12_gram10_run0Rows.map Grid.ofRows
private theorem box17149_12_gram10_run0_eq : (box17149_12_gram9_left.bind (run row17149Orientation.signs 21 0x4075746576a450747542704250424031431074a64296946576a476544072945274a5926542657065a564)) = box17149_12_gram10_run0 := by decide +kernel

private theorem box17149_12_gram10_run : box17149_12_gram9_left.bind (run row17149Orientation.signs 21 0x4075746576a450747542704250424031431074a64296946576a476544072945274a5926542657065a564) = box17149_12_gram10_run0 :=
  box17149_12_gram10_run0_eq

def box17149_12_gram10 : Tree 12 := .close 21 0x4075746576a450747542704250424031431074a64296946576a476544072945274a5926542657065a564
private theorem box17149_12_gram10_checked : box17149_12_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box17149_12_gram10_run (by decide +kernel)

private def box17149_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram9_right.bind (run row17149Orientation.signs 32 0x40314370734074307310431074a57154407275427342514270424031214071204310429674a594657054407275424031431094a574a57065a56450924072a562329074a5a29592654265706576a4a564))).map Grid.toRows)
private def box17149_12_gram11_run0 : Option (Grid 12) := box17149_12_gram11_run0Rows.map Grid.ofRows
private theorem box17149_12_gram11_run0_eq : (box17149_12_gram9_right.bind (run row17149Orientation.signs 32 0x40314370734074307310431074a57154407275427342514270424031214071204310429674a594657054407275424031431094a574a57065a56450924072a562329074a5a29592654265706576a4a564)) = box17149_12_gram11_run0 := by decide +kernel

private def box17149_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram11_run0.bind (run row17149Orientation.signs 8 0x40314370734074307310431074a57154))).map Grid.toRows)
private def box17149_12_gram11_run32 : Option (Grid 12) := box17149_12_gram11_run32Rows.map Grid.ofRows
private theorem box17149_12_gram11_run32_eq : (box17149_12_gram11_run0.bind (run row17149Orientation.signs 8 0x40314370734074307310431074a57154)) = box17149_12_gram11_run32 := by decide +kernel

private theorem box17149_12_gram11_run : box17149_12_gram9_right.bind (run row17149Orientation.signs 40 0x40314370734074307310431074a57154407275427342514270424031214071204310429674a594657054407275424031431094a574a57065a56450924072a562329074a5a29592654265706576a4a564) = box17149_12_gram11_run32 :=
  run_from_eq row17149Orientation.signs 32 8 0x40314370734074307310431074a57154407275427342514270424031214071204310429674a594657054407275424031431094a574a57065a56450924072a562329074a5a29592654265706576a4a564 box17149_12_gram11_run0_eq (box17149_12_gram11_run32_eq)

def box17149_12_gram11 : Tree 12 := .close 40 0x40314370734074307310431074a57154407275427342514270424031214071204310429674a594657054407275424031431094a574a57065a56450924072a562329074a5a29592654265706576a4a564
private theorem box17149_12_gram11_checked : box17149_12_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram11_run (by decide +kernel)

def box17149_12_gram9 : Tree 12 := .split 2 0x40212140 5 6 (134155952416548) box17149_12_gram10 box17149_12_gram11
private theorem box17149_12_gram9_checked : box17149_12_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box17149_12_gram9_run box17149_12_gram9_left_eq box17149_12_gram9_right_eq box17149_12_gram10_checked box17149_12_gram11_checked

def box17149_12_gram7 : Tree 12 := .split 10 0x74a6706576a4a56274a6a2965096926550627652 4 5 (37963310762219) box17149_12_gram8 box17149_12_gram9
private theorem box17149_12_gram7_checked : box17149_12_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram7_run box17149_12_gram7_left_eq box17149_12_gram7_right_eq box17149_12_gram8_checked box17149_12_gram9_checked

private def box17149_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram6_right.bind (run row17149Orientation.signs 6 0x40212140a562a2969265a564))).map Grid.toRows)
private def box17149_12_gram12_run0 : Option (Grid 12) := box17149_12_gram12_run0Rows.map Grid.ofRows
private theorem box17149_12_gram12_run0_eq : (box17149_12_gram6_right.bind (run row17149Orientation.signs 6 0x40212140a562a2969265a564)) = box17149_12_gram12_run0 := by decide +kernel

private theorem box17149_12_gram12_run : box17149_12_gram6_right.bind (run row17149Orientation.signs 6 0x40212140a562a2969265a564) = box17149_12_gram12_run0 :=
  box17149_12_gram12_run0_eq

private def box17149_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram12_run0 0 0 4 5 (37963310762219) false).map Grid.toRows)
private def box17149_12_gram12_left : Option (Grid 12) := box17149_12_gram12_leftRows.map Grid.ofRows
private theorem box17149_12_gram12_left_eq : splitChild? row17149Orientation.signs box17149_12_gram12_run0 0 0 4 5 (37963310762219) false = box17149_12_gram12_left := by decide +kernel

private def box17149_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram12_run0 0 0 4 5 (37963310762219) true).map Grid.toRows)
private def box17149_12_gram12_right : Option (Grid 12) := box17149_12_gram12_rightRows.map Grid.ofRows
private theorem box17149_12_gram12_right_eq : splitChild? row17149Orientation.signs box17149_12_gram12_run0 0 0 4 5 (37963310762219) true = box17149_12_gram12_right := by decide +kernel

private def box17149_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram12_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a4764284327420431082a74287a27674a576a4327473544072a56275424031534043103210a8b782a7a276507674a576a4a874ba54b75470544072a56275424031431074a5a25470544072a56275424021214074a5a254705484b2a56274a5a564b254a254))).map Grid.toRows)
private def box17149_12_gram13_run0 : Option (Grid 12) := box17149_12_gram13_run0Rows.map Grid.ofRows
private theorem box17149_12_gram13_run0_eq : (box17149_12_gram12_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a4764284327420431082a74287a27674a576a4327473544072a56275424031534043103210a8b782a7a276507674a576a4a874ba54b75470544072a56275424031431074a5a25470544072a56275424021214074a5a254705484b2a56274a5a564b254a254)) = box17149_12_gram13_run0 := by decide +kernel

private def box17149_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram13_run0.bind (run row17149Orientation.signs 23 0x428774a642a6a27676a4764284327420431082a74287a27674a576a4327473544072a56275424031534043103210))).map Grid.toRows)
private def box17149_12_gram13_run32 : Option (Grid 12) := box17149_12_gram13_run32Rows.map Grid.ofRows
private theorem box17149_12_gram13_run32_eq : (box17149_12_gram13_run0.bind (run row17149Orientation.signs 23 0x428774a642a6a27676a4764284327420431082a74287a27674a576a4327473544072a56275424031534043103210)) = box17149_12_gram13_run32 := by decide +kernel

private theorem box17149_12_gram13_run : box17149_12_gram12_left.bind (run row17149Orientation.signs 55 0x428774a642a6a27676a4764284327420431082a74287a27674a576a4327473544072a56275424031534043103210a8b782a7a276507674a576a4a874ba54b75470544072a56275424031431074a5a25470544072a56275424021214074a5a254705484b2a56274a5a564b254a254) = box17149_12_gram13_run32 :=
  run_from_eq row17149Orientation.signs 32 23 0x428774a642a6a27676a4764284327420431082a74287a27674a576a4327473544072a56275424031534043103210a8b782a7a276507674a576a4a874ba54b75470544072a56275424031431074a5a25470544072a56275424021214074a5a254705484b2a56274a5a564b254a254 box17149_12_gram13_run0_eq (box17149_12_gram13_run32_eq)

def box17149_12_gram13 : Tree 12 := .close 55 0x428774a642a6a27676a4764284327420431082a74287a27674a576a4327473544072a56275424031534043103210a8b782a7a276507674a576a4a874ba54b75470544072a56275424031431074a5a25470544072a56275424021214074a5a254705484b2a56274a5a564b254a254
private theorem box17149_12_gram13_checked : box17149_12_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box17149_12_gram13_run (by decide +kernel)

private def box17149_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram12_right.bind (run row17149Orientation.signs 32 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a53274715470544072a562754273425142403121404310321082a774a5a874a2544072754240312140431074a570544072a562507674a571b476a4a2547054a56274a5a295a564b754))).map Grid.toRows)
private def box17149_12_gram14_run0 : Option (Grid 12) := box17149_12_gram14_run0Rows.map Grid.ofRows
private theorem box17149_12_gram14_run0_eq : (box17149_12_gram12_right.bind (run row17149Orientation.signs 32 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a53274715470544072a562754273425142403121404310321082a774a5a874a2544072754240312140431074a570544072a562507674a571b476a4a2547054a56274a5a295a564b754)) = box17149_12_gram14_run0 := by decide +kernel

private def box17149_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram14_run0.bind (run row17149Orientation.signs 26 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a53274715470544072))).map Grid.toRows)
private def box17149_12_gram14_run32 : Option (Grid 12) := box17149_12_gram14_run32Rows.map Grid.ofRows
private theorem box17149_12_gram14_run32_eq : (box17149_12_gram14_run0.bind (run row17149Orientation.signs 26 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a53274715470544072)) = box17149_12_gram14_run32 := by decide +kernel

private theorem box17149_12_gram14_run : box17149_12_gram12_right.bind (run row17149Orientation.signs 58 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a53274715470544072a562754273425142403121404310321082a774a5a874a2544072754240312140431074a570544072a562507674a571b476a4a2547054a56274a5a295a564b754) = box17149_12_gram14_run32 :=
  run_from_eq row17149Orientation.signs 32 26 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a53274715470544072a562754273425142403121404310321082a774a5a874a2544072754240312140431074a570544072a562507674a571b476a4a2547054a56274a5a295a564b754 box17149_12_gram14_run0_eq (box17149_12_gram14_run32_eq)

def box17149_12_gram14 : Tree 12 := .close 58 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a53274715470544072a562754273425142403121404310321082a774a5a874a2544072754240312140431074a570544072a562507674a571b476a4a2547054a56274a5a295a564b754
private theorem box17149_12_gram14_checked : box17149_12_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram14_run (by decide +kernel)

def box17149_12_gram12 : Tree 12 := .split 6 0x40212140a562a2969265a564 4 5 (37963310762219) box17149_12_gram13 box17149_12_gram14
private theorem box17149_12_gram12_checked : box17149_12_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box17149_12_gram12_run box17149_12_gram12_left_eq box17149_12_gram12_right_eq box17149_12_gram13_checked box17149_12_gram14_checked

def box17149_12_gram6 : Tree 12 := .split 0 0x0 5 6 (144088004474312) box17149_12_gram7 box17149_12_gram12
private theorem box17149_12_gram6_checked : box17149_12_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram6_run box17149_12_gram6_left_eq box17149_12_gram6_right_eq box17149_12_gram7_checked box17149_12_gram12_checked

private theorem box17149_12_gram15_run : box17149_12_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_12_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_12_gram5_right

private def box17149_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram5_right 0 0 5 6 (144088004474312) false).map Grid.toRows)
private def box17149_12_gram15_left : Option (Grid 12) := box17149_12_gram15_leftRows.map Grid.ofRows
private theorem box17149_12_gram15_left_eq : splitChild? row17149Orientation.signs box17149_12_gram5_right 0 0 5 6 (144088004474312) false = box17149_12_gram15_left := by decide +kernel

private def box17149_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram5_right 0 0 5 6 (144088004474312) true).map Grid.toRows)
private def box17149_12_gram15_right : Option (Grid 12) := box17149_12_gram15_rightRows.map Grid.ofRows
private theorem box17149_12_gram15_right_eq : splitChild? row17149Orientation.signs box17149_12_gram5_right 0 0 5 6 (144088004474312) true = box17149_12_gram15_right := by decide +kernel

private def box17149_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram15_left.bind (run row17149Orientation.signs 4 0x3290509692657652))).map Grid.toRows)
private def box17149_12_gram16_run0 : Option (Grid 12) := box17149_12_gram16_run0Rows.map Grid.ofRows
private theorem box17149_12_gram16_run0_eq : (box17149_12_gram15_left.bind (run row17149Orientation.signs 4 0x3290509692657652)) = box17149_12_gram16_run0 := by decide +kernel

private theorem box17149_12_gram16_run : box17149_12_gram15_left.bind (run row17149Orientation.signs 4 0x3290509692657652) = box17149_12_gram16_run0 :=
  box17149_12_gram16_run0_eq

private def box17149_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram16_run0 0 0 4 5 (60713609317741) false).map Grid.toRows)
private def box17149_12_gram16_left : Option (Grid 12) := box17149_12_gram16_leftRows.map Grid.ofRows
private theorem box17149_12_gram16_left_eq : splitChild? row17149Orientation.signs box17149_12_gram16_run0 0 0 4 5 (60713609317741) false = box17149_12_gram16_left := by decide +kernel

private def box17149_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram16_run0 0 0 4 5 (60713609317741) true).map Grid.toRows)
private def box17149_12_gram16_right : Option (Grid 12) := box17149_12_gram16_rightRows.map Grid.ofRows
private theorem box17149_12_gram16_right_eq : splitChild? row17149Orientation.signs box17149_12_gram16_run0 0 0 4 5 (60713609317741) true = box17149_12_gram16_right := by decide +kernel

private def box17149_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram16_left.bind (run row17149Orientation.signs 14 0x4021214074a676a4a294407274a6706576a44021214074a69465a564))).map Grid.toRows)
private def box17149_12_gram17_run0 : Option (Grid 12) := box17149_12_gram17_run0Rows.map Grid.ofRows
private theorem box17149_12_gram17_run0_eq : (box17149_12_gram16_left.bind (run row17149Orientation.signs 14 0x4021214074a676a4a294407274a6706576a44021214074a69465a564)) = box17149_12_gram17_run0 := by decide +kernel

private theorem box17149_12_gram17_run : box17149_12_gram16_left.bind (run row17149Orientation.signs 14 0x4021214074a676a4a294407274a6706576a44021214074a69465a564) = box17149_12_gram17_run0 :=
  box17149_12_gram17_run0_eq

private def box17149_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram17_run0 0 0 5 6 (134155952416548) false).map Grid.toRows)
private def box17149_12_gram17_left : Option (Grid 12) := box17149_12_gram17_leftRows.map Grid.ofRows
private theorem box17149_12_gram17_left_eq : splitChild? row17149Orientation.signs box17149_12_gram17_run0 0 0 5 6 (134155952416548) false = box17149_12_gram17_left := by decide +kernel

private def box17149_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram17_run0 0 0 5 6 (134155952416548) true).map Grid.toRows)
private def box17149_12_gram17_right : Option (Grid 12) := box17149_12_gram17_rightRows.map Grid.ofRows
private theorem box17149_12_gram17_right_eq : splitChild? row17149Orientation.signs box17149_12_gram17_run0 0 0 5 6 (134155952416548) true = box17149_12_gram17_right := by decide +kernel

private def box17149_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram17_left.bind (run row17149Orientation.signs 32 0x428774a6428684b585b476a485a4a85484b286728562864284328271a82132402140743071307310431076a574a576a4327471548672407275627542734251427042403121407130431082a7a27674a5a875706576a4407275424031431074a5a295a564b2544072a56274a6a29592654265706576a47652))).map Grid.toRows)
private def box17149_12_gram18_run0 : Option (Grid 12) := box17149_12_gram18_run0Rows.map Grid.ofRows
private theorem box17149_12_gram18_run0_eq : (box17149_12_gram17_left.bind (run row17149Orientation.signs 32 0x428774a6428684b585b476a485a4a85484b286728562864284328271a82132402140743071307310431076a574a576a4327471548672407275627542734251427042403121407130431082a7a27674a5a875706576a4407275424031431074a5a295a564b2544072a56274a6a29592654265706576a47652)) = box17149_12_gram18_run0 := by decide +kernel

private def box17149_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram18_run0.bind (run row17149Orientation.signs 28 0x428774a6428684b585b476a485a4a85484b286728562864284328271a82132402140743071307310431076a574a576a43274715486724072))).map Grid.toRows)
private def box17149_12_gram18_run32 : Option (Grid 12) := box17149_12_gram18_run32Rows.map Grid.ofRows
private theorem box17149_12_gram18_run32_eq : (box17149_12_gram18_run0.bind (run row17149Orientation.signs 28 0x428774a6428684b585b476a485a4a85484b286728562864284328271a82132402140743071307310431076a574a576a43274715486724072)) = box17149_12_gram18_run32 := by decide +kernel

private theorem box17149_12_gram18_run : box17149_12_gram17_left.bind (run row17149Orientation.signs 60 0x428774a6428684b585b476a485a4a85484b286728562864284328271a82132402140743071307310431076a574a576a4327471548672407275627542734251427042403121407130431082a7a27674a5a875706576a4407275424031431074a5a295a564b2544072a56274a6a29592654265706576a47652) = box17149_12_gram18_run32 :=
  run_from_eq row17149Orientation.signs 32 28 0x428774a6428684b585b476a485a4a85484b286728562864284328271a82132402140743071307310431076a574a576a4327471548672407275627542734251427042403121407130431082a7a27674a5a875706576a4407275424031431074a5a295a564b2544072a56274a6a29592654265706576a47652 box17149_12_gram18_run0_eq (box17149_12_gram18_run32_eq)

def box17149_12_gram18 : Tree 12 := .close 60 0x428774a6428684b585b476a485a4a85484b286728562864284328271a82132402140743071307310431076a574a576a4327471548672407275627542734251427042403121407130431082a7a27674a5a875706576a4407275424031431074a5a295a564b2544072a56274a6a29592654265706576a47652
private theorem box17149_12_gram18_checked : box17149_12_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box17149_12_gram18_run (by decide +kernel)

private def box17149_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram17_right.bind (run row17149Orientation.signs 32 0xb683638286728642b342634284328271427132402140713074204310428774a576a43274b25471544072754251427042843282714031214071304310428774a532747154705440727562734251424031431082a7507674a576a471a4a874a2544072a56240312140431074a5706576a4a25484b24072a562429674a5a29594659265706576a4a564a562))).map Grid.toRows)
private def box17149_12_gram19_run0 : Option (Grid 12) := box17149_12_gram19_run0Rows.map Grid.ofRows
private theorem box17149_12_gram19_run0_eq : (box17149_12_gram17_right.bind (run row17149Orientation.signs 32 0xb683638286728642b342634284328271427132402140713074204310428774a576a43274b25471544072754251427042843282714031214071304310428774a532747154705440727562734251424031431082a7507674a576a471a4a874a2544072a56240312140431074a5706576a4a25484b24072a562429674a5a29594659265706576a4a564a562)) = box17149_12_gram19_run0 := by decide +kernel

private def box17149_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram19_run0.bind (run row17149Orientation.signs 32 0xb683638286728642b342634284328271427132402140713074204310428774a576a43274b25471544072754251427042843282714031214071304310428774a532747154705440727562))).map Grid.toRows)
private def box17149_12_gram19_run32 : Option (Grid 12) := box17149_12_gram19_run32Rows.map Grid.ofRows
private theorem box17149_12_gram19_run32_eq : (box17149_12_gram19_run0.bind (run row17149Orientation.signs 32 0xb683638286728642b342634284328271427132402140713074204310428774a576a43274b25471544072754251427042843282714031214071304310428774a532747154705440727562)) = box17149_12_gram19_run32 := by decide +kernel

private def box17149_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram19_run32.bind (run row17149Orientation.signs 5 0xb683638286728642b342))).map Grid.toRows)
private def box17149_12_gram19_run64 : Option (Grid 12) := box17149_12_gram19_run64Rows.map Grid.ofRows
private theorem box17149_12_gram19_run64_eq : (box17149_12_gram19_run32.bind (run row17149Orientation.signs 5 0xb683638286728642b342)) = box17149_12_gram19_run64 := by decide +kernel

private theorem box17149_12_gram19_run : box17149_12_gram17_right.bind (run row17149Orientation.signs 69 0xb683638286728642b342634284328271427132402140713074204310428774a576a43274b25471544072754251427042843282714031214071304310428774a532747154705440727562734251424031431082a7507674a576a471a4a874a2544072a56240312140431074a5706576a4a25484b24072a562429674a5a29594659265706576a4a564a562) = box17149_12_gram19_run64 :=
  run_from_eq row17149Orientation.signs 32 37 0xb683638286728642b342634284328271427132402140713074204310428774a576a43274b25471544072754251427042843282714031214071304310428774a532747154705440727562734251424031431082a7507674a576a471a4a874a2544072a56240312140431074a5706576a4a25484b24072a562429674a5a29594659265706576a4a564a562 box17149_12_gram19_run0_eq (run_from_eq row17149Orientation.signs 32 5 0xb683638286728642b342634284328271427132402140713074204310428774a576a43274b25471544072754251427042843282714031214071304310428774a532747154705440727562 box17149_12_gram19_run32_eq (box17149_12_gram19_run64_eq))

def box17149_12_gram19 : Tree 12 := .close 69 0xb683638286728642b342634284328271427132402140713074204310428774a576a43274b25471544072754251427042843282714031214071304310428774a532747154705440727562734251424031431082a7507674a576a471a4a874a2544072a56240312140431074a5706576a4a25484b24072a562429674a5a29594659265706576a4a564a562
private theorem box17149_12_gram19_checked : box17149_12_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram19_run (by decide +kernel)

def box17149_12_gram17 : Tree 12 := .split 14 0x4021214074a676a4a294407274a6706576a44021214074a69465a564 5 6 (134155952416548) box17149_12_gram18 box17149_12_gram19
private theorem box17149_12_gram17_checked : box17149_12_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram17_run box17149_12_gram17_left_eq box17149_12_gram17_right_eq box17149_12_gram18_checked box17149_12_gram19_checked

private def box17149_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram16_right.bind (run row17149Orientation.signs 27 0x4031431040724031431074a54072a5624031431074a5a2544072a562706576a471a4a254a56274a5a294a56240219460a2959465a564))).map Grid.toRows)
private def box17149_12_gram20_run0 : Option (Grid 12) := box17149_12_gram20_run0Rows.map Grid.ofRows
private theorem box17149_12_gram20_run0_eq : (box17149_12_gram16_right.bind (run row17149Orientation.signs 27 0x4031431040724031431074a54072a5624031431074a5a2544072a562706576a471a4a254a56274a5a294a56240219460a2959465a564)) = box17149_12_gram20_run0 := by decide +kernel

private theorem box17149_12_gram20_run : box17149_12_gram16_right.bind (run row17149Orientation.signs 27 0x4031431040724031431074a54072a5624031431074a5a2544072a562706576a471a4a254a56274a5a294a56240219460a2959465a564) = box17149_12_gram20_run0 :=
  box17149_12_gram20_run0_eq

private def box17149_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram20_run0 0 0 5 6 (134155952416548) false).map Grid.toRows)
private def box17149_12_gram20_left : Option (Grid 12) := box17149_12_gram20_leftRows.map Grid.ofRows
private theorem box17149_12_gram20_left_eq : splitChild? row17149Orientation.signs box17149_12_gram20_run0 0 0 5 6 (134155952416548) false = box17149_12_gram20_left := by decide +kernel

private def box17149_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram20_run0 0 0 5 6 (134155952416548) true).map Grid.toRows)
private def box17149_12_gram20_right : Option (Grid 12) := box17149_12_gram20_rightRows.map Grid.ofRows
private theorem box17149_12_gram20_right_eq : splitChild? row17149Orientation.signs box17149_12_gram20_run0 0 0 5 6 (134155952416548) true = box17149_12_gram20_right := by decide +kernel

private def box17149_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram20_left.bind (run row17149Orientation.signs 18 0x40724031431074a54072a562756274a5706576a4a294a562946042965096507694659265))).map Grid.toRows)
private def box17149_12_gram21_run0 : Option (Grid 12) := box17149_12_gram21_run0Rows.map Grid.ofRows
private theorem box17149_12_gram21_run0_eq : (box17149_12_gram20_left.bind (run row17149Orientation.signs 18 0x40724031431074a54072a562756274a5706576a4a294a562946042965096507694659265)) = box17149_12_gram21_run0 := by decide +kernel

private theorem box17149_12_gram21_run : box17149_12_gram20_left.bind (run row17149Orientation.signs 18 0x40724031431074a54072a562756274a5706576a4a294a562946042965096507694659265) = box17149_12_gram21_run0 :=
  box17149_12_gram21_run0_eq

private def box17149_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram21_run0 0 0 4 5 (66401183956622) false).map Grid.toRows)
private def box17149_12_gram21_left : Option (Grid 12) := box17149_12_gram21_leftRows.map Grid.ofRows
private theorem box17149_12_gram21_left_eq : splitChild? row17149Orientation.signs box17149_12_gram21_run0 0 0 4 5 (66401183956622) false = box17149_12_gram21_left := by decide +kernel

private def box17149_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram21_run0 0 0 4 5 (66401183956622) true).map Grid.toRows)
private def box17149_12_gram21_right : Option (Grid 12) := box17149_12_gram21_rightRows.map Grid.ofRows
private theorem box17149_12_gram21_right_eq : splitChild? row17149Orientation.signs box17149_12_gram21_run0 0 0 4 5 (66401183956622) true = box17149_12_gram21_right := by decide +kernel

private def box17149_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram21_left.bind (run row17149Orientation.signs 32 0xa57475627642a57151407130742073104287509671547562605251427042843282714031214071304310507674a576a4327471544072a562756273425142704240314310429674a5946576a4a564a254403121404310))).map Grid.toRows)
private def box17149_12_gram22_run0 : Option (Grid 12) := box17149_12_gram22_run0Rows.map Grid.ofRows
private theorem box17149_12_gram22_run0_eq : (box17149_12_gram21_left.bind (run row17149Orientation.signs 32 0xa57475627642a57151407130742073104287509671547562605251427042843282714031214071304310507674a576a4327471544072a562756273425142704240314310429674a5946576a4a564a254403121404310)) = box17149_12_gram22_run0 := by decide +kernel

private def box17149_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram22_run0.bind (run row17149Orientation.signs 11 0xa57475627642a5715140713074207310428750967154))).map Grid.toRows)
private def box17149_12_gram22_run32 : Option (Grid 12) := box17149_12_gram22_run32Rows.map Grid.ofRows
private theorem box17149_12_gram22_run32_eq : (box17149_12_gram22_run0.bind (run row17149Orientation.signs 11 0xa57475627642a5715140713074207310428750967154)) = box17149_12_gram22_run32 := by decide +kernel

private theorem box17149_12_gram22_run : box17149_12_gram21_left.bind (run row17149Orientation.signs 43 0xa57475627642a57151407130742073104287509671547562605251427042843282714031214071304310507674a576a4327471544072a562756273425142704240314310429674a5946576a4a564a254403121404310) = box17149_12_gram22_run32 :=
  run_from_eq row17149Orientation.signs 32 11 0xa57475627642a57151407130742073104287509671547562605251427042843282714031214071304310507674a576a4327471544072a562756273425142704240314310429674a5946576a4a564a254403121404310 box17149_12_gram22_run0_eq (box17149_12_gram22_run32_eq)

def box17149_12_gram22 : Tree 12 := .close 43 0xa57475627642a57151407130742073104287509671547562605251427042843282714031214071304310507674a576a4327471544072a562756273425142704240314310429674a5946576a4a564a254403121404310
private theorem box17149_12_gram22_checked : box17149_12_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box17149_12_gram22_run (by decide +kernel)

private def box17149_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram21_right.bind (run row17149Orientation.signs 32 0xb283824384b2b382b342827132402140713073104310428774a53274b25471544072a56275625142704284328271403121407130431082a7429674a59465a26576a43274a5647154734251427042403121404310))).map Grid.toRows)
private def box17149_12_gram23_run0 : Option (Grid 12) := box17149_12_gram23_run0Rows.map Grid.ofRows
private theorem box17149_12_gram23_run0_eq : (box17149_12_gram21_right.bind (run row17149Orientation.signs 32 0xb283824384b2b382b342827132402140713073104310428774a53274b25471544072a56275625142704284328271403121407130431082a7429674a59465a26576a43274a5647154734251427042403121404310)) = box17149_12_gram23_run0 := by decide +kernel

private def box17149_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram23_run0.bind (run row17149Orientation.signs 10 0xb283824384b2b382b34282713240214071307310))).map Grid.toRows)
private def box17149_12_gram23_run32 : Option (Grid 12) := box17149_12_gram23_run32Rows.map Grid.ofRows
private theorem box17149_12_gram23_run32_eq : (box17149_12_gram23_run0.bind (run row17149Orientation.signs 10 0xb283824384b2b382b34282713240214071307310)) = box17149_12_gram23_run32 := by decide +kernel

private theorem box17149_12_gram23_run : box17149_12_gram21_right.bind (run row17149Orientation.signs 42 0xb283824384b2b382b342827132402140713073104310428774a53274b25471544072a56275625142704284328271403121407130431082a7429674a59465a26576a43274a5647154734251427042403121404310) = box17149_12_gram23_run32 :=
  run_from_eq row17149Orientation.signs 32 10 0xb283824384b2b382b342827132402140713073104310428774a53274b25471544072a56275625142704284328271403121407130431082a7429674a59465a26576a43274a5647154734251427042403121404310 box17149_12_gram23_run0_eq (box17149_12_gram23_run32_eq)

def box17149_12_gram23 : Tree 12 := .close 42 0xb283824384b2b382b342827132402140713073104310428774a53274b25471544072a56275625142704284328271403121407130431082a7429674a59465a26576a43274a5647154734251427042403121404310
private theorem box17149_12_gram23_checked : box17149_12_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram23_run (by decide +kernel)

def box17149_12_gram21 : Tree 12 := .split 18 0x40724031431074a54072a562756274a5706576a4a294a562946042965096507694659265 4 5 (66401183956622) box17149_12_gram22 box17149_12_gram23
private theorem box17149_12_gram21_checked : box17149_12_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram21_run box17149_12_gram21_left_eq box17149_12_gram21_right_eq box17149_12_gram22_checked box17149_12_gram23_checked

private def box17149_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram20_right.bind (run row17149Orientation.signs 26 0x76a476427420428774a54072a5628432827121407120431082a7429674a571a59465a26592653274a56473425142403121404310))).map Grid.toRows)
private def box17149_12_gram24_run0 : Option (Grid 12) := box17149_12_gram24_run0Rows.map Grid.ofRows
private theorem box17149_12_gram24_run0_eq : (box17149_12_gram20_right.bind (run row17149Orientation.signs 26 0x76a476427420428774a54072a5628432827121407120431082a7429674a571a59465a26592653274a56473425142403121404310)) = box17149_12_gram24_run0 := by decide +kernel

private theorem box17149_12_gram24_run : box17149_12_gram20_right.bind (run row17149Orientation.signs 26 0x76a476427420428774a54072a5628432827121407120431082a7429674a571a59465a26592653274a56473425142403121404310) = box17149_12_gram24_run0 :=
  box17149_12_gram24_run0_eq

def box17149_12_gram24 : Tree 12 := .close 26 0x76a476427420428774a54072a5628432827121407120431082a7429674a571a59465a26592653274a56473425142403121404310
private theorem box17149_12_gram24_checked : box17149_12_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram24_run (by decide +kernel)

def box17149_12_gram20 : Tree 12 := .split 27 0x4031431040724031431074a54072a5624031431074a5a2544072a562706576a471a4a254a56274a5a294a56240219460a2959465a564 5 6 (134155952416548) box17149_12_gram21 box17149_12_gram24
private theorem box17149_12_gram20_checked : box17149_12_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box17149_12_gram20_run box17149_12_gram20_left_eq box17149_12_gram20_right_eq box17149_12_gram21_checked box17149_12_gram24_checked

def box17149_12_gram16 : Tree 12 := .split 4 0x3290509692657652 4 5 (60713609317741) box17149_12_gram17 box17149_12_gram20
private theorem box17149_12_gram16_checked : box17149_12_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram16_run box17149_12_gram16_left_eq box17149_12_gram16_right_eq box17149_12_gram17_checked box17149_12_gram20_checked

private def box17149_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram15_right.bind (run row17149Orientation.signs 32 0x76a476427420428784328271403121407120431032747154407273425142403121404310321082a774a5a8744072a56240312140431070544072507674a576a471a4a2547054a56274a5a254a5625042402121404296a29594659265a564))).map Grid.toRows)
private def box17149_12_gram25_run0 : Option (Grid 12) := box17149_12_gram25_run0Rows.map Grid.ofRows
private theorem box17149_12_gram25_run0_eq : (box17149_12_gram15_right.bind (run row17149Orientation.signs 32 0x76a476427420428784328271403121407120431032747154407273425142403121404310321082a774a5a8744072a56240312140431070544072507674a576a471a4a2547054a56274a5a254a5625042402121404296a29594659265a564)) = box17149_12_gram25_run0 := by decide +kernel

private def box17149_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram25_run0.bind (run row17149Orientation.signs 15 0x76a476427420428784328271403121407120431032747154407273425142))).map Grid.toRows)
private def box17149_12_gram25_run32 : Option (Grid 12) := box17149_12_gram25_run32Rows.map Grid.ofRows
private theorem box17149_12_gram25_run32_eq : (box17149_12_gram25_run0.bind (run row17149Orientation.signs 15 0x76a476427420428784328271403121407120431032747154407273425142)) = box17149_12_gram25_run32 := by decide +kernel

private theorem box17149_12_gram25_run : box17149_12_gram15_right.bind (run row17149Orientation.signs 47 0x76a476427420428784328271403121407120431032747154407273425142403121404310321082a774a5a8744072a56240312140431070544072507674a576a471a4a2547054a56274a5a254a5625042402121404296a29594659265a564) = box17149_12_gram25_run32 :=
  run_from_eq row17149Orientation.signs 32 15 0x76a476427420428784328271403121407120431032747154407273425142403121404310321082a774a5a8744072a56240312140431070544072507674a576a471a4a2547054a56274a5a254a5625042402121404296a29594659265a564 box17149_12_gram25_run0_eq (box17149_12_gram25_run32_eq)

def box17149_12_gram25 : Tree 12 := .close 47 0x76a476427420428784328271403121407120431032747154407273425142403121404310321082a774a5a8744072a56240312140431070544072507674a576a471a4a2547054a56274a5a254a5625042402121404296a29594659265a564
private theorem box17149_12_gram25_checked : box17149_12_gram25.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram25_run (by decide +kernel)

def box17149_12_gram15 : Tree 12 := .split 0 0x0 5 6 (144088004474312) box17149_12_gram16 box17149_12_gram25
private theorem box17149_12_gram15_checked : box17149_12_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_12_gram15_run box17149_12_gram15_left_eq box17149_12_gram15_right_eq box17149_12_gram16_checked box17149_12_gram25_checked

def box17149_12_gram5 : Tree 12 := .split 1 0x5096 4 5 (49338460039980) box17149_12_gram6 box17149_12_gram15
private theorem box17149_12_gram5_checked : box17149_12_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram5_run box17149_12_gram5_left_eq box17149_12_gram5_right_eq box17149_12_gram6_checked box17149_12_gram15_checked

private theorem box17149_12_gram26_run : box17149_12_gram4_right.bind (run row17149Orientation.signs 0 0x0) = box17149_12_gram4_right :=
  run_from_zero row17149Orientation.signs 0 box17149_12_gram4_right

private def box17149_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram4_right 0 0 4 5 (47317362099274) false).map Grid.toRows)
private def box17149_12_gram26_left : Option (Grid 12) := box17149_12_gram26_leftRows.map Grid.ofRows
private theorem box17149_12_gram26_left_eq : splitChild? row17149Orientation.signs box17149_12_gram4_right 0 0 4 5 (47317362099274) false = box17149_12_gram26_left := by decide +kernel

private def box17149_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram4_right 0 0 4 5 (47317362099274) true).map Grid.toRows)
private def box17149_12_gram26_right : Option (Grid 12) := box17149_12_gram26_rightRows.map Grid.ofRows
private theorem box17149_12_gram26_right_eq : splitChild? row17149Orientation.signs box17149_12_gram4_right 0 0 4 5 (47317362099274) true = box17149_12_gram26_right := by decide +kernel

private def box17149_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram26_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_12_gram27_run0 : Option (Grid 12) := box17149_12_gram27_run0Rows.map Grid.ofRows
private theorem box17149_12_gram27_run0_eq : (box17149_12_gram26_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_12_gram27_run0 := by decide +kernel

private theorem box17149_12_gram27_run : box17149_12_gram26_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_12_gram27_run0 :=
  box17149_12_gram27_run0_eq

private def box17149_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram27_run0 0 0 5 6 (183816212705366) false).map Grid.toRows)
private def box17149_12_gram27_left : Option (Grid 12) := box17149_12_gram27_leftRows.map Grid.ofRows
private theorem box17149_12_gram27_left_eq : splitChild? row17149Orientation.signs box17149_12_gram27_run0 0 0 5 6 (183816212705366) false = box17149_12_gram27_left := by decide +kernel

private def box17149_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram27_run0 0 0 5 6 (183816212705366) true).map Grid.toRows)
private def box17149_12_gram27_right : Option (Grid 12) := box17149_12_gram27_rightRows.map Grid.ofRows
private theorem box17149_12_gram27_right_eq : splitChild? row17149Orientation.signs box17149_12_gram27_run0 0 0 5 6 (183816212705366) true = box17149_12_gram27_right := by decide +kernel

private def box17149_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram27_left.bind (run row17149Orientation.signs 32 0x7052504275a1427170314031742151402140713073104310428774a55064715470544072756276425142504240312140431051a9428774a576a470544072a56275427342514240314310321082a774a5a874a25470544072a562754274a5a2547054a5624021214074a571a4a29484b2a56294624021214042965096b295a295b96594659265))).map Grid.toRows)
private def box17149_12_gram28_run0 : Option (Grid 12) := box17149_12_gram28_run0Rows.map Grid.ofRows
private theorem box17149_12_gram28_run0_eq : (box17149_12_gram27_left.bind (run row17149Orientation.signs 32 0x7052504275a1427170314031742151402140713073104310428774a55064715470544072756276425142504240312140431051a9428774a576a470544072a56275427342514240314310321082a774a5a874a25470544072a562754274a5a2547054a5624021214074a571a4a29484b2a56294624021214042965096b295a295b96594659265)) = box17149_12_gram28_run0 := by decide +kernel

private def box17149_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram28_run0.bind (run row17149Orientation.signs 32 0x7052504275a1427170314031742151402140713073104310428774a55064715470544072756276425142504240312140431051a9428774a576a470544072a562754273425142))).map Grid.toRows)
private def box17149_12_gram28_run32 : Option (Grid 12) := box17149_12_gram28_run32Rows.map Grid.ofRows
private theorem box17149_12_gram28_run32_eq : (box17149_12_gram28_run0.bind (run row17149Orientation.signs 32 0x7052504275a1427170314031742151402140713073104310428774a55064715470544072756276425142504240312140431051a9428774a576a470544072a562754273425142)) = box17149_12_gram28_run32 := by decide +kernel

private def box17149_12_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram28_run32.bind (run row17149Orientation.signs 3 0x7052504275a1))).map Grid.toRows)
private def box17149_12_gram28_run64 : Option (Grid 12) := box17149_12_gram28_run64Rows.map Grid.ofRows
private theorem box17149_12_gram28_run64_eq : (box17149_12_gram28_run32.bind (run row17149Orientation.signs 3 0x7052504275a1)) = box17149_12_gram28_run64 := by decide +kernel

private theorem box17149_12_gram28_run : box17149_12_gram27_left.bind (run row17149Orientation.signs 67 0x7052504275a1427170314031742151402140713073104310428774a55064715470544072756276425142504240312140431051a9428774a576a470544072a56275427342514240314310321082a774a5a874a25470544072a562754274a5a2547054a5624021214074a571a4a29484b2a56294624021214042965096b295a295b96594659265) = box17149_12_gram28_run64 :=
  run_from_eq row17149Orientation.signs 32 35 0x7052504275a1427170314031742151402140713073104310428774a55064715470544072756276425142504240312140431051a9428774a576a470544072a56275427342514240314310321082a774a5a874a25470544072a562754274a5a2547054a5624021214074a571a4a29484b2a56294624021214042965096b295a295b96594659265 box17149_12_gram28_run0_eq (run_from_eq row17149Orientation.signs 32 3 0x7052504275a1427170314031742151402140713073104310428774a55064715470544072756276425142504240312140431051a9428774a576a470544072a562754273425142 box17149_12_gram28_run32_eq (box17149_12_gram28_run64_eq))

def box17149_12_gram28 : Tree 12 := .close 67 0x7052504275a1427170314031742151402140713073104310428774a55064715470544072756276425142504240312140431051a9428774a576a470544072a56275427342514240314310321082a774a5a874a25470544072a562754274a5a2547054a5624021214074a571a4a29484b2a56294624021214042965096b295a295b96594659265
private theorem box17149_12_gram28_checked : box17149_12_gram28.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box17149_12_gram28_run (by decide +kernel)

private def box17149_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram27_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_12_gram29_run0 : Option (Grid 12) := box17149_12_gram29_run0Rows.map Grid.ofRows
private theorem box17149_12_gram29_run0_eq : (box17149_12_gram27_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_12_gram29_run0 := by decide +kernel

private theorem box17149_12_gram29_run : box17149_12_gram27_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_12_gram29_run0 :=
  box17149_12_gram29_run0_eq

def box17149_12_gram29 : Tree 12 := .close 1 0x6054
private theorem box17149_12_gram29_checked : box17149_12_gram29.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram29_run (by decide +kernel)

def box17149_12_gram27 : Tree 12 := .split 1 0xa564 5 6 (183816212705366) box17149_12_gram28 box17149_12_gram29
private theorem box17149_12_gram27_checked : box17149_12_gram27.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram27_run box17149_12_gram27_left_eq box17149_12_gram27_right_eq box17149_12_gram28_checked box17149_12_gram29_checked

private def box17149_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram26_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_12_gram30_run0 : Option (Grid 12) := box17149_12_gram30_run0Rows.map Grid.ofRows
private theorem box17149_12_gram30_run0_eq : (box17149_12_gram26_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_12_gram30_run0 := by decide +kernel

private theorem box17149_12_gram30_run : box17149_12_gram26_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_12_gram30_run0 :=
  box17149_12_gram30_run0_eq

def box17149_12_gram30 : Tree 12 := .close 1 0x6054
private theorem box17149_12_gram30_checked : box17149_12_gram30.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram30_run (by decide +kernel)

def box17149_12_gram26 : Tree 12 := .split 0 0x0 4 5 (47317362099274) box17149_12_gram27 box17149_12_gram30
private theorem box17149_12_gram26_checked : box17149_12_gram26.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_12_gram26_run box17149_12_gram26_left_eq box17149_12_gram26_right_eq box17149_12_gram27_checked box17149_12_gram30_checked

def box17149_12_gram4 : Tree 12 := .split 0 0x0 5 6 (163952108589839) box17149_12_gram5 box17149_12_gram26
private theorem box17149_12_gram4_checked : box17149_12_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram4_run box17149_12_gram4_left_eq box17149_12_gram4_right_eq box17149_12_gram5_checked box17149_12_gram26_checked

private def box17149_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram3_right.bind (run row17149Orientation.signs 1 0x5142))).map Grid.toRows)
private def box17149_12_gram31_run0 : Option (Grid 12) := box17149_12_gram31_run0Rows.map Grid.ofRows
private theorem box17149_12_gram31_run0_eq : (box17149_12_gram3_right.bind (run row17149Orientation.signs 1 0x5142)) = box17149_12_gram31_run0 := by decide +kernel

private theorem box17149_12_gram31_run : box17149_12_gram3_right.bind (run row17149Orientation.signs 1 0x5142) = box17149_12_gram31_run0 :=
  box17149_12_gram31_run0_eq

private def box17149_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram31_run0 0 0 4 5 (94839057151026) false).map Grid.toRows)
private def box17149_12_gram31_left : Option (Grid 12) := box17149_12_gram31_leftRows.map Grid.ofRows
private theorem box17149_12_gram31_left_eq : splitChild? row17149Orientation.signs box17149_12_gram31_run0 0 0 4 5 (94839057151026) false = box17149_12_gram31_left := by decide +kernel

private def box17149_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram31_run0 0 0 4 5 (94839057151026) true).map Grid.toRows)
private def box17149_12_gram31_right : Option (Grid 12) := box17149_12_gram31_rightRows.map Grid.ofRows
private theorem box17149_12_gram31_right_eq : splitChild? row17149Orientation.signs box17149_12_gram31_run0 0 0 4 5 (94839057151026) true = box17149_12_gram31_right := by decide +kernel

private theorem box17149_12_gram32_run : box17149_12_gram31_left.bind (run row17149Orientation.signs 0 0x0) = box17149_12_gram31_left :=
  run_from_zero row17149Orientation.signs 0 box17149_12_gram31_left

private def box17149_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram31_left 0 0 5 6 (146854868168025) false).map Grid.toRows)
private def box17149_12_gram32_left : Option (Grid 12) := box17149_12_gram32_leftRows.map Grid.ofRows
private theorem box17149_12_gram32_left_eq : splitChild? row17149Orientation.signs box17149_12_gram31_left 0 0 5 6 (146854868168025) false = box17149_12_gram32_left := by decide +kernel

private def box17149_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram31_left 0 0 5 6 (146854868168025) true).map Grid.toRows)
private def box17149_12_gram32_right : Option (Grid 12) := box17149_12_gram32_rightRows.map Grid.ofRows
private theorem box17149_12_gram32_right_eq : splitChild? row17149Orientation.signs box17149_12_gram31_left 0 0 5 6 (146854868168025) true = box17149_12_gram32_right := by decide +kernel

private def box17149_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram32_left.bind (run row17149Orientation.signs 23 0xa294a0949143403194604310a07240724021214074a5706576a471a4a56274a5a294a5625096a29594659265a564))).map Grid.toRows)
private def box17149_12_gram33_run0 : Option (Grid 12) := box17149_12_gram33_run0Rows.map Grid.ofRows
private theorem box17149_12_gram33_run0_eq : (box17149_12_gram32_left.bind (run row17149Orientation.signs 23 0xa294a0949143403194604310a07240724021214074a5706576a471a4a56274a5a294a5625096a29594659265a564)) = box17149_12_gram33_run0 := by decide +kernel

private theorem box17149_12_gram33_run : box17149_12_gram32_left.bind (run row17149Orientation.signs 23 0xa294a0949143403194604310a07240724021214074a5706576a471a4a56274a5a294a5625096a29594659265a564) = box17149_12_gram33_run0 :=
  box17149_12_gram33_run0_eq

private def box17149_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram33_run0 0 0 4 5 (83463907873264) false).map Grid.toRows)
private def box17149_12_gram33_left : Option (Grid 12) := box17149_12_gram33_leftRows.map Grid.ofRows
private theorem box17149_12_gram33_left_eq : splitChild? row17149Orientation.signs box17149_12_gram33_run0 0 0 4 5 (83463907873264) false = box17149_12_gram33_left := by decide +kernel

private def box17149_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram33_run0 0 0 4 5 (83463907873264) true).map Grid.toRows)
private def box17149_12_gram33_right : Option (Grid 12) := box17149_12_gram33_rightRows.map Grid.ofRows
private theorem box17149_12_gram33_right_eq : splitChild? row17149Orientation.signs box17149_12_gram33_run0 0 0 4 5 (83463907873264) true = box17149_12_gram33_right := by decide +kernel

private def box17149_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram33_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a47642843282712140713074204310428774a532747154704340727562734284328271403121407120431051a982a774a576a4a874327471544072a5627342403191a021404310321051a974a5a564a254a072a562403191a021404310))).map Grid.toRows)
private def box17149_12_gram34_run0 : Option (Grid 12) := box17149_12_gram34_run0Rows.map Grid.ofRows
private theorem box17149_12_gram34_run0_eq : (box17149_12_gram33_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a47642843282712140713074204310428774a532747154704340727562734284328271403121407120431051a982a774a576a4a874327471544072a5627342403191a021404310321051a974a5a564a254a072a562403191a021404310)) = box17149_12_gram34_run0 := by decide +kernel

private def box17149_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram34_run0.bind (run row17149Orientation.signs 19 0x428774a642a6a27676a47642843282712140713074204310428774a532747154704340727562))).map Grid.toRows)
private def box17149_12_gram34_run32 : Option (Grid 12) := box17149_12_gram34_run32Rows.map Grid.ofRows
private theorem box17149_12_gram34_run32_eq : (box17149_12_gram34_run0.bind (run row17149Orientation.signs 19 0x428774a642a6a27676a47642843282712140713074204310428774a532747154704340727562)) = box17149_12_gram34_run32 := by decide +kernel

private theorem box17149_12_gram34_run : box17149_12_gram33_left.bind (run row17149Orientation.signs 51 0x428774a642a6a27676a47642843282712140713074204310428774a532747154704340727562734284328271403121407120431051a982a774a576a4a874327471544072a5627342403191a021404310321051a974a5a564a254a072a562403191a021404310) = box17149_12_gram34_run32 :=
  run_from_eq row17149Orientation.signs 32 19 0x428774a642a6a27676a47642843282712140713074204310428774a532747154704340727562734284328271403121407120431051a982a774a576a4a874327471544072a5627342403191a021404310321051a974a5a564a254a072a562403191a021404310 box17149_12_gram34_run0_eq (box17149_12_gram34_run32_eq)

def box17149_12_gram34 : Tree 12 := .close 51 0x428774a642a6a27676a47642843282712140713074204310428774a532747154704340727562734284328271403121407120431051a982a774a576a4a874327471544072a5627342403191a021404310321051a974a5a564a254a072a562403191a021404310
private theorem box17149_12_gram34_checked : box17149_12_gram34.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box17149_12_gram34_run (by decide +kernel)

private def box17149_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram33_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_12_gram35_run0 : Option (Grid 12) := box17149_12_gram35_run0Rows.map Grid.ofRows
private theorem box17149_12_gram35_run0_eq : (box17149_12_gram33_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_12_gram35_run0 := by decide +kernel

private theorem box17149_12_gram35_run : box17149_12_gram33_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_12_gram35_run0 :=
  box17149_12_gram35_run0_eq

def box17149_12_gram35 : Tree 12 := .close 1 0x6054
private theorem box17149_12_gram35_checked : box17149_12_gram35.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram35_run (by decide +kernel)

def box17149_12_gram33 : Tree 12 := .split 23 0xa294a0949143403194604310a07240724021214074a5706576a471a4a56274a5a294a5625096a29594659265a564 4 5 (83463907873264) box17149_12_gram34 box17149_12_gram35
private theorem box17149_12_gram33_checked : box17149_12_gram33.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram33_run box17149_12_gram33_left_eq box17149_12_gram33_right_eq box17149_12_gram34_checked box17149_12_gram35_checked

private def box17149_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram32_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_12_gram36_run0 : Option (Grid 12) := box17149_12_gram36_run0Rows.map Grid.ofRows
private theorem box17149_12_gram36_run0_eq : (box17149_12_gram32_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_12_gram36_run0 := by decide +kernel

private theorem box17149_12_gram36_run : box17149_12_gram32_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_12_gram36_run0 :=
  box17149_12_gram36_run0_eq

def box17149_12_gram36 : Tree 12 := .close 1 0x6054
private theorem box17149_12_gram36_checked : box17149_12_gram36.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram36_run (by decide +kernel)

def box17149_12_gram32 : Tree 12 := .split 0 0x0 5 6 (146854868168025) box17149_12_gram33 box17149_12_gram36
private theorem box17149_12_gram32_checked : box17149_12_gram32.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram32_run box17149_12_gram32_left_eq box17149_12_gram32_right_eq box17149_12_gram33_checked box17149_12_gram36_checked

private def box17149_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram31_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_12_gram37_run0 : Option (Grid 12) := box17149_12_gram37_run0Rows.map Grid.ofRows
private theorem box17149_12_gram37_run0_eq : (box17149_12_gram31_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_12_gram37_run0 := by decide +kernel

private theorem box17149_12_gram37_run : box17149_12_gram31_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_12_gram37_run0 :=
  box17149_12_gram37_run0_eq

def box17149_12_gram37 : Tree 12 := .close 1 0x6054
private theorem box17149_12_gram37_checked : box17149_12_gram37.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box17149_12_gram37_run (by decide +kernel)

def box17149_12_gram31 : Tree 12 := .split 1 0x5142 4 5 (94839057151026) box17149_12_gram32 box17149_12_gram37
private theorem box17149_12_gram31_checked : box17149_12_gram31.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_12_gram31_run box17149_12_gram31_left_eq box17149_12_gram31_right_eq box17149_12_gram32_checked box17149_12_gram37_checked

def box17149_12_gram3 : Tree 12 := .split 0 0x0 4 5 (72088758595503) box17149_12_gram4 box17149_12_gram31
theorem box17149_12_gram3_checked : box17149_12_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_12_gram3_run box17149_12_gram3_left_eq box17149_12_gram3_right_eq box17149_12_gram4_checked box17149_12_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
