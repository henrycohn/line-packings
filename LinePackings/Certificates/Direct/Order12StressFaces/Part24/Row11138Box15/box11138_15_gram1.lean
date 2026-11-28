module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box15.Bounds

/-! # Gram checks for row 11138 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11138_15_gram1_run : box11138_15_gram0_left.bind (run row11138Orientation.signs 0 0x0) = box11138_15_gram0_left :=
  run_from_zero row11138Orientation.signs 0 box11138_15_gram0_left

private def box11138_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram0_left 0 0 3 4 (70083913581737) false).map Grid.toRows)
private def box11138_15_gram1_left : Option (Grid 12) := box11138_15_gram1_leftRows.map Grid.ofRows
private theorem box11138_15_gram1_left_eq : splitChild? row11138Orientation.signs box11138_15_gram0_left 0 0 3 4 (70083913581737) false = box11138_15_gram1_left := by decide +kernel

private def box11138_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram0_left 0 0 3 4 (70083913581737) true).map Grid.toRows)
private def box11138_15_gram1_right : Option (Grid 12) := box11138_15_gram1_rightRows.map Grid.ofRows
private theorem box11138_15_gram1_right_eq : splitChild? row11138Orientation.signs box11138_15_gram0_left 0 0 3 4 (70083913581737) true = box11138_15_gram1_right := by decide +kernel

private theorem box11138_15_gram2_run : box11138_15_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_15_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_15_gram1_left

private def box11138_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram1_left 0 0 4 7 (-171636254431094) false).map Grid.toRows)
private def box11138_15_gram2_left : Option (Grid 12) := box11138_15_gram2_leftRows.map Grid.ofRows
private theorem box11138_15_gram2_left_eq : splitChild? row11138Orientation.signs box11138_15_gram1_left 0 0 4 7 (-171636254431094) false = box11138_15_gram2_left := by decide +kernel

private def box11138_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram1_left 0 0 4 7 (-171636254431094) true).map Grid.toRows)
private def box11138_15_gram2_right : Option (Grid 12) := box11138_15_gram2_rightRows.map Grid.ofRows
private theorem box11138_15_gram2_right_eq : splitChild? row11138Orientation.signs box11138_15_gram1_left 0 0 4 7 (-171636254431094) true = box11138_15_gram2_right := by decide +kernel

private def box11138_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram2_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_15_gram3_run0 : Option (Grid 12) := box11138_15_gram3_run0Rows.map Grid.ofRows
private theorem box11138_15_gram3_run0_eq : (box11138_15_gram2_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_15_gram3_run0 := by decide +kernel

private theorem box11138_15_gram3_run : box11138_15_gram2_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_15_gram3_run0 :=
  box11138_15_gram3_run0_eq

def box11138_15_gram3 : Tree 12 := .close 1 0x7041
private theorem box11138_15_gram3_checked : box11138_15_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram3_run (by decide +kernel)

private theorem box11138_15_gram4_run : box11138_15_gram2_right.bind (run row11138Orientation.signs 0 0x0) = box11138_15_gram2_right :=
  run_from_zero row11138Orientation.signs 0 box11138_15_gram2_right

private def box11138_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram2_right 0 0 3 4 (49980142767669) false).map Grid.toRows)
private def box11138_15_gram4_left : Option (Grid 12) := box11138_15_gram4_leftRows.map Grid.ofRows
private theorem box11138_15_gram4_left_eq : splitChild? row11138Orientation.signs box11138_15_gram2_right 0 0 3 4 (49980142767669) false = box11138_15_gram4_left := by decide +kernel

private def box11138_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram2_right 0 0 3 4 (49980142767669) true).map Grid.toRows)
private def box11138_15_gram4_right : Option (Grid 12) := box11138_15_gram4_rightRows.map Grid.ofRows
private theorem box11138_15_gram4_right_eq : splitChild? row11138Orientation.signs box11138_15_gram2_right 0 0 3 4 (49980142767669) true = box11138_15_gram4_right := by decide +kernel

private def box11138_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram4_left.bind (run row11138Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11138_15_gram5_run0 : Option (Grid 12) := box11138_15_gram5_run0Rows.map Grid.ofRows
private theorem box11138_15_gram5_run0_eq : (box11138_15_gram4_left.bind (run row11138Orientation.signs 2 0x32102140)) = box11138_15_gram5_run0 := by decide +kernel

private theorem box11138_15_gram5_run : box11138_15_gram4_left.bind (run row11138Orientation.signs 2 0x32102140) = box11138_15_gram5_run0 :=
  box11138_15_gram5_run0_eq

private def box11138_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram5_run0 0 0 4 7 (-152604952821921) false).map Grid.toRows)
private def box11138_15_gram5_left : Option (Grid 12) := box11138_15_gram5_leftRows.map Grid.ofRows
private theorem box11138_15_gram5_left_eq : splitChild? row11138Orientation.signs box11138_15_gram5_run0 0 0 4 7 (-152604952821921) false = box11138_15_gram5_left := by decide +kernel

private def box11138_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram5_run0 0 0 4 7 (-152604952821921) true).map Grid.toRows)
private def box11138_15_gram5_right : Option (Grid 12) := box11138_15_gram5_rightRows.map Grid.ofRows
private theorem box11138_15_gram5_right_eq : splitChild? row11138Orientation.signs box11138_15_gram5_run0 0 0 4 7 (-152604952821921) true = box11138_15_gram5_right := by decide +kernel

private def box11138_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram5_left.bind (run row11138Orientation.signs 17 0xb39898a7a84384b998a7a84384a7a9649364a86363a76394a6749374917497648473))).map Grid.toRows)
private def box11138_15_gram6_run0 : Option (Grid 12) := box11138_15_gram6_run0Rows.map Grid.ofRows
private theorem box11138_15_gram6_run0_eq : (box11138_15_gram5_left.bind (run row11138Orientation.signs 17 0xb39898a7a84384b998a7a84384a7a9649364a86363a76394a6749374917497648473)) = box11138_15_gram6_run0 := by decide +kernel

private theorem box11138_15_gram6_run : box11138_15_gram5_left.bind (run row11138Orientation.signs 17 0xb39898a7a84384b998a7a84384a7a9649364a86363a76394a6749374917497648473) = box11138_15_gram6_run0 :=
  box11138_15_gram6_run0_eq

private def box11138_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram6_run0 0 0 3 4 (39928257360635) false).map Grid.toRows)
private def box11138_15_gram6_left : Option (Grid 12) := box11138_15_gram6_leftRows.map Grid.ofRows
private theorem box11138_15_gram6_left_eq : splitChild? row11138Orientation.signs box11138_15_gram6_run0 0 0 3 4 (39928257360635) false = box11138_15_gram6_left := by decide +kernel

private def box11138_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram6_run0 0 0 3 4 (39928257360635) true).map Grid.toRows)
private def box11138_15_gram6_right : Option (Grid 12) := box11138_15_gram6_rightRows.map Grid.ofRows
private theorem box11138_15_gram6_right_eq : splitChild? row11138Orientation.signs box11138_15_gram6_run0 0 0 3 4 (39928257360635) true = box11138_15_gram6_right := by decide +kernel

private def box11138_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram6_left.bind (run row11138Orientation.signs 2 0x21404031))).map Grid.toRows)
private def box11138_15_gram7_run0 : Option (Grid 12) := box11138_15_gram7_run0Rows.map Grid.ofRows
private theorem box11138_15_gram7_run0_eq : (box11138_15_gram6_left.bind (run row11138Orientation.signs 2 0x21404031)) = box11138_15_gram7_run0 := by decide +kernel

private theorem box11138_15_gram7_run : box11138_15_gram6_left.bind (run row11138Orientation.signs 2 0x21404031) = box11138_15_gram7_run0 :=
  box11138_15_gram7_run0_eq

private def box11138_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram7_run0 0 0 4 7 (-162120603626508) false).map Grid.toRows)
private def box11138_15_gram7_left : Option (Grid 12) := box11138_15_gram7_leftRows.map Grid.ofRows
private theorem box11138_15_gram7_left_eq : splitChild? row11138Orientation.signs box11138_15_gram7_run0 0 0 4 7 (-162120603626508) false = box11138_15_gram7_left := by decide +kernel

private def box11138_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram7_run0 0 0 4 7 (-162120603626508) true).map Grid.toRows)
private def box11138_15_gram7_right : Option (Grid 12) := box11138_15_gram7_rightRows.map Grid.ofRows
private theorem box11138_15_gram7_right_eq : splitChild? row11138Orientation.signs box11138_15_gram7_run0 0 0 4 7 (-162120603626508) true = box11138_15_gram7_right := by decide +kernel

private def box11138_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram7_left.bind (run row11138Orientation.signs 32 0x403232414231403142302130321043b993b898a7427632b4b394b3849374a8649764b4937483b243726132402130321084b998a793a7427632b4b394b384a964b493726184b9b39898a793a76194b384a974a874a674a37493749174976484737143))).map Grid.toRows)
private def box11138_15_gram8_run0 : Option (Grid 12) := box11138_15_gram8_run0Rows.map Grid.ofRows
private theorem box11138_15_gram8_run0_eq : (box11138_15_gram7_left.bind (run row11138Orientation.signs 32 0x403232414231403142302130321043b993b898a7427632b4b394b3849374a8649764b4937483b243726132402130321084b998a793a7427632b4b394b384a964b493726184b9b39898a793a76194b384a974a874a674a37493749174976484737143)) = box11138_15_gram8_run0 := by decide +kernel

private def box11138_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram8_run0.bind (run row11138Orientation.signs 17 0x403232414231403142302130321043b993b898a7427632b4b394b3849374a8649764))).map Grid.toRows)
private def box11138_15_gram8_run32 : Option (Grid 12) := box11138_15_gram8_run32Rows.map Grid.ofRows
private theorem box11138_15_gram8_run32_eq : (box11138_15_gram8_run0.bind (run row11138Orientation.signs 17 0x403232414231403142302130321043b993b898a7427632b4b394b3849374a8649764)) = box11138_15_gram8_run32 := by decide +kernel

private theorem box11138_15_gram8_run : box11138_15_gram7_left.bind (run row11138Orientation.signs 49 0x403232414231403142302130321043b993b898a7427632b4b394b3849374a8649764b4937483b243726132402130321084b998a793a7427632b4b394b384a964b493726184b9b39898a793a76194b384a974a874a674a37493749174976484737143) = box11138_15_gram8_run32 :=
  run_from_eq row11138Orientation.signs 32 17 0x403232414231403142302130321043b993b898a7427632b4b394b3849374a8649764b4937483b243726132402130321084b998a793a7427632b4b394b384a964b493726184b9b39898a793a76194b384a974a874a674a37493749174976484737143 box11138_15_gram8_run0_eq (box11138_15_gram8_run32_eq)

def box11138_15_gram8 : Tree 12 := .close 49 0x403232414231403142302130321043b993b898a7427632b4b394b3849374a8649764b4937483b243726132402130321084b998a793a7427632b4b394b384a964b493726184b9b39898a793a76194b384a974a874a674a37493749174976484737143
private theorem box11138_15_gram8_checked : box11138_15_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram8_run (by decide +kernel)

private def box11138_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram7_right.bind (run row11138Orientation.signs 32 0x42b8b2a5ba93b493a2438243b342321084b998a793a7a38782b4b384a864b493b24382432130321084b998a732b4b384a864b493b24384b998a793a7a387b384a864b493a84384b9b39898a7a964936463a7a67493749764))).map Grid.toRows)
private def box11138_15_gram9_run0 : Option (Grid 12) := box11138_15_gram9_run0Rows.map Grid.ofRows
private theorem box11138_15_gram9_run0_eq : (box11138_15_gram7_right.bind (run row11138Orientation.signs 32 0x42b8b2a5ba93b493a2438243b342321084b998a793a7a38782b4b384a864b493b24382432130321084b998a732b4b384a864b493b24384b998a793a7a387b384a864b493a84384b9b39898a7a964936463a7a67493749764)) = box11138_15_gram9_run0 := by decide +kernel

private def box11138_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram9_run0.bind (run row11138Orientation.signs 12 0x42b8b2a5ba93b493a2438243b342321084b998a793a7a387))).map Grid.toRows)
private def box11138_15_gram9_run32 : Option (Grid 12) := box11138_15_gram9_run32Rows.map Grid.ofRows
private theorem box11138_15_gram9_run32_eq : (box11138_15_gram9_run0.bind (run row11138Orientation.signs 12 0x42b8b2a5ba93b493a2438243b342321084b998a793a7a387)) = box11138_15_gram9_run32 := by decide +kernel

private theorem box11138_15_gram9_run : box11138_15_gram7_right.bind (run row11138Orientation.signs 44 0x42b8b2a5ba93b493a2438243b342321084b998a793a7a38782b4b384a864b493b24382432130321084b998a732b4b384a864b493b24384b998a793a7a387b384a864b493a84384b9b39898a7a964936463a7a67493749764) = box11138_15_gram9_run32 :=
  run_from_eq row11138Orientation.signs 32 12 0x42b8b2a5ba93b493a2438243b342321084b998a793a7a38782b4b384a864b493b24382432130321084b998a732b4b384a864b493b24384b998a793a7a387b384a864b493a84384b9b39898a7a964936463a7a67493749764 box11138_15_gram9_run0_eq (box11138_15_gram9_run32_eq)

def box11138_15_gram9 : Tree 12 := .close 44 0x42b8b2a5ba93b493a2438243b342321084b998a793a7a38782b4b384a864b493b24382432130321084b998a732b4b384a864b493b24384b998a793a7a387b384a864b493a84384b9b39898a7a964936463a7a67493749764
private theorem box11138_15_gram9_checked : box11138_15_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram9_run (by decide +kernel)

def box11138_15_gram7 : Tree 12 := .split 2 0x21404031 4 7 (-162120603626508) box11138_15_gram8 box11138_15_gram9
private theorem box11138_15_gram7_checked : box11138_15_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram7_run box11138_15_gram7_left_eq box11138_15_gram7_right_eq box11138_15_gram8_checked box11138_15_gram9_checked

private def box11138_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram6_right.bind (run row11138Orientation.signs 29 0x43b993b8b384b483b342b497b783b243b342b39898a7b493b243a8403240b39898a7a097b384a87493749364b493847380437043934190414031))).map Grid.toRows)
private def box11138_15_gram10_run0 : Option (Grid 12) := box11138_15_gram10_run0Rows.map Grid.ofRows
private theorem box11138_15_gram10_run0_eq : (box11138_15_gram6_right.bind (run row11138Orientation.signs 29 0x43b993b8b384b483b342b497b783b243b342b39898a7b493b243a8403240b39898a7a097b384a87493749364b493847380437043934190414031)) = box11138_15_gram10_run0 := by decide +kernel

private theorem box11138_15_gram10_run : box11138_15_gram6_right.bind (run row11138Orientation.signs 29 0x43b993b8b384b483b342b497b783b243b342b39898a7b493b243a8403240b39898a7a097b384a87493749364b493847380437043934190414031) = box11138_15_gram10_run0 :=
  box11138_15_gram10_run0_eq

def box11138_15_gram10 : Tree 12 := .close 29 0x43b993b8b384b483b342b497b783b243b342b39898a7b493b243a8403240b39898a7a097b384a87493749364b493847380437043934190414031
private theorem box11138_15_gram10_checked : box11138_15_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram10_run (by decide +kernel)

def box11138_15_gram6 : Tree 12 := .split 17 0xb39898a7a84384b998a7a84384a7a9649364a86363a76394a6749374917497648473 3 4 (39928257360635) box11138_15_gram7 box11138_15_gram10
private theorem box11138_15_gram6_checked : box11138_15_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram6_run box11138_15_gram6_left_eq box11138_15_gram6_right_eq box11138_15_gram7_checked box11138_15_gram10_checked

private def box11138_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram5_right.bind (run row11138Orientation.signs 7 0xb4a9a9648273a86363a472a4a674))).map Grid.toRows)
private def box11138_15_gram11_run0 : Option (Grid 12) := box11138_15_gram11_run0Rows.map Grid.ofRows
private theorem box11138_15_gram11_run0_eq : (box11138_15_gram5_right.bind (run row11138Orientation.signs 7 0xb4a9a9648273a86363a472a4a674)) = box11138_15_gram11_run0 := by decide +kernel

private theorem box11138_15_gram11_run : box11138_15_gram5_right.bind (run row11138Orientation.signs 7 0xb4a9a9648273a86363a472a4a674) = box11138_15_gram11_run0 :=
  box11138_15_gram11_run0_eq

private def box11138_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram11_run0 0 0 3 4 (39928257360635) false).map Grid.toRows)
private def box11138_15_gram11_left : Option (Grid 12) := box11138_15_gram11_leftRows.map Grid.ofRows
private theorem box11138_15_gram11_left_eq : splitChild? row11138Orientation.signs box11138_15_gram11_run0 0 0 3 4 (39928257360635) false = box11138_15_gram11_left := by decide +kernel

private def box11138_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram11_run0 0 0 3 4 (39928257360635) true).map Grid.toRows)
private def box11138_15_gram11_right : Option (Grid 12) := box11138_15_gram11_rightRows.map Grid.ofRows
private theorem box11138_15_gram11_right_eq : splitChild? row11138Orientation.signs box11138_15_gram11_run0 0 0 3 4 (39928257360635) true = box11138_15_gram11_right := by decide +kernel

private def box11138_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram11_left.bind (run row11138Orientation.signs 7 0x321084a7a843214084a784734031))).map Grid.toRows)
private def box11138_15_gram12_run0 : Option (Grid 12) := box11138_15_gram12_run0Rows.map Grid.ofRows
private theorem box11138_15_gram12_run0_eq : (box11138_15_gram11_left.bind (run row11138Orientation.signs 7 0x321084a7a843214084a784734031)) = box11138_15_gram12_run0 := by decide +kernel

private theorem box11138_15_gram12_run : box11138_15_gram11_left.bind (run row11138Orientation.signs 7 0x321084a7a843214084a784734031) = box11138_15_gram12_run0 :=
  box11138_15_gram12_run0_eq

private def box11138_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram12_run0 0 0 4 7 (-143089302017335) false).map Grid.toRows)
private def box11138_15_gram12_left : Option (Grid 12) := box11138_15_gram12_leftRows.map Grid.ofRows
private theorem box11138_15_gram12_left_eq : splitChild? row11138Orientation.signs box11138_15_gram12_run0 0 0 4 7 (-143089302017335) false = box11138_15_gram12_left := by decide +kernel

private def box11138_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram12_run0 0 0 4 7 (-143089302017335) true).map Grid.toRows)
private def box11138_15_gram12_right : Option (Grid 12) := box11138_15_gram12_rightRows.map Grid.ofRows
private theorem box11138_15_gram12_right_eq : splitChild? row11138Orientation.signs box11138_15_gram12_run0 0 0 4 7 (-143089302017335) true = box11138_15_gram12_right := by decide +kernel

private def box11138_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram12_left.bind (run row11138Orientation.signs 32 0x432042b8b49782b432b4b38484b342b3b493b783b2438243b3424230321084b998a732b4b384a864b493a843b243213084b998a7a38732b4b384b284a8648264b493a843824384b998a7a387b384a8649364b493a84384b9b39898a7a3876374a964a8649364a84363a4a674937497648473))).map Grid.toRows)
private def box11138_15_gram13_run0 : Option (Grid 12) := box11138_15_gram13_run0Rows.map Grid.ofRows
private theorem box11138_15_gram13_run0_eq : (box11138_15_gram12_left.bind (run row11138Orientation.signs 32 0x432042b8b49782b432b4b38484b342b3b493b783b2438243b3424230321084b998a732b4b384a864b493a843b243213084b998a7a38732b4b384b284a8648264b493a843824384b998a7a387b384a8649364b493a84384b9b39898a7a3876374a964a8649364a84363a4a674937497648473)) = box11138_15_gram13_run0 := by decide +kernel

private def box11138_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram13_run0.bind (run row11138Orientation.signs 25 0x432042b8b49782b432b4b38484b342b3b493b783b2438243b3424230321084b998a732b4b384a864b493a843b243213084b9))).map Grid.toRows)
private def box11138_15_gram13_run32 : Option (Grid 12) := box11138_15_gram13_run32Rows.map Grid.ofRows
private theorem box11138_15_gram13_run32_eq : (box11138_15_gram13_run0.bind (run row11138Orientation.signs 25 0x432042b8b49782b432b4b38484b342b3b493b783b2438243b3424230321084b998a732b4b384a864b493a843b243213084b9)) = box11138_15_gram13_run32 := by decide +kernel

private theorem box11138_15_gram13_run : box11138_15_gram12_left.bind (run row11138Orientation.signs 57 0x432042b8b49782b432b4b38484b342b3b493b783b2438243b3424230321084b998a732b4b384a864b493a843b243213084b998a7a38732b4b384b284a8648264b493a843824384b998a7a387b384a8649364b493a84384b9b39898a7a3876374a964a8649364a84363a4a674937497648473) = box11138_15_gram13_run32 :=
  run_from_eq row11138Orientation.signs 32 25 0x432042b8b49782b432b4b38484b342b3b493b783b2438243b3424230321084b998a732b4b384a864b493a843b243213084b998a7a38732b4b384b284a8648264b493a843824384b998a7a387b384a8649364b493a84384b9b39898a7a3876374a964a8649364a84363a4a674937497648473 box11138_15_gram13_run0_eq (box11138_15_gram13_run32_eq)

def box11138_15_gram13 : Tree 12 := .close 57 0x432042b8b49782b432b4b38484b342b3b493b783b2438243b3424230321084b998a732b4b384a864b493a843b243213084b998a7a38732b4b384b284a8648264b493a843824384b998a7a387b384a8649364b493a84384b9b39898a7a3876374a964a8649364a84363a4a674937497648473
private theorem box11138_15_gram13_checked : box11138_15_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram13_run (by decide +kernel)

private def box11138_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram12_right.bind (run row11138Orientation.signs 23 0xb2a5b284ba93b493a24382433210a397b3849374a9649364b4932130937663a4b3843284a6749374976482648473))).map Grid.toRows)
private def box11138_15_gram14_run0 : Option (Grid 12) := box11138_15_gram14_run0Rows.map Grid.ofRows
private theorem box11138_15_gram14_run0_eq : (box11138_15_gram12_right.bind (run row11138Orientation.signs 23 0xb2a5b284ba93b493a24382433210a397b3849374a9649364b4932130937663a4b3843284a6749374976482648473)) = box11138_15_gram14_run0 := by decide +kernel

private theorem box11138_15_gram14_run : box11138_15_gram12_right.bind (run row11138Orientation.signs 23 0xb2a5b284ba93b493a24382433210a397b3849374a9649364b4932130937663a4b3843284a6749374976482648473) = box11138_15_gram14_run0 :=
  box11138_15_gram14_run0_eq

def box11138_15_gram14 : Tree 12 := .close 23 0xb2a5b284ba93b493a24382433210a397b3849374a9649364b4932130937663a4b3843284a6749374976482648473
private theorem box11138_15_gram14_checked : box11138_15_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram14_run (by decide +kernel)

def box11138_15_gram12 : Tree 12 := .split 7 0x321084a7a843214084a784734031 4 7 (-143089302017335) box11138_15_gram13 box11138_15_gram14
private theorem box11138_15_gram12_checked : box11138_15_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram12_run box11138_15_gram12_left_eq box11138_15_gram12_right_eq box11138_15_gram13_checked box11138_15_gram14_checked

private def box11138_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram11_right.bind (run row11138Orientation.signs 10 0x84a7a84384a7a84384a7a863324063a484734031))).map Grid.toRows)
private def box11138_15_gram15_run0 : Option (Grid 12) := box11138_15_gram15_run0Rows.map Grid.ofRows
private theorem box11138_15_gram15_run0_eq : (box11138_15_gram11_right.bind (run row11138Orientation.signs 10 0x84a7a84384a7a84384a7a863324063a484734031)) = box11138_15_gram15_run0 := by decide +kernel

private theorem box11138_15_gram15_run : box11138_15_gram11_right.bind (run row11138Orientation.signs 10 0x84a7a84384a7a84384a7a863324063a484734031) = box11138_15_gram15_run0 :=
  box11138_15_gram15_run0_eq

private def box11138_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram15_run0 0 0 4 7 (-143089302017335) false).map Grid.toRows)
private def box11138_15_gram15_left : Option (Grid 12) := box11138_15_gram15_leftRows.map Grid.ofRows
private theorem box11138_15_gram15_left_eq : splitChild? row11138Orientation.signs box11138_15_gram15_run0 0 0 4 7 (-143089302017335) false = box11138_15_gram15_left := by decide +kernel

private def box11138_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram15_run0 0 0 4 7 (-143089302017335) true).map Grid.toRows)
private def box11138_15_gram15_right : Option (Grid 12) := box11138_15_gram15_rightRows.map Grid.ofRows
private theorem box11138_15_gram15_right_eq : splitChild? row11138Orientation.signs box11138_15_gram15_run0 0 0 4 7 (-143089302017335) true = box11138_15_gram15_right := by decide +kernel

private def box11138_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram15_left.bind (run row11138Orientation.signs 28 0xb394b3849364b493b483b34284b998a74286b3846384a8648264b493b243824384b9b39898a786a7a9649364a84363a7a674937497648473))).map Grid.toRows)
private def box11138_15_gram16_run0 : Option (Grid 12) := box11138_15_gram16_run0Rows.map Grid.ofRows
private theorem box11138_15_gram16_run0_eq : (box11138_15_gram15_left.bind (run row11138Orientation.signs 28 0xb394b3849364b493b483b34284b998a74286b3846384a8648264b493b243824384b9b39898a786a7a9649364a84363a7a674937497648473)) = box11138_15_gram16_run0 := by decide +kernel

private theorem box11138_15_gram16_run : box11138_15_gram15_left.bind (run row11138Orientation.signs 28 0xb394b3849364b493b483b34284b998a74286b3846384a8648264b493b243824384b9b39898a786a7a9649364a84363a7a674937497648473) = box11138_15_gram16_run0 :=
  box11138_15_gram16_run0_eq

def box11138_15_gram16 : Tree 12 := .close 28 0xb394b3849364b493b483b34284b998a74286b3846384a8648264b493b243824384b9b39898a786a7a9649364a84363a7a674937497648473
private theorem box11138_15_gram16_checked : box11138_15_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram16_run (by decide +kernel)

private def box11138_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram15_right.bind (run row11138Orientation.signs 32 0xb386b694b394b68493749364b493b4828462b342934263423240b498b39898a786a742866374a9649364a843b2438243b39898a786a793a763a4a674a3749374a864976482648473a843))).map Grid.toRows)
private def box11138_15_gram17_run0 : Option (Grid 12) := box11138_15_gram17_run0Rows.map Grid.ofRows
private theorem box11138_15_gram17_run0_eq : (box11138_15_gram15_right.bind (run row11138Orientation.signs 32 0xb386b694b394b68493749364b493b4828462b342934263423240b498b39898a786a742866374a9649364a843b2438243b39898a786a793a763a4a674a3749374a864976482648473a843)) = box11138_15_gram17_run0 := by decide +kernel

private def box11138_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram17_run0.bind (run row11138Orientation.signs 5 0xb386b694b394b6849374))).map Grid.toRows)
private def box11138_15_gram17_run32 : Option (Grid 12) := box11138_15_gram17_run32Rows.map Grid.ofRows
private theorem box11138_15_gram17_run32_eq : (box11138_15_gram17_run0.bind (run row11138Orientation.signs 5 0xb386b694b394b6849374)) = box11138_15_gram17_run32 := by decide +kernel

private theorem box11138_15_gram17_run : box11138_15_gram15_right.bind (run row11138Orientation.signs 37 0xb386b694b394b68493749364b493b4828462b342934263423240b498b39898a786a742866374a9649364a843b2438243b39898a786a793a763a4a674a3749374a864976482648473a843) = box11138_15_gram17_run32 :=
  run_from_eq row11138Orientation.signs 32 5 0xb386b694b394b68493749364b493b4828462b342934263423240b498b39898a786a742866374a9649364a843b2438243b39898a786a793a763a4a674a3749374a864976482648473a843 box11138_15_gram17_run0_eq (box11138_15_gram17_run32_eq)

def box11138_15_gram17 : Tree 12 := .close 37 0xb386b694b394b68493749364b493b4828462b342934263423240b498b39898a786a742866374a9649364a843b2438243b39898a786a793a763a4a674a3749374a864976482648473a843
private theorem box11138_15_gram17_checked : box11138_15_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram17_run (by decide +kernel)

def box11138_15_gram15 : Tree 12 := .split 10 0x84a7a84384a7a84384a7a863324063a484734031 4 7 (-143089302017335) box11138_15_gram16 box11138_15_gram17
private theorem box11138_15_gram15_checked : box11138_15_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram15_run box11138_15_gram15_left_eq box11138_15_gram15_right_eq box11138_15_gram16_checked box11138_15_gram17_checked

def box11138_15_gram11 : Tree 12 := .split 7 0xb4a9a9648273a86363a472a4a674 3 4 (39928257360635) box11138_15_gram12 box11138_15_gram15
private theorem box11138_15_gram11_checked : box11138_15_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram11_run box11138_15_gram11_left_eq box11138_15_gram11_right_eq box11138_15_gram12_checked box11138_15_gram15_checked

def box11138_15_gram5 : Tree 12 := .split 2 0x32102140 4 7 (-152604952821921) box11138_15_gram6 box11138_15_gram11
private theorem box11138_15_gram5_checked : box11138_15_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram5_run box11138_15_gram5_left_eq box11138_15_gram5_right_eq box11138_15_gram6_checked box11138_15_gram11_checked

private def box11138_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram4_right.bind (run row11138Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11138_15_gram18_run0 : Option (Grid 12) := box11138_15_gram18_run0Rows.map Grid.ofRows
private theorem box11138_15_gram18_run0_eq : (box11138_15_gram4_right.bind (run row11138Orientation.signs 1 0x4031)) = box11138_15_gram18_run0 := by decide +kernel

private theorem box11138_15_gram18_run : box11138_15_gram4_right.bind (run row11138Orientation.signs 1 0x4031) = box11138_15_gram18_run0 :=
  box11138_15_gram18_run0_eq

private def box11138_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram18_run0 0 0 4 7 (-152604952821921) false).map Grid.toRows)
private def box11138_15_gram18_left : Option (Grid 12) := box11138_15_gram18_leftRows.map Grid.ofRows
private theorem box11138_15_gram18_left_eq : splitChild? row11138Orientation.signs box11138_15_gram18_run0 0 0 4 7 (-152604952821921) false = box11138_15_gram18_left := by decide +kernel

private def box11138_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram18_run0 0 0 4 7 (-152604952821921) true).map Grid.toRows)
private def box11138_15_gram18_right : Option (Grid 12) := box11138_15_gram18_rightRows.map Grid.ofRows
private theorem box11138_15_gram18_right_eq : splitChild? row11138Orientation.signs box11138_15_gram18_run0 0 0 4 7 (-152604952821921) true = box11138_15_gram18_right := by decide +kernel

private def box11138_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram18_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_15_gram19_run0 : Option (Grid 12) := box11138_15_gram19_run0Rows.map Grid.ofRows
private theorem box11138_15_gram19_run0_eq : (box11138_15_gram18_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_15_gram19_run0 := by decide +kernel

private theorem box11138_15_gram19_run : box11138_15_gram18_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_15_gram19_run0 :=
  box11138_15_gram19_run0_eq

def box11138_15_gram19 : Tree 12 := .close 1 0x7043
private theorem box11138_15_gram19_checked : box11138_15_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram19_run (by decide +kernel)

private def box11138_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram18_right.bind (run row11138Orientation.signs 11 0xb4a984a7a964a8636342324063a75476a67493749764))).map Grid.toRows)
private def box11138_15_gram20_run0 : Option (Grid 12) := box11138_15_gram20_run0Rows.map Grid.ofRows
private theorem box11138_15_gram20_run0_eq : (box11138_15_gram18_right.bind (run row11138Orientation.signs 11 0xb4a984a7a964a8636342324063a75476a67493749764)) = box11138_15_gram20_run0 := by decide +kernel

private theorem box11138_15_gram20_run : box11138_15_gram18_right.bind (run row11138Orientation.signs 11 0xb4a984a7a964a8636342324063a75476a67493749764) = box11138_15_gram20_run0 :=
  box11138_15_gram20_run0_eq

private def box11138_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram20_run0 0 0 3 4 (60032028174703) false).map Grid.toRows)
private def box11138_15_gram20_left : Option (Grid 12) := box11138_15_gram20_leftRows.map Grid.ofRows
private theorem box11138_15_gram20_left_eq : splitChild? row11138Orientation.signs box11138_15_gram20_run0 0 0 3 4 (60032028174703) false = box11138_15_gram20_left := by decide +kernel

private def box11138_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram20_run0 0 0 3 4 (60032028174703) true).map Grid.toRows)
private def box11138_15_gram20_right : Option (Grid 12) := box11138_15_gram20_rightRows.map Grid.ofRows
private theorem box11138_15_gram20_right_eq : splitChild? row11138Orientation.signs box11138_15_gram20_run0 0 0 3 4 (60032028174703) true = box11138_15_gram20_right := by decide +kernel

private def box11138_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram20_left.bind (run row11138Orientation.signs 32 0x53b8508465a354a3b4935362b34253b865a3b4935362b342854065a354a3b493b24353b8b398b4935362b34285409340b39865a3b493b243536290625062b34293409286608465a3b493b24390435362906263425342b39898a786a792864276608465a372a3b493a840824086a7a243804353625042a840324084b9b39898a78043a84084b998a74276936465a372a384738273a863a04380435362634240313240))).map Grid.toRows)
private def box11138_15_gram21_run0 : Option (Grid 12) := box11138_15_gram21_run0Rows.map Grid.ofRows
private theorem box11138_15_gram21_run0_eq : (box11138_15_gram20_left.bind (run row11138Orientation.signs 32 0x53b8508465a354a3b4935362b34253b865a3b4935362b342854065a354a3b493b24353b8b398b4935362b34285409340b39865a3b493b243536290625062b34293409286608465a3b493b24390435362906263425342b39898a786a792864276608465a372a3b493a840824086a7a243804353625042a840324084b9b39898a78043a84084b998a74276936465a372a384738273a863a04380435362634240313240)) = box11138_15_gram21_run0 := by decide +kernel

private def box11138_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram21_run0.bind (run row11138Orientation.signs 32 0x53b8508465a354a3b4935362b34253b865a3b4935362b342854065a354a3b493b24353b8b398b4935362b34285409340b39865a3b493b243536290625062b34293409286608465a3b493b24390435362906263425342b39898a786a7928642766084))).map Grid.toRows)
private def box11138_15_gram21_run32 : Option (Grid 12) := box11138_15_gram21_run32Rows.map Grid.ofRows
private theorem box11138_15_gram21_run32_eq : (box11138_15_gram21_run0.bind (run row11138Orientation.signs 32 0x53b8508465a354a3b4935362b34253b865a3b4935362b342854065a354a3b493b24353b8b398b4935362b34285409340b39865a3b493b243536290625062b34293409286608465a3b493b24390435362906263425342b39898a786a7928642766084)) = box11138_15_gram21_run32 := by decide +kernel

private def box11138_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram21_run32.bind (run row11138Orientation.signs 17 0x53b8508465a354a3b4935362b34253b865a3b4935362b342854065a354a3b493b243))).map Grid.toRows)
private def box11138_15_gram21_run64 : Option (Grid 12) := box11138_15_gram21_run64Rows.map Grid.ofRows
private theorem box11138_15_gram21_run64_eq : (box11138_15_gram21_run32.bind (run row11138Orientation.signs 17 0x53b8508465a354a3b4935362b34253b865a3b4935362b342854065a354a3b493b243)) = box11138_15_gram21_run64 := by decide +kernel

private theorem box11138_15_gram21_run : box11138_15_gram20_left.bind (run row11138Orientation.signs 81 0x53b8508465a354a3b4935362b34253b865a3b4935362b342854065a354a3b493b24353b8b398b4935362b34285409340b39865a3b493b243536290625062b34293409286608465a3b493b24390435362906263425342b39898a786a792864276608465a372a3b493a840824086a7a243804353625042a840324084b9b39898a78043a84084b998a74276936465a372a384738273a863a04380435362634240313240) = box11138_15_gram21_run64 :=
  run_from_eq row11138Orientation.signs 32 49 0x53b8508465a354a3b4935362b34253b865a3b4935362b342854065a354a3b493b24353b8b398b4935362b34285409340b39865a3b493b243536290625062b34293409286608465a3b493b24390435362906263425342b39898a786a792864276608465a372a3b493a840824086a7a243804353625042a840324084b9b39898a78043a84084b998a74276936465a372a384738273a863a04380435362634240313240 box11138_15_gram21_run0_eq (run_from_eq row11138Orientation.signs 32 17 0x53b8508465a354a3b4935362b34253b865a3b4935362b342854065a354a3b493b24353b8b398b4935362b34285409340b39865a3b493b243536290625062b34293409286608465a3b493b24390435362906263425342b39898a786a7928642766084 box11138_15_gram21_run32_eq (box11138_15_gram21_run64_eq))

private def box11138_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram21_run64 0 0 4 7 (-143089302017335) false).map Grid.toRows)
private def box11138_15_gram21_left : Option (Grid 12) := box11138_15_gram21_leftRows.map Grid.ofRows
private theorem box11138_15_gram21_left_eq : splitChild? row11138Orientation.signs box11138_15_gram21_run64 0 0 4 7 (-143089302017335) false = box11138_15_gram21_left := by decide +kernel

private def box11138_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram21_run64 0 0 4 7 (-143089302017335) true).map Grid.toRows)
private def box11138_15_gram21_right : Option (Grid 12) := box11138_15_gram21_rightRows.map Grid.ofRows
private theorem box11138_15_gram21_right_eq : splitChild? row11138Orientation.signs box11138_15_gram21_run64 0 0 4 7 (-143089302017335) true = box11138_15_gram21_right := by decide +kernel

private def box11138_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram21_left.bind (run row11138Orientation.signs 32 0x842084b982b992b898a782b5b284a964b493426382438043b482b342a8408540824084b9b498b39898a793a763a7a09782b55084a874a674a37493749764847370438540))).map Grid.toRows)
private def box11138_15_gram22_run0 : Option (Grid 12) := box11138_15_gram22_run0Rows.map Grid.ofRows
private theorem box11138_15_gram22_run0_eq : (box11138_15_gram21_left.bind (run row11138Orientation.signs 32 0x842084b982b992b898a782b5b284a964b493426382438043b482b342a8408540824084b9b498b39898a793a763a7a09782b55084a874a674a37493749764847370438540)) = box11138_15_gram22_run0 := by decide +kernel

private def box11138_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram22_run0.bind (run row11138Orientation.signs 2 0x842084b9))).map Grid.toRows)
private def box11138_15_gram22_run32 : Option (Grid 12) := box11138_15_gram22_run32Rows.map Grid.ofRows
private theorem box11138_15_gram22_run32_eq : (box11138_15_gram22_run0.bind (run row11138Orientation.signs 2 0x842084b9)) = box11138_15_gram22_run32 := by decide +kernel

private theorem box11138_15_gram22_run : box11138_15_gram21_left.bind (run row11138Orientation.signs 34 0x842084b982b992b898a782b5b284a964b493426382438043b482b342a8408540824084b9b498b39898a793a763a7a09782b55084a874a674a37493749764847370438540) = box11138_15_gram22_run32 :=
  run_from_eq row11138Orientation.signs 32 2 0x842084b982b992b898a782b5b284a964b493426382438043b482b342a8408540824084b9b498b39898a793a763a7a09782b55084a874a674a37493749764847370438540 box11138_15_gram22_run0_eq (box11138_15_gram22_run32_eq)

def box11138_15_gram22 : Tree 12 := .close 34 0x842084b982b992b898a782b5b284a964b493426382438043b482b342a8408540824084b9b498b39898a793a763a7a09782b55084a874a674a37493749764847370438540
private theorem box11138_15_gram22_checked : box11138_15_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram22_run (by decide +kernel)

private def box11138_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram21_right.bind (run row11138Orientation.signs 24 0x8462824084b998a7428682b5a96482438043b4828540824084b998a786a7427682b55084a674976454a3b24353628540))).map Grid.toRows)
private def box11138_15_gram23_run0 : Option (Grid 12) := box11138_15_gram23_run0Rows.map Grid.ofRows
private theorem box11138_15_gram23_run0_eq : (box11138_15_gram21_right.bind (run row11138Orientation.signs 24 0x8462824084b998a7428682b5a96482438043b4828540824084b998a786a7427682b55084a674976454a3b24353628540)) = box11138_15_gram23_run0 := by decide +kernel

private theorem box11138_15_gram23_run : box11138_15_gram21_right.bind (run row11138Orientation.signs 24 0x8462824084b998a7428682b5a96482438043b4828540824084b998a786a7427682b55084a674976454a3b24353628540) = box11138_15_gram23_run0 :=
  box11138_15_gram23_run0_eq

def box11138_15_gram23 : Tree 12 := .close 24 0x8462824084b998a7428682b5a96482438043b4828540824084b998a786a7427682b55084a674976454a3b24353628540
private theorem box11138_15_gram23_checked : box11138_15_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram23_run (by decide +kernel)

def box11138_15_gram21 : Tree 12 := .split 81 0x53b8508465a354a3b4935362b34253b865a3b4935362b342854065a354a3b493b24353b8b398b4935362b34285409340b39865a3b493b243536290625062b34293409286608465a3b493b24390435362906263425342b39898a786a792864276608465a372a3b493a840824086a7a243804353625042a840324084b9b39898a78043a84084b998a74276936465a372a384738273a863a04380435362634240313240 4 7 (-143089302017335) box11138_15_gram22 box11138_15_gram23
private theorem box11138_15_gram21_checked : box11138_15_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram21_run box11138_15_gram21_left_eq box11138_15_gram21_right_eq box11138_15_gram22_checked box11138_15_gram23_checked

private def box11138_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram20_right.bind (run row11138Orientation.signs 26 0x6432324042b8b497b783b3428240b39898a7b49382734263b2438043a840324084b9b39898a793746374a86493648473a0434031))).map Grid.toRows)
private def box11138_15_gram24_run0 : Option (Grid 12) := box11138_15_gram24_run0Rows.map Grid.ofRows
private theorem box11138_15_gram24_run0_eq : (box11138_15_gram20_right.bind (run row11138Orientation.signs 26 0x6432324042b8b497b783b3428240b39898a7b49382734263b2438043a840324084b9b39898a793746374a86493648473a0434031)) = box11138_15_gram24_run0 := by decide +kernel

private theorem box11138_15_gram24_run : box11138_15_gram20_right.bind (run row11138Orientation.signs 26 0x6432324042b8b497b783b3428240b39898a7b49382734263b2438043a840324084b9b39898a793746374a86493648473a0434031) = box11138_15_gram24_run0 :=
  box11138_15_gram24_run0_eq

def box11138_15_gram24 : Tree 12 := .close 26 0x6432324042b8b497b783b3428240b39898a7b49382734263b2438043a840324084b9b39898a793746374a86493648473a0434031
private theorem box11138_15_gram24_checked : box11138_15_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram24_run (by decide +kernel)

def box11138_15_gram20 : Tree 12 := .split 11 0xb4a984a7a964a8636342324063a75476a67493749764 3 4 (60032028174703) box11138_15_gram21 box11138_15_gram24
private theorem box11138_15_gram20_checked : box11138_15_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram20_run box11138_15_gram20_left_eq box11138_15_gram20_right_eq box11138_15_gram21_checked box11138_15_gram24_checked

def box11138_15_gram18 : Tree 12 := .split 1 0x4031 4 7 (-152604952821921) box11138_15_gram19 box11138_15_gram20
private theorem box11138_15_gram18_checked : box11138_15_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram18_run box11138_15_gram18_left_eq box11138_15_gram18_right_eq box11138_15_gram19_checked box11138_15_gram20_checked

def box11138_15_gram4 : Tree 12 := .split 0 0x0 3 4 (49980142767669) box11138_15_gram5 box11138_15_gram18
private theorem box11138_15_gram4_checked : box11138_15_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram4_run box11138_15_gram4_left_eq box11138_15_gram4_right_eq box11138_15_gram5_checked box11138_15_gram18_checked

def box11138_15_gram2 : Tree 12 := .split 0 0x0 4 7 (-171636254431094) box11138_15_gram3 box11138_15_gram4
private theorem box11138_15_gram2_checked : box11138_15_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram2_run box11138_15_gram2_left_eq box11138_15_gram2_right_eq box11138_15_gram3_checked box11138_15_gram4_checked

private def box11138_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram1_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_15_gram25_run0 : Option (Grid 12) := box11138_15_gram25_run0Rows.map Grid.ofRows
private theorem box11138_15_gram25_run0_eq : (box11138_15_gram1_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_15_gram25_run0 := by decide +kernel

private theorem box11138_15_gram25_run : box11138_15_gram1_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_15_gram25_run0 :=
  box11138_15_gram25_run0_eq

def box11138_15_gram25 : Tree 12 := .close 1 0x7043
private theorem box11138_15_gram25_checked : box11138_15_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram25_run (by decide +kernel)

def box11138_15_gram1 : Tree 12 := .split 0 0x0 3 4 (70083913581737) box11138_15_gram2 box11138_15_gram25
theorem box11138_15_gram1_checked : box11138_15_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram1_run box11138_15_gram1_left_eq box11138_15_gram1_right_eq box11138_15_gram2_checked box11138_15_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
