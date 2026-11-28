module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram443_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_30_gram444_run0 : Option (Grid 12) := box30328_30_gram444_run0Rows.map Grid.ofRows
private theorem box30328_30_gram444_run0_eq : (box30328_30_gram443_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_30_gram444_run0 := by decide +kernel

private theorem box30328_30_gram444_run : box30328_30_gram443_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_30_gram444_run0 :=
  box30328_30_gram444_run0_eq

private def box30328_30_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram444_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram444_left : Option (Grid 12) := box30328_30_gram444_leftRows.map Grid.ofRows
private theorem box30328_30_gram444_left_eq : splitChild? row30328Orientation.signs box30328_30_gram444_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram444_left := by decide +kernel

private def box30328_30_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram444_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram444_right : Option (Grid 12) := box30328_30_gram444_rightRows.map Grid.ofRows
private theorem box30328_30_gram444_right_eq : splitChild? row30328Orientation.signs box30328_30_gram444_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram444_right := by decide +kernel

private def box30328_30_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram444_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_30_gram445_run0 : Option (Grid 12) := box30328_30_gram445_run0Rows.map Grid.ofRows
private theorem box30328_30_gram445_run0_eq : (box30328_30_gram444_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_30_gram445_run0 := by decide +kernel

private theorem box30328_30_gram445_run : box30328_30_gram444_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_30_gram445_run0 :=
  box30328_30_gram445_run0_eq

private def box30328_30_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram445_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram445_left : Option (Grid 12) := box30328_30_gram445_leftRows.map Grid.ofRows
private theorem box30328_30_gram445_left_eq : splitChild? row30328Orientation.signs box30328_30_gram445_run0 0 0 0 7 (108467895340888) false = box30328_30_gram445_left := by decide +kernel

private def box30328_30_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram445_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram445_right : Option (Grid 12) := box30328_30_gram445_rightRows.map Grid.ofRows
private theorem box30328_30_gram445_right_eq : splitChild? row30328Orientation.signs box30328_30_gram445_run0 0 0 0 7 (108467895340888) true = box30328_30_gram445_right := by decide +kernel

private def box30328_30_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram445_left.bind (run row30328Orientation.signs 5 0xa07272a0a07272a0a072))).map Grid.toRows)
private def box30328_30_gram446_run0 : Option (Grid 12) := box30328_30_gram446_run0Rows.map Grid.ofRows
private theorem box30328_30_gram446_run0_eq : (box30328_30_gram445_left.bind (run row30328Orientation.signs 5 0xa07272a0a07272a0a072)) = box30328_30_gram446_run0 := by decide +kernel

private theorem box30328_30_gram446_run : box30328_30_gram445_left.bind (run row30328Orientation.signs 5 0xa07272a0a07272a0a072) = box30328_30_gram446_run0 :=
  box30328_30_gram446_run0_eq

private def box30328_30_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram446_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram446_left : Option (Grid 12) := box30328_30_gram446_leftRows.map Grid.ofRows
private theorem box30328_30_gram446_left_eq : splitChild? row30328Orientation.signs box30328_30_gram446_run0 0 0 0 5 (130922616308685) false = box30328_30_gram446_left := by decide +kernel

private def box30328_30_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram446_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram446_right : Option (Grid 12) := box30328_30_gram446_rightRows.map Grid.ofRows
private theorem box30328_30_gram446_right_eq : splitChild? row30328Orientation.signs box30328_30_gram446_run0 0 0 0 5 (130922616308685) true = box30328_30_gram446_right := by decide +kernel

private def box30328_30_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram446_left.bind (run row30328Orientation.signs 32 0x7653536263526532657063b865838653637286505320321053b7807360726052b3703170b310b1a571a5a175876565723172b071327071207210b0a772b571a5a172b052b271721071a5a172712031207210a0512150))).map Grid.toRows)
private def box30328_30_gram447_run0 : Option (Grid 12) := box30328_30_gram447_run0Rows.map Grid.ofRows
private theorem box30328_30_gram447_run0_eq : (box30328_30_gram446_left.bind (run row30328Orientation.signs 32 0x7653536263526532657063b865838653637286505320321053b7807360726052b3703170b310b1a571a5a175876565723172b071327071207210b0a772b571a5a172b052b271721071a5a172712031207210a0512150)) = box30328_30_gram447_run0 := by decide +kernel

private def box30328_30_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram447_run0.bind (run row30328Orientation.signs 11 0x7653536263526532657063b865838653637286505320))).map Grid.toRows)
private def box30328_30_gram447_run32 : Option (Grid 12) := box30328_30_gram447_run32Rows.map Grid.ofRows
private theorem box30328_30_gram447_run32_eq : (box30328_30_gram447_run0.bind (run row30328Orientation.signs 11 0x7653536263526532657063b865838653637286505320)) = box30328_30_gram447_run32 := by decide +kernel

private theorem box30328_30_gram447_run : box30328_30_gram446_left.bind (run row30328Orientation.signs 43 0x7653536263526532657063b865838653637286505320321053b7807360726052b3703170b310b1a571a5a175876565723172b071327071207210b0a772b571a5a172b052b271721071a5a172712031207210a0512150) = box30328_30_gram447_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x7653536263526532657063b865838653637286505320321053b7807360726052b3703170b310b1a571a5a175876565723172b071327071207210b0a772b571a5a172b052b271721071a5a172712031207210a0512150 box30328_30_gram447_run0_eq (box30328_30_gram447_run32_eq)

def box30328_30_gram447 : Tree 12 := .close 43 0x7653536263526532657063b865838653637286505320321053b7807360726052b3703170b310b1a571a5a175876565723172b071327071207210b0a772b571a5a172b052b271721071a5a172712031207210a0512150
private theorem box30328_30_gram447_checked : box30328_30_gram447.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram446_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram447_run (by decide +kernel)

private def box30328_30_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram446_right.bind (run row30328Orientation.signs 32 0xa372a072a0513270721072b571a5a172b052b27171203120721072b571a5a172b27171207210b0a772b571a5a172b271a0517120721072b571a5a172b271721071a5a172721071a5a172721071a5a172721071a5a17272a071a5a172a05171a5a172a07272a07120a0512150))).map Grid.toRows)
private def box30328_30_gram448_run0 : Option (Grid 12) := box30328_30_gram448_run0Rows.map Grid.ofRows
private theorem box30328_30_gram448_run0_eq : (box30328_30_gram446_right.bind (run row30328Orientation.signs 32 0xa372a072a0513270721072b571a5a172b052b27171203120721072b571a5a172b27171207210b0a772b571a5a172b271a0517120721072b571a5a172b271721071a5a172721071a5a172721071a5a172721071a5a17272a071a5a172a05171a5a172a07272a07120a0512150)) = box30328_30_gram448_run0 := by decide +kernel

private def box30328_30_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram448_run0.bind (run row30328Orientation.signs 22 0xa372a072a0513270721072b571a5a172b052b27171203120721072b571a5a172b27171207210b0a772b571a5))).map Grid.toRows)
private def box30328_30_gram448_run32 : Option (Grid 12) := box30328_30_gram448_run32Rows.map Grid.ofRows
private theorem box30328_30_gram448_run32_eq : (box30328_30_gram448_run0.bind (run row30328Orientation.signs 22 0xa372a072a0513270721072b571a5a172b052b27171203120721072b571a5a172b27171207210b0a772b571a5)) = box30328_30_gram448_run32 := by decide +kernel

private theorem box30328_30_gram448_run : box30328_30_gram446_right.bind (run row30328Orientation.signs 54 0xa372a072a0513270721072b571a5a172b052b27171203120721072b571a5a172b27171207210b0a772b571a5a172b271a0517120721072b571a5a172b271721071a5a172721071a5a172721071a5a172721071a5a17272a071a5a172a05171a5a172a07272a07120a0512150) = box30328_30_gram448_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0xa372a072a0513270721072b571a5a172b052b27171203120721072b571a5a172b27171207210b0a772b571a5a172b271a0517120721072b571a5a172b271721071a5a172721071a5a172721071a5a172721071a5a17272a071a5a172a05171a5a172a07272a07120a0512150 box30328_30_gram448_run0_eq (box30328_30_gram448_run32_eq)

private def box30328_30_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram448_run32 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram448_left : Option (Grid 12) := box30328_30_gram448_leftRows.map Grid.ofRows
private theorem box30328_30_gram448_left_eq : splitChild? row30328Orientation.signs box30328_30_gram448_run32 0 0 5 7 (-159934907026389) false = box30328_30_gram448_left := by decide +kernel

private def box30328_30_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram448_run32 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram448_right : Option (Grid 12) := box30328_30_gram448_rightRows.map Grid.ofRows
private theorem box30328_30_gram448_right_eq : splitChild? row30328Orientation.signs box30328_30_gram448_run32 0 0 5 7 (-159934907026389) true = box30328_30_gram448_right := by decide +kernel

private def box30328_30_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram448_left.bind (run row30328Orientation.signs 32 0x807676858675876565835382605287328532652060b882b680b6658380738653876286a063b882b686738073a8538753825363a2a672a3726372b071823053103210a8b7a2b5b1a5a175807387536572607265b0317071205310721053b7b0a772b571a5ba75b275a1753172607271b0b3a032a0))).map Grid.toRows)
private def box30328_30_gram449_run0 : Option (Grid 12) := box30328_30_gram449_run0Rows.map Grid.ofRows
private theorem box30328_30_gram449_run0_eq : (box30328_30_gram448_left.bind (run row30328Orientation.signs 32 0x807676858675876565835382605287328532652060b882b680b6658380738653876286a063b882b686738073a8538753825363a2a672a3726372b071823053103210a8b7a2b5b1a5a175807387536572607265b0317071205310721053b7b0a772b571a5ba75b275a1753172607271b0b3a032a0)) = box30328_30_gram449_run0 := by decide +kernel

private def box30328_30_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram449_run0.bind (run row30328Orientation.signs 26 0x807676858675876565835382605287328532652060b882b680b6658380738653876286a063b882b686738073a8538753825363a2))).map Grid.toRows)
private def box30328_30_gram449_run32 : Option (Grid 12) := box30328_30_gram449_run32Rows.map Grid.ofRows
private theorem box30328_30_gram449_run32_eq : (box30328_30_gram449_run0.bind (run row30328Orientation.signs 26 0x807676858675876565835382605287328532652060b882b680b6658380738653876286a063b882b686738073a8538753825363a2)) = box30328_30_gram449_run32 := by decide +kernel

private theorem box30328_30_gram449_run : box30328_30_gram448_left.bind (run row30328Orientation.signs 58 0x807676858675876565835382605287328532652060b882b680b6658380738653876286a063b882b686738073a8538753825363a2a672a3726372b071823053103210a8b7a2b5b1a5a175807387536572607265b0317071205310721053b7b0a772b571a5ba75b275a1753172607271b0b3a032a0) = box30328_30_gram449_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x807676858675876565835382605287328532652060b882b680b6658380738653876286a063b882b686738073a8538753825363a2a672a3726372b071823053103210a8b7a2b5b1a5a175807387536572607265b0317071205310721053b7b0a772b571a5ba75b275a1753172607271b0b3a032a0 box30328_30_gram449_run0_eq (box30328_30_gram449_run32_eq)

def box30328_30_gram449 : Tree 12 := .close 58 0x807676858675876565835382605287328532652060b882b680b6658380738653876286a063b882b686738073a8538753825363a2a672a3726372b071823053103210a8b7a2b5b1a5a175807387536572607265b0317071205310721053b7b0a772b571a5ba75b275a1753172607271b0b3a032a0
private theorem box30328_30_gram449_checked : box30328_30_gram449.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram448_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram449_run (by decide +kernel)

private def box30328_30_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram448_right.bind (run row30328Orientation.signs 7 0x50a7a0b570b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_30_gram450_run0 : Option (Grid 12) := box30328_30_gram450_run0Rows.map Grid.ofRows
private theorem box30328_30_gram450_run0_eq : (box30328_30_gram448_right.bind (run row30328Orientation.signs 7 0x50a7a0b570b5b0a5ba75b075a075)) = box30328_30_gram450_run0 := by decide +kernel

private theorem box30328_30_gram450_run : box30328_30_gram448_right.bind (run row30328Orientation.signs 7 0x50a7a0b570b5b0a5ba75b075a075) = box30328_30_gram450_run0 :=
  box30328_30_gram450_run0_eq

def box30328_30_gram450 : Tree 12 := .close 7 0x50a7a0b570b5b0a5ba75b075a075
private theorem box30328_30_gram450_checked : box30328_30_gram450.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram448_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram450_run (by decide +kernel)

def box30328_30_gram448 : Tree 12 := .split 54 0xa372a072a0513270721072b571a5a172b052b27171203120721072b571a5a172b27171207210b0a772b571a5a172b271a0517120721072b571a5a172b271721071a5a172721071a5a172721071a5a172721071a5a17272a071a5a172a05171a5a172a07272a07120a0512150 5 7 (-159934907026389) box30328_30_gram449 box30328_30_gram450
private theorem box30328_30_gram448_checked : box30328_30_gram448.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram446_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram448_run box30328_30_gram448_left_eq box30328_30_gram448_right_eq box30328_30_gram449_checked box30328_30_gram450_checked

def box30328_30_gram446 : Tree 12 := .split 5 0xa07272a0a07272a0a072 0 5 (130922616308685) box30328_30_gram447 box30328_30_gram448
private theorem box30328_30_gram446_checked : box30328_30_gram446.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram445_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram446_run box30328_30_gram446_left_eq box30328_30_gram446_right_eq box30328_30_gram447_checked box30328_30_gram448_checked

private def box30328_30_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram445_right.bind (run row30328Orientation.signs 10 0x72a0a07272a0a07272a6a073a672637232707230))).map Grid.toRows)
private def box30328_30_gram451_run0 : Option (Grid 12) := box30328_30_gram451_run0Rows.map Grid.ofRows
private theorem box30328_30_gram451_run0_eq : (box30328_30_gram445_right.bind (run row30328Orientation.signs 10 0x72a0a07272a0a07272a6a073a672637232707230)) = box30328_30_gram451_run0 := by decide +kernel

private theorem box30328_30_gram451_run : box30328_30_gram445_right.bind (run row30328Orientation.signs 10 0x72a0a07272a0a07272a6a073a672637232707230) = box30328_30_gram451_run0 :=
  box30328_30_gram451_run0_eq

private def box30328_30_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram451_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram451_left : Option (Grid 12) := box30328_30_gram451_leftRows.map Grid.ofRows
private theorem box30328_30_gram451_left_eq : splitChild? row30328Orientation.signs box30328_30_gram451_run0 0 0 0 5 (130922616308685) false = box30328_30_gram451_left := by decide +kernel

private def box30328_30_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram451_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram451_right : Option (Grid 12) := box30328_30_gram451_rightRows.map Grid.ofRows
private theorem box30328_30_gram451_right_eq : splitChild? row30328Orientation.signs box30328_30_gram451_run0 0 0 0 5 (130922616308685) true = box30328_30_gram451_right := by decide +kernel

private def box30328_30_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram451_left.bind (run row30328Orientation.signs 29 0x53b7b073a372b3a03210a37231723210b0733172b3a03210a3723172a072b052b271a0513270721071a5a175a172721071a5a172712031202150))).map Grid.toRows)
private def box30328_30_gram452_run0 : Option (Grid 12) := box30328_30_gram452_run0Rows.map Grid.ofRows
private theorem box30328_30_gram452_run0_eq : (box30328_30_gram451_left.bind (run row30328Orientation.signs 29 0x53b7b073a372b3a03210a37231723210b0733172b3a03210a3723172a072b052b271a0513270721071a5a175a172721071a5a172712031202150)) = box30328_30_gram452_run0 := by decide +kernel

private theorem box30328_30_gram452_run : box30328_30_gram451_left.bind (run row30328Orientation.signs 29 0x53b7b073a372b3a03210a37231723210b0733172b3a03210a3723172a072b052b271a0513270721071a5a175a172721071a5a172712031202150) = box30328_30_gram452_run0 :=
  box30328_30_gram452_run0_eq

private def box30328_30_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram452_run0 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram452_left : Option (Grid 12) := box30328_30_gram452_leftRows.map Grid.ofRows
private theorem box30328_30_gram452_left_eq : splitChild? row30328Orientation.signs box30328_30_gram452_run0 0 0 5 7 (-159934907026389) false = box30328_30_gram452_left := by decide +kernel

private def box30328_30_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram452_run0 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram452_right : Option (Grid 12) := box30328_30_gram452_rightRows.map Grid.ofRows
private theorem box30328_30_gram452_right_eq : splitChild? row30328Orientation.signs box30328_30_gram452_run0 0 0 5 7 (-159934907026389) true = box30328_30_gram452_right := by decide +kernel

private def box30328_30_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram452_left.bind (run row30328Orientation.signs 32 0x76536382536286528532653263b882b66583b273865382536372b35265325320321063b886a0317053b78073a8538753a672a3723172a0726072b3a08230531072103210a8b753b731b7b1a571a5ba75a175b07380738753b3a05310))).map Grid.toRows)
private def box30328_30_gram453_run0 : Option (Grid 12) := box30328_30_gram453_run0Rows.map Grid.ofRows
private theorem box30328_30_gram453_run0_eq : (box30328_30_gram452_left.bind (run row30328Orientation.signs 32 0x76536382536286528532653263b882b66583b273865382536372b35265325320321063b886a0317053b78073a8538753a672a3723172a0726072b3a08230531072103210a8b753b731b7b1a571a5ba75a175b07380738753b3a05310)) = box30328_30_gram453_run0 := by decide +kernel

private def box30328_30_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram453_run0.bind (run row30328Orientation.signs 14 0x76536382536286528532653263b882b66583b273865382536372b352))).map Grid.toRows)
private def box30328_30_gram453_run32 : Option (Grid 12) := box30328_30_gram453_run32Rows.map Grid.ofRows
private theorem box30328_30_gram453_run32_eq : (box30328_30_gram453_run0.bind (run row30328Orientation.signs 14 0x76536382536286528532653263b882b66583b273865382536372b352)) = box30328_30_gram453_run32 := by decide +kernel

private theorem box30328_30_gram453_run : box30328_30_gram452_left.bind (run row30328Orientation.signs 46 0x76536382536286528532653263b882b66583b273865382536372b35265325320321063b886a0317053b78073a8538753a672a3723172a0726072b3a08230531072103210a8b753b731b7b1a571a5ba75a175b07380738753b3a05310) = box30328_30_gram453_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x76536382536286528532653263b882b66583b273865382536372b35265325320321063b886a0317053b78073a8538753a672a3723172a0726072b3a08230531072103210a8b753b731b7b1a571a5ba75a175b07380738753b3a05310 box30328_30_gram453_run0_eq (box30328_30_gram453_run32_eq)

def box30328_30_gram453 : Tree 12 := .close 46 0x76536382536286528532653263b882b66583b273865382536372b35265325320321063b886a0317053b78073a8538753a672a3723172a0726072b3a08230531072103210a8b753b731b7b1a571a5ba75a175b07380738753b3a05310
private theorem box30328_30_gram453_checked : box30328_30_gram453.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram452_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram453_run (by decide +kernel)

private def box30328_30_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram452_right.bind (run row30328Orientation.signs 8 0x517071507130317031b7b3a771a5ba75))).map Grid.toRows)
private def box30328_30_gram454_run0 : Option (Grid 12) := box30328_30_gram454_run0Rows.map Grid.ofRows
private theorem box30328_30_gram454_run0_eq : (box30328_30_gram452_right.bind (run row30328Orientation.signs 8 0x517071507130317031b7b3a771a5ba75)) = box30328_30_gram454_run0 := by decide +kernel

private theorem box30328_30_gram454_run : box30328_30_gram452_right.bind (run row30328Orientation.signs 8 0x517071507130317031b7b3a771a5ba75) = box30328_30_gram454_run0 :=
  box30328_30_gram454_run0_eq

def box30328_30_gram454 : Tree 12 := .close 8 0x517071507130317031b7b3a771a5ba75
private theorem box30328_30_gram454_checked : box30328_30_gram454.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram452_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram454_run (by decide +kernel)

def box30328_30_gram452 : Tree 12 := .split 29 0x53b7b073a372b3a03210a37231723210b0733172b3a03210a3723172a072b052b271a0513270721071a5a175a172721071a5a172712031202150 5 7 (-159934907026389) box30328_30_gram453 box30328_30_gram454
private theorem box30328_30_gram452_checked : box30328_30_gram452.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram451_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram452_run box30328_30_gram452_left_eq box30328_30_gram452_right_eq box30328_30_gram453_checked box30328_30_gram454_checked

private def box30328_30_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram451_right.bind (run row30328Orientation.signs 31 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a07272a0a072a051a17271a5a172712031202150))).map Grid.toRows)
private def box30328_30_gram455_run0 : Option (Grid 12) := box30328_30_gram455_run0Rows.map Grid.ofRows
private theorem box30328_30_gram455_run0_eq : (box30328_30_gram451_right.bind (run row30328Orientation.signs 31 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a07272a0a072a051a17271a5a172712031202150)) = box30328_30_gram455_run0 := by decide +kernel

private theorem box30328_30_gram455_run : box30328_30_gram451_right.bind (run row30328Orientation.signs 31 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a07272a0a072a051a17271a5a172712031202150) = box30328_30_gram455_run0 :=
  box30328_30_gram455_run0_eq

private def box30328_30_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram455_run0 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram455_left : Option (Grid 12) := box30328_30_gram455_leftRows.map Grid.ofRows
private theorem box30328_30_gram455_left_eq : splitChild? row30328Orientation.signs box30328_30_gram455_run0 0 0 5 7 (-159934907026389) false = box30328_30_gram455_left := by decide +kernel

private def box30328_30_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram455_run0 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram455_right : Option (Grid 12) := box30328_30_gram455_rightRows.map Grid.ofRows
private theorem box30328_30_gram455_right_eq : splitChild? row30328Orientation.signs box30328_30_gram455_run0 0 0 5 7 (-159934907026389) true = box30328_30_gram455_right := by decide +kernel

private def box30328_30_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram455_left.bind (run row30328Orientation.signs 32 0x53b78073a85387533172a8b0b3a032a05310a3b753b7807387533172b3a032a05310a3b753b7b3a0a3b7b3a0a3b7b073b3a0a8b7a3b73172b3a0a3b7b3a072a0a0b571a5b0a58753a3726072b052a051a1b0b2a072a032a0531053b7a0b5b0a5a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b0a5a672a372b052a051a1b0b2a072a03270a0b5b0a5b052a051b2a072a0a0b5b0a5ba75a172b052b271a05172a0))).map Grid.toRows)
private def box30328_30_gram456_run0 : Option (Grid 12) := box30328_30_gram456_run0Rows.map Grid.ofRows
private theorem box30328_30_gram456_run0_eq : (box30328_30_gram455_left.bind (run row30328Orientation.signs 32 0x53b78073a85387533172a8b0b3a032a05310a3b753b7807387533172b3a032a05310a3b753b7b3a0a3b7b3a0a3b7b073b3a0a8b7a3b73172b3a0a3b7b3a072a0a0b571a5b0a58753a3726072b052a051a1b0b2a072a032a0531053b7a0b5b0a5a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b0a5a672a372b052a051a1b0b2a072a03270a0b5b0a5b052a051b2a072a0a0b5b0a5ba75a172b052b271a05172a0)) = box30328_30_gram456_run0 := by decide +kernel

private def box30328_30_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram456_run0.bind (run row30328Orientation.signs 32 0x53b78073a85387533172a8b0b3a032a05310a3b753b7807387533172b3a032a05310a3b753b7b3a0a3b7b3a0a3b7b073b3a0a8b7a3b73172b3a0a3b7b3a072a0a0b571a5b0a58753a3726072b052a051a1b0b2a072a032a0531053b7a0b5b0a5a3723172))).map Grid.toRows)
private def box30328_30_gram456_run32 : Option (Grid 12) := box30328_30_gram456_run32Rows.map Grid.ofRows
private theorem box30328_30_gram456_run32_eq : (box30328_30_gram456_run0.bind (run row30328Orientation.signs 32 0x53b78073a85387533172a8b0b3a032a05310a3b753b7807387533172b3a032a05310a3b753b7b3a0a3b7b3a0a3b7b073b3a0a8b7a3b73172b3a0a3b7b3a072a0a0b571a5b0a58753a3726072b052a051a1b0b2a072a032a0531053b7a0b5b0a5a3723172)) = box30328_30_gram456_run32 := by decide +kernel

private def box30328_30_gram456_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram456_run32.bind (run row30328Orientation.signs 18 0x53b78073a85387533172a8b0b3a032a05310a3b753b7807387533172b3a032a05310a3b7))).map Grid.toRows)
private def box30328_30_gram456_run64 : Option (Grid 12) := box30328_30_gram456_run64Rows.map Grid.ofRows
private theorem box30328_30_gram456_run64_eq : (box30328_30_gram456_run32.bind (run row30328Orientation.signs 18 0x53b78073a85387533172a8b0b3a032a05310a3b753b7807387533172b3a032a05310a3b7)) = box30328_30_gram456_run64 := by decide +kernel

private theorem box30328_30_gram456_run : box30328_30_gram455_left.bind (run row30328Orientation.signs 82 0x53b78073a85387533172a8b0b3a032a05310a3b753b7807387533172b3a032a05310a3b753b7b3a0a3b7b3a0a3b7b073b3a0a8b7a3b73172b3a0a3b7b3a072a0a0b571a5b0a58753a3726072b052a051a1b0b2a072a032a0531053b7a0b5b0a5a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b0a5a672a372b052a051a1b0b2a072a03270a0b5b0a5b052a051b2a072a0a0b5b0a5ba75a172b052b271a05172a0) = box30328_30_gram456_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x53b78073a85387533172a8b0b3a032a05310a3b753b7807387533172b3a032a05310a3b753b7b3a0a3b7b3a0a3b7b073b3a0a8b7a3b73172b3a0a3b7b3a072a0a0b571a5b0a58753a3726072b052a051a1b0b2a072a032a0531053b7a0b5b0a5a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b0a5a672a372b052a051a1b0b2a072a03270a0b5b0a5b052a051b2a072a0a0b5b0a5ba75a172b052b271a05172a0 box30328_30_gram456_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x53b78073a85387533172a8b0b3a032a05310a3b753b7807387533172b3a032a05310a3b753b7b3a0a3b7b3a0a3b7b073b3a0a8b7a3b73172b3a0a3b7b3a072a0a0b571a5b0a58753a3726072b052a051a1b0b2a072a032a0531053b7a0b5b0a5a3723172 box30328_30_gram456_run32_eq (box30328_30_gram456_run64_eq))

private def box30328_30_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram456_run64 0 0 0 7 (114081575582837) false).map Grid.toRows)
private def box30328_30_gram456_left : Option (Grid 12) := box30328_30_gram456_leftRows.map Grid.ofRows
private theorem box30328_30_gram456_left_eq : splitChild? row30328Orientation.signs box30328_30_gram456_run64 0 0 0 7 (114081575582837) false = box30328_30_gram456_left := by decide +kernel

private def box30328_30_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram456_run64 0 0 0 7 (114081575582837) true).map Grid.toRows)
private def box30328_30_gram456_right : Option (Grid 12) := box30328_30_gram456_rightRows.map Grid.ofRows
private theorem box30328_30_gram456_right_eq : splitChild? row30328Orientation.signs box30328_30_gram456_run64 0 0 0 7 (114081575582837) true = box30328_30_gram456_right := by decide +kernel

private def box30328_30_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram456_left.bind (run row30328Orientation.signs 22 0x807387628052763272a063b882b68653a25382536372653263705310321063b8607286a0b370317082307120))).map Grid.toRows)
private def box30328_30_gram457_run0 : Option (Grid 12) := box30328_30_gram457_run0Rows.map Grid.ofRows
private theorem box30328_30_gram457_run0_eq : (box30328_30_gram456_left.bind (run row30328Orientation.signs 22 0x807387628052763272a063b882b68653a25382536372653263705310321063b8607286a0b370317082307120)) = box30328_30_gram457_run0 := by decide +kernel

private theorem box30328_30_gram457_run : box30328_30_gram456_left.bind (run row30328Orientation.signs 22 0x807387628052763272a063b882b68653a25382536372653263705310321063b8607286a0b370317082307120) = box30328_30_gram457_run0 :=
  box30328_30_gram457_run0_eq

def box30328_30_gram457 : Tree 12 := .close 22 0x807387628052763272a063b882b68653a25382536372653263705310321063b8607286a0b370317082307120
private theorem box30328_30_gram457_checked : box30328_30_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram456_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram457_run (by decide +kernel)

private def box30328_30_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram456_right.bind (run row30328Orientation.signs 32 0x7652763263b86587728682768675876565837263825363728732653272a087305310321063b853b782b680b686a0b2a0b3703170b0738073a8538753a672a3723172a0726072a8b03270823072305310))).map Grid.toRows)
private def box30328_30_gram458_run0 : Option (Grid 12) := box30328_30_gram458_run0Rows.map Grid.ofRows
private theorem box30328_30_gram458_run0_eq : (box30328_30_gram456_right.bind (run row30328Orientation.signs 32 0x7652763263b86587728682768675876565837263825363728732653272a087305310321063b853b782b680b686a0b2a0b3703170b0738073a8538753a672a3723172a0726072a8b03270823072305310)) = box30328_30_gram458_run0 := by decide +kernel

private def box30328_30_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram458_run0.bind (run row30328Orientation.signs 8 0x7652763263b865877286827686758765))).map Grid.toRows)
private def box30328_30_gram458_run32 : Option (Grid 12) := box30328_30_gram458_run32Rows.map Grid.ofRows
private theorem box30328_30_gram458_run32_eq : (box30328_30_gram458_run0.bind (run row30328Orientation.signs 8 0x7652763263b865877286827686758765)) = box30328_30_gram458_run32 := by decide +kernel

private theorem box30328_30_gram458_run : box30328_30_gram456_right.bind (run row30328Orientation.signs 40 0x7652763263b86587728682768675876565837263825363728732653272a087305310321063b853b782b680b686a0b2a0b3703170b0738073a8538753a672a3723172a0726072a8b03270823072305310) = box30328_30_gram458_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x7652763263b86587728682768675876565837263825363728732653272a087305310321063b853b782b680b686a0b2a0b3703170b0738073a8538753a672a3723172a0726072a8b03270823072305310 box30328_30_gram458_run0_eq (box30328_30_gram458_run32_eq)

def box30328_30_gram458 : Tree 12 := .close 40 0x7652763263b86587728682768675876565837263825363728732653272a087305310321063b853b782b680b686a0b2a0b3703170b0738073a8538753a672a3723172a0726072a8b03270823072305310
private theorem box30328_30_gram458_checked : box30328_30_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram456_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram458_run (by decide +kernel)

def box30328_30_gram456 : Tree 12 := .split 82 0x53b78073a85387533172a8b0b3a032a05310a3b753b7807387533172b3a032a05310a3b753b7b3a0a3b7b3a0a3b7b073b3a0a8b7a3b73172b3a0a3b7b3a072a0a0b571a5b0a58753a3726072b052a051a1b0b2a072a032a0531053b7a0b5b0a5a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b0a5a672a372b052a051a1b0b2a072a03270a0b5b0a5b052a051b2a072a0a0b5b0a5ba75a172b052b271a05172a0 0 7 (114081575582837) box30328_30_gram457 box30328_30_gram458
private theorem box30328_30_gram456_checked : box30328_30_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram455_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram456_run box30328_30_gram456_left_eq box30328_30_gram456_right_eq box30328_30_gram457_checked box30328_30_gram458_checked

private def box30328_30_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram455_right.bind (run row30328Orientation.signs 32 0x7063605263b8658386536372b35286a05310321063b853b786738073a853875363a2b3a0637031705310a8b7a3b753b7a2b5b275875363a2a67231726072b3a072a032a05310a3b753b7a0b7b0a7a2b572b5b275b052b271a051b3a07210a0b7b0a7b1a571a5a1756572a372a1723172b052b271a0513270721071a5a172721065a7b3a771a5ba75))).map Grid.toRows)
private def box30328_30_gram459_run0 : Option (Grid 12) := box30328_30_gram459_run0Rows.map Grid.ofRows
private theorem box30328_30_gram459_run0_eq : (box30328_30_gram455_right.bind (run row30328Orientation.signs 32 0x7063605263b8658386536372b35286a05310321063b853b786738073a853875363a2b3a0637031705310a8b7a3b753b7a2b5b275875363a2a67231726072b3a072a032a05310a3b753b7a0b7b0a7a2b572b5b275b052b271a051b3a07210a0b7b0a7b1a571a5a1756572a372a1723172b052b271a0513270721071a5a172721065a7b3a771a5ba75)) = box30328_30_gram459_run0 := by decide +kernel

private def box30328_30_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram459_run0.bind (run row30328Orientation.signs 32 0x7063605263b8658386536372b35286a05310321063b853b786738073a853875363a2b3a0637031705310a8b7a3b753b7a2b5b275875363a2a67231726072b3a072a032a05310a3b7))).map Grid.toRows)
private def box30328_30_gram459_run32 : Option (Grid 12) := box30328_30_gram459_run32Rows.map Grid.ofRows
private theorem box30328_30_gram459_run32_eq : (box30328_30_gram459_run0.bind (run row30328Orientation.signs 32 0x7063605263b8658386536372b35286a05310321063b853b786738073a853875363a2b3a0637031705310a8b7a3b753b7a2b5b275875363a2a67231726072b3a072a032a05310a3b7)) = box30328_30_gram459_run32 := by decide +kernel

private def box30328_30_gram459_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram459_run32.bind (run row30328Orientation.signs 4 0x7063605263b86583))).map Grid.toRows)
private def box30328_30_gram459_run64 : Option (Grid 12) := box30328_30_gram459_run64Rows.map Grid.ofRows
private theorem box30328_30_gram459_run64_eq : (box30328_30_gram459_run32.bind (run row30328Orientation.signs 4 0x7063605263b86583)) = box30328_30_gram459_run64 := by decide +kernel

private theorem box30328_30_gram459_run : box30328_30_gram455_right.bind (run row30328Orientation.signs 68 0x7063605263b8658386536372b35286a05310321063b853b786738073a853875363a2b3a0637031705310a8b7a3b753b7a2b5b275875363a2a67231726072b3a072a032a05310a3b753b7a0b7b0a7a2b572b5b275b052b271a051b3a07210a0b7b0a7b1a571a5a1756572a372a1723172b052b271a0513270721071a5a172721065a7b3a771a5ba75) = box30328_30_gram459_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x7063605263b8658386536372b35286a05310321063b853b786738073a853875363a2b3a0637031705310a8b7a3b753b7a2b5b275875363a2a67231726072b3a072a032a05310a3b753b7a0b7b0a7a2b572b5b275b052b271a051b3a07210a0b7b0a7b1a571a5a1756572a372a1723172b052b271a0513270721071a5a172721065a7b3a771a5ba75 box30328_30_gram459_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x7063605263b8658386536372b35286a05310321063b853b786738073a853875363a2b3a0637031705310a8b7a3b753b7a2b5b275875363a2a67231726072b3a072a032a05310a3b7 box30328_30_gram459_run32_eq (box30328_30_gram459_run64_eq))

def box30328_30_gram459 : Tree 12 := .close 68 0x7063605263b8658386536372b35286a05310321063b853b786738073a853875363a2b3a0637031705310a8b7a3b753b7a2b5b275875363a2a67231726072b3a072a032a05310a3b753b7a0b7b0a7a2b572b5b275b052b271a051b3a07210a0b7b0a7b1a571a5a1756572a372a1723172b052b271a0513270721071a5a172721065a7b3a771a5ba75
private theorem box30328_30_gram459_checked : box30328_30_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram455_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram459_run (by decide +kernel)

def box30328_30_gram455 : Tree 12 := .split 31 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a07272a0a072a051a17271a5a172712031202150 5 7 (-159934907026389) box30328_30_gram456 box30328_30_gram459
private theorem box30328_30_gram455_checked : box30328_30_gram455.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram451_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram455_run box30328_30_gram455_left_eq box30328_30_gram455_right_eq box30328_30_gram456_checked box30328_30_gram459_checked

def box30328_30_gram451 : Tree 12 := .split 10 0x72a0a07272a0a07272a6a073a672637232707230 0 5 (130922616308685) box30328_30_gram452 box30328_30_gram455
private theorem box30328_30_gram451_checked : box30328_30_gram451.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram445_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram451_run box30328_30_gram451_left_eq box30328_30_gram451_right_eq box30328_30_gram452_checked box30328_30_gram455_checked

def box30328_30_gram445 : Tree 12 := .split 3 0x71a5a1b5ba75 0 7 (108467895340888) box30328_30_gram446 box30328_30_gram451
private theorem box30328_30_gram445_checked : box30328_30_gram445.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram444_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram445_run box30328_30_gram445_left_eq box30328_30_gram445_right_eq box30328_30_gram446_checked box30328_30_gram451_checked

private def box30328_30_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram444_right.bind (run row30328Orientation.signs 3 0xb2a6a672ba75))).map Grid.toRows)
private def box30328_30_gram460_run0 : Option (Grid 12) := box30328_30_gram460_run0Rows.map Grid.ofRows
private theorem box30328_30_gram460_run0_eq : (box30328_30_gram444_right.bind (run row30328Orientation.signs 3 0xb2a6a672ba75)) = box30328_30_gram460_run0 := by decide +kernel

private theorem box30328_30_gram460_run : box30328_30_gram444_right.bind (run row30328Orientation.signs 3 0xb2a6a672ba75) = box30328_30_gram460_run0 :=
  box30328_30_gram460_run0_eq

private def box30328_30_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram460_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram460_left : Option (Grid 12) := box30328_30_gram460_leftRows.map Grid.ofRows
private theorem box30328_30_gram460_left_eq : splitChild? row30328Orientation.signs box30328_30_gram460_run0 0 0 0 7 (108467895340888) false = box30328_30_gram460_left := by decide +kernel

private def box30328_30_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram460_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram460_right : Option (Grid 12) := box30328_30_gram460_rightRows.map Grid.ofRows
private theorem box30328_30_gram460_right_eq : splitChild? row30328Orientation.signs box30328_30_gram460_run0 0 0 0 7 (108467895340888) true = box30328_30_gram460_right := by decide +kernel

private def box30328_30_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram460_left.bind (run row30328Orientation.signs 12 0xa07575b0a0b7a0b5b052b210b0a7a051a120a0b7b052a051))).map Grid.toRows)
private def box30328_30_gram461_run0 : Option (Grid 12) := box30328_30_gram461_run0Rows.map Grid.ofRows
private theorem box30328_30_gram461_run0_eq : (box30328_30_gram460_left.bind (run row30328Orientation.signs 12 0xa07575b0a0b7a0b5b052b210b0a7a051a120a0b7b052a051)) = box30328_30_gram461_run0 := by decide +kernel

private theorem box30328_30_gram461_run : box30328_30_gram460_left.bind (run row30328Orientation.signs 12 0xa07575b0a0b7a0b5b052b210b0a7a051a120a0b7b052a051) = box30328_30_gram461_run0 :=
  box30328_30_gram461_run0_eq

def box30328_30_gram461 : Tree 12 := .close 12 0xa07575b0a0b7a0b5b052b210b0a7a051a120a0b7b052a051
private theorem box30328_30_gram461_checked : box30328_30_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram460_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram461_run (by decide +kernel)

private def box30328_30_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram460_right.bind (run row30328Orientation.signs 5 0x71a5a1b77120b3a77230))).map Grid.toRows)
private def box30328_30_gram462_run0 : Option (Grid 12) := box30328_30_gram462_run0Rows.map Grid.ofRows
private theorem box30328_30_gram462_run0_eq : (box30328_30_gram460_right.bind (run row30328Orientation.signs 5 0x71a5a1b77120b3a77230)) = box30328_30_gram462_run0 := by decide +kernel

private theorem box30328_30_gram462_run : box30328_30_gram460_right.bind (run row30328Orientation.signs 5 0x71a5a1b77120b3a77230) = box30328_30_gram462_run0 :=
  box30328_30_gram462_run0_eq

private def box30328_30_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram462_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram462_left : Option (Grid 12) := box30328_30_gram462_leftRows.map Grid.ofRows
private theorem box30328_30_gram462_left_eq : splitChild? row30328Orientation.signs box30328_30_gram462_run0 0 0 0 5 (130922616308685) false = box30328_30_gram462_left := by decide +kernel

private def box30328_30_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram462_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram462_right : Option (Grid 12) := box30328_30_gram462_rightRows.map Grid.ofRows
private theorem box30328_30_gram462_right_eq : splitChild? row30328Orientation.signs box30328_30_gram462_run0 0 0 0 5 (130922616308685) true = box30328_30_gram462_right := by decide +kernel

private def box30328_30_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram462_left.bind (run row30328Orientation.signs 4 0x5170715071202150))).map Grid.toRows)
private def box30328_30_gram463_run0 : Option (Grid 12) := box30328_30_gram463_run0Rows.map Grid.ofRows
private theorem box30328_30_gram463_run0_eq : (box30328_30_gram462_left.bind (run row30328Orientation.signs 4 0x5170715071202150)) = box30328_30_gram463_run0 := by decide +kernel

private theorem box30328_30_gram463_run : box30328_30_gram462_left.bind (run row30328Orientation.signs 4 0x5170715071202150) = box30328_30_gram463_run0 :=
  box30328_30_gram463_run0_eq

def box30328_30_gram463 : Tree 12 := .close 4 0x5170715071202150
private theorem box30328_30_gram463_checked : box30328_30_gram463.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram462_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram463_run (by decide +kernel)

private def box30328_30_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram462_right.bind (run row30328Orientation.signs 32 0x76535362653263b86583865363728650b3105310321063b853b78073b3a0317087656572a3723172607272a032a0a0b7b0a7a2b58675b2756572a372b052a0513270b2107210b0a7b1a571a5a175a1b771a5a17272a071203120a0b7b052a0512150))).map Grid.toRows)
private def box30328_30_gram464_run0 : Option (Grid 12) := box30328_30_gram464_run0Rows.map Grid.ofRows
private theorem box30328_30_gram464_run0_eq : (box30328_30_gram462_right.bind (run row30328Orientation.signs 32 0x76535362653263b86583865363728650b3105310321063b853b78073b3a0317087656572a3723172607272a032a0a0b7b0a7a2b58675b2756572a372b052a0513270b2107210b0a7b1a571a5a175a1b771a5a17272a071203120a0b7b052a0512150)) = box30328_30_gram464_run0 := by decide +kernel

private def box30328_30_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram464_run0.bind (run row30328Orientation.signs 17 0x76535362653263b86583865363728650b3105310321063b853b78073b3a031708765))).map Grid.toRows)
private def box30328_30_gram464_run32 : Option (Grid 12) := box30328_30_gram464_run32Rows.map Grid.ofRows
private theorem box30328_30_gram464_run32_eq : (box30328_30_gram464_run0.bind (run row30328Orientation.signs 17 0x76535362653263b86583865363728650b3105310321063b853b78073b3a031708765)) = box30328_30_gram464_run32 := by decide +kernel

private theorem box30328_30_gram464_run : box30328_30_gram462_right.bind (run row30328Orientation.signs 49 0x76535362653263b86583865363728650b3105310321063b853b78073b3a0317087656572a3723172607272a032a0a0b7b0a7a2b58675b2756572a372b052a0513270b2107210b0a7b1a571a5a175a1b771a5a17272a071203120a0b7b052a0512150) = box30328_30_gram464_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x76535362653263b86583865363728650b3105310321063b853b78073b3a0317087656572a3723172607272a032a0a0b7b0a7a2b58675b2756572a372b052a0513270b2107210b0a7b1a571a5a175a1b771a5a17272a071203120a0b7b052a0512150 box30328_30_gram464_run0_eq (box30328_30_gram464_run32_eq)

def box30328_30_gram464 : Tree 12 := .close 49 0x76535362653263b86583865363728650b3105310321063b853b78073b3a0317087656572a3723172607272a032a0a0b7b0a7a2b58675b2756572a372b052a0513270b2107210b0a7b1a571a5a175a1b771a5a17272a071203120a0b7b052a0512150
private theorem box30328_30_gram464_checked : box30328_30_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram462_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram464_run (by decide +kernel)

def box30328_30_gram462 : Tree 12 := .split 5 0x71a5a1b77120b3a77230 0 5 (130922616308685) box30328_30_gram463 box30328_30_gram464
private theorem box30328_30_gram462_checked : box30328_30_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram460_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram462_run box30328_30_gram462_left_eq box30328_30_gram462_right_eq box30328_30_gram463_checked box30328_30_gram464_checked

def box30328_30_gram460 : Tree 12 := .split 3 0xb2a6a672ba75 0 7 (108467895340888) box30328_30_gram461 box30328_30_gram462
private theorem box30328_30_gram460_checked : box30328_30_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram444_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram460_run box30328_30_gram460_left_eq box30328_30_gram460_right_eq box30328_30_gram461_checked box30328_30_gram462_checked

def box30328_30_gram444 : Tree 12 := .split 1 0x2150 5 7 (-150019060492472) box30328_30_gram445 box30328_30_gram460
theorem box30328_30_gram444_checked : box30328_30_gram444.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram443_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram444_run box30328_30_gram444_left_eq box30328_30_gram444_right_eq box30328_30_gram445_checked box30328_30_gram460_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
