module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

/-! # Gram checks for row 30493 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram20_right.bind (run row30493Orientation.signs 4 0x9082983287208253))).map Grid.toRows)
private def box30493_11_gram36_run0 : Option (Grid 12) := box30493_11_gram36_run0Rows.map Grid.ofRows
private theorem box30493_11_gram36_run0_eq : (box30493_11_gram20_right.bind (run row30493Orientation.signs 4 0x9082983287208253)) = box30493_11_gram36_run0 := by decide +kernel

private theorem box30493_11_gram36_run : box30493_11_gram20_right.bind (run row30493Orientation.signs 4 0x9082983287208253) = box30493_11_gram36_run0 :=
  box30493_11_gram36_run0_eq

private def box30493_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram36_run0 0 0 2 3 (73648891120961) false).map Grid.toRows)
private def box30493_11_gram36_left : Option (Grid 12) := box30493_11_gram36_leftRows.map Grid.ofRows
private theorem box30493_11_gram36_left_eq : splitChild? row30493Orientation.signs box30493_11_gram36_run0 0 0 2 3 (73648891120961) false = box30493_11_gram36_left := by decide +kernel

private def box30493_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram36_run0 0 0 2 3 (73648891120961) true).map Grid.toRows)
private def box30493_11_gram36_right : Option (Grid 12) := box30493_11_gram36_rightRows.map Grid.ofRows
private theorem box30493_11_gram36_right_eq : splitChild? row30493Orientation.signs box30493_11_gram36_run0 0 0 2 3 (73648891120961) true = box30493_11_gram36_right := by decide +kernel

private def box30493_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram36_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_11_gram37_run0 : Option (Grid 12) := box30493_11_gram37_run0Rows.map Grid.ofRows
private theorem box30493_11_gram37_run0_eq : (box30493_11_gram36_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_11_gram37_run0 := by decide +kernel

private theorem box30493_11_gram37_run : box30493_11_gram36_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_11_gram37_run0 :=
  box30493_11_gram37_run0_eq

private def box30493_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram37_run0 0 0 3 5 (-99728059999346) false).map Grid.toRows)
private def box30493_11_gram37_left : Option (Grid 12) := box30493_11_gram37_leftRows.map Grid.ofRows
private theorem box30493_11_gram37_left_eq : splitChild? row30493Orientation.signs box30493_11_gram37_run0 0 0 3 5 (-99728059999346) false = box30493_11_gram37_left := by decide +kernel

private def box30493_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram37_run0 0 0 3 5 (-99728059999346) true).map Grid.toRows)
private def box30493_11_gram37_right : Option (Grid 12) := box30493_11_gram37_rightRows.map Grid.ofRows
private theorem box30493_11_gram37_right_eq : splitChild? row30493Orientation.signs box30493_11_gram37_run0 0 0 3 5 (-99728059999346) true = box30493_11_gram37_right := by decide +kernel

private def box30493_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram37_left.bind (run row30493Orientation.signs 13 0xa3b8b276b860b375b07576838073875386536352605275325032))).map Grid.toRows)
private def box30493_11_gram38_run0 : Option (Grid 12) := box30493_11_gram38_run0Rows.map Grid.ofRows
private theorem box30493_11_gram38_run0_eq : (box30493_11_gram37_left.bind (run row30493Orientation.signs 13 0xa3b8b276b860b375b07576838073875386536352605275325032)) = box30493_11_gram38_run0 := by decide +kernel

private theorem box30493_11_gram38_run : box30493_11_gram37_left.bind (run row30493Orientation.signs 13 0xa3b8b276b860b375b07576838073875386536352605275325032) = box30493_11_gram38_run0 :=
  box30493_11_gram38_run0_eq

private def box30493_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram38_run0 0 0 2 3 (68833599049375) false).map Grid.toRows)
private def box30493_11_gram38_left : Option (Grid 12) := box30493_11_gram38_leftRows.map Grid.ofRows
private theorem box30493_11_gram38_left_eq : splitChild? row30493Orientation.signs box30493_11_gram38_run0 0 0 2 3 (68833599049375) false = box30493_11_gram38_left := by decide +kernel

private def box30493_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram38_run0 0 0 2 3 (68833599049375) true).map Grid.toRows)
private def box30493_11_gram38_right : Option (Grid 12) := box30493_11_gram38_rightRows.map Grid.ofRows
private theorem box30493_11_gram38_right_eq : splitChild? row30493Orientation.signs box30493_11_gram38_run0 0 0 2 3 (68833599049375) true = box30493_11_gram38_right := by decide +kernel

private def box30493_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram38_left.bind (run row30493Orientation.signs 1 0x7320))).map Grid.toRows)
private def box30493_11_gram39_run0 : Option (Grid 12) := box30493_11_gram39_run0Rows.map Grid.ofRows
private theorem box30493_11_gram39_run0_eq : (box30493_11_gram38_left.bind (run row30493Orientation.signs 1 0x7320)) = box30493_11_gram39_run0 := by decide +kernel

private theorem box30493_11_gram39_run : box30493_11_gram38_left.bind (run row30493Orientation.signs 1 0x7320) = box30493_11_gram39_run0 :=
  box30493_11_gram39_run0_eq

def box30493_11_gram39 : Tree 12 := .close 1 0x7320
private theorem box30493_11_gram39_checked : box30493_11_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram39_run (by decide +kernel)

private def box30493_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram38_right.bind (run row30493Orientation.signs 32 0x31bab375b175a194a982a382a231a194a2b3a1b3a982b560b16071203120a3b89286b276b3759175b075a2b39853a382b860b560716021507120b375b075a2b397837683a28380739563a2638753865382532153635260529832753270325032))).map Grid.toRows)
private def box30493_11_gram40_run0 : Option (Grid 12) := box30493_11_gram40_run0Rows.map Grid.ofRows
private theorem box30493_11_gram40_run0_eq : (box30493_11_gram38_right.bind (run row30493Orientation.signs 32 0x31bab375b175a194a982a382a231a194a2b3a1b3a982b560b16071203120a3b89286b276b3759175b075a2b39853a382b860b560716021507120b375b075a2b397837683a28380739563a2638753865382532153635260529832753270325032)) = box30493_11_gram40_run0 := by decide +kernel

private def box30493_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram40_run0.bind (run row30493Orientation.signs 16 0x31bab375b175a194a982a382a231a194a2b3a1b3a982b560b16071203120a3b8))).map Grid.toRows)
private def box30493_11_gram40_run32 : Option (Grid 12) := box30493_11_gram40_run32Rows.map Grid.ofRows
private theorem box30493_11_gram40_run32_eq : (box30493_11_gram40_run0.bind (run row30493Orientation.signs 16 0x31bab375b175a194a982a382a231a194a2b3a1b3a982b560b16071203120a3b8)) = box30493_11_gram40_run32 := by decide +kernel

private theorem box30493_11_gram40_run : box30493_11_gram38_right.bind (run row30493Orientation.signs 48 0x31bab375b175a194a982a382a231a194a2b3a1b3a982b560b16071203120a3b89286b276b3759175b075a2b39853a382b860b560716021507120b375b075a2b397837683a28380739563a2638753865382532153635260529832753270325032) = box30493_11_gram40_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0x31bab375b175a194a982a382a231a194a2b3a1b3a982b560b16071203120a3b89286b276b3759175b075a2b39853a382b860b560716021507120b375b075a2b397837683a28380739563a2638753865382532153635260529832753270325032 box30493_11_gram40_run0_eq (box30493_11_gram40_run32_eq)

def box30493_11_gram40 : Tree 12 := .close 48 0x31bab375b175a194a982a382a231a194a2b3a1b3a982b560b16071203120a3b89286b276b3759175b075a2b39853a382b860b560716021507120b375b075a2b397837683a28380739563a2638753865382532153635260529832753270325032
private theorem box30493_11_gram40_checked : box30493_11_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram40_run (by decide +kernel)

def box30493_11_gram38 : Tree 12 := .split 13 0xa3b8b276b860b375b07576838073875386536352605275325032 2 3 (68833599049375) box30493_11_gram39 box30493_11_gram40
private theorem box30493_11_gram38_checked : box30493_11_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram38_run box30493_11_gram38_left_eq box30493_11_gram38_right_eq box30493_11_gram39_checked box30493_11_gram40_checked

private def box30493_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram37_right.bind (run row30493Orientation.signs 32 0xa194a982a231a194a2b3a1b3a982a38291753175a2b3a382a2b3a3827160a2b3a382a2b3a382b1756175a2b3a382a2b3a382a2b3a382a2b3a2837120a3b89286b276b8539853b86076502150b375b07597837683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_11_gram41_run0 : Option (Grid 12) := box30493_11_gram41_run0Rows.map Grid.ofRows
private theorem box30493_11_gram41_run0_eq : (box30493_11_gram37_right.bind (run row30493Orientation.signs 32 0xa194a982a231a194a2b3a1b3a982a38291753175a2b3a382a2b3a3827160a2b3a382a2b3a382b1756175a2b3a382a2b3a382a2b3a382a2b3a2837120a3b89286b276b8539853b86076502150b375b07597837683807395638753865382536352605275325032)) = box30493_11_gram41_run0 := by decide +kernel

private def box30493_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram41_run0.bind (run row30493Orientation.signs 19 0xa194a982a231a194a2b3a1b3a982a38291753175a2b3a382a2b3a3827160a2b3a382a2b3a382))).map Grid.toRows)
private def box30493_11_gram41_run32 : Option (Grid 12) := box30493_11_gram41_run32Rows.map Grid.ofRows
private theorem box30493_11_gram41_run32_eq : (box30493_11_gram41_run0.bind (run row30493Orientation.signs 19 0xa194a982a231a194a2b3a1b3a982a38291753175a2b3a382a2b3a3827160a2b3a382a2b3a382)) = box30493_11_gram41_run32 := by decide +kernel

private theorem box30493_11_gram41_run : box30493_11_gram37_right.bind (run row30493Orientation.signs 51 0xa194a982a231a194a2b3a1b3a982a38291753175a2b3a382a2b3a3827160a2b3a382a2b3a382b1756175a2b3a382a2b3a382a2b3a382a2b3a2837120a3b89286b276b8539853b86076502150b375b07597837683807395638753865382536352605275325032) = box30493_11_gram41_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0xa194a982a231a194a2b3a1b3a982a38291753175a2b3a382a2b3a3827160a2b3a382a2b3a382b1756175a2b3a382a2b3a382a2b3a382a2b3a2837120a3b89286b276b8539853b86076502150b375b07597837683807395638753865382536352605275325032 box30493_11_gram41_run0_eq (box30493_11_gram41_run32_eq)

private def box30493_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram41_run32 0 0 2 3 (68833599049375) false).map Grid.toRows)
private def box30493_11_gram41_left : Option (Grid 12) := box30493_11_gram41_leftRows.map Grid.ofRows
private theorem box30493_11_gram41_left_eq : splitChild? row30493Orientation.signs box30493_11_gram41_run32 0 0 2 3 (68833599049375) false = box30493_11_gram41_left := by decide +kernel

private def box30493_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram41_run32 0 0 2 3 (68833599049375) true).map Grid.toRows)
private def box30493_11_gram41_right : Option (Grid 12) := box30493_11_gram41_rightRows.map Grid.ofRows
private theorem box30493_11_gram41_right_eq : splitChild? row30493Orientation.signs box30493_11_gram41_run32 0 0 2 3 (68833599049375) true = box30493_11_gram41_right := by decide +kernel

private def box30493_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram41_left.bind (run row30493Orientation.signs 1 0x7320))).map Grid.toRows)
private def box30493_11_gram42_run0 : Option (Grid 12) := box30493_11_gram42_run0Rows.map Grid.ofRows
private theorem box30493_11_gram42_run0_eq : (box30493_11_gram41_left.bind (run row30493Orientation.signs 1 0x7320)) = box30493_11_gram42_run0 := by decide +kernel

private theorem box30493_11_gram42_run : box30493_11_gram41_left.bind (run row30493Orientation.signs 1 0x7320) = box30493_11_gram42_run0 :=
  box30493_11_gram42_run0_eq

def box30493_11_gram42 : Tree 12 := .close 1 0x7320
private theorem box30493_11_gram42_checked : box30493_11_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram42_run (by decide +kernel)

private def box30493_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram41_right.bind (run row30493Orientation.signs 31 0x219591a4a194a1b3b1a3a982a3829832a231b16021509286b37561753175b075a194a2b37683956386538253a982a382635260529832953275325032a231))).map Grid.toRows)
private def box30493_11_gram43_run0 : Option (Grid 12) := box30493_11_gram43_run0Rows.map Grid.ofRows
private theorem box30493_11_gram43_run0_eq : (box30493_11_gram41_right.bind (run row30493Orientation.signs 31 0x219591a4a194a1b3b1a3a982a3829832a231b16021509286b37561753175b075a194a2b37683956386538253a982a382635260529832953275325032a231)) = box30493_11_gram43_run0 := by decide +kernel

private theorem box30493_11_gram43_run : box30493_11_gram41_right.bind (run row30493Orientation.signs 31 0x219591a4a194a1b3b1a3a982a3829832a231b16021509286b37561753175b075a194a2b37683956386538253a982a382635260529832953275325032a231) = box30493_11_gram43_run0 :=
  box30493_11_gram43_run0_eq

def box30493_11_gram43 : Tree 12 := .close 31 0x219591a4a194a1b3b1a3a982a3829832a231b16021509286b37561753175b075a194a2b37683956386538253a982a382635260529832953275325032a231
private theorem box30493_11_gram43_checked : box30493_11_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram43_run (by decide +kernel)

def box30493_11_gram41 : Tree 12 := .split 51 0xa194a982a231a194a2b3a1b3a982a38291753175a2b3a382a2b3a3827160a2b3a382a2b3a382b1756175a2b3a382a2b3a382a2b3a382a2b3a2837120a3b89286b276b8539853b86076502150b375b07597837683807395638753865382536352605275325032 2 3 (68833599049375) box30493_11_gram42 box30493_11_gram43
private theorem box30493_11_gram41_checked : box30493_11_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram41_run box30493_11_gram41_left_eq box30493_11_gram41_right_eq box30493_11_gram42_checked box30493_11_gram43_checked

def box30493_11_gram37 : Tree 12 := .split 1 0x7032 3 5 (-99728059999346) box30493_11_gram38 box30493_11_gram41
private theorem box30493_11_gram37_checked : box30493_11_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram37_run box30493_11_gram37_left_eq box30493_11_gram37_right_eq box30493_11_gram38_checked box30493_11_gram41_checked

private theorem box30493_11_gram44_run : box30493_11_gram36_right.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram36_right :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram36_right

private def box30493_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram36_right 0 0 3 5 (-99728059999346) false).map Grid.toRows)
private def box30493_11_gram44_left : Option (Grid 12) := box30493_11_gram44_leftRows.map Grid.ofRows
private theorem box30493_11_gram44_left_eq : splitChild? row30493Orientation.signs box30493_11_gram36_right 0 0 3 5 (-99728059999346) false = box30493_11_gram44_left := by decide +kernel

private def box30493_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram36_right 0 0 3 5 (-99728059999346) true).map Grid.toRows)
private def box30493_11_gram44_right : Option (Grid 12) := box30493_11_gram44_rightRows.map Grid.ofRows
private theorem box30493_11_gram44_right_eq : splitChild? row30493Orientation.signs box30493_11_gram36_right 0 0 3 5 (-99728059999346) true = box30493_11_gram44_right := by decide +kernel

private def box30493_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram44_left.bind (run row30493Orientation.signs 3 0x403131202153))).map Grid.toRows)
private def box30493_11_gram45_run0 : Option (Grid 12) := box30493_11_gram45_run0Rows.map Grid.ofRows
private theorem box30493_11_gram45_run0_eq : (box30493_11_gram44_left.bind (run row30493Orientation.signs 3 0x403131202153)) = box30493_11_gram45_run0 := by decide +kernel

private theorem box30493_11_gram45_run : box30493_11_gram44_left.bind (run row30493Orientation.signs 3 0x403131202153) = box30493_11_gram45_run0 :=
  box30493_11_gram45_run0_eq

private def box30493_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram45_run0 0 0 2 3 (78464183192547) false).map Grid.toRows)
private def box30493_11_gram45_left : Option (Grid 12) := box30493_11_gram45_leftRows.map Grid.ofRows
private theorem box30493_11_gram45_left_eq : splitChild? row30493Orientation.signs box30493_11_gram45_run0 0 0 2 3 (78464183192547) false = box30493_11_gram45_left := by decide +kernel

private def box30493_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram45_run0 0 0 2 3 (78464183192547) true).map Grid.toRows)
private def box30493_11_gram45_right : Option (Grid 12) := box30493_11_gram45_rightRows.map Grid.ofRows
private theorem box30493_11_gram45_right_eq : splitChild? row30493Orientation.signs box30493_11_gram45_run0 0 0 2 3 (78464183192547) true = box30493_11_gram45_right := by decide +kernel

private def box30493_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram45_left.bind (run row30493Orientation.signs 32 0x9583984343924382423184bab4a8429884924392b431423184bab175b1a4a1b34392b4314231b860b560a3b8b375b175b07543924231b860b560b07543924231b56043924391423171203120421092869185b075817398538160715061502150807395638753865382536352605298329532753270325032))).map Grid.toRows)
private def box30493_11_gram46_run0 : Option (Grid 12) := box30493_11_gram46_run0Rows.map Grid.ofRows
private theorem box30493_11_gram46_run0_eq : (box30493_11_gram45_left.bind (run row30493Orientation.signs 32 0x9583984343924382423184bab4a8429884924392b431423184bab175b1a4a1b34392b4314231b860b560a3b8b375b175b07543924231b860b560b07543924231b56043924391423171203120421092869185b075817398538160715061502150807395638753865382536352605298329532753270325032)) = box30493_11_gram46_run0 := by decide +kernel

private def box30493_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram46_run0.bind (run row30493Orientation.signs 28 0x9583984343924382423184bab4a8429884924392b431423184bab175b1a4a1b34392b4314231b860b560a3b8b375b175b07543924231b860))).map Grid.toRows)
private def box30493_11_gram46_run32 : Option (Grid 12) := box30493_11_gram46_run32Rows.map Grid.ofRows
private theorem box30493_11_gram46_run32_eq : (box30493_11_gram46_run0.bind (run row30493Orientation.signs 28 0x9583984343924382423184bab4a8429884924392b431423184bab175b1a4a1b34392b4314231b860b560a3b8b375b175b07543924231b860)) = box30493_11_gram46_run32 := by decide +kernel

private theorem box30493_11_gram46_run : box30493_11_gram45_left.bind (run row30493Orientation.signs 60 0x9583984343924382423184bab4a8429884924392b431423184bab175b1a4a1b34392b4314231b860b560a3b8b375b175b07543924231b860b560b07543924231b56043924391423171203120421092869185b075817398538160715061502150807395638753865382536352605298329532753270325032) = box30493_11_gram46_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x9583984343924382423184bab4a8429884924392b431423184bab175b1a4a1b34392b4314231b860b560a3b8b375b175b07543924231b860b560b07543924231b56043924391423171203120421092869185b075817398538160715061502150807395638753865382536352605298329532753270325032 box30493_11_gram46_run0_eq (box30493_11_gram46_run32_eq)

def box30493_11_gram46 : Tree 12 := .close 60 0x9583984343924382423184bab4a8429884924392b431423184bab175b1a4a1b34392b4314231b860b560a3b8b375b175b07543924231b860b560b07543924231b56043924391423171203120421092869185b075817398538160715061502150807395638753865382536352605298329532753270325032
private theorem box30493_11_gram46_checked : box30493_11_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram46_run (by decide +kernel)

private def box30493_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram45_right.bind (run row30493Orientation.signs 32 0x98212180821081ba91a4a194a1b3b1a3a982a382b8a0a280b160a286a061a6b0a680a0b8b075a2b3a061a6b0a280b860b560b230a3b8a0b8b375b075a0414031b860b560a1859175b075a5b3a083817343924231b56071203120a3b89286b375b075985343924231b860b56081606150215031209286b0759783807395638753865382532153635260529832753270325032))).map Grid.toRows)
private def box30493_11_gram47_run0 : Option (Grid 12) := box30493_11_gram47_run0Rows.map Grid.ofRows
private theorem box30493_11_gram47_run0_eq : (box30493_11_gram45_right.bind (run row30493Orientation.signs 32 0x98212180821081ba91a4a194a1b3b1a3a982a382b8a0a280b160a286a061a6b0a680a0b8b075a2b3a061a6b0a280b860b560b230a3b8a0b8b375b075a0414031b860b560a1859175b075a5b3a083817343924231b56071203120a3b89286b375b075985343924231b860b56081606150215031209286b0759783807395638753865382532153635260529832753270325032)) = box30493_11_gram47_run0 := by decide +kernel

private def box30493_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram47_run0.bind (run row30493Orientation.signs 32 0x98212180821081ba91a4a194a1b3b1a3a982a382b8a0a280b160a286a061a6b0a680a0b8b075a2b3a061a6b0a280b860b560b230a3b8a0b8b375b075a0414031b860b560a1859175b075a5b3a08381734392))).map Grid.toRows)
private def box30493_11_gram47_run32 : Option (Grid 12) := box30493_11_gram47_run32Rows.map Grid.ofRows
private theorem box30493_11_gram47_run32_eq : (box30493_11_gram47_run0.bind (run row30493Orientation.signs 32 0x98212180821081ba91a4a194a1b3b1a3a982a382b8a0a280b160a286a061a6b0a680a0b8b075a2b3a061a6b0a280b860b560b230a3b8a0b8b375b075a0414031b860b560a1859175b075a5b3a08381734392)) = box30493_11_gram47_run32 := by decide +kernel

private def box30493_11_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram47_run32.bind (run row30493Orientation.signs 9 0x98212180821081ba91a4a194a1b3b1a3a982))).map Grid.toRows)
private def box30493_11_gram47_run64 : Option (Grid 12) := box30493_11_gram47_run64Rows.map Grid.ofRows
private theorem box30493_11_gram47_run64_eq : (box30493_11_gram47_run32.bind (run row30493Orientation.signs 9 0x98212180821081ba91a4a194a1b3b1a3a982)) = box30493_11_gram47_run64 := by decide +kernel

private theorem box30493_11_gram47_run : box30493_11_gram45_right.bind (run row30493Orientation.signs 73 0x98212180821081ba91a4a194a1b3b1a3a982a382b8a0a280b160a286a061a6b0a680a0b8b075a2b3a061a6b0a280b860b560b230a3b8a0b8b375b075a0414031b860b560a1859175b075a5b3a083817343924231b56071203120a3b89286b375b075985343924231b860b56081606150215031209286b0759783807395638753865382532153635260529832753270325032) = box30493_11_gram47_run64 :=
  run_from_eq row30493Orientation.signs 32 41 0x98212180821081ba91a4a194a1b3b1a3a982a382b8a0a280b160a286a061a6b0a680a0b8b075a2b3a061a6b0a280b860b560b230a3b8a0b8b375b075a0414031b860b560a1859175b075a5b3a083817343924231b56071203120a3b89286b375b075985343924231b860b56081606150215031209286b0759783807395638753865382532153635260529832753270325032 box30493_11_gram47_run0_eq (run_from_eq row30493Orientation.signs 32 9 0x98212180821081ba91a4a194a1b3b1a3a982a382b8a0a280b160a286a061a6b0a680a0b8b075a2b3a061a6b0a280b860b560b230a3b8a0b8b375b075a0414031b860b560a1859175b075a5b3a08381734392 box30493_11_gram47_run32_eq (box30493_11_gram47_run64_eq))

def box30493_11_gram47 : Tree 12 := .close 73 0x98212180821081ba91a4a194a1b3b1a3a982a382b8a0a280b160a286a061a6b0a680a0b8b075a2b3a061a6b0a280b860b560b230a3b8a0b8b375b075a0414031b860b560a1859175b075a5b3a083817343924231b56071203120a3b89286b375b075985343924231b860b56081606150215031209286b0759783807395638753865382532153635260529832753270325032
private theorem box30493_11_gram47_checked : box30493_11_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram47_run (by decide +kernel)

def box30493_11_gram45 : Tree 12 := .split 3 0x403131202153 2 3 (78464183192547) box30493_11_gram46 box30493_11_gram47
private theorem box30493_11_gram45_checked : box30493_11_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram45_run box30493_11_gram45_left_eq box30493_11_gram45_right_eq box30493_11_gram46_checked box30493_11_gram47_checked

private def box30493_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram44_right.bind (run row30493Orientation.signs 2 0x21505032))).map Grid.toRows)
private def box30493_11_gram48_run0 : Option (Grid 12) := box30493_11_gram48_run0Rows.map Grid.ofRows
private theorem box30493_11_gram48_run0_eq : (box30493_11_gram44_right.bind (run row30493Orientation.signs 2 0x21505032)) = box30493_11_gram48_run0 := by decide +kernel

private theorem box30493_11_gram48_run : box30493_11_gram44_right.bind (run row30493Orientation.signs 2 0x21505032) = box30493_11_gram48_run0 :=
  box30493_11_gram48_run0_eq

private def box30493_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram48_run0 0 0 2 3 (78464183192547) false).map Grid.toRows)
private def box30493_11_gram48_left : Option (Grid 12) := box30493_11_gram48_leftRows.map Grid.ofRows
private theorem box30493_11_gram48_left_eq : splitChild? row30493Orientation.signs box30493_11_gram48_run0 0 0 2 3 (78464183192547) false = box30493_11_gram48_left := by decide +kernel

private def box30493_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram48_run0 0 0 2 3 (78464183192547) true).map Grid.toRows)
private def box30493_11_gram48_right : Option (Grid 12) := box30493_11_gram48_rightRows.map Grid.ofRows
private theorem box30493_11_gram48_right_eq : splitChild? row30493Orientation.signs box30493_11_gram48_run0 0 0 2 3 (78464183192547) true = box30493_11_gram48_right := by decide +kernel

private def box30493_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram48_left.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982a382b431a231a194a2b3a1b3a982a3824391b1759175a2b3816071203120a3b8a2839853b860b5602150a3b8b8969286b276b975b375b07597837683807398639563875386538253635260529832753270325032))).map Grid.toRows)
private def box30493_11_gram49_run0 : Option (Grid 12) := box30493_11_gram49_run0Rows.map Grid.ofRows
private theorem box30493_11_gram49_run0_eq : (box30493_11_gram48_left.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982a382b431a231a194a2b3a1b3a982a3824391b1759175a2b3816071203120a3b8a2839853b860b5602150a3b8b8969286b276b975b375b07597837683807398639563875386538253635260529832753270325032)) = box30493_11_gram49_run0 := by decide +kernel

private def box30493_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram49_run0.bind (run row30493Orientation.signs 15 0x81bab1a4a194a1b3a982a382b431a231a194a2b3a1b3a982a3824391b175))).map Grid.toRows)
private def box30493_11_gram49_run32 : Option (Grid 12) := box30493_11_gram49_run32Rows.map Grid.ofRows
private theorem box30493_11_gram49_run32_eq : (box30493_11_gram49_run0.bind (run row30493Orientation.signs 15 0x81bab1a4a194a1b3a982a382b431a231a194a2b3a1b3a982a3824391b175)) = box30493_11_gram49_run32 := by decide +kernel

private theorem box30493_11_gram49_run : box30493_11_gram48_left.bind (run row30493Orientation.signs 47 0x81bab1a4a194a1b3a982a382b431a231a194a2b3a1b3a982a3824391b1759175a2b3816071203120a3b8a2839853b860b5602150a3b8b8969286b276b975b375b07597837683807398639563875386538253635260529832753270325032) = box30493_11_gram49_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x81bab1a4a194a1b3a982a382b431a231a194a2b3a1b3a982a3824391b1759175a2b3816071203120a3b8a2839853b860b5602150a3b8b8969286b276b975b375b07597837683807398639563875386538253635260529832753270325032 box30493_11_gram49_run0_eq (box30493_11_gram49_run32_eq)

def box30493_11_gram49 : Tree 12 := .close 47 0x81bab1a4a194a1b3a982a382b431a231a194a2b3a1b3a982a3824391b1759175a2b3816071203120a3b8a2839853b860b5602150a3b8b8969286b276b975b375b07597837683807398639563875386538253635260529832753270325032
private theorem box30493_11_gram49_checked : box30493_11_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram49_run (by decide +kernel)

private def box30493_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram48_right.bind (run row30493Orientation.signs 32 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392a751a051b4314231a580b860b560a3b8a0b8b375b175b075a5b3a1b34392a0414231b560a3b8b375b1759175b075a1b3a08381734392903243914031b860b560b160712031204210a3b89286b375b1759175b07598534031b860b560215071203120b07597838073956387538653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_11_gram50_run0 : Option (Grid 12) := box30493_11_gram50_run0Rows.map Grid.ofRows
private theorem box30493_11_gram50_run0_eq : (box30493_11_gram48_right.bind (run row30493Orientation.signs 32 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392a751a051b4314231a580b860b560a3b8a0b8b375b175b075a5b3a1b34392a0414231b560a3b8b375b1759175b075a1b3a08381734392903243914031b860b560b160712031204210a3b89286b375b1759175b07598534031b860b560215071203120b07597838073956387538653825321536352605298329532753270325032)) = box30493_11_gram50_run0 := by decide +kernel

private def box30493_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram50_run0.bind (run row30493Orientation.signs 32 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392a751a051b4314231a580b860b560a3b8a0b8b375b175b075a5b3a1b34392a0414231b560a3b8b375b1759175b075a1b3a08381734392903243914031b860b560))).map Grid.toRows)
private def box30493_11_gram50_run32 : Option (Grid 12) := box30493_11_gram50_run32Rows.map Grid.ofRows
private theorem box30493_11_gram50_run32_eq : (box30493_11_gram50_run0.bind (run row30493Orientation.signs 32 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392a751a051b4314231a580b860b560a3b8a0b8b375b175b075a5b3a1b34392a0414231b560a3b8b375b1759175b075a1b3a08381734392903243914031b860b560)) = box30493_11_gram50_run32 := by decide +kernel

private def box30493_11_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram50_run32.bind (run row30493Orientation.signs 32 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392))).map Grid.toRows)
private def box30493_11_gram50_run64 : Option (Grid 12) := box30493_11_gram50_run64Rows.map Grid.ofRows
private theorem box30493_11_gram50_run64_eq : (box30493_11_gram50_run32.bind (run row30493Orientation.signs 32 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392)) = box30493_11_gram50_run64 := by decide +kernel

private def box30493_11_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram50_run64.bind (run row30493Orientation.signs 13 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471))).map Grid.toRows)
private def box30493_11_gram50_run96 : Option (Grid 12) := box30493_11_gram50_run96Rows.map Grid.ofRows
private theorem box30493_11_gram50_run96_eq : (box30493_11_gram50_run64.bind (run row30493Orientation.signs 13 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471)) = box30493_11_gram50_run96 := by decide +kernel

private theorem box30493_11_gram50_run : box30493_11_gram48_right.bind (run row30493Orientation.signs 109 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392a751a051b4314231a580b860b560a3b8a0b8b375b175b075a5b3a1b34392a0414231b560a3b8b375b1759175b075a1b3a08381734392903243914031b860b560b160712031204210a3b89286b375b1759175b07598534031b860b560215071203120b07597838073956387538653825321536352605298329532753270325032) = box30493_11_gram50_run96 :=
  run_from_eq row30493Orientation.signs 32 77 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392a751a051b4314231a580b860b560a3b8a0b8b375b175b075a5b3a1b34392a0414231b560a3b8b375b1759175b075a1b3a08381734392903243914031b860b560b160712031204210a3b89286b375b1759175b07598534031b860b560215071203120b07597838073956387538653825321536352605298329532753270325032 box30493_11_gram50_run0_eq (run_from_eq row30493Orientation.signs 32 45 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392a751a051b4314231a580b860b560a3b8a0b8b375b175b075a5b3a1b34392a0414231b560a3b8b375b1759175b075a1b3a08381734392903243914031b860b560 box30493_11_gram50_run32_eq (run_from_eq row30493Orientation.signs 32 13 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392 box30493_11_gram50_run64_eq (box30493_11_gram50_run96_eq)))

def box30493_11_gram50 : Tree 12 := .close 109 0x841081ba40984085b175b8a4b1a4a194a1b38492a98298425471b4314231a280b56084ba74ba43bab4a8b075b1a4a2b3b26384924392a051b4314231a580b280a280b860b56084ba43baa3b8b375b175b075b1a4a5b3a1b34392a751a051b4314231a580b860b560a3b8a0b8b375b175b075a5b3a1b34392a0414231b560a3b8b375b1759175b075a1b3a08381734392903243914031b860b560b160712031204210a3b89286b375b1759175b07598534031b860b560215071203120b07597838073956387538653825321536352605298329532753270325032
private theorem box30493_11_gram50_checked : box30493_11_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram50_run (by decide +kernel)

def box30493_11_gram48 : Tree 12 := .split 2 0x21505032 2 3 (78464183192547) box30493_11_gram49 box30493_11_gram50
private theorem box30493_11_gram48_checked : box30493_11_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram48_run box30493_11_gram48_left_eq box30493_11_gram48_right_eq box30493_11_gram49_checked box30493_11_gram50_checked

def box30493_11_gram44 : Tree 12 := .split 0 0x0 3 5 (-99728059999346) box30493_11_gram45 box30493_11_gram48
private theorem box30493_11_gram44_checked : box30493_11_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram44_run box30493_11_gram44_left_eq box30493_11_gram44_right_eq box30493_11_gram45_checked box30493_11_gram48_checked

def box30493_11_gram36 : Tree 12 := .split 4 0x9082983287208253 2 3 (73648891120961) box30493_11_gram37 box30493_11_gram44
theorem box30493_11_gram36_checked : box30493_11_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram36_run box30493_11_gram36_left_eq box30493_11_gram36_right_eq box30493_11_gram37_checked box30493_11_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
