module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.Bounds

/-! # Gram checks for row 23860 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram7_left.bind (run row23860Orientation.signs 4 0x43214251425354b1))).map Grid.toRows)
private def box23860_11_gram8_run0 : Option (Grid 12) := box23860_11_gram8_run0Rows.map Grid.ofRows
private theorem box23860_11_gram8_run0_eq : (box23860_11_gram7_left.bind (run row23860Orientation.signs 4 0x43214251425354b1)) = box23860_11_gram8_run0 := by decide +kernel

private theorem box23860_11_gram8_run : box23860_11_gram7_left.bind (run row23860Orientation.signs 4 0x43214251425354b1) = box23860_11_gram8_run0 :=
  box23860_11_gram8_run0_eq

private def box23860_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram8_run0 0 0 0 5 (185419257365096) false).map Grid.toRows)
private def box23860_11_gram8_left : Option (Grid 12) := box23860_11_gram8_leftRows.map Grid.ofRows
private theorem box23860_11_gram8_left_eq : splitChild? row23860Orientation.signs box23860_11_gram8_run0 0 0 0 5 (185419257365096) false = box23860_11_gram8_left := by decide +kernel

private def box23860_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram8_run0 0 0 0 5 (185419257365096) true).map Grid.toRows)
private def box23860_11_gram8_right : Option (Grid 12) := box23860_11_gram8_rightRows.map Grid.ofRows
private theorem box23860_11_gram8_right_eq : splitChild? row23860Orientation.signs box23860_11_gram8_run0 0 0 0 5 (185419257365096) true = box23860_11_gram8_right := by decide +kernel

private def box23860_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram8_left.bind (run row23860Orientation.signs 2 0x71205310))).map Grid.toRows)
private def box23860_11_gram9_run0 : Option (Grid 12) := box23860_11_gram9_run0Rows.map Grid.ofRows
private theorem box23860_11_gram9_run0_eq : (box23860_11_gram8_left.bind (run row23860Orientation.signs 2 0x71205310)) = box23860_11_gram9_run0 := by decide +kernel

private theorem box23860_11_gram9_run : box23860_11_gram8_left.bind (run row23860Orientation.signs 2 0x71205310) = box23860_11_gram9_run0 :=
  box23860_11_gram9_run0_eq

private def box23860_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram9_run0 0 0 1 11 (77798873050951) false).map Grid.toRows)
private def box23860_11_gram9_left : Option (Grid 12) := box23860_11_gram9_leftRows.map Grid.ofRows
private theorem box23860_11_gram9_left_eq : splitChild? row23860Orientation.signs box23860_11_gram9_run0 0 0 1 11 (77798873050951) false = box23860_11_gram9_left := by decide +kernel

private def box23860_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram9_run0 0 0 1 11 (77798873050951) true).map Grid.toRows)
private def box23860_11_gram9_right : Option (Grid 12) := box23860_11_gram9_rightRows.map Grid.ofRows
private theorem box23860_11_gram9_right_eq : splitChild? row23860Orientation.signs box23860_11_gram9_run0 0 0 1 11 (77798873050951) true = box23860_11_gram9_right := by decide +kernel

private def box23860_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram9_left.bind (run row23860Orientation.signs 29 0x738575327385753273857532738575323240213073854253753273859460324042536052753264b0654032404310738542534351405154b1b051))).map Grid.toRows)
private def box23860_11_gram10_run0 : Option (Grid 12) := box23860_11_gram10_run0Rows.map Grid.ofRows
private theorem box23860_11_gram10_run0_eq : (box23860_11_gram9_left.bind (run row23860Orientation.signs 29 0x738575327385753273857532738575323240213073854253753273859460324042536052753264b0654032404310738542534351405154b1b051)) = box23860_11_gram10_run0 := by decide +kernel

private theorem box23860_11_gram10_run : box23860_11_gram9_left.bind (run row23860Orientation.signs 29 0x738575327385753273857532738575323240213073854253753273859460324042536052753264b0654032404310738542534351405154b1b051) = box23860_11_gram10_run0 :=
  box23860_11_gram10_run0_eq

private def box23860_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram10_run0 0 0 0 5 (175126636757589) false).map Grid.toRows)
private def box23860_11_gram10_left : Option (Grid 12) := box23860_11_gram10_leftRows.map Grid.ofRows
private theorem box23860_11_gram10_left_eq : splitChild? row23860Orientation.signs box23860_11_gram10_run0 0 0 0 5 (175126636757589) false = box23860_11_gram10_left := by decide +kernel

private def box23860_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram10_run0 0 0 0 5 (175126636757589) true).map Grid.toRows)
private def box23860_11_gram10_right : Option (Grid 12) := box23860_11_gram10_rightRows.map Grid.ofRows
private theorem box23860_11_gram10_right_eq : splitChild? row23860Orientation.signs box23860_11_gram10_run0 0 0 0 5 (175126636757589) true = box23860_11_gram10_right := by decide +kernel

private def box23860_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram10_left.bind (run row23860Orientation.signs 26 0x5174715475327432713274a994a7738597a497539543753274324321946021303210738542536052753243514051215095305310))).map Grid.toRows)
private def box23860_11_gram11_run0 : Option (Grid 12) := box23860_11_gram11_run0Rows.map Grid.ofRows
private theorem box23860_11_gram11_run0_eq : (box23860_11_gram10_left.bind (run row23860Orientation.signs 26 0x5174715475327432713274a994a7738597a497539543753274324321946021303210738542536052753243514051215095305310)) = box23860_11_gram11_run0 := by decide +kernel

private theorem box23860_11_gram11_run : box23860_11_gram10_left.bind (run row23860Orientation.signs 26 0x5174715475327432713274a994a7738597a497539543753274324321946021303210738542536052753243514051215095305310) = box23860_11_gram11_run0 :=
  box23860_11_gram11_run0_eq

def box23860_11_gram11 : Tree 12 := .close 26 0x5174715475327432713274a994a7738597a497539543753274324321946021303210738542536052753243514051215095305310
private theorem box23860_11_gram11_checked : box23860_11_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram11_run (by decide +kernel)

private def box23860_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram10_right.bind (run row23860Orientation.signs 32 0x51747154754373427532713274a994a7738597a49753954375327432953194b091b0b960324074a9738597a4975342539543753274324351b0514051215095305310))).map Grid.toRows)
private def box23860_11_gram12_run0 : Option (Grid 12) := box23860_11_gram12_run0Rows.map Grid.ofRows
private theorem box23860_11_gram12_run0_eq : (box23860_11_gram10_right.bind (run row23860Orientation.signs 32 0x51747154754373427532713274a994a7738597a49753954375327432953194b091b0b960324074a9738597a4975342539543753274324351b0514051215095305310)) = box23860_11_gram12_run0 := by decide +kernel

private def box23860_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram12_run0.bind (run row23860Orientation.signs 1 0x5174))).map Grid.toRows)
private def box23860_11_gram12_run32 : Option (Grid 12) := box23860_11_gram12_run32Rows.map Grid.ofRows
private theorem box23860_11_gram12_run32_eq : (box23860_11_gram12_run0.bind (run row23860Orientation.signs 1 0x5174)) = box23860_11_gram12_run32 := by decide +kernel

private theorem box23860_11_gram12_run : box23860_11_gram10_right.bind (run row23860Orientation.signs 33 0x51747154754373427532713274a994a7738597a49753954375327432953194b091b0b960324074a9738597a4975342539543753274324351b0514051215095305310) = box23860_11_gram12_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x51747154754373427532713274a994a7738597a49753954375327432953194b091b0b960324074a9738597a4975342539543753274324351b0514051215095305310 box23860_11_gram12_run0_eq (box23860_11_gram12_run32_eq)

def box23860_11_gram12 : Tree 12 := .close 33 0x51747154754373427532713274a994a7738597a49753954375327432953194b091b0b960324074a9738597a4975342539543753274324351b0514051215095305310
private theorem box23860_11_gram12_checked : box23860_11_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram12_run (by decide +kernel)

def box23860_11_gram10 : Tree 12 := .split 29 0x738575327385753273857532738575323240213073854253753273859460324042536052753264b0654032404310738542534351405154b1b051 0 5 (175126636757589) box23860_11_gram11 box23860_11_gram12
private theorem box23860_11_gram10_checked : box23860_11_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram10_run box23860_11_gram10_left_eq box23860_11_gram10_right_eq box23860_11_gram11_checked box23860_11_gram12_checked

private def box23860_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram9_right.bind (run row23860Orientation.signs 20 0x738575327385753273857532738575323240738542537532324073856052435140516540425354b1))).map Grid.toRows)
private def box23860_11_gram13_run0 : Option (Grid 12) := box23860_11_gram13_run0Rows.map Grid.ofRows
private theorem box23860_11_gram13_run0_eq : (box23860_11_gram9_right.bind (run row23860Orientation.signs 20 0x738575327385753273857532738575323240738542537532324073856052435140516540425354b1)) = box23860_11_gram13_run0 := by decide +kernel

private theorem box23860_11_gram13_run : box23860_11_gram9_right.bind (run row23860Orientation.signs 20 0x738575327385753273857532738575323240738542537532324073856052435140516540425354b1) = box23860_11_gram13_run0 :=
  box23860_11_gram13_run0_eq

private def box23860_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram13_run0 0 0 0 5 (175126636757589) false).map Grid.toRows)
private def box23860_11_gram13_left : Option (Grid 12) := box23860_11_gram13_leftRows.map Grid.ofRows
private theorem box23860_11_gram13_left_eq : splitChild? row23860Orientation.signs box23860_11_gram13_run0 0 0 0 5 (175126636757589) false = box23860_11_gram13_left := by decide +kernel

private def box23860_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram13_run0 0 0 0 5 (175126636757589) true).map Grid.toRows)
private def box23860_11_gram13_right : Option (Grid 12) := box23860_11_gram13_rightRows.map Grid.ofRows
private theorem box23860_11_gram13_right_eq : splitChild? row23860Orientation.signs box23860_11_gram13_run0 0 0 0 5 (175126636757589) true = box23860_11_gram13_right := by decide +kernel

private def box23860_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram13_left.bind (run row23860Orientation.signs 32 0x43977395738597a497537532743285b194609540321074a994a795b6738597a49753425381539562753285b1923194b064b091b0b96092602130742032107385425381537053605275324351b05140513250215095305310))).map Grid.toRows)
private def box23860_11_gram14_run0 : Option (Grid 12) := box23860_11_gram14_run0Rows.map Grid.ofRows
private theorem box23860_11_gram14_run0_eq : (box23860_11_gram13_left.bind (run row23860Orientation.signs 32 0x43977395738597a497537532743285b194609540321074a994a795b6738597a49753425381539562753285b1923194b064b091b0b96092602130742032107385425381537053605275324351b05140513250215095305310)) = box23860_11_gram14_run0 := by decide +kernel

private def box23860_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram14_run0.bind (run row23860Orientation.signs 12 0x43977395738597a497537532743285b194609540321074a9))).map Grid.toRows)
private def box23860_11_gram14_run32 : Option (Grid 12) := box23860_11_gram14_run32Rows.map Grid.ofRows
private theorem box23860_11_gram14_run32_eq : (box23860_11_gram14_run0.bind (run row23860Orientation.signs 12 0x43977395738597a497537532743285b194609540321074a9)) = box23860_11_gram14_run32 := by decide +kernel

private theorem box23860_11_gram14_run : box23860_11_gram13_left.bind (run row23860Orientation.signs 44 0x43977395738597a497537532743285b194609540321074a994a795b6738597a49753425381539562753285b1923194b064b091b0b96092602130742032107385425381537053605275324351b05140513250215095305310) = box23860_11_gram14_run32 :=
  run_from_eq row23860Orientation.signs 32 12 0x43977395738597a497537532743285b194609540321074a994a795b6738597a49753425381539562753285b1923194b064b091b0b96092602130742032107385425381537053605275324351b05140513250215095305310 box23860_11_gram14_run0_eq (box23860_11_gram14_run32_eq)

def box23860_11_gram14 : Tree 12 := .close 44 0x43977395738597a497537532743285b194609540321074a994a795b6738597a49753425381539562753285b1923194b064b091b0b96092602130742032107385425381537053605275324351b05140513250215095305310
private theorem box23860_11_gram14_checked : box23860_11_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram14_run (by decide +kernel)

private def box23860_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram13_right.bind (run row23860Orientation.signs 29 0x74a994a797a49753742074a994a7738597a49753425395437532953194b091b0b9607420321073854253705375324351b0514051215095305310))).map Grid.toRows)
private def box23860_11_gram15_run0 : Option (Grid 12) := box23860_11_gram15_run0Rows.map Grid.ofRows
private theorem box23860_11_gram15_run0_eq : (box23860_11_gram13_right.bind (run row23860Orientation.signs 29 0x74a994a797a49753742074a994a7738597a49753425395437532953194b091b0b9607420321073854253705375324351b0514051215095305310)) = box23860_11_gram15_run0 := by decide +kernel

private theorem box23860_11_gram15_run : box23860_11_gram13_right.bind (run row23860Orientation.signs 29 0x74a994a797a49753742074a994a7738597a49753425395437532953194b091b0b9607420321073854253705375324351b0514051215095305310) = box23860_11_gram15_run0 :=
  box23860_11_gram15_run0_eq

def box23860_11_gram15 : Tree 12 := .close 29 0x74a994a797a49753742074a994a7738597a49753425395437532953194b091b0b9607420321073854253705375324351b0514051215095305310
private theorem box23860_11_gram15_checked : box23860_11_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram15_run (by decide +kernel)

def box23860_11_gram13 : Tree 12 := .split 20 0x738575327385753273857532738575323240738542537532324073856052435140516540425354b1 0 5 (175126636757589) box23860_11_gram14 box23860_11_gram15
private theorem box23860_11_gram13_checked : box23860_11_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram13_run box23860_11_gram13_left_eq box23860_11_gram13_right_eq box23860_11_gram14_checked box23860_11_gram15_checked

def box23860_11_gram9 : Tree 12 := .split 2 0x71205310 1 11 (77798873050951) box23860_11_gram10 box23860_11_gram13
private theorem box23860_11_gram9_checked : box23860_11_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram9_run box23860_11_gram9_left_eq box23860_11_gram9_right_eq box23860_11_gram10_checked box23860_11_gram13_checked

private def box23860_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram8_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
private def box23860_11_gram16_run0 : Option (Grid 12) := box23860_11_gram16_run0Rows.map Grid.ofRows
private theorem box23860_11_gram16_run0_eq : (box23860_11_gram8_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_11_gram16_run0 := by decide +kernel

private theorem box23860_11_gram16_run : box23860_11_gram8_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_11_gram16_run0 :=
  box23860_11_gram16_run0_eq

private def box23860_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram16_run0 0 0 1 11 (77798873050951) false).map Grid.toRows)
private def box23860_11_gram16_left : Option (Grid 12) := box23860_11_gram16_leftRows.map Grid.ofRows
private theorem box23860_11_gram16_left_eq : splitChild? row23860Orientation.signs box23860_11_gram16_run0 0 0 1 11 (77798873050951) false = box23860_11_gram16_left := by decide +kernel

private def box23860_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram16_run0 0 0 1 11 (77798873050951) true).map Grid.toRows)
private def box23860_11_gram16_right : Option (Grid 12) := box23860_11_gram16_rightRows.map Grid.ofRows
private theorem box23860_11_gram16_right_eq : splitChild? row23860Orientation.signs box23860_11_gram16_run0 0 0 1 11 (77798873050951) true = box23860_11_gram16_right := by decide +kernel

private def box23860_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram16_left.bind (run row23860Orientation.signs 13 0x65436342324042533240425394b04351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_11_gram17_run0 : Option (Grid 12) := box23860_11_gram17_run0Rows.map Grid.ofRows
private theorem box23860_11_gram17_run0_eq : (box23860_11_gram16_left.bind (run row23860Orientation.signs 13 0x65436342324042533240425394b04351405191b0b96054b1b051)) = box23860_11_gram17_run0 := by decide +kernel

private theorem box23860_11_gram17_run : box23860_11_gram16_left.bind (run row23860Orientation.signs 13 0x65436342324042533240425394b04351405191b0b96054b1b051) = box23860_11_gram17_run0 :=
  box23860_11_gram17_run0_eq

private def box23860_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram17_run0 0 0 0 5 (195711877972603) false).map Grid.toRows)
private def box23860_11_gram17_left : Option (Grid 12) := box23860_11_gram17_leftRows.map Grid.ofRows
private theorem box23860_11_gram17_left_eq : splitChild? row23860Orientation.signs box23860_11_gram17_run0 0 0 0 5 (195711877972603) false = box23860_11_gram17_left := by decide +kernel

private def box23860_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram17_run0 0 0 0 5 (195711877972603) true).map Grid.toRows)
private def box23860_11_gram17_right : Option (Grid 12) := box23860_11_gram17_rightRows.map Grid.ofRows
private theorem box23860_11_gram17_right_eq : splitChild? row23860Orientation.signs box23860_11_gram17_run0 0 0 0 5 (195711877972603) true = box23860_11_gram17_right := by decide +kernel

private def box23860_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram17_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975395437532743294b0b960324074a994a7738597a497539543904360427532743294b064b0b96074a9738597a4975342539543904360427532743294b064b0b960324073859453425360524351b051405195315310))).map Grid.toRows)
private def box23860_11_gram18_run0 : Option (Grid 12) := box23860_11_gram18_run0Rows.map Grid.ofRows
private theorem box23860_11_gram18_run0_eq : (box23860_11_gram17_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975395437532743294b0b960324074a994a7738597a497539543904360427532743294b064b0b96074a9738597a4975342539543904360427532743294b064b0b960324073859453425360524351b051405195315310)) = box23860_11_gram18_run0 := by decide +kernel

private def box23860_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram18_run0.bind (run row23860Orientation.signs 14 0x74a994a797a4975395437532743294b0b960324074a994a7738597a4))).map Grid.toRows)
private def box23860_11_gram18_run32 : Option (Grid 12) := box23860_11_gram18_run32Rows.map Grid.ofRows
private theorem box23860_11_gram18_run32_eq : (box23860_11_gram18_run0.bind (run row23860Orientation.signs 14 0x74a994a797a4975395437532743294b0b960324074a994a7738597a4)) = box23860_11_gram18_run32 := by decide +kernel

private theorem box23860_11_gram18_run : box23860_11_gram17_left.bind (run row23860Orientation.signs 46 0x74a994a797a4975395437532743294b0b960324074a994a7738597a497539543904360427532743294b064b0b96074a9738597a4975342539543904360427532743294b064b0b960324073859453425360524351b051405195315310) = box23860_11_gram18_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0x74a994a797a4975395437532743294b0b960324074a994a7738597a497539543904360427532743294b064b0b96074a9738597a4975342539543904360427532743294b064b0b960324073859453425360524351b051405195315310 box23860_11_gram18_run0_eq (box23860_11_gram18_run32_eq)

def box23860_11_gram18 : Tree 12 := .close 46 0x74a994a797a4975395437532743294b0b960324074a994a7738597a497539543904360427532743294b064b0b96074a9738597a4975342539543904360427532743294b064b0b960324073859453425360524351b051405195315310
private theorem box23860_11_gram18_checked : box23860_11_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram18_run (by decide +kernel)

private def box23860_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram17_right.bind (run row23860Orientation.signs 32 0x97a497539543754373427532743294b0b96074a973b894a7b79597a497534253954390436042743294b064b0b960324074a997a4975342539543904360427532743294b064b0b96032407385945342539043b3514351b051405195315310))).map Grid.toRows)
private def box23860_11_gram19_run0 : Option (Grid 12) := box23860_11_gram19_run0Rows.map Grid.ofRows
private theorem box23860_11_gram19_run0_eq : (box23860_11_gram17_right.bind (run row23860Orientation.signs 32 0x97a497539543754373427532743294b0b96074a973b894a7b79597a497534253954390436042743294b064b0b960324074a997a4975342539543904360427532743294b064b0b96032407385945342539043b3514351b051405195315310)) = box23860_11_gram19_run0 := by decide +kernel

private def box23860_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram19_run0.bind (run row23860Orientation.signs 15 0x97a497539543754373427532743294b0b96074a973b894a7b79597a49753))).map Grid.toRows)
private def box23860_11_gram19_run32 : Option (Grid 12) := box23860_11_gram19_run32Rows.map Grid.ofRows
private theorem box23860_11_gram19_run32_eq : (box23860_11_gram19_run0.bind (run row23860Orientation.signs 15 0x97a497539543754373427532743294b0b96074a973b894a7b79597a49753)) = box23860_11_gram19_run32 := by decide +kernel

private theorem box23860_11_gram19_run : box23860_11_gram17_right.bind (run row23860Orientation.signs 47 0x97a497539543754373427532743294b0b96074a973b894a7b79597a497534253954390436042743294b064b0b960324074a997a4975342539543904360427532743294b064b0b96032407385945342539043b3514351b051405195315310) = box23860_11_gram19_run32 :=
  run_from_eq row23860Orientation.signs 32 15 0x97a497539543754373427532743294b0b96074a973b894a7b79597a497534253954390436042743294b064b0b960324074a997a4975342539543904360427532743294b064b0b96032407385945342539043b3514351b051405195315310 box23860_11_gram19_run0_eq (box23860_11_gram19_run32_eq)

def box23860_11_gram19 : Tree 12 := .close 47 0x97a497539543754373427532743294b0b96074a973b894a7b79597a497534253954390436042743294b064b0b960324074a997a4975342539543904360427532743294b064b0b96032407385945342539043b3514351b051405195315310
private theorem box23860_11_gram19_checked : box23860_11_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram19_run (by decide +kernel)

def box23860_11_gram17 : Tree 12 := .split 13 0x65436342324042533240425394b04351405191b0b96054b1b051 0 5 (195711877972603) box23860_11_gram18 box23860_11_gram19
private theorem box23860_11_gram17_checked : box23860_11_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram17_run box23860_11_gram17_left_eq box23860_11_gram17_right_eq box23860_11_gram18_checked box23860_11_gram19_checked

private def box23860_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram16_right.bind (run row23860Orientation.signs 3 0x7032405154b1))).map Grid.toRows)
private def box23860_11_gram20_run0 : Option (Grid 12) := box23860_11_gram20_run0Rows.map Grid.ofRows
private theorem box23860_11_gram20_run0_eq : (box23860_11_gram16_right.bind (run row23860Orientation.signs 3 0x7032405154b1)) = box23860_11_gram20_run0 := by decide +kernel

private theorem box23860_11_gram20_run : box23860_11_gram16_right.bind (run row23860Orientation.signs 3 0x7032405154b1) = box23860_11_gram20_run0 :=
  box23860_11_gram20_run0_eq

private def box23860_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram20_run0 0 0 0 5 (195711877972603) false).map Grid.toRows)
private def box23860_11_gram20_left : Option (Grid 12) := box23860_11_gram20_leftRows.map Grid.ofRows
private theorem box23860_11_gram20_left_eq : splitChild? row23860Orientation.signs box23860_11_gram20_run0 0 0 0 5 (195711877972603) false = box23860_11_gram20_left := by decide +kernel

private def box23860_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram20_run0 0 0 0 5 (195711877972603) true).map Grid.toRows)
private def box23860_11_gram20_right : Option (Grid 12) := box23860_11_gram20_rightRows.map Grid.ofRows
private theorem box23860_11_gram20_right_eq : splitChild? row23860Orientation.signs box23860_11_gram20_run0 0 0 0 5 (195711877972603) true = box23860_11_gram20_right := by decide +kernel

private def box23860_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram20_left.bind (run row23860Orientation.signs 32 0x4397738597a497537342753274a994a7738597a49753753274a994a797a474a994a797a4975374a9738597a497537532742074a9738597a49753425375323240742073854253705395437532953194b091b0b9603210738560524351b0514051215065405310))).map Grid.toRows)
private def box23860_11_gram21_run0 : Option (Grid 12) := box23860_11_gram21_run0Rows.map Grid.ofRows
private theorem box23860_11_gram21_run0_eq : (box23860_11_gram20_left.bind (run row23860Orientation.signs 32 0x4397738597a497537342753274a994a7738597a49753753274a994a797a474a994a797a4975374a9738597a497537532742074a9738597a49753425375323240742073854253705395437532953194b091b0b9603210738560524351b0514051215065405310)) = box23860_11_gram21_run0 := by decide +kernel

private def box23860_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram21_run0.bind (run row23860Orientation.signs 19 0x4397738597a497537342753274a994a7738597a49753753274a994a797a474a994a797a49753))).map Grid.toRows)
private def box23860_11_gram21_run32 : Option (Grid 12) := box23860_11_gram21_run32Rows.map Grid.ofRows
private theorem box23860_11_gram21_run32_eq : (box23860_11_gram21_run0.bind (run row23860Orientation.signs 19 0x4397738597a497537342753274a994a7738597a49753753274a994a797a474a994a797a49753)) = box23860_11_gram21_run32 := by decide +kernel

private theorem box23860_11_gram21_run : box23860_11_gram20_left.bind (run row23860Orientation.signs 51 0x4397738597a497537342753274a994a7738597a49753753274a994a797a474a994a797a4975374a9738597a497537532742074a9738597a49753425375323240742073854253705395437532953194b091b0b9603210738560524351b0514051215065405310) = box23860_11_gram21_run32 :=
  run_from_eq row23860Orientation.signs 32 19 0x4397738597a497537342753274a994a7738597a49753753274a994a797a474a994a797a4975374a9738597a497537532742074a9738597a49753425375323240742073854253705395437532953194b091b0b9603210738560524351b0514051215065405310 box23860_11_gram21_run0_eq (box23860_11_gram21_run32_eq)

def box23860_11_gram21 : Tree 12 := .close 51 0x4397738597a497537342753274a994a7738597a49753753274a994a797a474a994a797a4975374a9738597a497537532742074a9738597a49753425375323240742073854253705395437532953194b091b0b9603210738560524351b0514051215065405310
private theorem box23860_11_gram21_checked : box23860_11_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram21_run (by decide +kernel)

private def box23860_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram20_right.bind (run row23860Orientation.signs 11 0x94b07432953191b0b9603240738542534351b0515310))).map Grid.toRows)
private def box23860_11_gram22_run0 : Option (Grid 12) := box23860_11_gram22_run0Rows.map Grid.ofRows
private theorem box23860_11_gram22_run0_eq : (box23860_11_gram20_right.bind (run row23860Orientation.signs 11 0x94b07432953191b0b9603240738542534351b0515310)) = box23860_11_gram22_run0 := by decide +kernel

private theorem box23860_11_gram22_run : box23860_11_gram20_right.bind (run row23860Orientation.signs 11 0x94b07432953191b0b9603240738542534351b0515310) = box23860_11_gram22_run0 :=
  box23860_11_gram22_run0_eq

private def box23860_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram22_run0 0 0 1 11 (83626401484094) false).map Grid.toRows)
private def box23860_11_gram22_left : Option (Grid 12) := box23860_11_gram22_leftRows.map Grid.ofRows
private theorem box23860_11_gram22_left_eq : splitChild? row23860Orientation.signs box23860_11_gram22_run0 0 0 1 11 (83626401484094) false = box23860_11_gram22_left := by decide +kernel

private def box23860_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram22_run0 0 0 1 11 (83626401484094) true).map Grid.toRows)
private def box23860_11_gram22_right : Option (Grid 12) := box23860_11_gram22_rightRows.map Grid.ofRows
private theorem box23860_11_gram22_right_eq : splitChild? row23860Orientation.signs box23860_11_gram22_run0 0 0 1 11 (83626401484094) true = box23860_11_gram22_right := by decide +kernel

private def box23860_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram22_left.bind (run row23860Orientation.signs 22 0x74a994a797a49753945395437432435194b0b960324074a99785738597a498b39453425385b154b1b351b051))).map Grid.toRows)
private def box23860_11_gram23_run0 : Option (Grid 12) := box23860_11_gram23_run0Rows.map Grid.ofRows
private theorem box23860_11_gram23_run0_eq : (box23860_11_gram22_left.bind (run row23860Orientation.signs 22 0x74a994a797a49753945395437432435194b0b960324074a99785738597a498b39453425385b154b1b351b051)) = box23860_11_gram23_run0 := by decide +kernel

private theorem box23860_11_gram23_run : box23860_11_gram22_left.bind (run row23860Orientation.signs 22 0x74a994a797a49753945395437432435194b0b960324074a99785738597a498b39453425385b154b1b351b051) = box23860_11_gram23_run0 :=
  box23860_11_gram23_run0_eq

def box23860_11_gram23 : Tree 12 := .close 22 0x74a994a797a49753945395437432435194b0b960324074a99785738597a498b39453425385b154b1b351b051
private theorem box23860_11_gram23_checked : box23860_11_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram23_run (by decide +kernel)

private def box23860_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram22_right.bind (run row23860Orientation.signs 23 0x74a994a7978597a498b3954375327432435194b0b960324074a99785738597a498b34253954385b154b1b351b051))).map Grid.toRows)
private def box23860_11_gram24_run0 : Option (Grid 12) := box23860_11_gram24_run0Rows.map Grid.ofRows
private theorem box23860_11_gram24_run0_eq : (box23860_11_gram22_right.bind (run row23860Orientation.signs 23 0x74a994a7978597a498b3954375327432435194b0b960324074a99785738597a498b34253954385b154b1b351b051)) = box23860_11_gram24_run0 := by decide +kernel

private theorem box23860_11_gram24_run : box23860_11_gram22_right.bind (run row23860Orientation.signs 23 0x74a994a7978597a498b3954375327432435194b0b960324074a99785738597a498b34253954385b154b1b351b051) = box23860_11_gram24_run0 :=
  box23860_11_gram24_run0_eq

def box23860_11_gram24 : Tree 12 := .close 23 0x74a994a7978597a498b3954375327432435194b0b960324074a99785738597a498b34253954385b154b1b351b051
private theorem box23860_11_gram24_checked : box23860_11_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram24_run (by decide +kernel)

def box23860_11_gram22 : Tree 12 := .split 11 0x94b07432953191b0b9603240738542534351b0515310 1 11 (83626401484094) box23860_11_gram23 box23860_11_gram24
private theorem box23860_11_gram22_checked : box23860_11_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram22_run box23860_11_gram22_left_eq box23860_11_gram22_right_eq box23860_11_gram23_checked box23860_11_gram24_checked

def box23860_11_gram20 : Tree 12 := .split 3 0x7032405154b1 0 5 (195711877972603) box23860_11_gram21 box23860_11_gram22
private theorem box23860_11_gram20_checked : box23860_11_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram20_run box23860_11_gram20_left_eq box23860_11_gram20_right_eq box23860_11_gram21_checked box23860_11_gram22_checked

def box23860_11_gram16 : Tree 12 := .split 2 0x95305310 1 11 (77798873050951) box23860_11_gram17 box23860_11_gram20
private theorem box23860_11_gram16_checked : box23860_11_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram16_run box23860_11_gram16_left_eq box23860_11_gram16_right_eq box23860_11_gram17_checked box23860_11_gram20_checked

def box23860_11_gram8 : Tree 12 := .split 4 0x43214251425354b1 0 5 (185419257365096) box23860_11_gram9 box23860_11_gram16
theorem box23860_11_gram8_checked : box23860_11_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram8_run box23860_11_gram8_left_eq box23860_11_gram8_right_eq box23860_11_gram9_checked box23860_11_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
