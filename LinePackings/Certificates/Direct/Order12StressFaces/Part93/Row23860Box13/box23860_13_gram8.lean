module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box13.Bounds

/-! # Gram checks for row 23860 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram7_left.bind (run row23860Orientation.signs 4 0x4321425354b14251))).map Grid.toRows)
private def box23860_13_gram8_run0 : Option (Grid 12) := box23860_13_gram8_run0Rows.map Grid.ofRows
private theorem box23860_13_gram8_run0_eq : (box23860_13_gram7_left.bind (run row23860Orientation.signs 4 0x4321425354b14251)) = box23860_13_gram8_run0 := by decide +kernel

private theorem box23860_13_gram8_run : box23860_13_gram7_left.bind (run row23860Orientation.signs 4 0x4321425354b14251) = box23860_13_gram8_run0 :=
  box23860_13_gram8_run0_eq

private def box23860_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram8_run0 0 0 0 5 (185811711999163) false).map Grid.toRows)
private def box23860_13_gram8_left : Option (Grid 12) := box23860_13_gram8_leftRows.map Grid.ofRows
private theorem box23860_13_gram8_left_eq : splitChild? row23860Orientation.signs box23860_13_gram8_run0 0 0 0 5 (185811711999163) false = box23860_13_gram8_left := by decide +kernel

private def box23860_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram8_run0 0 0 0 5 (185811711999163) true).map Grid.toRows)
private def box23860_13_gram8_right : Option (Grid 12) := box23860_13_gram8_rightRows.map Grid.ofRows
private theorem box23860_13_gram8_right_eq : splitChild? row23860Orientation.signs box23860_13_gram8_run0 0 0 0 5 (185811711999163) true = box23860_13_gram8_right := by decide +kernel

private def box23860_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram8_left.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_13_gram9_run0 : Option (Grid 12) := box23860_13_gram9_run0Rows.map Grid.ofRows
private theorem box23860_13_gram9_run0_eq : (box23860_13_gram8_left.bind (run row23860Orientation.signs 1 0x5310)) = box23860_13_gram9_run0 := by decide +kernel

private theorem box23860_13_gram9_run : box23860_13_gram8_left.bind (run row23860Orientation.signs 1 0x5310) = box23860_13_gram9_run0 :=
  box23860_13_gram9_run0_eq

private def box23860_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram9_run0 0 0 1 11 (78657869258930) false).map Grid.toRows)
private def box23860_13_gram9_left : Option (Grid 12) := box23860_13_gram9_leftRows.map Grid.ofRows
private theorem box23860_13_gram9_left_eq : splitChild? row23860Orientation.signs box23860_13_gram9_run0 0 0 1 11 (78657869258930) false = box23860_13_gram9_left := by decide +kernel

private def box23860_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram9_run0 0 0 1 11 (78657869258930) true).map Grid.toRows)
private def box23860_13_gram9_right : Option (Grid 12) := box23860_13_gram9_rightRows.map Grid.ofRows
private theorem box23860_13_gram9_right_eq : splitChild? row23860Orientation.signs box23860_13_gram9_run0 0 0 1 11 (78657869258930) true = box23860_13_gram9_right := by decide +kernel

private def box23860_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram9_left.bind (run row23860Orientation.signs 16 0x73857532738532402130425360527532654032404310738542534351405154b1))).map Grid.toRows)
private def box23860_13_gram10_run0 : Option (Grid 12) := box23860_13_gram10_run0Rows.map Grid.ofRows
private theorem box23860_13_gram10_run0_eq : (box23860_13_gram9_left.bind (run row23860Orientation.signs 16 0x73857532738532402130425360527532654032404310738542534351405154b1)) = box23860_13_gram10_run0 := by decide +kernel

private theorem box23860_13_gram10_run : box23860_13_gram9_left.bind (run row23860Orientation.signs 16 0x73857532738532402130425360527532654032404310738542534351405154b1) = box23860_13_gram10_run0 :=
  box23860_13_gram10_run0_eq

private def box23860_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram10_run0 0 0 0 5 (175530600755223) false).map Grid.toRows)
private def box23860_13_gram10_left : Option (Grid 12) := box23860_13_gram10_leftRows.map Grid.ofRows
private theorem box23860_13_gram10_left_eq : splitChild? row23860Orientation.signs box23860_13_gram10_run0 0 0 0 5 (175530600755223) false = box23860_13_gram10_left := by decide +kernel

private def box23860_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram10_run0 0 0 0 5 (175530600755223) true).map Grid.toRows)
private def box23860_13_gram10_right : Option (Grid 12) := box23860_13_gram10_rightRows.map Grid.ofRows
private theorem box23860_13_gram10_right_eq : splitChild? row23860Orientation.signs box23860_13_gram10_run0 0 0 0 5 (175530600755223) true = box23860_13_gram10_right := by decide +kernel

private def box23860_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram10_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753954375327432432194602130321074a994a7738597a49753425395437532743294b064b0b9609460213074203210738542537053605275324351b0514051215095305310))).map Grid.toRows)
private def box23860_13_gram11_run0 : Option (Grid 12) := box23860_13_gram11_run0Rows.map Grid.ofRows
private theorem box23860_13_gram11_run0_eq : (box23860_13_gram10_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753954375327432432194602130321074a994a7738597a49753425395437532743294b064b0b9609460213074203210738542537053605275324351b0514051215095305310)) = box23860_13_gram11_run0 := by decide +kernel

private def box23860_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram11_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975395437532))).map Grid.toRows)
private def box23860_13_gram11_run32 : Option (Grid 12) := box23860_13_gram11_run32Rows.map Grid.ofRows
private theorem box23860_13_gram11_run32_eq : (box23860_13_gram11_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975395437532)) = box23860_13_gram11_run32 := by decide +kernel

private theorem box23860_13_gram11_run : box23860_13_gram10_left.bind (run row23860Orientation.signs 38 0x74a994a797a49753954375327432432194602130321074a994a7738597a49753425395437532743294b064b0b9609460213074203210738542537053605275324351b0514051215095305310) = box23860_13_gram11_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x74a994a797a49753954375327432432194602130321074a994a7738597a49753425395437532743294b064b0b9609460213074203210738542537053605275324351b0514051215095305310 box23860_13_gram11_run0_eq (box23860_13_gram11_run32_eq)

def box23860_13_gram11 : Tree 12 := .close 38 0x74a994a797a49753954375327432432194602130321074a994a7738597a49753425395437532743294b064b0b9609460213074203210738542537053605275324351b0514051215095305310
private theorem box23860_13_gram11_checked : box23860_13_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram11_run (by decide +kernel)

private def box23860_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram10_right.bind (run row23860Orientation.signs 32 0x43977395738597a474a994a797a497537532743274a994a7738597a497534253954375327432953194b091b0b9603240742073854253705375324351b051405195305310))).map Grid.toRows)
private def box23860_13_gram12_run0 : Option (Grid 12) := box23860_13_gram12_run0Rows.map Grid.ofRows
private theorem box23860_13_gram12_run0_eq : (box23860_13_gram10_right.bind (run row23860Orientation.signs 32 0x43977395738597a474a994a797a497537532743274a994a7738597a497534253954375327432953194b091b0b9603240742073854253705375324351b051405195305310)) = box23860_13_gram12_run0 := by decide +kernel

private def box23860_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram12_run0.bind (run row23860Orientation.signs 2 0x43977395))).map Grid.toRows)
private def box23860_13_gram12_run32 : Option (Grid 12) := box23860_13_gram12_run32Rows.map Grid.ofRows
private theorem box23860_13_gram12_run32_eq : (box23860_13_gram12_run0.bind (run row23860Orientation.signs 2 0x43977395)) = box23860_13_gram12_run32 := by decide +kernel

private theorem box23860_13_gram12_run : box23860_13_gram10_right.bind (run row23860Orientation.signs 34 0x43977395738597a474a994a797a497537532743274a994a7738597a497534253954375327432953194b091b0b9603240742073854253705375324351b051405195305310) = box23860_13_gram12_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x43977395738597a474a994a797a497537532743274a994a7738597a497534253954375327432953194b091b0b9603240742073854253705375324351b051405195305310 box23860_13_gram12_run0_eq (box23860_13_gram12_run32_eq)

def box23860_13_gram12 : Tree 12 := .close 34 0x43977395738597a474a994a797a497537532743274a994a7738597a497534253954375327432953194b091b0b9603240742073854253705375324351b051405195305310
private theorem box23860_13_gram12_checked : box23860_13_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram12_run (by decide +kernel)

def box23860_13_gram10 : Tree 12 := .split 16 0x73857532738532402130425360527532654032404310738542534351405154b1 0 5 (175530600755223) box23860_13_gram11 box23860_13_gram12
private theorem box23860_13_gram10_checked : box23860_13_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram10_run box23860_13_gram10_left_eq box23860_13_gram10_right_eq box23860_13_gram11_checked box23860_13_gram12_checked

private def box23860_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram9_right.bind (run row23860Orientation.signs 25 0x738575327385753273857532324095b6738542537532b9603240431061b54253605243514051654161b061b5738554b1b051))).map Grid.toRows)
private def box23860_13_gram13_run0 : Option (Grid 12) := box23860_13_gram13_run0Rows.map Grid.ofRows
private theorem box23860_13_gram13_run0_eq : (box23860_13_gram9_right.bind (run row23860Orientation.signs 25 0x738575327385753273857532324095b6738542537532b9603240431061b54253605243514051654161b061b5738554b1b051)) = box23860_13_gram13_run0 := by decide +kernel

private theorem box23860_13_gram13_run : box23860_13_gram9_right.bind (run row23860Orientation.signs 25 0x738575327385753273857532324095b6738542537532b9603240431061b54253605243514051654161b061b5738554b1b051) = box23860_13_gram13_run0 :=
  box23860_13_gram13_run0_eq

private def box23860_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram13_run0 0 0 0 5 (175530600755223) false).map Grid.toRows)
private def box23860_13_gram13_left : Option (Grid 12) := box23860_13_gram13_leftRows.map Grid.ofRows
private theorem box23860_13_gram13_left_eq : splitChild? row23860Orientation.signs box23860_13_gram13_run0 0 0 0 5 (175530600755223) false = box23860_13_gram13_left := by decide +kernel

private def box23860_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram13_run0 0 0 0 5 (175530600755223) true).map Grid.toRows)
private def box23860_13_gram13_right : Option (Grid 12) := box23860_13_gram13_rightRows.map Grid.ofRows
private theorem box23860_13_gram13_right_eq : splitChild? row23860Orientation.signs box23860_13_gram13_run0 0 0 0 5 (175530600755223) true = box23860_13_gram13_right := by decide +kernel

private def box23860_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram13_left.bind (run row23860Orientation.signs 32 0x6472762176402130321074a994a797a4975375327132703294602130742074a995b6738597a497534253753285b194b064b061b0b9607420712032107385425381537053605275324351b05140513250215095305310))).map Grid.toRows)
private def box23860_13_gram14_run0 : Option (Grid 12) := box23860_13_gram14_run0Rows.map Grid.ofRows
private theorem box23860_13_gram14_run0_eq : (box23860_13_gram13_left.bind (run row23860Orientation.signs 32 0x6472762176402130321074a994a797a4975375327132703294602130742074a995b6738597a497534253753285b194b064b061b0b9607420712032107385425381537053605275324351b05140513250215095305310)) = box23860_13_gram14_run0 := by decide +kernel

private def box23860_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram14_run0.bind (run row23860Orientation.signs 11 0x6472762176402130321074a994a797a4975375327132))).map Grid.toRows)
private def box23860_13_gram14_run32 : Option (Grid 12) := box23860_13_gram14_run32Rows.map Grid.ofRows
private theorem box23860_13_gram14_run32_eq : (box23860_13_gram14_run0.bind (run row23860Orientation.signs 11 0x6472762176402130321074a994a797a4975375327132)) = box23860_13_gram14_run32 := by decide +kernel

private theorem box23860_13_gram14_run : box23860_13_gram13_left.bind (run row23860Orientation.signs 43 0x6472762176402130321074a994a797a4975375327132703294602130742074a995b6738597a497534253753285b194b064b061b0b9607420712032107385425381537053605275324351b05140513250215095305310) = box23860_13_gram14_run32 :=
  run_from_eq row23860Orientation.signs 32 11 0x6472762176402130321074a994a797a4975375327132703294602130742074a995b6738597a497534253753285b194b064b061b0b9607420712032107385425381537053605275324351b05140513250215095305310 box23860_13_gram14_run0_eq (box23860_13_gram14_run32_eq)

def box23860_13_gram14 : Tree 12 := .close 43 0x6472762176402130321074a994a797a4975375327132703294602130742074a995b6738597a497534253753285b194b064b061b0b9607420712032107385425381537053605275324351b05140513250215095305310
private theorem box23860_13_gram14_checked : box23860_13_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram14_run (by decide +kernel)

private def box23860_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram13_right.bind (run row23860Orientation.signs 32 0x94709740742070b974a9b79894a7987597a498b34273975395437342b781b94074a994a797a49753b732753274a994a7738597a49753753274a994a7738597a49753753274a9738597a4975375327132742073854253705395437532953194b091b0b9607120321073857532b3514351b251b05140513250215095305310))).map Grid.toRows)
private def box23860_13_gram15_run0 : Option (Grid 12) := box23860_13_gram15_run0Rows.map Grid.ofRows
private theorem box23860_13_gram15_run0_eq : (box23860_13_gram13_right.bind (run row23860Orientation.signs 32 0x94709740742070b974a9b79894a7987597a498b34273975395437342b781b94074a994a797a49753b732753274a994a7738597a49753753274a994a7738597a49753753274a9738597a4975375327132742073854253705395437532953194b091b0b9607120321073857532b3514351b251b05140513250215095305310)) = box23860_13_gram15_run0 := by decide +kernel

private def box23860_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram15_run0.bind (run row23860Orientation.signs 31 0x94709740742070b974a9b79894a7987597a498b34273975395437342b781b94074a994a797a49753b732753274a994a7738597a49753753274a994a77385))).map Grid.toRows)
private def box23860_13_gram15_run32 : Option (Grid 12) := box23860_13_gram15_run32Rows.map Grid.ofRows
private theorem box23860_13_gram15_run32_eq : (box23860_13_gram15_run0.bind (run row23860Orientation.signs 31 0x94709740742070b974a9b79894a7987597a498b34273975395437342b781b94074a994a797a49753b732753274a994a7738597a49753753274a994a77385)) = box23860_13_gram15_run32 := by decide +kernel

private theorem box23860_13_gram15_run : box23860_13_gram13_right.bind (run row23860Orientation.signs 63 0x94709740742070b974a9b79894a7987597a498b34273975395437342b781b94074a994a797a49753b732753274a994a7738597a49753753274a994a7738597a49753753274a9738597a4975375327132742073854253705395437532953194b091b0b9607120321073857532b3514351b251b05140513250215095305310) = box23860_13_gram15_run32 :=
  run_from_eq row23860Orientation.signs 32 31 0x94709740742070b974a9b79894a7987597a498b34273975395437342b781b94074a994a797a49753b732753274a994a7738597a49753753274a994a7738597a49753753274a9738597a4975375327132742073854253705395437532953194b091b0b9607120321073857532b3514351b251b05140513250215095305310 box23860_13_gram15_run0_eq (box23860_13_gram15_run32_eq)

def box23860_13_gram15 : Tree 12 := .close 63 0x94709740742070b974a9b79894a7987597a498b34273975395437342b781b94074a994a797a49753b732753274a994a7738597a49753753274a994a7738597a49753753274a9738597a4975375327132742073854253705395437532953194b091b0b9607120321073857532b3514351b251b05140513250215095305310
private theorem box23860_13_gram15_checked : box23860_13_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram15_run (by decide +kernel)

def box23860_13_gram13 : Tree 12 := .split 25 0x738575327385753273857532324095b6738542537532b9603240431061b54253605243514051654161b061b5738554b1b051 0 5 (175530600755223) box23860_13_gram14 box23860_13_gram15
private theorem box23860_13_gram13_checked : box23860_13_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram13_run box23860_13_gram13_left_eq box23860_13_gram13_right_eq box23860_13_gram14_checked box23860_13_gram15_checked

def box23860_13_gram9 : Tree 12 := .split 1 0x5310 1 11 (78657869258930) box23860_13_gram10 box23860_13_gram13
private theorem box23860_13_gram9_checked : box23860_13_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram9_run box23860_13_gram9_left_eq box23860_13_gram9_right_eq box23860_13_gram10_checked box23860_13_gram13_checked

private def box23860_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram8_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
private def box23860_13_gram16_run0 : Option (Grid 12) := box23860_13_gram16_run0Rows.map Grid.ofRows
private theorem box23860_13_gram16_run0_eq : (box23860_13_gram8_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_13_gram16_run0 := by decide +kernel

private theorem box23860_13_gram16_run : box23860_13_gram8_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_13_gram16_run0 :=
  box23860_13_gram16_run0_eq

private def box23860_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram16_run0 0 0 1 11 (78657869258930) false).map Grid.toRows)
private def box23860_13_gram16_left : Option (Grid 12) := box23860_13_gram16_leftRows.map Grid.ofRows
private theorem box23860_13_gram16_left_eq : splitChild? row23860Orientation.signs box23860_13_gram16_run0 0 0 1 11 (78657869258930) false = box23860_13_gram16_left := by decide +kernel

private def box23860_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram16_run0 0 0 1 11 (78657869258930) true).map Grid.toRows)
private def box23860_13_gram16_right : Option (Grid 12) := box23860_13_gram16_rightRows.map Grid.ofRows
private theorem box23860_13_gram16_right_eq : splitChild? row23860Orientation.signs box23860_13_gram16_run0 0 0 1 11 (78657869258930) true = box23860_13_gram16_right := by decide +kernel

private def box23860_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram16_left.bind (run row23860Orientation.signs 12 0x3240425365436342324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_13_gram17_run0 : Option (Grid 12) := box23860_13_gram17_run0Rows.map Grid.ofRows
private theorem box23860_13_gram17_run0_eq : (box23860_13_gram16_left.bind (run row23860Orientation.signs 12 0x3240425365436342324042534351405191b0b96054b1b051)) = box23860_13_gram17_run0 := by decide +kernel

private theorem box23860_13_gram17_run : box23860_13_gram16_left.bind (run row23860Orientation.signs 12 0x3240425365436342324042534351405191b0b96054b1b051) = box23860_13_gram17_run0 :=
  box23860_13_gram17_run0_eq

private def box23860_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram17_run0 0 0 0 5 (196092823243103) false).map Grid.toRows)
private def box23860_13_gram17_left : Option (Grid 12) := box23860_13_gram17_leftRows.map Grid.ofRows
private theorem box23860_13_gram17_left_eq : splitChild? row23860Orientation.signs box23860_13_gram17_run0 0 0 0 5 (196092823243103) false = box23860_13_gram17_left := by decide +kernel

private def box23860_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram17_run0 0 0 0 5 (196092823243103) true).map Grid.toRows)
private def box23860_13_gram17_right : Option (Grid 12) := box23860_13_gram17_rightRows.map Grid.ofRows
private theorem box23860_13_gram17_right_eq : splitChild? row23860Orientation.signs box23860_13_gram17_run0 0 0 0 5 (196092823243103) true = box23860_13_gram17_right := by decide +kernel

private def box23860_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram17_left.bind (run row23860Orientation.signs 32 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b064b0b960742074a9738597a497534253954390436042753294b064b0b960324074a9738597a497539543904360427532743294b064b0b960742073854253904360427532703294b064b0b96032407385425390436042753294b064b0b9603240738542536042753264b0324071207385425360524351b0514051953121505310))).map Grid.toRows)
private def box23860_13_gram18_run0 : Option (Grid 12) := box23860_13_gram18_run0Rows.map Grid.ofRows
private theorem box23860_13_gram18_run0_eq : (box23860_13_gram17_left.bind (run row23860Orientation.signs 32 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b064b0b960742074a9738597a497534253954390436042753294b064b0b960324074a9738597a497539543904360427532743294b064b0b960742073854253904360427532703294b064b0b96032407385425390436042753294b064b0b9603240738542536042753264b0324071207385425360524351b0514051953121505310)) = box23860_13_gram18_run0 := by decide +kernel

private def box23860_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram18_run0.bind (run row23860Orientation.signs 32 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b064b0b960742074a9738597a497534253954390436042753294b064b0b960324074a9738597a497539543904360427532743294b064b0b9607420738542539043))).map Grid.toRows)
private def box23860_13_gram18_run32 : Option (Grid 12) := box23860_13_gram18_run32Rows.map Grid.ofRows
private theorem box23860_13_gram18_run32_eq : (box23860_13_gram18_run0.bind (run row23860Orientation.signs 32 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b064b0b960742074a9738597a497534253954390436042753294b064b0b960324074a9738597a497539543904360427532743294b064b0b9607420738542539043)) = box23860_13_gram18_run32 := by decide +kernel

private def box23860_13_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram18_run32.bind (run row23860Orientation.signs 32 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b0))).map Grid.toRows)
private def box23860_13_gram18_run64 : Option (Grid 12) := box23860_13_gram18_run64Rows.map Grid.ofRows
private theorem box23860_13_gram18_run64_eq : (box23860_13_gram18_run32.bind (run row23860Orientation.signs 32 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b0)) = box23860_13_gram18_run64 := by decide +kernel

private def box23860_13_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram18_run64.bind (run row23860Orientation.signs 25 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4))).map Grid.toRows)
private def box23860_13_gram18_run96 : Option (Grid 12) := box23860_13_gram18_run96Rows.map Grid.ofRows
private theorem box23860_13_gram18_run96_eq : (box23860_13_gram18_run64.bind (run row23860Orientation.signs 25 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4)) = box23860_13_gram18_run96 := by decide +kernel

private theorem box23860_13_gram18_run : box23860_13_gram17_left.bind (run row23860Orientation.signs 121 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b064b0b960742074a9738597a497534253954390436042753294b064b0b960324074a9738597a497539543904360427532743294b064b0b960742073854253904360427532703294b064b0b96032407385425390436042753294b064b0b9603240738542536042753264b0324071207385425360524351b0514051953121505310) = box23860_13_gram18_run96 :=
  run_from_eq row23860Orientation.signs 32 89 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b064b0b960742074a9738597a497534253954390436042753294b064b0b960324074a9738597a497539543904360427532743294b064b0b960742073854253904360427532703294b064b0b96032407385425390436042753294b064b0b9603240738542536042753264b0324071207385425360524351b0514051953121505310 box23860_13_gram18_run0_eq (run_from_eq row23860Orientation.signs 32 57 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b064b0b960742074a9738597a497534253954390436042753294b064b0b960324074a9738597a497539543904360427532743294b064b0b9607420738542539043 box23860_13_gram18_run32_eq (run_from_eq row23860Orientation.signs 32 25 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b0 box23860_13_gram18_run64_eq (box23860_13_gram18_run96_eq)))

private def box23860_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram18_run96 0 0 1 11 (72852593566743) false).map Grid.toRows)
private def box23860_13_gram18_left : Option (Grid 12) := box23860_13_gram18_leftRows.map Grid.ofRows
private theorem box23860_13_gram18_left_eq : splitChild? row23860Orientation.signs box23860_13_gram18_run96 0 0 1 11 (72852593566743) false = box23860_13_gram18_left := by decide +kernel

private def box23860_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram18_run96 0 0 1 11 (72852593566743) true).map Grid.toRows)
private def box23860_13_gram18_right : Option (Grid 12) := box23860_13_gram18_rightRows.map Grid.ofRows
private theorem box23860_13_gram18_right_eq : splitChild? row23860Orientation.signs box23860_13_gram18_run96 0 0 1 11 (72852593566743) true = box23860_13_gram18_right := by decide +kernel

private def box23860_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram18_left.bind (run row23860Orientation.signs 26 0x94a797a49753954373427532435194b0b9603240742070b974a994a7738597a49753425395439043753285b154b1b781b05194b0))).map Grid.toRows)
private def box23860_13_gram19_run0 : Option (Grid 12) := box23860_13_gram19_run0Rows.map Grid.ofRows
private theorem box23860_13_gram19_run0_eq : (box23860_13_gram18_left.bind (run row23860Orientation.signs 26 0x94a797a49753954373427532435194b0b9603240742070b974a994a7738597a49753425395439043753285b154b1b781b05194b0)) = box23860_13_gram19_run0 := by decide +kernel

private theorem box23860_13_gram19_run : box23860_13_gram18_left.bind (run row23860Orientation.signs 26 0x94a797a49753954373427532435194b0b9603240742070b974a994a7738597a49753425395439043753285b154b1b781b05194b0) = box23860_13_gram19_run0 :=
  box23860_13_gram19_run0_eq

def box23860_13_gram19 : Tree 12 := .close 26 0x94a797a49753954373427532435194b0b9603240742070b974a994a7738597a49753425395439043753285b154b1b781b05194b0
private theorem box23860_13_gram19_checked : box23860_13_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram19_run (by decide +kernel)

private def box23860_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram18_right.bind (run row23860Orientation.signs 17 0x74a994a797a4975395437432435194b0b96074a994a7738597a4425385b154b1b051))).map Grid.toRows)
private def box23860_13_gram20_run0 : Option (Grid 12) := box23860_13_gram20_run0Rows.map Grid.ofRows
private theorem box23860_13_gram20_run0_eq : (box23860_13_gram18_right.bind (run row23860Orientation.signs 17 0x74a994a797a4975395437432435194b0b96074a994a7738597a4425385b154b1b051)) = box23860_13_gram20_run0 := by decide +kernel

private theorem box23860_13_gram20_run : box23860_13_gram18_right.bind (run row23860Orientation.signs 17 0x74a994a797a4975395437432435194b0b96074a994a7738597a4425385b154b1b051) = box23860_13_gram20_run0 :=
  box23860_13_gram20_run0_eq

def box23860_13_gram20 : Tree 12 := .close 17 0x74a994a797a4975395437432435194b0b96074a994a7738597a4425385b154b1b051
private theorem box23860_13_gram20_checked : box23860_13_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram20_run (by decide +kernel)

def box23860_13_gram18 : Tree 12 := .split 121 0x74a994a7b795738597a4975395439043753294b0b96074a994a7738597a49753954390436042753294b074a994a7738597a4975395439043753294b064b0b96074a994a797a4975374a9738597a49753954390436042753294b064b0b96074a9738597a497539543904360427532713294b064b0b960742074a9738597a497534253954390436042753294b064b0b960324074a9738597a497539543904360427532743294b064b0b960742073854253904360427532703294b064b0b96032407385425390436042753294b064b0b9603240738542536042753264b0324071207385425360524351b0514051953121505310 1 11 (72852593566743) box23860_13_gram19 box23860_13_gram20
private theorem box23860_13_gram18_checked : box23860_13_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram18_run box23860_13_gram18_left_eq box23860_13_gram18_right_eq box23860_13_gram19_checked box23860_13_gram20_checked

private def box23860_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram17_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a54398b194b0ba90b960ba40a395a375a543a0439043a07260427032a39573854253a543a243a395a543954394b064b0b9603240a39498b390436042a54194b064b0b96094534253a143b3514351b051405195315310))).map Grid.toRows)
private def box23860_13_gram21_run0 : Option (Grid 12) := box23860_13_gram21_run0Rows.map Grid.ofRows
private theorem box23860_13_gram21_run0_eq : (box23860_13_gram17_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a54398b194b0ba90b960ba40a395a375a543a0439043a07260427032a39573854253a543a243a395a543954394b064b0b9603240a39498b390436042a54194b064b0b96094534253a143b3514351b051405195315310)) = box23860_13_gram21_run0 := by decide +kernel

private def box23860_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram21_run0.bind (run row23860Orientation.signs 15 0x43a9a3b8a895a875a54398b194b0ba90b960ba40a395a375a543a0439043))).map Grid.toRows)
private def box23860_13_gram21_run32 : Option (Grid 12) := box23860_13_gram21_run32Rows.map Grid.ofRows
private theorem box23860_13_gram21_run32_eq : (box23860_13_gram21_run0.bind (run row23860Orientation.signs 15 0x43a9a3b8a895a875a54398b194b0ba90b960ba40a395a375a543a0439043)) = box23860_13_gram21_run32 := by decide +kernel

private theorem box23860_13_gram21_run : box23860_13_gram17_right.bind (run row23860Orientation.signs 47 0x43a9a3b8a895a875a54398b194b0ba90b960ba40a395a375a543a0439043a07260427032a39573854253a543a243a395a543954394b064b0b9603240a39498b390436042a54194b064b0b96094534253a143b3514351b051405195315310) = box23860_13_gram21_run32 :=
  run_from_eq row23860Orientation.signs 32 15 0x43a9a3b8a895a875a54398b194b0ba90b960ba40a395a375a543a0439043a07260427032a39573854253a543a243a395a543954394b064b0b9603240a39498b390436042a54194b064b0b96094534253a143b3514351b051405195315310 box23860_13_gram21_run0_eq (box23860_13_gram21_run32_eq)

def box23860_13_gram21 : Tree 12 := .close 47 0x43a9a3b8a895a875a54398b194b0ba90b960ba40a395a375a543a0439043a07260427032a39573854253a543a243a395a543954394b064b0b9603240a39498b390436042a54194b064b0b96094534253a143b3514351b051405195315310
private theorem box23860_13_gram21_checked : box23860_13_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram21_run (by decide +kernel)

def box23860_13_gram17 : Tree 12 := .split 12 0x3240425365436342324042534351405191b0b96054b1b051 0 5 (196092823243103) box23860_13_gram18 box23860_13_gram21
private theorem box23860_13_gram17_checked : box23860_13_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram17_run box23860_13_gram17_left_eq box23860_13_gram17_right_eq box23860_13_gram18_checked box23860_13_gram21_checked

private def box23860_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram16_right.bind (run row23860Orientation.signs 3 0x7032405154b1))).map Grid.toRows)
private def box23860_13_gram22_run0 : Option (Grid 12) := box23860_13_gram22_run0Rows.map Grid.ofRows
private theorem box23860_13_gram22_run0_eq : (box23860_13_gram16_right.bind (run row23860Orientation.signs 3 0x7032405154b1)) = box23860_13_gram22_run0 := by decide +kernel

private theorem box23860_13_gram22_run : box23860_13_gram16_right.bind (run row23860Orientation.signs 3 0x7032405154b1) = box23860_13_gram22_run0 :=
  box23860_13_gram22_run0_eq

private def box23860_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram22_run0 0 0 0 5 (196092823243103) false).map Grid.toRows)
private def box23860_13_gram22_left : Option (Grid 12) := box23860_13_gram22_leftRows.map Grid.ofRows
private theorem box23860_13_gram22_left_eq : splitChild? row23860Orientation.signs box23860_13_gram22_run0 0 0 0 5 (196092823243103) false = box23860_13_gram22_left := by decide +kernel

private def box23860_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram22_run0 0 0 0 5 (196092823243103) true).map Grid.toRows)
private def box23860_13_gram22_right : Option (Grid 12) := box23860_13_gram22_rightRows.map Grid.ofRows
private theorem box23860_13_gram22_right_eq : splitChild? row23860Orientation.signs box23860_13_gram22_run0 0 0 0 5 (196092823243103) true = box23860_13_gram22_right := by decide +kernel

private def box23860_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram22_left.bind (run row23860Orientation.signs 8 0x32107385605243514051215065405310))).map Grid.toRows)
private def box23860_13_gram23_run0 : Option (Grid 12) := box23860_13_gram23_run0Rows.map Grid.ofRows
private theorem box23860_13_gram23_run0_eq : (box23860_13_gram22_left.bind (run row23860Orientation.signs 8 0x32107385605243514051215065405310)) = box23860_13_gram23_run0 := by decide +kernel

private theorem box23860_13_gram23_run : box23860_13_gram22_left.bind (run row23860Orientation.signs 8 0x32107385605243514051215065405310) = box23860_13_gram23_run0 :=
  box23860_13_gram23_run0_eq

private def box23860_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram23_run0 0 0 1 11 (84463144951117) false).map Grid.toRows)
private def box23860_13_gram23_left : Option (Grid 12) := box23860_13_gram23_leftRows.map Grid.ofRows
private theorem box23860_13_gram23_left_eq : splitChild? row23860Orientation.signs box23860_13_gram23_run0 0 0 1 11 (84463144951117) false = box23860_13_gram23_left := by decide +kernel

private def box23860_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram23_run0 0 0 1 11 (84463144951117) true).map Grid.toRows)
private def box23860_13_gram23_right : Option (Grid 12) := box23860_13_gram23_rightRows.map Grid.ofRows
private theorem box23860_13_gram23_right_eq : splitChild? row23860Orientation.signs box23860_13_gram23_run0 0 0 1 11 (84463144951117) true = box23860_13_gram23_right := by decide +kernel

private def box23860_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram23_left.bind (run row23860Orientation.signs 31 0x94a797a497539543743294b0b96074a994a7738597a4975342539543604275324351953194b064b091b0b96032407420738542537053753285b154b1b051))).map Grid.toRows)
private def box23860_13_gram24_run0 : Option (Grid 12) := box23860_13_gram24_run0Rows.map Grid.ofRows
private theorem box23860_13_gram24_run0_eq : (box23860_13_gram23_left.bind (run row23860Orientation.signs 31 0x94a797a497539543743294b0b96074a994a7738597a4975342539543604275324351953194b064b091b0b96032407420738542537053753285b154b1b051)) = box23860_13_gram24_run0 := by decide +kernel

private theorem box23860_13_gram24_run : box23860_13_gram23_left.bind (run row23860Orientation.signs 31 0x94a797a497539543743294b0b96074a994a7738597a4975342539543604275324351953194b064b091b0b96032407420738542537053753285b154b1b051) = box23860_13_gram24_run0 :=
  box23860_13_gram24_run0_eq

def box23860_13_gram24 : Tree 12 := .close 31 0x94a797a497539543743294b0b96074a994a7738597a4975342539543604275324351953194b064b091b0b96032407420738542537053753285b154b1b051
private theorem box23860_13_gram24_checked : box23860_13_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram24_run (by decide +kernel)

private def box23860_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram23_right.bind (run row23860Orientation.signs 29 0x74a994a797a4975395437532743294b074a994a7738597a4975375327432435140519541953194b091b0b960324073854253753285b154b1b051))).map Grid.toRows)
private def box23860_13_gram25_run0 : Option (Grid 12) := box23860_13_gram25_run0Rows.map Grid.ofRows
private theorem box23860_13_gram25_run0_eq : (box23860_13_gram23_right.bind (run row23860Orientation.signs 29 0x74a994a797a4975395437532743294b074a994a7738597a4975375327432435140519541953194b091b0b960324073854253753285b154b1b051)) = box23860_13_gram25_run0 := by decide +kernel

private theorem box23860_13_gram25_run : box23860_13_gram23_right.bind (run row23860Orientation.signs 29 0x74a994a797a4975395437532743294b074a994a7738597a4975375327432435140519541953194b091b0b960324073854253753285b154b1b051) = box23860_13_gram25_run0 :=
  box23860_13_gram25_run0_eq

def box23860_13_gram25 : Tree 12 := .close 29 0x74a994a797a4975395437532743294b074a994a7738597a4975375327432435140519541953194b091b0b960324073854253753285b154b1b051
private theorem box23860_13_gram25_checked : box23860_13_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram25_run (by decide +kernel)

def box23860_13_gram23 : Tree 12 := .split 8 0x32107385605243514051215065405310 1 11 (84463144951117) box23860_13_gram24 box23860_13_gram25
private theorem box23860_13_gram23_checked : box23860_13_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram23_run box23860_13_gram23_left_eq box23860_13_gram23_right_eq box23860_13_gram24_checked box23860_13_gram25_checked

private def box23860_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram22_right.bind (run row23860Orientation.signs 9 0x32404253953191b0b9604351b05140515310))).map Grid.toRows)
private def box23860_13_gram26_run0 : Option (Grid 12) := box23860_13_gram26_run0Rows.map Grid.ofRows
private theorem box23860_13_gram26_run0_eq : (box23860_13_gram22_right.bind (run row23860Orientation.signs 9 0x32404253953191b0b9604351b05140515310)) = box23860_13_gram26_run0 := by decide +kernel

private theorem box23860_13_gram26_run : box23860_13_gram22_right.bind (run row23860Orientation.signs 9 0x32404253953191b0b9604351b05140515310) = box23860_13_gram26_run0 :=
  box23860_13_gram26_run0_eq

private def box23860_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram26_run0 0 0 1 11 (84463144951117) false).map Grid.toRows)
private def box23860_13_gram26_left : Option (Grid 12) := box23860_13_gram26_leftRows.map Grid.ofRows
private theorem box23860_13_gram26_left_eq : splitChild? row23860Orientation.signs box23860_13_gram26_run0 0 0 1 11 (84463144951117) false = box23860_13_gram26_left := by decide +kernel

private def box23860_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram26_run0 0 0 1 11 (84463144951117) true).map Grid.toRows)
private def box23860_13_gram26_right : Option (Grid 12) := box23860_13_gram26_rightRows.map Grid.ofRows
private theorem box23860_13_gram26_right_eq : splitChild? row23860Orientation.signs box23860_13_gram26_run0 0 0 1 11 (84463144951117) true = box23860_13_gram26_right := by decide +kernel

private def box23860_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram26_left.bind (run row23860Orientation.signs 27 0x74a994a797a4975395437532743294b0b960324074a997a49753945395439043604274324351405194b064b07385425385b154b1b051))).map Grid.toRows)
private def box23860_13_gram27_run0 : Option (Grid 12) := box23860_13_gram27_run0Rows.map Grid.ofRows
private theorem box23860_13_gram27_run0_eq : (box23860_13_gram26_left.bind (run row23860Orientation.signs 27 0x74a994a797a4975395437532743294b0b960324074a997a49753945395439043604274324351405194b064b07385425385b154b1b051)) = box23860_13_gram27_run0 := by decide +kernel

private theorem box23860_13_gram27_run : box23860_13_gram26_left.bind (run row23860Orientation.signs 27 0x74a994a797a4975395437532743294b0b960324074a997a49753945395439043604274324351405194b064b07385425385b154b1b051) = box23860_13_gram27_run0 :=
  box23860_13_gram27_run0_eq

def box23860_13_gram27 : Tree 12 := .close 27 0x74a994a797a4975395437532743294b0b960324074a997a49753945395439043604274324351405194b064b07385425385b154b1b051
private theorem box23860_13_gram27_checked : box23860_13_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram27_run (by decide +kernel)

private def box23860_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram26_right.bind (run row23860Orientation.signs 32 0x74a994a79785987597a498b37532743294b0b960324074a994a79785738597a498b34253954390436042753274324351405194b064b0b96032407385425385b154b140b1b351b051))).map Grid.toRows)
private def box23860_13_gram28_run0 : Option (Grid 12) := box23860_13_gram28_run0Rows.map Grid.ofRows
private theorem box23860_13_gram28_run0_eq : (box23860_13_gram26_right.bind (run row23860Orientation.signs 32 0x74a994a79785987597a498b37532743294b0b960324074a994a79785738597a498b34253954390436042753274324351405194b064b0b96032407385425385b154b140b1b351b051)) = box23860_13_gram28_run0 := by decide +kernel

private def box23860_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram28_run0.bind (run row23860Orientation.signs 4 0x74a994a797859875))).map Grid.toRows)
private def box23860_13_gram28_run32 : Option (Grid 12) := box23860_13_gram28_run32Rows.map Grid.ofRows
private theorem box23860_13_gram28_run32_eq : (box23860_13_gram28_run0.bind (run row23860Orientation.signs 4 0x74a994a797859875)) = box23860_13_gram28_run32 := by decide +kernel

private theorem box23860_13_gram28_run : box23860_13_gram26_right.bind (run row23860Orientation.signs 36 0x74a994a79785987597a498b37532743294b0b960324074a994a79785738597a498b34253954390436042753274324351405194b064b0b96032407385425385b154b140b1b351b051) = box23860_13_gram28_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x74a994a79785987597a498b37532743294b0b960324074a994a79785738597a498b34253954390436042753274324351405194b064b0b96032407385425385b154b140b1b351b051 box23860_13_gram28_run0_eq (box23860_13_gram28_run32_eq)

def box23860_13_gram28 : Tree 12 := .close 36 0x74a994a79785987597a498b37532743294b0b960324074a994a79785738597a498b34253954390436042753274324351405194b064b0b96032407385425385b154b140b1b351b051
private theorem box23860_13_gram28_checked : box23860_13_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram28_run (by decide +kernel)

def box23860_13_gram26 : Tree 12 := .split 9 0x32404253953191b0b9604351b05140515310 1 11 (84463144951117) box23860_13_gram27 box23860_13_gram28
private theorem box23860_13_gram26_checked : box23860_13_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram26_run box23860_13_gram26_left_eq box23860_13_gram26_right_eq box23860_13_gram27_checked box23860_13_gram28_checked

def box23860_13_gram22 : Tree 12 := .split 3 0x7032405154b1 0 5 (196092823243103) box23860_13_gram23 box23860_13_gram26
private theorem box23860_13_gram22_checked : box23860_13_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram22_run box23860_13_gram22_left_eq box23860_13_gram22_right_eq box23860_13_gram23_checked box23860_13_gram26_checked

def box23860_13_gram16 : Tree 12 := .split 2 0x95305310 1 11 (78657869258930) box23860_13_gram17 box23860_13_gram22
private theorem box23860_13_gram16_checked : box23860_13_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram16_run box23860_13_gram16_left_eq box23860_13_gram16_right_eq box23860_13_gram17_checked box23860_13_gram22_checked

def box23860_13_gram8 : Tree 12 := .split 4 0x4321425354b14251 0 5 (185811711999163) box23860_13_gram9 box23860_13_gram16
theorem box23860_13_gram8_checked : box23860_13_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram8_run box23860_13_gram8_left_eq box23860_13_gram8_right_eq box23860_13_gram9_checked box23860_13_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
