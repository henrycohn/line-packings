module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box10.Bounds

/-! # Gram checks for row 23860 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram5_right.bind (run row23860Orientation.signs 1 0x4251))).map Grid.toRows)
private def box23860_10_gram7_run0 : Option (Grid 12) := box23860_10_gram7_run0Rows.map Grid.ofRows
private theorem box23860_10_gram7_run0_eq : (box23860_10_gram5_right.bind (run row23860Orientation.signs 1 0x4251)) = box23860_10_gram7_run0 := by decide +kernel

private theorem box23860_10_gram7_run : box23860_10_gram5_right.bind (run row23860Orientation.signs 1 0x4251) = box23860_10_gram7_run0 :=
  box23860_10_gram7_run0_eq

private def box23860_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram7_run0 0 0 1 11 (89047139133544) false).map Grid.toRows)
private def box23860_10_gram7_left : Option (Grid 12) := box23860_10_gram7_leftRows.map Grid.ofRows
private theorem box23860_10_gram7_left_eq : splitChild? row23860Orientation.signs box23860_10_gram7_run0 0 0 1 11 (89047139133544) false = box23860_10_gram7_left := by decide +kernel

private def box23860_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram7_run0 0 0 1 11 (89047139133544) true).map Grid.toRows)
private def box23860_10_gram7_right : Option (Grid 12) := box23860_10_gram7_rightRows.map Grid.ofRows
private theorem box23860_10_gram7_right_eq : splitChild? row23860Orientation.signs box23860_10_gram7_run0 0 0 1 11 (89047139133544) true = box23860_10_gram7_right := by decide +kernel

private def box23860_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1))).map Grid.toRows)
private def box23860_10_gram8_run0 : Option (Grid 12) := box23860_10_gram8_run0Rows.map Grid.ofRows
private theorem box23860_10_gram8_run0_eq : (box23860_10_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1)) = box23860_10_gram8_run0 := by decide +kernel

private theorem box23860_10_gram8_run : box23860_10_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1) = box23860_10_gram8_run0 :=
  box23860_10_gram8_run0_eq

private def box23860_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram8_run0 0 0 0 5 (185222530198707) false).map Grid.toRows)
private def box23860_10_gram8_left : Option (Grid 12) := box23860_10_gram8_leftRows.map Grid.ofRows
private theorem box23860_10_gram8_left_eq : splitChild? row23860Orientation.signs box23860_10_gram8_run0 0 0 0 5 (185222530198707) false = box23860_10_gram8_left := by decide +kernel

private def box23860_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram8_run0 0 0 0 5 (185222530198707) true).map Grid.toRows)
private def box23860_10_gram8_right : Option (Grid 12) := box23860_10_gram8_rightRows.map Grid.ofRows
private theorem box23860_10_gram8_right_eq : splitChild? row23860Orientation.signs box23860_10_gram8_run0 0 0 0 5 (185222530198707) true = box23860_10_gram8_right := by decide +kernel

private def box23860_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram8_left.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_10_gram9_run0 : Option (Grid 12) := box23860_10_gram9_run0Rows.map Grid.ofRows
private theorem box23860_10_gram9_run0_eq : (box23860_10_gram8_left.bind (run row23860Orientation.signs 1 0x5310)) = box23860_10_gram9_run0 := by decide +kernel

private theorem box23860_10_gram9_run : box23860_10_gram8_left.bind (run row23860Orientation.signs 1 0x5310) = box23860_10_gram9_run0 :=
  box23860_10_gram9_run0_eq

private def box23860_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram9_run0 0 0 1 11 (77369874984234) false).map Grid.toRows)
private def box23860_10_gram9_left : Option (Grid 12) := box23860_10_gram9_leftRows.map Grid.ofRows
private theorem box23860_10_gram9_left_eq : splitChild? row23860Orientation.signs box23860_10_gram9_run0 0 0 1 11 (77369874984234) false = box23860_10_gram9_left := by decide +kernel

private def box23860_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram9_run0 0 0 1 11 (77369874984234) true).map Grid.toRows)
private def box23860_10_gram9_right : Option (Grid 12) := box23860_10_gram9_rightRows.map Grid.ofRows
private theorem box23860_10_gram9_right_eq : splitChild? row23860Orientation.signs box23860_10_gram9_run0 0 0 1 11 (77369874984234) true = box23860_10_gram9_right := by decide +kernel

private def box23860_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram9_left.bind (run row23860Orientation.signs 22 0x73857532738575327385753294603240738542536052753264b0654032404310738542534351405154b1b051))).map Grid.toRows)
private def box23860_10_gram10_run0 : Option (Grid 12) := box23860_10_gram10_run0Rows.map Grid.ofRows
private theorem box23860_10_gram10_run0_eq : (box23860_10_gram9_left.bind (run row23860Orientation.signs 22 0x73857532738575327385753294603240738542536052753264b0654032404310738542534351405154b1b051)) = box23860_10_gram10_run0 := by decide +kernel

private theorem box23860_10_gram10_run : box23860_10_gram9_left.bind (run row23860Orientation.signs 22 0x73857532738575327385753294603240738542536052753264b0654032404310738542534351405154b1b051) = box23860_10_gram10_run0 :=
  box23860_10_gram10_run0_eq

private def box23860_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram10_run0 0 0 0 5 (174923904984739) false).map Grid.toRows)
private def box23860_10_gram10_left : Option (Grid 12) := box23860_10_gram10_leftRows.map Grid.ofRows
private theorem box23860_10_gram10_left_eq : splitChild? row23860Orientation.signs box23860_10_gram10_run0 0 0 0 5 (174923904984739) false = box23860_10_gram10_left := by decide +kernel

private def box23860_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram10_run0 0 0 0 5 (174923904984739) true).map Grid.toRows)
private def box23860_10_gram10_right : Option (Grid 12) := box23860_10_gram10_rightRows.map Grid.ofRows
private theorem box23860_10_gram10_right_eq : splitChild? row23860Orientation.signs box23860_10_gram10_run0 0 0 0 5 (174923904984739) true = box23860_10_gram10_right := by decide +kernel

private def box23860_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram10_left.bind (run row23860Orientation.signs 20 0x74a994a797a49753954375327432946074a9738597a4975374534253954360527532435195305310))).map Grid.toRows)
private def box23860_10_gram11_run0 : Option (Grid 12) := box23860_10_gram11_run0Rows.map Grid.ofRows
private theorem box23860_10_gram11_run0_eq : (box23860_10_gram10_left.bind (run row23860Orientation.signs 20 0x74a994a797a49753954375327432946074a9738597a4975374534253954360527532435195305310)) = box23860_10_gram11_run0 := by decide +kernel

private theorem box23860_10_gram11_run : box23860_10_gram10_left.bind (run row23860Orientation.signs 20 0x74a994a797a49753954375327432946074a9738597a4975374534253954360527532435195305310) = box23860_10_gram11_run0 :=
  box23860_10_gram11_run0_eq

def box23860_10_gram11 : Tree 12 := .close 20 0x74a994a797a49753954375327432946074a9738597a4975374534253954360527532435195305310
private theorem box23860_10_gram11_checked : box23860_10_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram11_run (by decide +kernel)

private def box23860_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram10_right.bind (run row23860Orientation.signs 24 0x94a797a49753954375327432953194b091b0b960324074a994a7738597a4975342539543753274324351b05195305310))).map Grid.toRows)
private def box23860_10_gram12_run0 : Option (Grid 12) := box23860_10_gram12_run0Rows.map Grid.ofRows
private theorem box23860_10_gram12_run0_eq : (box23860_10_gram10_right.bind (run row23860Orientation.signs 24 0x94a797a49753954375327432953194b091b0b960324074a994a7738597a4975342539543753274324351b05195305310)) = box23860_10_gram12_run0 := by decide +kernel

private theorem box23860_10_gram12_run : box23860_10_gram10_right.bind (run row23860Orientation.signs 24 0x94a797a49753954375327432953194b091b0b960324074a994a7738597a4975342539543753274324351b05195305310) = box23860_10_gram12_run0 :=
  box23860_10_gram12_run0_eq

def box23860_10_gram12 : Tree 12 := .close 24 0x94a797a49753954375327432953194b091b0b960324074a994a7738597a4975342539543753274324351b05195305310
private theorem box23860_10_gram12_checked : box23860_10_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram12_run (by decide +kernel)

def box23860_10_gram10 : Tree 12 := .split 22 0x73857532738575327385753294603240738542536052753264b0654032404310738542534351405154b1b051 0 5 (174923904984739) box23860_10_gram11 box23860_10_gram12
private theorem box23860_10_gram10_checked : box23860_10_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram10_run box23860_10_gram10_left_eq box23860_10_gram10_right_eq box23860_10_gram11_checked box23860_10_gram12_checked

private def box23860_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram9_right.bind (run row23860Orientation.signs 15 0x7385753232407385425375323240431073854253605243514051654054b1))).map Grid.toRows)
private def box23860_10_gram13_run0 : Option (Grid 12) := box23860_10_gram13_run0Rows.map Grid.ofRows
private theorem box23860_10_gram13_run0_eq : (box23860_10_gram9_right.bind (run row23860Orientation.signs 15 0x7385753232407385425375323240431073854253605243514051654054b1)) = box23860_10_gram13_run0 := by decide +kernel

private theorem box23860_10_gram13_run : box23860_10_gram9_right.bind (run row23860Orientation.signs 15 0x7385753232407385425375323240431073854253605243514051654054b1) = box23860_10_gram13_run0 :=
  box23860_10_gram13_run0_eq

private def box23860_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram13_run0 0 0 0 5 (174923904984739) false).map Grid.toRows)
private def box23860_10_gram13_left : Option (Grid 12) := box23860_10_gram13_leftRows.map Grid.ofRows
private theorem box23860_10_gram13_left_eq : splitChild? row23860Orientation.signs box23860_10_gram13_run0 0 0 0 5 (174923904984739) false = box23860_10_gram13_left := by decide +kernel

private def box23860_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram13_run0 0 0 0 5 (174923904984739) true).map Grid.toRows)
private def box23860_10_gram13_right : Option (Grid 12) := box23860_10_gram13_rightRows.map Grid.ofRows
private theorem box23860_10_gram13_right_eq : splitChild? row23860Orientation.signs box23860_10_gram13_run0 0 0 0 5 (174923904984739) true = box23860_10_gram13_right := by decide +kernel

private def box23860_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram13_left.bind (run row23860Orientation.signs 32 0x207442737453734270427532703274a994a7738597a49753425395627532923194b091b0b9609260213074203210738542537053605275324351b05140513250215095305310))).map Grid.toRows)
private def box23860_10_gram14_run0 : Option (Grid 12) := box23860_10_gram14_run0Rows.map Grid.ofRows
private theorem box23860_10_gram14_run0_eq : (box23860_10_gram13_left.bind (run row23860Orientation.signs 32 0x207442737453734270427532703274a994a7738597a49753425395627532923194b091b0b9609260213074203210738542537053605275324351b05140513250215095305310)) = box23860_10_gram14_run0 := by decide +kernel

private def box23860_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram14_run0.bind (run row23860Orientation.signs 3 0x207442737453))).map Grid.toRows)
private def box23860_10_gram14_run32 : Option (Grid 12) := box23860_10_gram14_run32Rows.map Grid.ofRows
private theorem box23860_10_gram14_run32_eq : (box23860_10_gram14_run0.bind (run row23860Orientation.signs 3 0x207442737453)) = box23860_10_gram14_run32 := by decide +kernel

private theorem box23860_10_gram14_run : box23860_10_gram13_left.bind (run row23860Orientation.signs 35 0x207442737453734270427532703274a994a7738597a49753425395627532923194b091b0b9609260213074203210738542537053605275324351b05140513250215095305310) = box23860_10_gram14_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x207442737453734270427532703274a994a7738597a49753425395627532923194b091b0b9609260213074203210738542537053605275324351b05140513250215095305310 box23860_10_gram14_run0_eq (box23860_10_gram14_run32_eq)

def box23860_10_gram14 : Tree 12 := .close 35 0x207442737453734270427532703274a994a7738597a49753425395627532923194b091b0b9609260213074203210738542537053605275324351b05140513250215095305310
private theorem box23860_10_gram14_checked : box23860_10_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram14_run (by decide +kernel)

private def box23860_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram13_right.bind (run row23860Orientation.signs 30 0x43977395738597a4975374537342753274a994a7738597a49753954375327432953194b091b0b96032107385425375324351b0514051215095305310))).map Grid.toRows)
private def box23860_10_gram15_run0 : Option (Grid 12) := box23860_10_gram15_run0Rows.map Grid.ofRows
private theorem box23860_10_gram15_run0_eq : (box23860_10_gram13_right.bind (run row23860Orientation.signs 30 0x43977395738597a4975374537342753274a994a7738597a49753954375327432953194b091b0b96032107385425375324351b0514051215095305310)) = box23860_10_gram15_run0 := by decide +kernel

private theorem box23860_10_gram15_run : box23860_10_gram13_right.bind (run row23860Orientation.signs 30 0x43977395738597a4975374537342753274a994a7738597a49753954375327432953194b091b0b96032107385425375324351b0514051215095305310) = box23860_10_gram15_run0 :=
  box23860_10_gram15_run0_eq

def box23860_10_gram15 : Tree 12 := .close 30 0x43977395738597a4975374537342753274a994a7738597a49753954375327432953194b091b0b96032107385425375324351b0514051215095305310
private theorem box23860_10_gram15_checked : box23860_10_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram15_run (by decide +kernel)

def box23860_10_gram13 : Tree 12 := .split 15 0x7385753232407385425375323240431073854253605243514051654054b1 0 5 (174923904984739) box23860_10_gram14 box23860_10_gram15
private theorem box23860_10_gram13_checked : box23860_10_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram13_run box23860_10_gram13_left_eq box23860_10_gram13_right_eq box23860_10_gram14_checked box23860_10_gram15_checked

def box23860_10_gram9 : Tree 12 := .split 1 0x5310 1 11 (77369874984234) box23860_10_gram10 box23860_10_gram13
private theorem box23860_10_gram9_checked : box23860_10_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram9_run box23860_10_gram9_left_eq box23860_10_gram9_right_eq box23860_10_gram10_checked box23860_10_gram13_checked

private def box23860_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram8_right.bind (run row23860Orientation.signs 3 0x738595305310))).map Grid.toRows)
private def box23860_10_gram16_run0 : Option (Grid 12) := box23860_10_gram16_run0Rows.map Grid.ofRows
private theorem box23860_10_gram16_run0_eq : (box23860_10_gram8_right.bind (run row23860Orientation.signs 3 0x738595305310)) = box23860_10_gram16_run0 := by decide +kernel

private theorem box23860_10_gram16_run : box23860_10_gram8_right.bind (run row23860Orientation.signs 3 0x738595305310) = box23860_10_gram16_run0 :=
  box23860_10_gram16_run0_eq

private def box23860_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram16_run0 0 0 1 11 (77369874984234) false).map Grid.toRows)
private def box23860_10_gram16_left : Option (Grid 12) := box23860_10_gram16_leftRows.map Grid.ofRows
private theorem box23860_10_gram16_left_eq : splitChild? row23860Orientation.signs box23860_10_gram16_run0 0 0 1 11 (77369874984234) false = box23860_10_gram16_left := by decide +kernel

private def box23860_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram16_run0 0 0 1 11 (77369874984234) true).map Grid.toRows)
private def box23860_10_gram16_right : Option (Grid 12) := box23860_10_gram16_rightRows.map Grid.ofRows
private theorem box23860_10_gram16_right_eq : splitChild? row23860Orientation.signs box23860_10_gram16_run0 0 0 1 11 (77369874984234) true = box23860_10_gram16_right := by decide +kernel

private def box23860_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram16_left.bind (run row23860Orientation.signs 12 0x65436342425394b063403240425343514051b96054b1b051))).map Grid.toRows)
private def box23860_10_gram17_run0 : Option (Grid 12) := box23860_10_gram17_run0Rows.map Grid.ofRows
private theorem box23860_10_gram17_run0_eq : (box23860_10_gram16_left.bind (run row23860Orientation.signs 12 0x65436342425394b063403240425343514051b96054b1b051)) = box23860_10_gram17_run0 := by decide +kernel

private theorem box23860_10_gram17_run : box23860_10_gram16_left.bind (run row23860Orientation.signs 12 0x65436342425394b063403240425343514051b96054b1b051) = box23860_10_gram17_run0 :=
  box23860_10_gram17_run0_eq

private def box23860_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram17_run0 0 0 0 5 (195521155412675) false).map Grid.toRows)
private def box23860_10_gram17_left : Option (Grid 12) := box23860_10_gram17_leftRows.map Grid.ofRows
private theorem box23860_10_gram17_left_eq : splitChild? row23860Orientation.signs box23860_10_gram17_run0 0 0 0 5 (195521155412675) false = box23860_10_gram17_left := by decide +kernel

private def box23860_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram17_run0 0 0 0 5 (195521155412675) true).map Grid.toRows)
private def box23860_10_gram17_right : Option (Grid 12) := box23860_10_gram17_rightRows.map Grid.ofRows
private theorem box23860_10_gram17_right_eq : splitChild? row23860Orientation.signs box23860_10_gram17_run0 0 0 0 5 (195521155412675) true = box23860_10_gram17_right := by decide +kernel

private def box23860_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram17_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975395437532743294b0b960324074a994a7738597a49753425395439043604275327432953194b064b091b0b960324073854253605275324351b05140515310))).map Grid.toRows)
private def box23860_10_gram18_run0 : Option (Grid 12) := box23860_10_gram18_run0Rows.map Grid.ofRows
private theorem box23860_10_gram18_run0_eq : (box23860_10_gram17_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975395437532743294b0b960324074a994a7738597a49753425395439043604275327432953194b064b091b0b960324073854253605275324351b05140515310)) = box23860_10_gram18_run0 := by decide +kernel

private def box23860_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram18_run0.bind (run row23860Orientation.signs 3 0x74a994a797a4))).map Grid.toRows)
private def box23860_10_gram18_run32 : Option (Grid 12) := box23860_10_gram18_run32Rows.map Grid.ofRows
private theorem box23860_10_gram18_run32_eq : (box23860_10_gram18_run0.bind (run row23860Orientation.signs 3 0x74a994a797a4)) = box23860_10_gram18_run32 := by decide +kernel

private theorem box23860_10_gram18_run : box23860_10_gram17_left.bind (run row23860Orientation.signs 35 0x74a994a797a4975395437532743294b0b960324074a994a7738597a49753425395439043604275327432953194b064b091b0b960324073854253605275324351b05140515310) = box23860_10_gram18_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x74a994a797a4975395437532743294b0b960324074a994a7738597a49753425395439043604275327432953194b064b091b0b960324073854253605275324351b05140515310 box23860_10_gram18_run0_eq (box23860_10_gram18_run32_eq)

def box23860_10_gram18 : Tree 12 := .close 35 0x74a994a797a4975395437532743294b0b960324074a994a7738597a49753425395439043604275327432953194b064b091b0b960324073854253605275324351b05140515310
private theorem box23860_10_gram18_checked : box23860_10_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram18_run (by decide +kernel)

private def box23860_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram17_right.bind (run row23860Orientation.signs 32 0x743274a973b894a7b79597a497539543743294b0b96074a997a4975342539543904360427432953194b064b091b0b9603240945342539043b3514351b051405195305310))).map Grid.toRows)
private def box23860_10_gram19_run0 : Option (Grid 12) := box23860_10_gram19_run0Rows.map Grid.ofRows
private theorem box23860_10_gram19_run0_eq : (box23860_10_gram17_right.bind (run row23860Orientation.signs 32 0x743274a973b894a7b79597a497539543743294b0b96074a997a4975342539543904360427432953194b064b091b0b9603240945342539043b3514351b051405195305310)) = box23860_10_gram19_run0 := by decide +kernel

private def box23860_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram19_run0.bind (run row23860Orientation.signs 2 0x743274a9))).map Grid.toRows)
private def box23860_10_gram19_run32 : Option (Grid 12) := box23860_10_gram19_run32Rows.map Grid.ofRows
private theorem box23860_10_gram19_run32_eq : (box23860_10_gram19_run0.bind (run row23860Orientation.signs 2 0x743274a9)) = box23860_10_gram19_run32 := by decide +kernel

private theorem box23860_10_gram19_run : box23860_10_gram17_right.bind (run row23860Orientation.signs 34 0x743274a973b894a7b79597a497539543743294b0b96074a997a4975342539543904360427432953194b064b091b0b9603240945342539043b3514351b051405195305310) = box23860_10_gram19_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x743274a973b894a7b79597a497539543743294b0b96074a997a4975342539543904360427432953194b064b091b0b9603240945342539043b3514351b051405195305310 box23860_10_gram19_run0_eq (box23860_10_gram19_run32_eq)

def box23860_10_gram19 : Tree 12 := .close 34 0x743274a973b894a7b79597a497539543743294b0b96074a997a4975342539543904360427432953194b064b091b0b9603240945342539043b3514351b051405195305310
private theorem box23860_10_gram19_checked : box23860_10_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram19_run (by decide +kernel)

def box23860_10_gram17 : Tree 12 := .split 12 0x65436342425394b063403240425343514051b96054b1b051 0 5 (195521155412675) box23860_10_gram18 box23860_10_gram19
private theorem box23860_10_gram17_checked : box23860_10_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram17_run box23860_10_gram17_left_eq box23860_10_gram17_right_eq box23860_10_gram18_checked box23860_10_gram19_checked

private def box23860_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram16_right.bind (run row23860Orientation.signs 11 0x703232404253324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_10_gram20_run0 : Option (Grid 12) := box23860_10_gram20_run0Rows.map Grid.ofRows
private theorem box23860_10_gram20_run0_eq : (box23860_10_gram16_right.bind (run row23860Orientation.signs 11 0x703232404253324042534351405191b0b96054b1b051)) = box23860_10_gram20_run0 := by decide +kernel

private theorem box23860_10_gram20_run : box23860_10_gram16_right.bind (run row23860Orientation.signs 11 0x703232404253324042534351405191b0b96054b1b051) = box23860_10_gram20_run0 :=
  box23860_10_gram20_run0_eq

private def box23860_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram20_run0 0 0 0 5 (195521155412675) false).map Grid.toRows)
private def box23860_10_gram20_left : Option (Grid 12) := box23860_10_gram20_leftRows.map Grid.ofRows
private theorem box23860_10_gram20_left_eq : splitChild? row23860Orientation.signs box23860_10_gram20_run0 0 0 0 5 (195521155412675) false = box23860_10_gram20_left := by decide +kernel

private def box23860_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram20_run0 0 0 0 5 (195521155412675) true).map Grid.toRows)
private def box23860_10_gram20_right : Option (Grid 12) := box23860_10_gram20_rightRows.map Grid.ofRows
private theorem box23860_10_gram20_right_eq : splitChild? row23860Orientation.signs box23860_10_gram20_run0 0 0 0 5 (195521155412675) true = box23860_10_gram20_right := by decide +kernel

private def box23860_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram20_left.bind (run row23860Orientation.signs 32 0x71537143437273427132734074a994a7738571b497a497537532743274a994a7738597a49753705375323240742074a9738597a4975342539543753294b0b96032407420738542537053605275324351b05140519531215065405310))).map Grid.toRows)
private def box23860_10_gram21_run0 : Option (Grid 12) := box23860_10_gram21_run0Rows.map Grid.ofRows
private theorem box23860_10_gram21_run0_eq : (box23860_10_gram20_left.bind (run row23860Orientation.signs 32 0x71537143437273427132734074a994a7738571b497a497537532743274a994a7738597a49753705375323240742074a9738597a4975342539543753294b0b96032407420738542537053605275324351b05140519531215065405310)) = box23860_10_gram21_run0 := by decide +kernel

private def box23860_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram21_run0.bind (run row23860Orientation.signs 14 0x71537143437273427132734074a994a7738571b497a4975375327432))).map Grid.toRows)
private def box23860_10_gram21_run32 : Option (Grid 12) := box23860_10_gram21_run32Rows.map Grid.ofRows
private theorem box23860_10_gram21_run32_eq : (box23860_10_gram21_run0.bind (run row23860Orientation.signs 14 0x71537143437273427132734074a994a7738571b497a4975375327432)) = box23860_10_gram21_run32 := by decide +kernel

private theorem box23860_10_gram21_run : box23860_10_gram20_left.bind (run row23860Orientation.signs 46 0x71537143437273427132734074a994a7738571b497a497537532743274a994a7738597a49753705375323240742074a9738597a4975342539543753294b0b96032407420738542537053605275324351b05140519531215065405310) = box23860_10_gram21_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0x71537143437273427132734074a994a7738571b497a497537532743274a994a7738597a49753705375323240742074a9738597a4975342539543753294b0b96032407420738542537053605275324351b05140519531215065405310 box23860_10_gram21_run0_eq (box23860_10_gram21_run32_eq)

def box23860_10_gram21 : Tree 12 := .close 46 0x71537143437273427132734074a994a7738571b497a497537532743274a994a7738597a49753705375323240742074a9738597a4975342539543753294b0b96032407420738542537053605275324351b05140519531215065405310
private theorem box23860_10_gram21_checked : box23860_10_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram21_run (by decide +kernel)

private def box23860_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram20_right.bind (run row23860Orientation.signs 32 0x74a994a797a4904374a994a797a474a994a797a474a994a797a474a994a797a474a997a4743274a997a442537432324074a997a4425374a997a497539543743294b0324074a997a49043743294b074a997a49753425395439043743294b0b96032407385945342534351b051405195315310))).map Grid.toRows)
private def box23860_10_gram22_run0 : Option (Grid 12) := box23860_10_gram22_run0Rows.map Grid.ofRows
private theorem box23860_10_gram22_run0_eq : (box23860_10_gram20_right.bind (run row23860Orientation.signs 32 0x74a994a797a4904374a994a797a474a994a797a474a994a797a474a994a797a474a997a4743274a997a442537432324074a997a4425374a997a497539543743294b0324074a997a49043743294b074a997a49753425395439043743294b0b96032407385945342534351b051405195315310)) = box23860_10_gram22_run0 := by decide +kernel

private def box23860_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram22_run0.bind (run row23860Orientation.signs 25 0x74a994a797a4904374a994a797a474a994a797a474a994a797a474a994a797a474a997a4743274a997a442537432324074a9))).map Grid.toRows)
private def box23860_10_gram22_run32 : Option (Grid 12) := box23860_10_gram22_run32Rows.map Grid.ofRows
private theorem box23860_10_gram22_run32_eq : (box23860_10_gram22_run0.bind (run row23860Orientation.signs 25 0x74a994a797a4904374a994a797a474a994a797a474a994a797a474a994a797a474a997a4743274a997a442537432324074a9)) = box23860_10_gram22_run32 := by decide +kernel

private theorem box23860_10_gram22_run : box23860_10_gram20_right.bind (run row23860Orientation.signs 57 0x74a994a797a4904374a994a797a474a994a797a474a994a797a474a994a797a474a997a4743274a997a442537432324074a997a4425374a997a497539543743294b0324074a997a49043743294b074a997a49753425395439043743294b0b96032407385945342534351b051405195315310) = box23860_10_gram22_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0x74a994a797a4904374a994a797a474a994a797a474a994a797a474a994a797a474a997a4743274a997a442537432324074a997a4425374a997a497539543743294b0324074a997a49043743294b074a997a49753425395439043743294b0b96032407385945342534351b051405195315310 box23860_10_gram22_run0_eq (box23860_10_gram22_run32_eq)

private def box23860_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram22_run32 0 0 1 11 (83208507058889) false).map Grid.toRows)
private def box23860_10_gram22_left : Option (Grid 12) := box23860_10_gram22_leftRows.map Grid.ofRows
private theorem box23860_10_gram22_left_eq : splitChild? row23860Orientation.signs box23860_10_gram22_run32 0 0 1 11 (83208507058889) false = box23860_10_gram22_left := by decide +kernel

private def box23860_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram22_run32 0 0 1 11 (83208507058889) true).map Grid.toRows)
private def box23860_10_gram22_right : Option (Grid 12) := box23860_10_gram22_rightRows.map Grid.ofRows
private theorem box23860_10_gram22_right_eq : splitChild? row23860Orientation.signs box23860_10_gram22_run32 0 0 1 11 (83208507058889) true = box23860_10_gram22_right := by decide +kernel

private def box23860_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram22_left.bind (run row23860Orientation.signs 14 0x7432435174a973b894a7b795978597a498b385b154b1b351953191b0))).map Grid.toRows)
private def box23860_10_gram23_run0 : Option (Grid 12) := box23860_10_gram23_run0Rows.map Grid.ofRows
private theorem box23860_10_gram23_run0_eq : (box23860_10_gram22_left.bind (run row23860Orientation.signs 14 0x7432435174a973b894a7b795978597a498b385b154b1b351953191b0)) = box23860_10_gram23_run0 := by decide +kernel

private theorem box23860_10_gram23_run : box23860_10_gram22_left.bind (run row23860Orientation.signs 14 0x7432435174a973b894a7b795978597a498b385b154b1b351953191b0) = box23860_10_gram23_run0 :=
  box23860_10_gram23_run0_eq

def box23860_10_gram23 : Tree 12 := .close 14 0x7432435174a973b894a7b795978597a498b385b154b1b351953191b0
private theorem box23860_10_gram23_checked : box23860_10_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram23_run (by decide +kernel)

private def box23860_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram22_right.bind (run row23860Orientation.signs 19 0x742040b974a994a79785987597a498b37453425395439043704385b154b140b1b351b05194b0))).map Grid.toRows)
private def box23860_10_gram24_run0 : Option (Grid 12) := box23860_10_gram24_run0Rows.map Grid.ofRows
private theorem box23860_10_gram24_run0_eq : (box23860_10_gram22_right.bind (run row23860Orientation.signs 19 0x742040b974a994a79785987597a498b37453425395439043704385b154b140b1b351b05194b0)) = box23860_10_gram24_run0 := by decide +kernel

private theorem box23860_10_gram24_run : box23860_10_gram22_right.bind (run row23860Orientation.signs 19 0x742040b974a994a79785987597a498b37453425395439043704385b154b140b1b351b05194b0) = box23860_10_gram24_run0 :=
  box23860_10_gram24_run0_eq

def box23860_10_gram24 : Tree 12 := .close 19 0x742040b974a994a79785987597a498b37453425395439043704385b154b140b1b351b05194b0
private theorem box23860_10_gram24_checked : box23860_10_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram24_run (by decide +kernel)

def box23860_10_gram22 : Tree 12 := .split 57 0x74a994a797a4904374a994a797a474a994a797a474a994a797a474a994a797a474a997a4743274a997a442537432324074a997a4425374a997a497539543743294b0324074a997a49043743294b074a997a49753425395439043743294b0b96032407385945342534351b051405195315310 1 11 (83208507058889) box23860_10_gram23 box23860_10_gram24
private theorem box23860_10_gram22_checked : box23860_10_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram22_run box23860_10_gram22_left_eq box23860_10_gram22_right_eq box23860_10_gram23_checked box23860_10_gram24_checked

def box23860_10_gram20 : Tree 12 := .split 11 0x703232404253324042534351405191b0b96054b1b051 0 5 (195521155412675) box23860_10_gram21 box23860_10_gram22
private theorem box23860_10_gram20_checked : box23860_10_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram20_run box23860_10_gram20_left_eq box23860_10_gram20_right_eq box23860_10_gram21_checked box23860_10_gram22_checked

def box23860_10_gram16 : Tree 12 := .split 3 0x738595305310 1 11 (77369874984234) box23860_10_gram17 box23860_10_gram20
private theorem box23860_10_gram16_checked : box23860_10_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram16_run box23860_10_gram16_left_eq box23860_10_gram16_right_eq box23860_10_gram17_checked box23860_10_gram20_checked

def box23860_10_gram8 : Tree 12 := .split 3 0x4321425354b1 0 5 (185222530198707) box23860_10_gram9 box23860_10_gram16
private theorem box23860_10_gram8_checked : box23860_10_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram8_run box23860_10_gram8_left_eq box23860_10_gram8_right_eq box23860_10_gram9_checked box23860_10_gram16_checked

private def box23860_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram7_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_10_gram25_run0 : Option (Grid 12) := box23860_10_gram25_run0Rows.map Grid.ofRows
private theorem box23860_10_gram25_run0_eq : (box23860_10_gram7_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_10_gram25_run0 := by decide +kernel

private theorem box23860_10_gram25_run : box23860_10_gram7_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_10_gram25_run0 :=
  box23860_10_gram25_run0_eq

private def box23860_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram25_run0 0 0 0 5 (185222530198707) false).map Grid.toRows)
private def box23860_10_gram25_left : Option (Grid 12) := box23860_10_gram25_leftRows.map Grid.ofRows
private theorem box23860_10_gram25_left_eq : splitChild? row23860Orientation.signs box23860_10_gram25_run0 0 0 0 5 (185222530198707) false = box23860_10_gram25_left := by decide +kernel

private def box23860_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram25_run0 0 0 0 5 (185222530198707) true).map Grid.toRows)
private def box23860_10_gram25_right : Option (Grid 12) := box23860_10_gram25_rightRows.map Grid.ofRows
private theorem box23860_10_gram25_right_eq : splitChild? row23860Orientation.signs box23860_10_gram25_run0 0 0 0 5 (185222530198707) true = box23860_10_gram25_right := by decide +kernel

private def box23860_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram25_left.bind (run row23860Orientation.signs 21 0x738521537532213032107385215375322130321073857532426021303210738560524051215065405310))).map Grid.toRows)
private def box23860_10_gram26_run0 : Option (Grid 12) := box23860_10_gram26_run0Rows.map Grid.ofRows
private theorem box23860_10_gram26_run0_eq : (box23860_10_gram25_left.bind (run row23860Orientation.signs 21 0x738521537532213032107385215375322130321073857532426021303210738560524051215065405310)) = box23860_10_gram26_run0 := by decide +kernel

private theorem box23860_10_gram26_run : box23860_10_gram25_left.bind (run row23860Orientation.signs 21 0x738521537532213032107385215375322130321073857532426021303210738560524051215065405310) = box23860_10_gram26_run0 :=
  box23860_10_gram26_run0_eq

private def box23860_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram26_run0 0 0 1 11 (100724403282854) false).map Grid.toRows)
private def box23860_10_gram26_left : Option (Grid 12) := box23860_10_gram26_leftRows.map Grid.ofRows
private theorem box23860_10_gram26_left_eq : splitChild? row23860Orientation.signs box23860_10_gram26_run0 0 0 1 11 (100724403282854) false = box23860_10_gram26_left := by decide +kernel

private def box23860_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram26_run0 0 0 1 11 (100724403282854) true).map Grid.toRows)
private def box23860_10_gram26_right : Option (Grid 12) := box23860_10_gram26_rightRows.map Grid.ofRows
private theorem box23860_10_gram26_right_eq : splitChild? row23860Orientation.signs box23860_10_gram26_run0 0 0 1 11 (100724403282854) true = box23860_10_gram26_right := by decide +kernel

private def box23860_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram26_left.bind (run row23860Orientation.signs 14 0x97a4946074204253705364b095b67385753243514051b96054b1b051))).map Grid.toRows)
private def box23860_10_gram27_run0 : Option (Grid 12) := box23860_10_gram27_run0Rows.map Grid.ofRows
private theorem box23860_10_gram27_run0_eq : (box23860_10_gram26_left.bind (run row23860Orientation.signs 14 0x97a4946074204253705364b095b67385753243514051b96054b1b051)) = box23860_10_gram27_run0 := by decide +kernel

private theorem box23860_10_gram27_run : box23860_10_gram26_left.bind (run row23860Orientation.signs 14 0x97a4946074204253705364b095b67385753243514051b96054b1b051) = box23860_10_gram27_run0 :=
  box23860_10_gram27_run0_eq

private def box23860_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram27_run0 0 0 0 5 (174923904984739) false).map Grid.toRows)
private def box23860_10_gram27_left : Option (Grid 12) := box23860_10_gram27_leftRows.map Grid.ofRows
private theorem box23860_10_gram27_left_eq : splitChild? row23860Orientation.signs box23860_10_gram27_run0 0 0 0 5 (174923904984739) false = box23860_10_gram27_left := by decide +kernel

private def box23860_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram27_run0 0 0 0 5 (174923904984739) true).map Grid.toRows)
private def box23860_10_gram27_right : Option (Grid 12) := box23860_10_gram27_rightRows.map Grid.ofRows
private theorem box23860_10_gram27_right_eq : splitChild? row23860Orientation.signs box23860_10_gram27_run0 0 0 0 5 (174923904984739) true = box23860_10_gram27_right := by decide +kernel

private def box23860_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram27_left.bind (run row23860Orientation.signs 28 0x43977395738597a49753753285b19560946095407420321074a994a773859753425381536052753243514051956032502150954065405310))).map Grid.toRows)
private def box23860_10_gram28_run0 : Option (Grid 12) := box23860_10_gram28_run0Rows.map Grid.ofRows
private theorem box23860_10_gram28_run0_eq : (box23860_10_gram27_left.bind (run row23860Orientation.signs 28 0x43977395738597a49753753285b19560946095407420321074a994a773859753425381536052753243514051956032502150954065405310)) = box23860_10_gram28_run0 := by decide +kernel

private theorem box23860_10_gram28_run : box23860_10_gram27_left.bind (run row23860Orientation.signs 28 0x43977395738597a49753753285b19560946095407420321074a994a773859753425381536052753243514051956032502150954065405310) = box23860_10_gram28_run0 :=
  box23860_10_gram28_run0_eq

def box23860_10_gram28 : Tree 12 := .close 28 0x43977395738597a49753753285b19560946095407420321074a994a773859753425381536052753243514051956032502150954065405310
private theorem box23860_10_gram28_checked : box23860_10_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram28_run (by decide +kernel)

private def box23860_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram27_right.bind (run row23860Orientation.signs 21 0x74a994a797a497537453753294b0b960321074a994a7738597a49753745375324351b051215095305310))).map Grid.toRows)
private def box23860_10_gram29_run0 : Option (Grid 12) := box23860_10_gram29_run0Rows.map Grid.ofRows
private theorem box23860_10_gram29_run0_eq : (box23860_10_gram27_right.bind (run row23860Orientation.signs 21 0x74a994a797a497537453753294b0b960321074a994a7738597a49753745375324351b051215095305310)) = box23860_10_gram29_run0 := by decide +kernel

private theorem box23860_10_gram29_run : box23860_10_gram27_right.bind (run row23860Orientation.signs 21 0x74a994a797a497537453753294b0b960321074a994a7738597a49753745375324351b051215095305310) = box23860_10_gram29_run0 :=
  box23860_10_gram29_run0_eq

def box23860_10_gram29 : Tree 12 := .close 21 0x74a994a797a497537453753294b0b960321074a994a7738597a49753745375324351b051215095305310
private theorem box23860_10_gram29_checked : box23860_10_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram29_run (by decide +kernel)

def box23860_10_gram27 : Tree 12 := .split 14 0x97a4946074204253705364b095b67385753243514051b96054b1b051 0 5 (174923904984739) box23860_10_gram28 box23860_10_gram29
private theorem box23860_10_gram27_checked : box23860_10_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram27_run box23860_10_gram27_left_eq box23860_10_gram27_right_eq box23860_10_gram28_checked box23860_10_gram29_checked

private def box23860_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram26_right.bind (run row23860Orientation.signs 32 0x94a797a497539540742074a994a795b697a49753b960946042609540742074a994a795b6738597a497536052753294b064b0b9609460426095406540742095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b0513210))).map Grid.toRows)
private def box23860_10_gram30_run0 : Option (Grid 12) := box23860_10_gram30_run0Rows.map Grid.ofRows
private theorem box23860_10_gram30_run0_eq : (box23860_10_gram26_right.bind (run row23860Orientation.signs 32 0x94a797a497539540742074a994a795b697a49753b960946042609540742074a994a795b6738597a497536052753294b064b0b9609460426095406540742095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b0513210)) = box23860_10_gram30_run0 := by decide +kernel

private def box23860_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram30_run0.bind (run row23860Orientation.signs 18 0x94a797a497539540742074a994a795b697a49753b960946042609540742074a994a795b6))).map Grid.toRows)
private def box23860_10_gram30_run32 : Option (Grid 12) := box23860_10_gram30_run32Rows.map Grid.ofRows
private theorem box23860_10_gram30_run32_eq : (box23860_10_gram30_run0.bind (run row23860Orientation.signs 18 0x94a797a497539540742074a994a795b697a49753b960946042609540742074a994a795b6)) = box23860_10_gram30_run32 := by decide +kernel

private theorem box23860_10_gram30_run : box23860_10_gram26_right.bind (run row23860Orientation.signs 50 0x94a797a497539540742074a994a795b697a49753b960946042609540742074a994a795b6738597a497536052753294b064b0b9609460426095406540742095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b0513210) = box23860_10_gram30_run32 :=
  run_from_eq row23860Orientation.signs 32 18 0x94a797a497539540742074a994a795b697a49753b960946042609540742074a994a795b6738597a497536052753294b064b0b9609460426095406540742095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b0513210 box23860_10_gram30_run0_eq (box23860_10_gram30_run32_eq)

def box23860_10_gram30 : Tree 12 := .close 50 0x94a797a497539540742074a994a795b697a49753b960946042609540742074a994a795b6738597a497536052753294b064b0b9609460426095406540742095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b0513210
private theorem box23860_10_gram30_checked : box23860_10_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram30_run (by decide +kernel)

def box23860_10_gram26 : Tree 12 := .split 21 0x738521537532213032107385215375322130321073857532426021303210738560524051215065405310 1 11 (100724403282854) box23860_10_gram27 box23860_10_gram30
private theorem box23860_10_gram26_checked : box23860_10_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram26_run box23860_10_gram26_left_eq box23860_10_gram26_right_eq box23860_10_gram27_checked box23860_10_gram30_checked

private theorem box23860_10_gram31_run : box23860_10_gram25_right.bind (run row23860Orientation.signs 0 0x0) = box23860_10_gram25_right :=
  run_from_zero row23860Orientation.signs 0 box23860_10_gram25_right

private def box23860_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram25_right 0 0 1 11 (100724403282854) false).map Grid.toRows)
private def box23860_10_gram31_left : Option (Grid 12) := box23860_10_gram31_leftRows.map Grid.ofRows
private theorem box23860_10_gram31_left_eq : splitChild? row23860Orientation.signs box23860_10_gram25_right 0 0 1 11 (100724403282854) false = box23860_10_gram31_left := by decide +kernel

private def box23860_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram25_right 0 0 1 11 (100724403282854) true).map Grid.toRows)
private def box23860_10_gram31_right : Option (Grid 12) := box23860_10_gram31_rightRows.map Grid.ofRows
private theorem box23860_10_gram31_right_eq : splitChild? row23860Orientation.signs box23860_10_gram25_right 0 0 1 11 (100724403282854) true = box23860_10_gram31_right := by decide +kernel

private def box23860_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram31_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_10_gram32_run0 : Option (Grid 12) := box23860_10_gram32_run0Rows.map Grid.ofRows
private theorem box23860_10_gram32_run0_eq : (box23860_10_gram31_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_10_gram32_run0 := by decide +kernel

private theorem box23860_10_gram32_run : box23860_10_gram31_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_10_gram32_run0 :=
  box23860_10_gram32_run0_eq

private def box23860_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram32_run0 0 0 0 5 (195521155412675) false).map Grid.toRows)
private def box23860_10_gram32_left : Option (Grid 12) := box23860_10_gram32_leftRows.map Grid.ofRows
private theorem box23860_10_gram32_left_eq : splitChild? row23860Orientation.signs box23860_10_gram32_run0 0 0 0 5 (195521155412675) false = box23860_10_gram32_left := by decide +kernel

private def box23860_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram32_run0 0 0 0 5 (195521155412675) true).map Grid.toRows)
private def box23860_10_gram32_right : Option (Grid 12) := box23860_10_gram32_rightRows.map Grid.ofRows
private theorem box23860_10_gram32_right_eq : splitChild? row23860Orientation.signs box23860_10_gram32_run0 0 0 0 5 (195521155412675) true = box23860_10_gram32_right := by decide +kernel

private def box23860_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram32_left.bind (run row23860Orientation.signs 29 0x43a9a3b8a875a5b47532ba90ba407385a072753273857053a2437532a394425394b0b9603210738560527032b3514351b0514051215065405310))).map Grid.toRows)
private def box23860_10_gram33_run0 : Option (Grid 12) := box23860_10_gram33_run0Rows.map Grid.ofRows
private theorem box23860_10_gram33_run0_eq : (box23860_10_gram32_left.bind (run row23860Orientation.signs 29 0x43a9a3b8a875a5b47532ba90ba407385a072753273857053a2437532a394425394b0b9603210738560527032b3514351b0514051215065405310)) = box23860_10_gram33_run0 := by decide +kernel

private theorem box23860_10_gram33_run : box23860_10_gram32_left.bind (run row23860Orientation.signs 29 0x43a9a3b8a875a5b47532ba90ba407385a072753273857053a2437532a394425394b0b9603210738560527032b3514351b0514051215065405310) = box23860_10_gram33_run0 :=
  box23860_10_gram33_run0_eq

def box23860_10_gram33 : Tree 12 := .close 29 0x43a9a3b8a875a5b47532ba90ba407385a072753273857053a2437532a394425394b0b9603210738560527032b3514351b0514051215065405310
private theorem box23860_10_gram33_checked : box23860_10_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram33_run (by decide +kernel)

private def box23860_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram32_right.bind (run row23860Orientation.signs 32 0xa59895a7a587958797a5a8959785a87598b3a5439543a532b9a094a0ba40a3b9a0b943a9a3b8a895a875a543a072ba90ba40a395a543a243a072a395a853a543a24370323210a395a543a39498b3425321539543a541953194b091b0b96032107385a143b3514351b0514051215095305310))).map Grid.toRows)
private def box23860_10_gram34_run0 : Option (Grid 12) := box23860_10_gram34_run0Rows.map Grid.ofRows
private theorem box23860_10_gram34_run0_eq : (box23860_10_gram32_right.bind (run row23860Orientation.signs 32 0xa59895a7a587958797a5a8959785a87598b3a5439543a532b9a094a0ba40a3b9a0b943a9a3b8a895a875a543a072ba90ba40a395a543a243a072a395a853a543a24370323210a395a543a39498b3425321539543a541953194b091b0b96032107385a143b3514351b0514051215095305310)) = box23860_10_gram34_run0 := by decide +kernel

private def box23860_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram34_run0.bind (run row23860Orientation.signs 25 0xa59895a7a587958797a5a8959785a87598b3a5439543a532b9a094a0ba40a3b9a0b943a9a3b8a895a875a543a072ba90ba40))).map Grid.toRows)
private def box23860_10_gram34_run32 : Option (Grid 12) := box23860_10_gram34_run32Rows.map Grid.ofRows
private theorem box23860_10_gram34_run32_eq : (box23860_10_gram34_run0.bind (run row23860Orientation.signs 25 0xa59895a7a587958797a5a8959785a87598b3a5439543a532b9a094a0ba40a3b9a0b943a9a3b8a895a875a543a072ba90ba40)) = box23860_10_gram34_run32 := by decide +kernel

private theorem box23860_10_gram34_run : box23860_10_gram32_right.bind (run row23860Orientation.signs 57 0xa59895a7a587958797a5a8959785a87598b3a5439543a532b9a094a0ba40a3b9a0b943a9a3b8a895a875a543a072ba90ba40a395a543a243a072a395a853a543a24370323210a395a543a39498b3425321539543a541953194b091b0b96032107385a143b3514351b0514051215095305310) = box23860_10_gram34_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0xa59895a7a587958797a5a8959785a87598b3a5439543a532b9a094a0ba40a3b9a0b943a9a3b8a895a875a543a072ba90ba40a395a543a243a072a395a853a543a24370323210a395a543a39498b3425321539543a541953194b091b0b96032107385a143b3514351b0514051215095305310 box23860_10_gram34_run0_eq (box23860_10_gram34_run32_eq)

def box23860_10_gram34 : Tree 12 := .close 57 0xa59895a7a587958797a5a8959785a87598b3a5439543a532b9a094a0ba40a3b9a0b943a9a3b8a895a875a543a072ba90ba40a395a543a243a072a395a853a543a24370323210a395a543a39498b3425321539543a541953194b091b0b96032107385a143b3514351b0514051215095305310
private theorem box23860_10_gram34_checked : box23860_10_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram34_run (by decide +kernel)

def box23860_10_gram32 : Tree 12 := .split 1 0x54b1 0 5 (195521155412675) box23860_10_gram33 box23860_10_gram34
private theorem box23860_10_gram32_checked : box23860_10_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram32_run box23860_10_gram32_left_eq box23860_10_gram32_right_eq box23860_10_gram33_checked box23860_10_gram34_checked

private def box23860_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram31_right.bind (run row23860Orientation.signs 5 0x94b04051b96054b1b051))).map Grid.toRows)
private def box23860_10_gram35_run0 : Option (Grid 12) := box23860_10_gram35_run0Rows.map Grid.ofRows
private theorem box23860_10_gram35_run0_eq : (box23860_10_gram31_right.bind (run row23860Orientation.signs 5 0x94b04051b96054b1b051)) = box23860_10_gram35_run0 := by decide +kernel

private theorem box23860_10_gram35_run : box23860_10_gram31_right.bind (run row23860Orientation.signs 5 0x94b04051b96054b1b051) = box23860_10_gram35_run0 :=
  box23860_10_gram35_run0_eq

private def box23860_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram35_run0 0 0 0 5 (195521155412675) false).map Grid.toRows)
private def box23860_10_gram35_left : Option (Grid 12) := box23860_10_gram35_leftRows.map Grid.ofRows
private theorem box23860_10_gram35_left_eq : splitChild? row23860Orientation.signs box23860_10_gram35_run0 0 0 0 5 (195521155412675) false = box23860_10_gram35_left := by decide +kernel

private def box23860_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram35_run0 0 0 0 5 (195521155412675) true).map Grid.toRows)
private def box23860_10_gram35_right : Option (Grid 12) := box23860_10_gram35_rightRows.map Grid.ofRows
private theorem box23860_10_gram35_right_eq : splitChild? row23860Orientation.signs box23860_10_gram35_run0 0 0 0 5 (195521155412675) true = box23860_10_gram35_right := by decide +kernel

private def box23860_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram35_left.bind (run row23860Orientation.signs 22 0x43a9a375a54343a9a375a54375327385a5b4a394753294b0b9603210738560524351b0514051215065405310))).map Grid.toRows)
private def box23860_10_gram36_run0 : Option (Grid 12) := box23860_10_gram36_run0Rows.map Grid.ofRows
private theorem box23860_10_gram36_run0_eq : (box23860_10_gram35_left.bind (run row23860Orientation.signs 22 0x43a9a375a54343a9a375a54375327385a5b4a394753294b0b9603210738560524351b0514051215065405310)) = box23860_10_gram36_run0 := by decide +kernel

private theorem box23860_10_gram36_run : box23860_10_gram35_left.bind (run row23860Orientation.signs 22 0x43a9a375a54343a9a375a54375327385a5b4a394753294b0b9603210738560524351b0514051215065405310) = box23860_10_gram36_run0 :=
  box23860_10_gram36_run0_eq

def box23860_10_gram36 : Tree 12 := .close 22 0x43a9a375a54343a9a375a54375327385a5b4a394753294b0b9603210738560524351b0514051215065405310
private theorem box23860_10_gram36_checked : box23860_10_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram36_run (by decide +kernel)

private def box23860_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram35_right.bind (run row23860Orientation.signs 32 0x938798a597a573a59785a875a39498b3a5439543a532954194b0b9a094a0ba409130a3b9a0b943a9a3b8a87590a4a543a243a072ba40a395a375ba64a054a853a543a243a0723210a394425321537053a2437032a5419541953194b064b091b0b96032107385a39442532153b3514351b0514051215095305310))).map Grid.toRows)
private def box23860_10_gram37_run0 : Option (Grid 12) := box23860_10_gram37_run0Rows.map Grid.ofRows
private theorem box23860_10_gram37_run0_eq : (box23860_10_gram35_right.bind (run row23860Orientation.signs 32 0x938798a597a573a59785a875a39498b3a5439543a532954194b0b9a094a0ba409130a3b9a0b943a9a3b8a87590a4a543a243a072ba40a395a375ba64a054a853a543a243a0723210a394425321537053a2437032a5419541953194b064b091b0b96032107385a39442532153b3514351b0514051215095305310)) = box23860_10_gram37_run0 := by decide +kernel

private def box23860_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram37_run0.bind (run row23860Orientation.signs 29 0x938798a597a573a59785a875a39498b3a5439543a532954194b0b9a094a0ba409130a3b9a0b943a9a3b8a87590a4a543a243a072ba40a395a375))).map Grid.toRows)
private def box23860_10_gram37_run32 : Option (Grid 12) := box23860_10_gram37_run32Rows.map Grid.ofRows
private theorem box23860_10_gram37_run32_eq : (box23860_10_gram37_run0.bind (run row23860Orientation.signs 29 0x938798a597a573a59785a875a39498b3a5439543a532954194b0b9a094a0ba409130a3b9a0b943a9a3b8a87590a4a543a243a072ba40a395a375)) = box23860_10_gram37_run32 := by decide +kernel

private theorem box23860_10_gram37_run : box23860_10_gram35_right.bind (run row23860Orientation.signs 61 0x938798a597a573a59785a875a39498b3a5439543a532954194b0b9a094a0ba409130a3b9a0b943a9a3b8a87590a4a543a243a072ba40a395a375ba64a054a853a543a243a0723210a394425321537053a2437032a5419541953194b064b091b0b96032107385a39442532153b3514351b0514051215095305310) = box23860_10_gram37_run32 :=
  run_from_eq row23860Orientation.signs 32 29 0x938798a597a573a59785a875a39498b3a5439543a532954194b0b9a094a0ba409130a3b9a0b943a9a3b8a87590a4a543a243a072ba40a395a375ba64a054a853a543a243a0723210a394425321537053a2437032a5419541953194b064b091b0b96032107385a39442532153b3514351b0514051215095305310 box23860_10_gram37_run0_eq (box23860_10_gram37_run32_eq)

def box23860_10_gram37 : Tree 12 := .close 61 0x938798a597a573a59785a875a39498b3a5439543a532954194b0b9a094a0ba409130a3b9a0b943a9a3b8a87590a4a543a243a072ba40a395a375ba64a054a853a543a243a0723210a394425321537053a2437032a5419541953194b064b091b0b96032107385a39442532153b3514351b0514051215095305310
private theorem box23860_10_gram37_checked : box23860_10_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram37_run (by decide +kernel)

def box23860_10_gram35 : Tree 12 := .split 5 0x94b04051b96054b1b051 0 5 (195521155412675) box23860_10_gram36 box23860_10_gram37
private theorem box23860_10_gram35_checked : box23860_10_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram35_run box23860_10_gram35_left_eq box23860_10_gram35_right_eq box23860_10_gram36_checked box23860_10_gram37_checked

def box23860_10_gram31 : Tree 12 := .split 0 0x0 1 11 (100724403282854) box23860_10_gram32 box23860_10_gram35
private theorem box23860_10_gram31_checked : box23860_10_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram31_run box23860_10_gram31_left_eq box23860_10_gram31_right_eq box23860_10_gram32_checked box23860_10_gram35_checked

def box23860_10_gram25 : Tree 12 := .split 1 0x54b1 0 5 (185222530198707) box23860_10_gram26 box23860_10_gram31
private theorem box23860_10_gram25_checked : box23860_10_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram25_run box23860_10_gram25_left_eq box23860_10_gram25_right_eq box23860_10_gram26_checked box23860_10_gram31_checked

def box23860_10_gram7 : Tree 12 := .split 1 0x4251 1 11 (89047139133544) box23860_10_gram8 box23860_10_gram25
theorem box23860_10_gram7_checked : box23860_10_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram7_run box23860_10_gram7_left_eq box23860_10_gram7_right_eq box23860_10_gram8_checked box23860_10_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
