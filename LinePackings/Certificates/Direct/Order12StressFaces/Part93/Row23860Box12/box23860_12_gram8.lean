module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.Bounds

/-! # Gram checks for row 23860 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram7_left.bind (run row23860Orientation.signs 4 0x43214253425154b1))).map Grid.toRows)
private def box23860_12_gram8_run0 : Option (Grid 12) := box23860_12_gram8_run0Rows.map Grid.ofRows
private theorem box23860_12_gram8_run0_eq : (box23860_12_gram7_left.bind (run row23860Orientation.signs 4 0x43214253425154b1)) = box23860_12_gram8_run0 := by decide +kernel

private theorem box23860_12_gram8_run : box23860_12_gram7_left.bind (run row23860Orientation.signs 4 0x43214253425154b1) = box23860_12_gram8_run0 :=
  box23860_12_gram8_run0_eq

private def box23860_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram8_run0 0 0 0 5 (185615652419476) false).map Grid.toRows)
private def box23860_12_gram8_left : Option (Grid 12) := box23860_12_gram8_leftRows.map Grid.ofRows
private theorem box23860_12_gram8_left_eq : splitChild? row23860Orientation.signs box23860_12_gram8_run0 0 0 0 5 (185615652419476) false = box23860_12_gram8_left := by decide +kernel

private def box23860_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram8_run0 0 0 0 5 (185615652419476) true).map Grid.toRows)
private def box23860_12_gram8_right : Option (Grid 12) := box23860_12_gram8_rightRows.map Grid.ofRows
private theorem box23860_12_gram8_right_eq : splitChild? row23860Orientation.signs box23860_12_gram8_run0 0 0 0 5 (185615652419476) true = box23860_12_gram8_right := by decide +kernel

private def box23860_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram8_left.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_12_gram9_run0 : Option (Grid 12) := box23860_12_gram9_run0Rows.map Grid.ofRows
private theorem box23860_12_gram9_run0_eq : (box23860_12_gram8_left.bind (run row23860Orientation.signs 1 0x5310)) = box23860_12_gram9_run0 := by decide +kernel

private theorem box23860_12_gram9_run : box23860_12_gram8_left.bind (run row23860Orientation.signs 1 0x5310) = box23860_12_gram9_run0 :=
  box23860_12_gram9_run0_eq

private def box23860_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram9_run0 0 0 1 11 (78228204475852) false).map Grid.toRows)
private def box23860_12_gram9_left : Option (Grid 12) := box23860_12_gram9_leftRows.map Grid.ofRows
private theorem box23860_12_gram9_left_eq : splitChild? row23860Orientation.signs box23860_12_gram9_run0 0 0 1 11 (78228204475852) false = box23860_12_gram9_left := by decide +kernel

private def box23860_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram9_run0 0 0 1 11 (78228204475852) true).map Grid.toRows)
private def box23860_12_gram9_right : Option (Grid 12) := box23860_12_gram9_rightRows.map Grid.ofRows
private theorem box23860_12_gram9_right_eq : splitChild? row23860Orientation.signs box23860_12_gram9_run0 0 0 1 11 (78228204475852) true = box23860_12_gram9_right := by decide +kernel

private def box23860_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram9_left.bind (run row23860Orientation.signs 23 0x738575327385753273857532738594603240213042536052753265403240431073854253753243514051738554b1))).map Grid.toRows)
private def box23860_12_gram10_run0 : Option (Grid 12) := box23860_12_gram10_run0Rows.map Grid.ofRows
private theorem box23860_12_gram10_run0_eq : (box23860_12_gram9_left.bind (run row23860Orientation.signs 23 0x738575327385753273857532738594603240213042536052753265403240431073854253753243514051738554b1)) = box23860_12_gram10_run0 := by decide +kernel

private theorem box23860_12_gram10_run : box23860_12_gram9_left.bind (run row23860Orientation.signs 23 0x738575327385753273857532738594603240213042536052753265403240431073854253753243514051738554b1) = box23860_12_gram10_run0 :=
  box23860_12_gram10_run0_eq

private def box23860_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram10_run0 0 0 0 5 (175328870362426) false).map Grid.toRows)
private def box23860_12_gram10_left : Option (Grid 12) := box23860_12_gram10_leftRows.map Grid.ofRows
private theorem box23860_12_gram10_left_eq : splitChild? row23860Orientation.signs box23860_12_gram10_run0 0 0 0 5 (175328870362426) false = box23860_12_gram10_left := by decide +kernel

private def box23860_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram10_run0 0 0 0 5 (175328870362426) true).map Grid.toRows)
private def box23860_12_gram10_right : Option (Grid 12) := box23860_12_gram10_rightRows.map Grid.ofRows
private theorem box23860_12_gram10_right_eq : splitChild? row23860Orientation.signs box23860_12_gram10_run0 0 0 0 5 (175328870362426) true = box23860_12_gram10_right := by decide +kernel

private def box23860_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram10_left.bind (run row23860Orientation.signs 32 0x539795877395738597a49753954375327432432194602130321074a994a7738597a49753425395437532743298b1432194b064b091b0b96094602130321073859853425381539543605275324351b0514051215095305310))).map Grid.toRows)
private def box23860_12_gram11_run0 : Option (Grid 12) := box23860_12_gram11_run0Rows.map Grid.ofRows
private theorem box23860_12_gram11_run0_eq : (box23860_12_gram10_left.bind (run row23860Orientation.signs 32 0x539795877395738597a49753954375327432432194602130321074a994a7738597a49753425395437532743298b1432194b064b091b0b96094602130321073859853425381539543605275324351b0514051215095305310)) = box23860_12_gram11_run0 := by decide +kernel

private def box23860_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram11_run0.bind (run row23860Orientation.signs 12 0x539795877395738597a49753954375327432432194602130))).map Grid.toRows)
private def box23860_12_gram11_run32 : Option (Grid 12) := box23860_12_gram11_run32Rows.map Grid.ofRows
private theorem box23860_12_gram11_run32_eq : (box23860_12_gram11_run0.bind (run row23860Orientation.signs 12 0x539795877395738597a49753954375327432432194602130)) = box23860_12_gram11_run32 := by decide +kernel

private theorem box23860_12_gram11_run : box23860_12_gram10_left.bind (run row23860Orientation.signs 44 0x539795877395738597a49753954375327432432194602130321074a994a7738597a49753425395437532743298b1432194b064b091b0b96094602130321073859853425381539543605275324351b0514051215095305310) = box23860_12_gram11_run32 :=
  run_from_eq row23860Orientation.signs 32 12 0x539795877395738597a49753954375327432432194602130321074a994a7738597a49753425395437532743298b1432194b064b091b0b96094602130321073859853425381539543605275324351b0514051215095305310 box23860_12_gram11_run0_eq (box23860_12_gram11_run32_eq)

def box23860_12_gram11 : Tree 12 := .close 44 0x539795877395738597a49753954375327432432194602130321074a994a7738597a49753425395437532743298b1432194b064b091b0b96094602130321073859853425381539543605275324351b0514051215095305310
private theorem box23860_12_gram11_checked : box23860_12_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram11_run (by decide +kernel)

private def box23860_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram10_right.bind (run row23860Orientation.signs 25 0x74a994a797a4975375327432324074a994a7738597a49753954375327432953194b091b0b960738542534351b05195305310))).map Grid.toRows)
private def box23860_12_gram12_run0 : Option (Grid 12) := box23860_12_gram12_run0Rows.map Grid.ofRows
private theorem box23860_12_gram12_run0_eq : (box23860_12_gram10_right.bind (run row23860Orientation.signs 25 0x74a994a797a4975375327432324074a994a7738597a49753954375327432953194b091b0b960738542534351b05195305310)) = box23860_12_gram12_run0 := by decide +kernel

private theorem box23860_12_gram12_run : box23860_12_gram10_right.bind (run row23860Orientation.signs 25 0x74a994a797a4975375327432324074a994a7738597a49753954375327432953194b091b0b960738542534351b05195305310) = box23860_12_gram12_run0 :=
  box23860_12_gram12_run0_eq

def box23860_12_gram12 : Tree 12 := .close 25 0x74a994a797a4975375327432324074a994a7738597a49753954375327432953194b091b0b960738542534351b05195305310
private theorem box23860_12_gram12_checked : box23860_12_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram12_run (by decide +kernel)

def box23860_12_gram10 : Tree 12 := .split 23 0x738575327385753273857532738594603240213042536052753265403240431073854253753243514051738554b1 0 5 (175328870362426) box23860_12_gram11 box23860_12_gram12
private theorem box23860_12_gram10_checked : box23860_12_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram10_run box23860_12_gram10_left_eq box23860_12_gram10_right_eq box23860_12_gram11_checked box23860_12_gram12_checked

private def box23860_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram9_right.bind (run row23860Orientation.signs 26 0x738575327385753273857532738575323240213073854253753232407385425375323240431042536052435140516540738554b1))).map Grid.toRows)
private def box23860_12_gram13_run0 : Option (Grid 12) := box23860_12_gram13_run0Rows.map Grid.ofRows
private theorem box23860_12_gram13_run0_eq : (box23860_12_gram9_right.bind (run row23860Orientation.signs 26 0x738575327385753273857532738575323240213073854253753232407385425375323240431042536052435140516540738554b1)) = box23860_12_gram13_run0 := by decide +kernel

private theorem box23860_12_gram13_run : box23860_12_gram9_right.bind (run row23860Orientation.signs 26 0x738575327385753273857532738575323240213073854253753232407385425375323240431042536052435140516540738554b1) = box23860_12_gram13_run0 :=
  box23860_12_gram13_run0_eq

private def box23860_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram13_run0 0 0 0 5 (175328870362426) false).map Grid.toRows)
private def box23860_12_gram13_left : Option (Grid 12) := box23860_12_gram13_leftRows.map Grid.ofRows
private theorem box23860_12_gram13_left_eq : splitChild? row23860Orientation.signs box23860_12_gram13_run0 0 0 0 5 (175328870362426) false = box23860_12_gram13_left := by decide +kernel

private def box23860_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram13_run0 0 0 0 5 (175328870362426) true).map Grid.toRows)
private def box23860_12_gram13_right : Option (Grid 12) := box23860_12_gram13_rightRows.map Grid.ofRows
private theorem box23860_12_gram13_right_eq : splitChild? row23860Orientation.signs box23860_12_gram13_run0 0 0 0 5 (175328870362426) true = box23860_12_gram13_right := by decide +kernel

private def box23860_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram13_left.bind (run row23860Orientation.signs 32 0x94a797a4975375329460742074a994a795b6738597a4975342539562753285b1923194b064b091b0b96092602130742032107385425381537053605275324351b05140513250215095305310))).map Grid.toRows)
private def box23860_12_gram14_run0 : Option (Grid 12) := box23860_12_gram14_run0Rows.map Grid.ofRows
private theorem box23860_12_gram14_run0_eq : (box23860_12_gram13_left.bind (run row23860Orientation.signs 32 0x94a797a4975375329460742074a994a795b6738597a4975342539562753285b1923194b064b091b0b96092602130742032107385425381537053605275324351b05140513250215095305310)) = box23860_12_gram14_run0 := by decide +kernel

private def box23860_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram14_run0.bind (run row23860Orientation.signs 6 0x94a797a49753753294607420))).map Grid.toRows)
private def box23860_12_gram14_run32 : Option (Grid 12) := box23860_12_gram14_run32Rows.map Grid.ofRows
private theorem box23860_12_gram14_run32_eq : (box23860_12_gram14_run0.bind (run row23860Orientation.signs 6 0x94a797a49753753294607420)) = box23860_12_gram14_run32 := by decide +kernel

private theorem box23860_12_gram14_run : box23860_12_gram13_left.bind (run row23860Orientation.signs 38 0x94a797a4975375329460742074a994a795b6738597a4975342539562753285b1923194b064b091b0b96092602130742032107385425381537053605275324351b05140513250215095305310) = box23860_12_gram14_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x94a797a4975375329460742074a994a795b6738597a4975342539562753285b1923194b064b091b0b96092602130742032107385425381537053605275324351b05140513250215095305310 box23860_12_gram14_run0_eq (box23860_12_gram14_run32_eq)

def box23860_12_gram14 : Tree 12 := .close 38 0x94a797a4975375329460742074a994a795b6738597a4975342539562753285b1923194b064b091b0b96092602130742032107385425381537053605275324351b05140513250215095305310
private theorem box23860_12_gram14_checked : box23860_12_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram14_run (by decide +kernel)

private def box23860_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram13_right.bind (run row23860Orientation.signs 32 0x9740742070b974a9b79894a797a442739753753274a994a7738597a497537532b781742074a9738597a498b397534253715370539543b7327532953194b091b0b9607420712032107385425370537532b3514351b251b0514051215095305310))).map Grid.toRows)
private def box23860_12_gram15_run0 : Option (Grid 12) := box23860_12_gram15_run0Rows.map Grid.ofRows
private theorem box23860_12_gram15_run0_eq : (box23860_12_gram13_right.bind (run row23860Orientation.signs 32 0x9740742070b974a9b79894a797a442739753753274a994a7738597a497537532b781742074a9738597a498b397534253715370539543b7327532953194b091b0b9607420712032107385425370537532b3514351b251b0514051215095305310)) = box23860_12_gram15_run0 := by decide +kernel

private def box23860_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram15_run0.bind (run row23860Orientation.signs 16 0x9740742070b974a9b79894a797a442739753753274a994a7738597a497537532))).map Grid.toRows)
private def box23860_12_gram15_run32 : Option (Grid 12) := box23860_12_gram15_run32Rows.map Grid.ofRows
private theorem box23860_12_gram15_run32_eq : (box23860_12_gram15_run0.bind (run row23860Orientation.signs 16 0x9740742070b974a9b79894a797a442739753753274a994a7738597a497537532)) = box23860_12_gram15_run32 := by decide +kernel

private theorem box23860_12_gram15_run : box23860_12_gram13_right.bind (run row23860Orientation.signs 48 0x9740742070b974a9b79894a797a442739753753274a994a7738597a497537532b781742074a9738597a498b397534253715370539543b7327532953194b091b0b9607420712032107385425370537532b3514351b251b0514051215095305310) = box23860_12_gram15_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0x9740742070b974a9b79894a797a442739753753274a994a7738597a497537532b781742074a9738597a498b397534253715370539543b7327532953194b091b0b9607420712032107385425370537532b3514351b251b0514051215095305310 box23860_12_gram15_run0_eq (box23860_12_gram15_run32_eq)

def box23860_12_gram15 : Tree 12 := .close 48 0x9740742070b974a9b79894a797a442739753753274a994a7738597a497537532b781742074a9738597a498b397534253715370539543b7327532953194b091b0b9607420712032107385425370537532b3514351b251b0514051215095305310
private theorem box23860_12_gram15_checked : box23860_12_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram15_run (by decide +kernel)

def box23860_12_gram13 : Tree 12 := .split 26 0x738575327385753273857532738575323240213073854253753232407385425375323240431042536052435140516540738554b1 0 5 (175328870362426) box23860_12_gram14 box23860_12_gram15
private theorem box23860_12_gram13_checked : box23860_12_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram13_run box23860_12_gram13_left_eq box23860_12_gram13_right_eq box23860_12_gram14_checked box23860_12_gram15_checked

def box23860_12_gram9 : Tree 12 := .split 1 0x5310 1 11 (78228204475852) box23860_12_gram10 box23860_12_gram13
private theorem box23860_12_gram9_checked : box23860_12_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram9_run box23860_12_gram9_left_eq box23860_12_gram9_right_eq box23860_12_gram10_checked box23860_12_gram13_checked

private def box23860_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram8_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
private def box23860_12_gram16_run0 : Option (Grid 12) := box23860_12_gram16_run0Rows.map Grid.ofRows
private theorem box23860_12_gram16_run0_eq : (box23860_12_gram8_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_12_gram16_run0 := by decide +kernel

private theorem box23860_12_gram16_run : box23860_12_gram8_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_12_gram16_run0 :=
  box23860_12_gram16_run0_eq

private def box23860_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram16_run0 0 0 1 11 (78228204475852) false).map Grid.toRows)
private def box23860_12_gram16_left : Option (Grid 12) := box23860_12_gram16_leftRows.map Grid.ofRows
private theorem box23860_12_gram16_left_eq : splitChild? row23860Orientation.signs box23860_12_gram16_run0 0 0 1 11 (78228204475852) false = box23860_12_gram16_left := by decide +kernel

private def box23860_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram16_run0 0 0 1 11 (78228204475852) true).map Grid.toRows)
private def box23860_12_gram16_right : Option (Grid 12) := box23860_12_gram16_rightRows.map Grid.ofRows
private theorem box23860_12_gram16_right_eq : splitChild? row23860Orientation.signs box23860_12_gram16_run0 0 0 1 11 (78228204475852) true = box23860_12_gram16_right := by decide +kernel

private def box23860_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram16_left.bind (run row23860Orientation.signs 13 0x654363423240425394b0324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_12_gram17_run0 : Option (Grid 12) := box23860_12_gram17_run0Rows.map Grid.ofRows
private theorem box23860_12_gram17_run0_eq : (box23860_12_gram16_left.bind (run row23860Orientation.signs 13 0x654363423240425394b0324042534351405191b0b96054b1b051)) = box23860_12_gram17_run0 := by decide +kernel

private theorem box23860_12_gram17_run : box23860_12_gram16_left.bind (run row23860Orientation.signs 13 0x654363423240425394b0324042534351405191b0b96054b1b051) = box23860_12_gram17_run0 :=
  box23860_12_gram17_run0_eq

private def box23860_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram17_run0 0 0 0 5 (195902434476526) false).map Grid.toRows)
private def box23860_12_gram17_left : Option (Grid 12) := box23860_12_gram17_leftRows.map Grid.ofRows
private theorem box23860_12_gram17_left_eq : splitChild? row23860Orientation.signs box23860_12_gram17_run0 0 0 0 5 (195902434476526) false = box23860_12_gram17_left := by decide +kernel

private def box23860_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram17_run0 0 0 0 5 (195902434476526) true).map Grid.toRows)
private def box23860_12_gram17_right : Option (Grid 12) := box23860_12_gram17_rightRows.map Grid.ofRows
private theorem box23860_12_gram17_right_eq : splitChild? row23860Orientation.signs box23860_12_gram17_run0 0 0 0 5 (195902434476526) true = box23860_12_gram17_right := by decide +kernel

private def box23860_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram17_left.bind (run row23860Orientation.signs 32 0x73b87398b397b7957395987597a4b7837342753298b1b94074a994a797a49753954394b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4975342539543904360427532743294b064b0b96032407420738542539043604275327032953194b064b0b9603240738598b342536052b3514351b05140515310))).map Grid.toRows)
private def box23860_12_gram18_run0 : Option (Grid 12) := box23860_12_gram18_run0Rows.map Grid.ofRows
private theorem box23860_12_gram18_run0_eq : (box23860_12_gram17_left.bind (run row23860Orientation.signs 32 0x73b87398b397b7957395987597a4b7837342753298b1b94074a994a797a49753954394b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4975342539543904360427532743294b064b0b96032407420738542539043604275327032953194b064b0b9603240738598b342536052b3514351b05140515310)) = box23860_12_gram18_run0 := by decide +kernel

private def box23860_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram18_run0.bind (run row23860Orientation.signs 32 0x73b87398b397b7957395987597a4b7837342753298b1b94074a994a797a49753954394b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4))).map Grid.toRows)
private def box23860_12_gram18_run32 : Option (Grid 12) := box23860_12_gram18_run32Rows.map Grid.ofRows
private theorem box23860_12_gram18_run32_eq : (box23860_12_gram18_run0.bind (run row23860Orientation.signs 32 0x73b87398b397b7957395987597a4b7837342753298b1b94074a994a797a49753954394b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4)) = box23860_12_gram18_run32 := by decide +kernel

private def box23860_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram18_run32.bind (run row23860Orientation.signs 3 0x73b87398b397))).map Grid.toRows)
private def box23860_12_gram18_run64 : Option (Grid 12) := box23860_12_gram18_run64Rows.map Grid.ofRows
private theorem box23860_12_gram18_run64_eq : (box23860_12_gram18_run32.bind (run row23860Orientation.signs 3 0x73b87398b397)) = box23860_12_gram18_run64 := by decide +kernel

private theorem box23860_12_gram18_run : box23860_12_gram17_left.bind (run row23860Orientation.signs 67 0x73b87398b397b7957395987597a4b7837342753298b1b94074a994a797a49753954394b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4975342539543904360427532743294b064b0b96032407420738542539043604275327032953194b064b0b9603240738598b342536052b3514351b05140515310) = box23860_12_gram18_run64 :=
  run_from_eq row23860Orientation.signs 32 35 0x73b87398b397b7957395987597a4b7837342753298b1b94074a994a797a49753954394b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4975342539543904360427532743294b064b0b96032407420738542539043604275327032953194b064b0b9603240738598b342536052b3514351b05140515310 box23860_12_gram18_run0_eq (run_from_eq row23860Orientation.signs 32 3 0x73b87398b397b7957395987597a4b7837342753298b1b94074a994a797a49753954394b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4 box23860_12_gram18_run32_eq (box23860_12_gram18_run64_eq))

def box23860_12_gram18 : Tree 12 := .close 67 0x73b87398b397b7957395987597a4b7837342753298b1b94074a994a797a49753954394b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4975342539543904360427532743294b064b0b96032407420738542539043604275327032953194b064b0b9603240738598b342536052b3514351b05140515310
private theorem box23860_12_gram18_checked : box23860_12_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram18_run (by decide +kernel)

private def box23860_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram17_right.bind (run row23860Orientation.signs 32 0xb387b795739597a4b7839543754373427532743294b0b96074a973b894a797a5b79597a49753a54395439043604294b064b0b960742074a9a39597a497534253a543954390436042753294b064b0b9603240742074a9738597a4a3949753425395439043604275327432703294b064b0b96032407385945342539043b3514351b051405195315310))).map Grid.toRows)
private def box23860_12_gram19_run0 : Option (Grid 12) := box23860_12_gram19_run0Rows.map Grid.ofRows
private theorem box23860_12_gram19_run0_eq : (box23860_12_gram17_right.bind (run row23860Orientation.signs 32 0xb387b795739597a4b7839543754373427532743294b0b96074a973b894a797a5b79597a49753a54395439043604294b064b0b960742074a9a39597a497534253a543954390436042753294b064b0b9603240742074a9738597a4a3949753425395439043604275327432703294b064b0b96032407385945342539043b3514351b051405195315310)) = box23860_12_gram19_run0 := by decide +kernel

private def box23860_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram19_run0.bind (run row23860Orientation.signs 32 0xb387b795739597a4b7839543754373427532743294b0b96074a973b894a797a5b79597a49753a54395439043604294b064b0b960742074a9a39597a497534253a543954390436042))).map Grid.toRows)
private def box23860_12_gram19_run32 : Option (Grid 12) := box23860_12_gram19_run32Rows.map Grid.ofRows
private theorem box23860_12_gram19_run32_eq : (box23860_12_gram19_run0.bind (run row23860Orientation.signs 32 0xb387b795739597a4b7839543754373427532743294b0b96074a973b894a797a5b79597a49753a54395439043604294b064b0b960742074a9a39597a497534253a543954390436042)) = box23860_12_gram19_run32 := by decide +kernel

private def box23860_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram19_run32.bind (run row23860Orientation.signs 4 0xb387b795739597a4))).map Grid.toRows)
private def box23860_12_gram19_run64 : Option (Grid 12) := box23860_12_gram19_run64Rows.map Grid.ofRows
private theorem box23860_12_gram19_run64_eq : (box23860_12_gram19_run32.bind (run row23860Orientation.signs 4 0xb387b795739597a4)) = box23860_12_gram19_run64 := by decide +kernel

private theorem box23860_12_gram19_run : box23860_12_gram17_right.bind (run row23860Orientation.signs 68 0xb387b795739597a4b7839543754373427532743294b0b96074a973b894a797a5b79597a49753a54395439043604294b064b0b960742074a9a39597a497534253a543954390436042753294b064b0b9603240742074a9738597a4a3949753425395439043604275327432703294b064b0b96032407385945342539043b3514351b051405195315310) = box23860_12_gram19_run64 :=
  run_from_eq row23860Orientation.signs 32 36 0xb387b795739597a4b7839543754373427532743294b0b96074a973b894a797a5b79597a49753a54395439043604294b064b0b960742074a9a39597a497534253a543954390436042753294b064b0b9603240742074a9738597a4a3949753425395439043604275327432703294b064b0b96032407385945342539043b3514351b051405195315310 box23860_12_gram19_run0_eq (run_from_eq row23860Orientation.signs 32 4 0xb387b795739597a4b7839543754373427532743294b0b96074a973b894a797a5b79597a49753a54395439043604294b064b0b960742074a9a39597a497534253a543954390436042 box23860_12_gram19_run32_eq (box23860_12_gram19_run64_eq))

def box23860_12_gram19 : Tree 12 := .close 68 0xb387b795739597a4b7839543754373427532743294b0b96074a973b894a797a5b79597a49753a54395439043604294b064b0b960742074a9a39597a497534253a543954390436042753294b064b0b9603240742074a9738597a4a3949753425395439043604275327432703294b064b0b96032407385945342539043b3514351b051405195315310
private theorem box23860_12_gram19_checked : box23860_12_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram19_run (by decide +kernel)

def box23860_12_gram17 : Tree 12 := .split 13 0x654363423240425394b0324042534351405191b0b96054b1b051 0 5 (195902434476526) box23860_12_gram18 box23860_12_gram19
private theorem box23860_12_gram17_checked : box23860_12_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram17_run box23860_12_gram17_left_eq box23860_12_gram17_right_eq box23860_12_gram18_checked box23860_12_gram19_checked

private def box23860_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram16_right.bind (run row23860Orientation.signs 3 0x7032405154b1))).map Grid.toRows)
private def box23860_12_gram20_run0 : Option (Grid 12) := box23860_12_gram20_run0Rows.map Grid.ofRows
private theorem box23860_12_gram20_run0_eq : (box23860_12_gram16_right.bind (run row23860Orientation.signs 3 0x7032405154b1)) = box23860_12_gram20_run0 := by decide +kernel

private theorem box23860_12_gram20_run : box23860_12_gram16_right.bind (run row23860Orientation.signs 3 0x7032405154b1) = box23860_12_gram20_run0 :=
  box23860_12_gram20_run0_eq

private def box23860_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram20_run0 0 0 0 5 (195902434476526) false).map Grid.toRows)
private def box23860_12_gram20_left : Option (Grid 12) := box23860_12_gram20_leftRows.map Grid.ofRows
private theorem box23860_12_gram20_left_eq : splitChild? row23860Orientation.signs box23860_12_gram20_run0 0 0 0 5 (195902434476526) false = box23860_12_gram20_left := by decide +kernel

private def box23860_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram20_run0 0 0 0 5 (195902434476526) true).map Grid.toRows)
private def box23860_12_gram20_right : Option (Grid 12) := box23860_12_gram20_rightRows.map Grid.ofRows
private theorem box23860_12_gram20_right_eq : splitChild? row23860Orientation.signs box23860_12_gram20_run0 0 0 0 5 (195902434476526) true = box23860_12_gram20_right := by decide +kernel

private def box23860_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram20_left.bind (run row23860Orientation.signs 28 0x738575327385753273857532738597a4753232407420738542537053753232407385953194b091b0b960425360524351b051405165405310))).map Grid.toRows)
private def box23860_12_gram21_run0 : Option (Grid 12) := box23860_12_gram21_run0Rows.map Grid.ofRows
private theorem box23860_12_gram21_run0_eq : (box23860_12_gram20_left.bind (run row23860Orientation.signs 28 0x738575327385753273857532738597a4753232407420738542537053753232407385953194b091b0b960425360524351b051405165405310)) = box23860_12_gram21_run0 := by decide +kernel

private theorem box23860_12_gram21_run : box23860_12_gram20_left.bind (run row23860Orientation.signs 28 0x738575327385753273857532738597a4753232407420738542537053753232407385953194b091b0b960425360524351b051405165405310) = box23860_12_gram21_run0 :=
  box23860_12_gram21_run0_eq

private def box23860_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram21_run0 0 0 1 11 (84044614114839) false).map Grid.toRows)
private def box23860_12_gram21_left : Option (Grid 12) := box23860_12_gram21_leftRows.map Grid.ofRows
private theorem box23860_12_gram21_left_eq : splitChild? row23860Orientation.signs box23860_12_gram21_run0 0 0 1 11 (84044614114839) false = box23860_12_gram21_left := by decide +kernel

private def box23860_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram21_run0 0 0 1 11 (84044614114839) true).map Grid.toRows)
private def box23860_12_gram21_right : Option (Grid 12) := box23860_12_gram21_rightRows.map Grid.ofRows
private theorem box23860_12_gram21_right_eq : splitChild? row23860Orientation.signs box23860_12_gram21_run0 0 0 1 11 (84044614114839) true = box23860_12_gram21_right := by decide +kernel

private def box23860_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram21_left.bind (run row23860Orientation.signs 27 0x2054427340734372734274a994a7738597a497534253954375327432435194b0b960324074a97385975342539543753285b154b1b051))).map Grid.toRows)
private def box23860_12_gram22_run0 : Option (Grid 12) := box23860_12_gram22_run0Rows.map Grid.ofRows
private theorem box23860_12_gram22_run0_eq : (box23860_12_gram21_left.bind (run row23860Orientation.signs 27 0x2054427340734372734274a994a7738597a497534253954375327432435194b0b960324074a97385975342539543753285b154b1b051)) = box23860_12_gram22_run0 := by decide +kernel

private theorem box23860_12_gram22_run : box23860_12_gram21_left.bind (run row23860Orientation.signs 27 0x2054427340734372734274a994a7738597a497534253954375327432435194b0b960324074a97385975342539543753285b154b1b051) = box23860_12_gram22_run0 :=
  box23860_12_gram22_run0_eq

def box23860_12_gram22 : Tree 12 := .close 27 0x2054427340734372734274a994a7738597a497534253954375327432435194b0b960324074a97385975342539543753285b154b1b051
private theorem box23860_12_gram22_checked : box23860_12_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram22_run (by decide +kernel)

private def box23860_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram21_right.bind (run row23860Orientation.signs 32 0x97a4975374539543754343727342753294b0324074a994a7738597a4975342539543753274324351405194b0b960324074a99785738598b342539543753285b154b1b351b051))).map Grid.toRows)
private def box23860_12_gram23_run0 : Option (Grid 12) := box23860_12_gram23_run0Rows.map Grid.ofRows
private theorem box23860_12_gram23_run0_eq : (box23860_12_gram21_right.bind (run row23860Orientation.signs 32 0x97a4975374539543754343727342753294b0324074a994a7738597a4975342539543753274324351405194b0b960324074a99785738598b342539543753285b154b1b351b051)) = box23860_12_gram23_run0 := by decide +kernel

private def box23860_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram23_run0.bind (run row23860Orientation.signs 3 0x97a497537453))).map Grid.toRows)
private def box23860_12_gram23_run32 : Option (Grid 12) := box23860_12_gram23_run32Rows.map Grid.ofRows
private theorem box23860_12_gram23_run32_eq : (box23860_12_gram23_run0.bind (run row23860Orientation.signs 3 0x97a497537453)) = box23860_12_gram23_run32 := by decide +kernel

private theorem box23860_12_gram23_run : box23860_12_gram21_right.bind (run row23860Orientation.signs 35 0x97a4975374539543754343727342753294b0324074a994a7738597a4975342539543753274324351405194b0b960324074a99785738598b342539543753285b154b1b351b051) = box23860_12_gram23_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x97a4975374539543754343727342753294b0324074a994a7738597a4975342539543753274324351405194b0b960324074a99785738598b342539543753285b154b1b351b051 box23860_12_gram23_run0_eq (box23860_12_gram23_run32_eq)

def box23860_12_gram23 : Tree 12 := .close 35 0x97a4975374539543754343727342753294b0324074a994a7738597a4975342539543753274324351405194b0b960324074a99785738598b342539543753285b154b1b351b051
private theorem box23860_12_gram23_checked : box23860_12_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram23_run (by decide +kernel)

def box23860_12_gram21 : Tree 12 := .split 28 0x738575327385753273857532738597a4753232407420738542537053753232407385953194b091b0b960425360524351b051405165405310 1 11 (84044614114839) box23860_12_gram22 box23860_12_gram23
private theorem box23860_12_gram21_checked : box23860_12_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram21_run box23860_12_gram21_left_eq box23860_12_gram21_right_eq box23860_12_gram22_checked box23860_12_gram23_checked

private def box23860_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram20_right.bind (run row23860Orientation.signs 14 0x742042537032953194b091b0b960321073854351b051405121505310))).map Grid.toRows)
private def box23860_12_gram24_run0 : Option (Grid 12) := box23860_12_gram24_run0Rows.map Grid.ofRows
private theorem box23860_12_gram24_run0_eq : (box23860_12_gram20_right.bind (run row23860Orientation.signs 14 0x742042537032953194b091b0b960321073854351b051405121505310)) = box23860_12_gram24_run0 := by decide +kernel

private theorem box23860_12_gram24_run : box23860_12_gram20_right.bind (run row23860Orientation.signs 14 0x742042537032953194b091b0b960321073854351b051405121505310) = box23860_12_gram24_run0 :=
  box23860_12_gram24_run0_eq

private def box23860_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram24_run0 0 0 1 11 (84044614114839) false).map Grid.toRows)
private def box23860_12_gram24_left : Option (Grid 12) := box23860_12_gram24_leftRows.map Grid.ofRows
private theorem box23860_12_gram24_left_eq : splitChild? row23860Orientation.signs box23860_12_gram24_run0 0 0 1 11 (84044614114839) false = box23860_12_gram24_left := by decide +kernel

private def box23860_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram24_run0 0 0 1 11 (84044614114839) true).map Grid.toRows)
private def box23860_12_gram24_right : Option (Grid 12) := box23860_12_gram24_rightRows.map Grid.ofRows
private theorem box23860_12_gram24_right_eq : splitChild? row23860Orientation.signs box23860_12_gram24_run0 0 0 1 11 (84044614114839) true = box23860_12_gram24_right := by decide +kernel

private def box23860_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram24_left.bind (run row23860Orientation.signs 32 0x97a497539543754394b0b96074a994a7738597a497539453954390436042753274324351405194b064b0b960324074a99785738597a498b394534253954385b154b1b351b051))).map Grid.toRows)
private def box23860_12_gram25_run0 : Option (Grid 12) := box23860_12_gram25_run0Rows.map Grid.ofRows
private theorem box23860_12_gram25_run0_eq : (box23860_12_gram24_left.bind (run row23860Orientation.signs 32 0x97a497539543754394b0b96074a994a7738597a497539453954390436042753274324351405194b064b0b960324074a99785738597a498b394534253954385b154b1b351b051)) = box23860_12_gram25_run0 := by decide +kernel

private def box23860_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram25_run0.bind (run row23860Orientation.signs 3 0x97a497539543))).map Grid.toRows)
private def box23860_12_gram25_run32 : Option (Grid 12) := box23860_12_gram25_run32Rows.map Grid.ofRows
private theorem box23860_12_gram25_run32_eq : (box23860_12_gram25_run0.bind (run row23860Orientation.signs 3 0x97a497539543)) = box23860_12_gram25_run32 := by decide +kernel

private theorem box23860_12_gram25_run : box23860_12_gram24_left.bind (run row23860Orientation.signs 35 0x97a497539543754394b0b96074a994a7738597a497539453954390436042753274324351405194b064b0b960324074a99785738597a498b394534253954385b154b1b351b051) = box23860_12_gram25_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x97a497539543754394b0b96074a994a7738597a497539453954390436042753274324351405194b064b0b960324074a99785738597a498b394534253954385b154b1b351b051 box23860_12_gram25_run0_eq (box23860_12_gram25_run32_eq)

def box23860_12_gram25 : Tree 12 := .close 35 0x97a497539543754394b0b96074a994a7738597a497539453954390436042753274324351405194b064b0b960324074a99785738597a498b394534253954385b154b1b351b051
private theorem box23860_12_gram25_checked : box23860_12_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram25_run (by decide +kernel)

private def box23860_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram24_right.bind (run row23860Orientation.signs 32 0xb475b754b783754373427532324074a994a79785738597a498b3945342539543753274324351405194b0b960324074a99785738597a498b3945374534253954385b154b140b1b351b051))).map Grid.toRows)
private def box23860_12_gram26_run0 : Option (Grid 12) := box23860_12_gram26_run0Rows.map Grid.ofRows
private theorem box23860_12_gram26_run0_eq : (box23860_12_gram24_right.bind (run row23860Orientation.signs 32 0xb475b754b783754373427532324074a994a79785738597a498b3945342539543753274324351405194b0b960324074a99785738597a498b3945374534253954385b154b140b1b351b051)) = box23860_12_gram26_run0 := by decide +kernel

private def box23860_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram26_run0.bind (run row23860Orientation.signs 5 0xb475b754b78375437342))).map Grid.toRows)
private def box23860_12_gram26_run32 : Option (Grid 12) := box23860_12_gram26_run32Rows.map Grid.ofRows
private theorem box23860_12_gram26_run32_eq : (box23860_12_gram26_run0.bind (run row23860Orientation.signs 5 0xb475b754b78375437342)) = box23860_12_gram26_run32 := by decide +kernel

private theorem box23860_12_gram26_run : box23860_12_gram24_right.bind (run row23860Orientation.signs 37 0xb475b754b783754373427532324074a994a79785738597a498b3945342539543753274324351405194b0b960324074a99785738597a498b3945374534253954385b154b140b1b351b051) = box23860_12_gram26_run32 :=
  run_from_eq row23860Orientation.signs 32 5 0xb475b754b783754373427532324074a994a79785738597a498b3945342539543753274324351405194b0b960324074a99785738597a498b3945374534253954385b154b140b1b351b051 box23860_12_gram26_run0_eq (box23860_12_gram26_run32_eq)

def box23860_12_gram26 : Tree 12 := .close 37 0xb475b754b783754373427532324074a994a79785738597a498b3945342539543753274324351405194b0b960324074a99785738597a498b3945374534253954385b154b140b1b351b051
private theorem box23860_12_gram26_checked : box23860_12_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram26_run (by decide +kernel)

def box23860_12_gram24 : Tree 12 := .split 14 0x742042537032953194b091b0b960321073854351b051405121505310 1 11 (84044614114839) box23860_12_gram25 box23860_12_gram26
private theorem box23860_12_gram24_checked : box23860_12_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram24_run box23860_12_gram24_left_eq box23860_12_gram24_right_eq box23860_12_gram25_checked box23860_12_gram26_checked

def box23860_12_gram20 : Tree 12 := .split 3 0x7032405154b1 0 5 (195902434476526) box23860_12_gram21 box23860_12_gram24
private theorem box23860_12_gram20_checked : box23860_12_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram20_run box23860_12_gram20_left_eq box23860_12_gram20_right_eq box23860_12_gram21_checked box23860_12_gram24_checked

def box23860_12_gram16 : Tree 12 := .split 2 0x95305310 1 11 (78228204475852) box23860_12_gram17 box23860_12_gram20
private theorem box23860_12_gram16_checked : box23860_12_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram16_run box23860_12_gram16_left_eq box23860_12_gram16_right_eq box23860_12_gram17_checked box23860_12_gram20_checked

def box23860_12_gram8 : Tree 12 := .split 4 0x43214253425154b1 0 5 (185615652419476) box23860_12_gram9 box23860_12_gram16
theorem box23860_12_gram8_checked : box23860_12_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram8_run box23860_12_gram8_left_eq box23860_12_gram8_right_eq box23860_12_gram9_checked box23860_12_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
