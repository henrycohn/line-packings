module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds

/-! # Gram checks for row 23860 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23860_18_gram7_run : box23860_18_gram6_left.bind (run row23860Orientation.signs 0 0x0) = box23860_18_gram6_left :=
  run_from_zero row23860Orientation.signs 0 box23860_18_gram6_left

private def box23860_18_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram6_left 0 0 1 11 (80291163546456) false).map Grid.toRows)
private def box23860_18_gram7_left : Option (Grid 12) := box23860_18_gram7_leftRows.map Grid.ofRows
private theorem box23860_18_gram7_left_eq : splitChild? row23860Orientation.signs box23860_18_gram6_left 0 0 1 11 (80291163546456) false = box23860_18_gram7_left := by decide +kernel

private def box23860_18_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram6_left 0 0 1 11 (80291163546456) true).map Grid.toRows)
private def box23860_18_gram7_right : Option (Grid 12) := box23860_18_gram7_rightRows.map Grid.ofRows
private theorem box23860_18_gram7_right_eq : splitChild? row23860Orientation.signs box23860_18_gram6_left 0 0 1 11 (80291163546456) true = box23860_18_gram7_right := by decide +kernel

private def box23860_18_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram7_left.bind (run row23860Orientation.signs 4 0x60526540405154b1))).map Grid.toRows)
private def box23860_18_gram8_run0 : Option (Grid 12) := box23860_18_gram8_run0Rows.map Grid.ofRows
private theorem box23860_18_gram8_run0_eq : (box23860_18_gram7_left.bind (run row23860Orientation.signs 4 0x60526540405154b1)) = box23860_18_gram8_run0 := by decide +kernel

private theorem box23860_18_gram8_run : box23860_18_gram7_left.bind (run row23860Orientation.signs 4 0x60526540405154b1) = box23860_18_gram8_run0 :=
  box23860_18_gram8_run0_eq

private def box23860_18_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram8_run0 0 0 0 5 (176531518032806) false).map Grid.toRows)
private def box23860_18_gram8_left : Option (Grid 12) := box23860_18_gram8_leftRows.map Grid.ofRows
private theorem box23860_18_gram8_left_eq : splitChild? row23860Orientation.signs box23860_18_gram8_run0 0 0 0 5 (176531518032806) false = box23860_18_gram8_left := by decide +kernel

private def box23860_18_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram8_run0 0 0 0 5 (176531518032806) true).map Grid.toRows)
private def box23860_18_gram8_right : Option (Grid 12) := box23860_18_gram8_rightRows.map Grid.ofRows
private theorem box23860_18_gram8_right_eq : splitChild? row23860Orientation.signs box23860_18_gram8_run0 0 0 0 5 (176531518032806) true = box23860_18_gram8_right := by decide +kernel

private def box23860_18_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram8_left.bind (run row23860Orientation.signs 32 0x73857532813243212130712032107385825342537532432121303210738542537532432121303210738542537532614021303210738560524051215095305310))).map Grid.toRows)
private def box23860_18_gram9_run0 : Option (Grid 12) := box23860_18_gram9_run0Rows.map Grid.ofRows
private theorem box23860_18_gram9_run0_eq : (box23860_18_gram8_left.bind (run row23860Orientation.signs 32 0x73857532813243212130712032107385825342537532432121303210738542537532432121303210738542537532614021303210738560524051215095305310)) = box23860_18_gram9_run0 := by decide +kernel

private theorem box23860_18_gram9_run : box23860_18_gram8_left.bind (run row23860Orientation.signs 32 0x73857532813243212130712032107385825342537532432121303210738542537532432121303210738542537532614021303210738560524051215095305310) = box23860_18_gram9_run0 :=
  box23860_18_gram9_run0_eq

private def box23860_18_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram9_run0 0 0 1 11 (74593787878002) false).map Grid.toRows)
private def box23860_18_gram9_left : Option (Grid 12) := box23860_18_gram9_leftRows.map Grid.ofRows
private theorem box23860_18_gram9_left_eq : splitChild? row23860Orientation.signs box23860_18_gram9_run0 0 0 1 11 (74593787878002) false = box23860_18_gram9_left := by decide +kernel

private def box23860_18_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram9_run0 0 0 1 11 (74593787878002) true).map Grid.toRows)
private def box23860_18_gram9_right : Option (Grid 12) := box23860_18_gram9_rightRows.map Grid.ofRows
private theorem box23860_18_gram9_right_eq : splitChild? row23860Orientation.signs box23860_18_gram9_run0 0 0 1 11 (74593787878002) true = box23860_18_gram9_right := by decide +kernel

private def box23860_18_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram9_left.bind (run row23860Orientation.signs 32 0x94a797a4975395437532432194607420431074a994a7738597a4975342537053954360427532743285b14051432194b064b0b960738542538153753285b154b1b051))).map Grid.toRows)
private def box23860_18_gram10_run0 : Option (Grid 12) := box23860_18_gram10_run0Rows.map Grid.ofRows
private theorem box23860_18_gram10_run0_eq : (box23860_18_gram9_left.bind (run row23860Orientation.signs 32 0x94a797a4975395437532432194607420431074a994a7738597a4975342537053954360427532743285b14051432194b064b0b960738542538153753285b154b1b051)) = box23860_18_gram10_run0 := by decide +kernel

private def box23860_18_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram10_run0.bind (run row23860Orientation.signs 1 0x94a7))).map Grid.toRows)
private def box23860_18_gram10_run32 : Option (Grid 12) := box23860_18_gram10_run32Rows.map Grid.ofRows
private theorem box23860_18_gram10_run32_eq : (box23860_18_gram10_run0.bind (run row23860Orientation.signs 1 0x94a7)) = box23860_18_gram10_run32 := by decide +kernel

private theorem box23860_18_gram10_run : box23860_18_gram9_left.bind (run row23860Orientation.signs 33 0x94a797a4975395437532432194607420431074a994a7738597a4975342537053954360427532743285b14051432194b064b0b960738542538153753285b154b1b051) = box23860_18_gram10_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x94a797a4975395437532432194607420431074a994a7738597a4975342537053954360427532743285b14051432194b064b0b960738542538153753285b154b1b051 box23860_18_gram10_run0_eq (box23860_18_gram10_run32_eq)

def box23860_18_gram10 : Tree 12 := .close 33 0x94a797a4975395437532432194607420431074a994a7738597a4975342537053954360427532743285b14051432194b064b0b960738542538153753285b154b1b051
private theorem box23860_18_gram10_checked : box23860_18_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram9_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram10_run (by decide +kernel)

private def box23860_18_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram9_right.bind (run row23860Orientation.signs 32 0x71434372734271324321213074a994a7738597a497534253753285b14321946032407420431074a994a79586738597a498b3975342538153705395437532743286b185b143514051432194b064b061b0b9607420b3107385425381537053753285b154b1b051))).map Grid.toRows)
private def box23860_18_gram11_run0 : Option (Grid 12) := box23860_18_gram11_run0Rows.map Grid.ofRows
private theorem box23860_18_gram11_run0_eq : (box23860_18_gram9_right.bind (run row23860Orientation.signs 32 0x71434372734271324321213074a994a7738597a497534253753285b14321946032407420431074a994a79586738597a498b3975342538153705395437532743286b185b143514051432194b064b061b0b9607420b3107385425381537053753285b154b1b051)) = box23860_18_gram11_run0 := by decide +kernel

private def box23860_18_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram11_run0.bind (run row23860Orientation.signs 19 0x71434372734271324321213074a994a7738597a497534253753285b143219460324074204310))).map Grid.toRows)
private def box23860_18_gram11_run32 : Option (Grid 12) := box23860_18_gram11_run32Rows.map Grid.ofRows
private theorem box23860_18_gram11_run32_eq : (box23860_18_gram11_run0.bind (run row23860Orientation.signs 19 0x71434372734271324321213074a994a7738597a497534253753285b143219460324074204310)) = box23860_18_gram11_run32 := by decide +kernel

private theorem box23860_18_gram11_run : box23860_18_gram9_right.bind (run row23860Orientation.signs 51 0x71434372734271324321213074a994a7738597a497534253753285b14321946032407420431074a994a79586738597a498b3975342538153705395437532743286b185b143514051432194b064b061b0b9607420b3107385425381537053753285b154b1b051) = box23860_18_gram11_run32 :=
  run_from_eq row23860Orientation.signs 32 19 0x71434372734271324321213074a994a7738597a497534253753285b14321946032407420431074a994a79586738597a498b3975342538153705395437532743286b185b143514051432194b064b061b0b9607420b3107385425381537053753285b154b1b051 box23860_18_gram11_run0_eq (box23860_18_gram11_run32_eq)

def box23860_18_gram11 : Tree 12 := .close 51 0x71434372734271324321213074a994a7738597a497534253753285b14321946032407420431074a994a79586738597a498b3975342538153705395437532743286b185b143514051432194b064b061b0b9607420b3107385425381537053753285b154b1b051
private theorem box23860_18_gram11_checked : box23860_18_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram9_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram11_run (by decide +kernel)

def box23860_18_gram9 : Tree 12 := .split 32 0x73857532813243212130712032107385825342537532432121303210738542537532432121303210738542537532614021303210738560524051215095305310 1 11 (74593787878002) box23860_18_gram10 box23860_18_gram11
private theorem box23860_18_gram9_checked : box23860_18_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram9_run box23860_18_gram9_left_eq box23860_18_gram9_right_eq box23860_18_gram10_checked box23860_18_gram11_checked

private def box23860_18_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram8_right.bind (run row23860Orientation.signs 23 0x73857532738575327385753273857532738575327385753232407385425375323240738542534351405195305310))).map Grid.toRows)
private def box23860_18_gram12_run0 : Option (Grid 12) := box23860_18_gram12_run0Rows.map Grid.ofRows
private theorem box23860_18_gram12_run0_eq : (box23860_18_gram8_right.bind (run row23860Orientation.signs 23 0x73857532738575327385753273857532738575327385753232407385425375323240738542534351405195305310)) = box23860_18_gram12_run0 := by decide +kernel

private theorem box23860_18_gram12_run : box23860_18_gram8_right.bind (run row23860Orientation.signs 23 0x73857532738575327385753273857532738575327385753232407385425375323240738542534351405195305310) = box23860_18_gram12_run0 :=
  box23860_18_gram12_run0_eq

private def box23860_18_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram12_run0 0 0 1 11 (74593787878002) false).map Grid.toRows)
private def box23860_18_gram12_left : Option (Grid 12) := box23860_18_gram12_leftRows.map Grid.ofRows
private theorem box23860_18_gram12_left_eq : splitChild? row23860Orientation.signs box23860_18_gram12_run0 0 0 1 11 (74593787878002) false = box23860_18_gram12_left := by decide +kernel

private def box23860_18_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram12_run0 0 0 1 11 (74593787878002) true).map Grid.toRows)
private def box23860_18_gram12_right : Option (Grid 12) := box23860_18_gram12_rightRows.map Grid.ofRows
private theorem box23860_18_gram12_right_eq : splitChild? row23860Orientation.signs box23860_18_gram12_run0 0 0 1 11 (74593787878002) true = box23860_18_gram12_right := by decide +kernel

private def box23860_18_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram12_left.bind (run row23860Orientation.signs 32 0x539795877395738597a498b397539543753294b0b960742074a994a7738597a497534253954360427532743294b064b0b960324074204310738542539043705260427532703243514051953194b064b091b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_18_gram13_run0 : Option (Grid 12) := box23860_18_gram13_run0Rows.map Grid.ofRows
private theorem box23860_18_gram13_run0_eq : (box23860_18_gram12_left.bind (run row23860Orientation.signs 32 0x539795877395738597a498b397539543753294b0b960742074a994a7738597a497534253954360427532743294b064b0b960324074204310738542539043705260427532703243514051953194b064b091b0b9603240b3107385425385b154b1b051)) = box23860_18_gram13_run0 := by decide +kernel

private def box23860_18_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram13_run0.bind (run row23860Orientation.signs 17 0x539795877395738597a498b397539543753294b0b960742074a994a7738597a49753))).map Grid.toRows)
private def box23860_18_gram13_run32 : Option (Grid 12) := box23860_18_gram13_run32Rows.map Grid.ofRows
private theorem box23860_18_gram13_run32_eq : (box23860_18_gram13_run0.bind (run row23860Orientation.signs 17 0x539795877395738597a498b397539543753294b0b960742074a994a7738597a49753)) = box23860_18_gram13_run32 := by decide +kernel

private theorem box23860_18_gram13_run : box23860_18_gram12_left.bind (run row23860Orientation.signs 49 0x539795877395738597a498b397539543753294b0b960742074a994a7738597a497534253954360427532743294b064b0b960324074204310738542539043705260427532703243514051953194b064b091b0b9603240b3107385425385b154b1b051) = box23860_18_gram13_run32 :=
  run_from_eq row23860Orientation.signs 32 17 0x539795877395738597a498b397539543753294b0b960742074a994a7738597a497534253954360427532743294b064b0b960324074204310738542539043705260427532703243514051953194b064b091b0b9603240b3107385425385b154b1b051 box23860_18_gram13_run0_eq (box23860_18_gram13_run32_eq)

def box23860_18_gram13 : Tree 12 := .close 49 0x539795877395738597a498b397539543753294b0b960742074a994a7738597a497534253954360427532743294b064b0b960324074204310738542539043705260427532703243514051953194b064b091b0b9603240b3107385425385b154b1b051
private theorem box23860_18_gram13_checked : box23860_18_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram12_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram13_run (by decide +kernel)

private def box23860_18_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram12_right.bind (run row23860Orientation.signs 32 0x906494739043734297407340742074a994a797a4975395437042753294b0b960742074a994a7738597a49753425395436042753294b064b0b9603240742074a994a7738597a4975342539543705260427532743294b064b0b960324074207385425370536042753243514051953164b091b0b960324073854253753285b154b1b051))).map Grid.toRows)
private def box23860_18_gram14_run0 : Option (Grid 12) := box23860_18_gram14_run0Rows.map Grid.ofRows
private theorem box23860_18_gram14_run0_eq : (box23860_18_gram12_right.bind (run row23860Orientation.signs 32 0x906494739043734297407340742074a994a797a4975395437042753294b0b960742074a994a7738597a49753425395436042753294b064b0b9603240742074a994a7738597a4975342539543705260427532743294b064b0b960324074207385425370536042753243514051953164b091b0b960324073854253753285b154b1b051)) = box23860_18_gram14_run0 := by decide +kernel

private def box23860_18_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram14_run0.bind (run row23860Orientation.signs 32 0x906494739043734297407340742074a994a797a4975395437042753294b0b960742074a994a7738597a49753425395436042753294b064b0b9603240742074a994a7))).map Grid.toRows)
private def box23860_18_gram14_run32 : Option (Grid 12) := box23860_18_gram14_run32Rows.map Grid.ofRows
private theorem box23860_18_gram14_run32_eq : (box23860_18_gram14_run0.bind (run row23860Orientation.signs 32 0x906494739043734297407340742074a994a797a4975395437042753294b0b960742074a994a7738597a49753425395436042753294b064b0b9603240742074a994a7)) = box23860_18_gram14_run32 := by decide +kernel

private def box23860_18_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram14_run32.bind (run row23860Orientation.signs 1 0x9064))).map Grid.toRows)
private def box23860_18_gram14_run64 : Option (Grid 12) := box23860_18_gram14_run64Rows.map Grid.ofRows
private theorem box23860_18_gram14_run64_eq : (box23860_18_gram14_run32.bind (run row23860Orientation.signs 1 0x9064)) = box23860_18_gram14_run64 := by decide +kernel

private theorem box23860_18_gram14_run : box23860_18_gram12_right.bind (run row23860Orientation.signs 65 0x906494739043734297407340742074a994a797a4975395437042753294b0b960742074a994a7738597a49753425395436042753294b064b0b9603240742074a994a7738597a4975342539543705260427532743294b064b0b960324074207385425370536042753243514051953164b091b0b960324073854253753285b154b1b051) = box23860_18_gram14_run64 :=
  run_from_eq row23860Orientation.signs 32 33 0x906494739043734297407340742074a994a797a4975395437042753294b0b960742074a994a7738597a49753425395436042753294b064b0b9603240742074a994a7738597a4975342539543705260427532743294b064b0b960324074207385425370536042753243514051953164b091b0b960324073854253753285b154b1b051 box23860_18_gram14_run0_eq (run_from_eq row23860Orientation.signs 32 1 0x906494739043734297407340742074a994a797a4975395437042753294b0b960742074a994a7738597a49753425395436042753294b064b0b9603240742074a994a7 box23860_18_gram14_run32_eq (box23860_18_gram14_run64_eq))

def box23860_18_gram14 : Tree 12 := .close 65 0x906494739043734297407340742074a994a797a4975395437042753294b0b960742074a994a7738597a49753425395436042753294b064b0b9603240742074a994a7738597a4975342539543705260427532743294b064b0b960324074207385425370536042753243514051953164b091b0b960324073854253753285b154b1b051
private theorem box23860_18_gram14_checked : box23860_18_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram12_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram14_run (by decide +kernel)

def box23860_18_gram12 : Tree 12 := .split 23 0x73857532738575327385753273857532738575327385753232407385425375323240738542534351405195305310 1 11 (74593787878002) box23860_18_gram13 box23860_18_gram14
private theorem box23860_18_gram12_checked : box23860_18_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram12_run box23860_18_gram12_left_eq box23860_18_gram12_right_eq box23860_18_gram13_checked box23860_18_gram14_checked

def box23860_18_gram8 : Tree 12 := .split 4 0x60526540405154b1 0 5 (176531518032806) box23860_18_gram9 box23860_18_gram12
private theorem box23860_18_gram8_checked : box23860_18_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram8_run box23860_18_gram8_left_eq box23860_18_gram8_right_eq box23860_18_gram9_checked box23860_18_gram12_checked

private def box23860_18_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram7_right.bind (run row23860Orientation.signs 6 0x6052654161b061b554b1b051))).map Grid.toRows)
private def box23860_18_gram15_run0 : Option (Grid 12) := box23860_18_gram15_run0Rows.map Grid.ofRows
private theorem box23860_18_gram15_run0_eq : (box23860_18_gram7_right.bind (run row23860Orientation.signs 6 0x6052654161b061b554b1b051)) = box23860_18_gram15_run0 := by decide +kernel

private theorem box23860_18_gram15_run : box23860_18_gram7_right.bind (run row23860Orientation.signs 6 0x6052654161b061b554b1b051) = box23860_18_gram15_run0 :=
  box23860_18_gram15_run0_eq

private def box23860_18_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram15_run0 0 0 0 5 (176531518032806) false).map Grid.toRows)
private def box23860_18_gram15_left : Option (Grid 12) := box23860_18_gram15_leftRows.map Grid.ofRows
private theorem box23860_18_gram15_left_eq : splitChild? row23860Orientation.signs box23860_18_gram15_run0 0 0 0 5 (176531518032806) false = box23860_18_gram15_left := by decide +kernel

private def box23860_18_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram15_run0 0 0 0 5 (176531518032806) true).map Grid.toRows)
private def box23860_18_gram15_right : Option (Grid 12) := box23860_18_gram15_rightRows.map Grid.ofRows
private theorem box23860_18_gram15_right_eq : splitChild? row23860Orientation.signs box23860_18_gram15_run0 0 0 0 5 (176531518032806) true = box23860_18_gram15_right := by decide +kernel

private def box23860_18_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram15_left.bind (run row23860Orientation.signs 18 0x3210738575329460213095b673857532b96032107385815360524351b051405121505310))).map Grid.toRows)
private def box23860_18_gram16_run0 : Option (Grid 12) := box23860_18_gram16_run0Rows.map Grid.ofRows
private theorem box23860_18_gram16_run0_eq : (box23860_18_gram15_left.bind (run row23860Orientation.signs 18 0x3210738575329460213095b673857532b96032107385815360524351b051405121505310)) = box23860_18_gram16_run0 := by decide +kernel

private theorem box23860_18_gram16_run : box23860_18_gram15_left.bind (run row23860Orientation.signs 18 0x3210738575329460213095b673857532b96032107385815360524351b051405121505310) = box23860_18_gram16_run0 :=
  box23860_18_gram16_run0_eq

private def box23860_18_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram16_run0 0 0 1 11 (85988539214910) false).map Grid.toRows)
private def box23860_18_gram16_left : Option (Grid 12) := box23860_18_gram16_leftRows.map Grid.ofRows
private theorem box23860_18_gram16_left_eq : splitChild? row23860Orientation.signs box23860_18_gram16_run0 0 0 1 11 (85988539214910) false = box23860_18_gram16_left := by decide +kernel

private def box23860_18_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram16_run0 0 0 1 11 (85988539214910) true).map Grid.toRows)
private def box23860_18_gram16_right : Option (Grid 12) := box23860_18_gram16_rightRows.map Grid.ofRows
private theorem box23860_18_gram16_right_eq : splitChild? row23860Orientation.signs box23860_18_gram16_run0 0 0 1 11 (85988539214910) true = box23860_18_gram16_right := by decide +kernel

private def box23860_18_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram16_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753753294609540742074a994a79586738597a498b39753425395627532743286b185b165b143514051923194b064b091b061b0b9607420b3107385425381537053753285b154b1b051))).map Grid.toRows)
private def box23860_18_gram17_run0 : Option (Grid 12) := box23860_18_gram17_run0Rows.map Grid.ofRows
private theorem box23860_18_gram17_run0_eq : (box23860_18_gram16_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753753294609540742074a994a79586738597a498b39753425395627532743286b185b165b143514051923194b064b091b061b0b9607420b3107385425381537053753285b154b1b051)) = box23860_18_gram17_run0 := by decide +kernel

private def box23860_18_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram17_run0.bind (run row23860Orientation.signs 8 0x74a994a797a497537532946095407420))).map Grid.toRows)
private def box23860_18_gram17_run32 : Option (Grid 12) := box23860_18_gram17_run32Rows.map Grid.ofRows
private theorem box23860_18_gram17_run32_eq : (box23860_18_gram17_run0.bind (run row23860Orientation.signs 8 0x74a994a797a497537532946095407420)) = box23860_18_gram17_run32 := by decide +kernel

private theorem box23860_18_gram17_run : box23860_18_gram16_left.bind (run row23860Orientation.signs 40 0x74a994a797a49753753294609540742074a994a79586738597a498b39753425395627532743286b185b165b143514051923194b064b091b061b0b9607420b3107385425381537053753285b154b1b051) = box23860_18_gram17_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x74a994a797a49753753294609540742074a994a79586738597a498b39753425395627532743286b185b165b143514051923194b064b091b061b0b9607420b3107385425381537053753285b154b1b051 box23860_18_gram17_run0_eq (box23860_18_gram17_run32_eq)

def box23860_18_gram17 : Tree 12 := .close 40 0x74a994a797a49753753294609540742074a994a79586738597a498b39753425395627532743286b185b165b143514051923194b064b091b061b0b9607420b3107385425381537053753285b154b1b051
private theorem box23860_18_gram17_checked : box23860_18_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram16_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram17_run (by decide +kernel)

private def box23860_18_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram16_right.bind (run row23860Orientation.signs 30 0x74a994a797a4975375329540742074a994a795b6738597a49753753285b1405194b0b960954074207385425381537053956285b165b154b1b05161b0))).map Grid.toRows)
private def box23860_18_gram18_run0 : Option (Grid 12) := box23860_18_gram18_run0Rows.map Grid.ofRows
private theorem box23860_18_gram18_run0_eq : (box23860_18_gram16_right.bind (run row23860Orientation.signs 30 0x74a994a797a4975375329540742074a994a795b6738597a49753753285b1405194b0b960954074207385425381537053956285b165b154b1b05161b0)) = box23860_18_gram18_run0 := by decide +kernel

private theorem box23860_18_gram18_run : box23860_18_gram16_right.bind (run row23860Orientation.signs 30 0x74a994a797a4975375329540742074a994a795b6738597a49753753285b1405194b0b960954074207385425381537053956285b165b154b1b05161b0) = box23860_18_gram18_run0 :=
  box23860_18_gram18_run0_eq

def box23860_18_gram18 : Tree 12 := .close 30 0x74a994a797a4975375329540742074a994a795b6738597a49753753285b1405194b0b960954074207385425381537053956285b165b154b1b05161b0
private theorem box23860_18_gram18_checked : box23860_18_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram16_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram18_run (by decide +kernel)

def box23860_18_gram16 : Tree 12 := .split 18 0x3210738575329460213095b673857532b96032107385815360524351b051405121505310 1 11 (85988539214910) box23860_18_gram17 box23860_18_gram18
private theorem box23860_18_gram16_checked : box23860_18_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram15_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram16_run box23860_18_gram16_left_eq box23860_18_gram16_right_eq box23860_18_gram17_checked box23860_18_gram18_checked

private def box23860_18_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram15_right.bind (run row23860Orientation.signs 13 0x7385753273857532738575323210738543514051215095305310))).map Grid.toRows)
private def box23860_18_gram19_run0 : Option (Grid 12) := box23860_18_gram19_run0Rows.map Grid.ofRows
private theorem box23860_18_gram19_run0_eq : (box23860_18_gram15_right.bind (run row23860Orientation.signs 13 0x7385753273857532738575323210738543514051215095305310)) = box23860_18_gram19_run0 := by decide +kernel

private theorem box23860_18_gram19_run : box23860_18_gram15_right.bind (run row23860Orientation.signs 13 0x7385753273857532738575323210738543514051215095305310) = box23860_18_gram19_run0 :=
  box23860_18_gram19_run0_eq

private def box23860_18_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram19_run0 0 0 1 11 (85988539214910) false).map Grid.toRows)
private def box23860_18_gram19_left : Option (Grid 12) := box23860_18_gram19_leftRows.map Grid.ofRows
private theorem box23860_18_gram19_left_eq : splitChild? row23860Orientation.signs box23860_18_gram19_run0 0 0 1 11 (85988539214910) false = box23860_18_gram19_left := by decide +kernel

private def box23860_18_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram19_run0 0 0 1 11 (85988539214910) true).map Grid.toRows)
private def box23860_18_gram19_right : Option (Grid 12) := box23860_18_gram19_rightRows.map Grid.ofRows
private theorem box23860_18_gram19_right_eq : splitChild? row23860Orientation.signs box23860_18_gram19_run0 0 0 1 11 (85988539214910) true = box23860_18_gram19_right := by decide +kernel

private def box23860_18_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram19_left.bind (run row23860Orientation.signs 32 0x9470974070b974a9b79894a7987597a498b39753954374a994a7738597a49753b732753274a994a7738597a497537532742074a9738597a49753425395437532743294b0b960324074207385425370536042753243514051953191b0b9603240b31073854253753285b154b1b251b051))).map Grid.toRows)
private def box23860_18_gram20_run0 : Option (Grid 12) := box23860_18_gram20_run0Rows.map Grid.ofRows
private theorem box23860_18_gram20_run0_eq : (box23860_18_gram19_left.bind (run row23860Orientation.signs 32 0x9470974070b974a9b79894a7987597a498b39753954374a994a7738597a49753b732753274a994a7738597a497537532742074a9738597a49753425395437532743294b0b960324074207385425370536042753243514051953191b0b9603240b31073854253753285b154b1b251b051)) = box23860_18_gram20_run0 := by decide +kernel

private def box23860_18_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram20_run0.bind (run row23860Orientation.signs 24 0x9470974070b974a9b79894a7987597a498b39753954374a994a7738597a49753b732753274a994a7738597a497537532))).map Grid.toRows)
private def box23860_18_gram20_run32 : Option (Grid 12) := box23860_18_gram20_run32Rows.map Grid.ofRows
private theorem box23860_18_gram20_run32_eq : (box23860_18_gram20_run0.bind (run row23860Orientation.signs 24 0x9470974070b974a9b79894a7987597a498b39753954374a994a7738597a49753b732753274a994a7738597a497537532)) = box23860_18_gram20_run32 := by decide +kernel

private theorem box23860_18_gram20_run : box23860_18_gram19_left.bind (run row23860Orientation.signs 56 0x9470974070b974a9b79894a7987597a498b39753954374a994a7738597a49753b732753274a994a7738597a497537532742074a9738597a49753425395437532743294b0b960324074207385425370536042753243514051953191b0b9603240b31073854253753285b154b1b251b051) = box23860_18_gram20_run32 :=
  run_from_eq row23860Orientation.signs 32 24 0x9470974070b974a9b79894a7987597a498b39753954374a994a7738597a49753b732753274a994a7738597a497537532742074a9738597a49753425395437532743294b0b960324074207385425370536042753243514051953191b0b9603240b31073854253753285b154b1b251b051 box23860_18_gram20_run0_eq (box23860_18_gram20_run32_eq)

def box23860_18_gram20 : Tree 12 := .close 56 0x9470974070b974a9b79894a7987597a498b39753954374a994a7738597a49753b732753274a994a7738597a497537532742074a9738597a49753425395437532743294b0b960324074207385425370536042753243514051953191b0b9603240b31073854253753285b154b1b251b051
private theorem box23860_18_gram20_checked : box23860_18_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram19_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram20_run (by decide +kernel)

private def box23860_18_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram19_right.bind (run row23860Orientation.signs 32 0x5397958797a474a994a797a498b3975374a994a7738597a49753753274a9738597a49753753285b194b0b96032408130742074a9738580b497a49753425395436042753294b0324084307420738580b442537053753243514051953164b091b0b960b3107385753285b184b154b1b051))).map Grid.toRows)
private def box23860_18_gram21_run0 : Option (Grid 12) := box23860_18_gram21_run0Rows.map Grid.ofRows
private theorem box23860_18_gram21_run0_eq : (box23860_18_gram19_right.bind (run row23860Orientation.signs 32 0x5397958797a474a994a797a498b3975374a994a7738597a49753753274a9738597a49753753285b194b0b96032408130742074a9738580b497a49753425395436042753294b0324084307420738580b442537053753243514051953164b091b0b960b3107385753285b184b154b1b051)) = box23860_18_gram21_run0 := by decide +kernel

private def box23860_18_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram21_run0.bind (run row23860Orientation.signs 24 0x5397958797a474a994a797a498b3975374a994a7738597a49753753274a9738597a49753753285b194b0b96032408130))).map Grid.toRows)
private def box23860_18_gram21_run32 : Option (Grid 12) := box23860_18_gram21_run32Rows.map Grid.ofRows
private theorem box23860_18_gram21_run32_eq : (box23860_18_gram21_run0.bind (run row23860Orientation.signs 24 0x5397958797a474a994a797a498b3975374a994a7738597a49753753274a9738597a49753753285b194b0b96032408130)) = box23860_18_gram21_run32 := by decide +kernel

private theorem box23860_18_gram21_run : box23860_18_gram19_right.bind (run row23860Orientation.signs 56 0x5397958797a474a994a797a498b3975374a994a7738597a49753753274a9738597a49753753285b194b0b96032408130742074a9738580b497a49753425395436042753294b0324084307420738580b442537053753243514051953164b091b0b960b3107385753285b184b154b1b051) = box23860_18_gram21_run32 :=
  run_from_eq row23860Orientation.signs 32 24 0x5397958797a474a994a797a498b3975374a994a7738597a49753753274a9738597a49753753285b194b0b96032408130742074a9738580b497a49753425395436042753294b0324084307420738580b442537053753243514051953164b091b0b960b3107385753285b184b154b1b051 box23860_18_gram21_run0_eq (box23860_18_gram21_run32_eq)

def box23860_18_gram21 : Tree 12 := .close 56 0x5397958797a474a994a797a498b3975374a994a7738597a49753753274a9738597a49753753285b194b0b96032408130742074a9738580b497a49753425395436042753294b0324084307420738580b442537053753243514051953164b091b0b960b3107385753285b184b154b1b051
private theorem box23860_18_gram21_checked : box23860_18_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram19_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram21_run (by decide +kernel)

def box23860_18_gram19 : Tree 12 := .split 13 0x7385753273857532738575323210738543514051215095305310 1 11 (85988539214910) box23860_18_gram20 box23860_18_gram21
private theorem box23860_18_gram19_checked : box23860_18_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram15_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram19_run box23860_18_gram19_left_eq box23860_18_gram19_right_eq box23860_18_gram20_checked box23860_18_gram21_checked

def box23860_18_gram15 : Tree 12 := .split 6 0x6052654161b061b554b1b051 0 5 (176531518032806) box23860_18_gram16 box23860_18_gram19
private theorem box23860_18_gram15_checked : box23860_18_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram15_run box23860_18_gram15_left_eq box23860_18_gram15_right_eq box23860_18_gram16_checked box23860_18_gram19_checked

def box23860_18_gram7 : Tree 12 := .split 0 0x0 1 11 (80291163546456) box23860_18_gram8 box23860_18_gram15
theorem box23860_18_gram7_checked : box23860_18_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram7_run box23860_18_gram7_left_eq box23860_18_gram7_right_eq box23860_18_gram8_checked box23860_18_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
