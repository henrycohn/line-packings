module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.Bounds

/-! # Gram checks for row 23860 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_17_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram6_left.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23860_17_gram7_run0 : Option (Grid 12) := box23860_17_gram7_run0Rows.map Grid.ofRows
private theorem box23860_17_gram7_run0_eq : (box23860_17_gram6_left.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_17_gram7_run0 := by decide +kernel

private theorem box23860_17_gram7_run : box23860_17_gram6_left.bind (run row23860Orientation.signs 2 0x73855310) = box23860_17_gram7_run0 :=
  box23860_17_gram7_run0_eq

private def box23860_17_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram7_run0 0 0 1 11 (80057595575720) false).map Grid.toRows)
private def box23860_17_gram7_left : Option (Grid 12) := box23860_17_gram7_leftRows.map Grid.ofRows
private theorem box23860_17_gram7_left_eq : splitChild? row23860Orientation.signs box23860_17_gram7_run0 0 0 1 11 (80057595575720) false = box23860_17_gram7_left := by decide +kernel

private def box23860_17_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram7_run0 0 0 1 11 (80057595575720) true).map Grid.toRows)
private def box23860_17_gram7_right : Option (Grid 12) := box23860_17_gram7_rightRows.map Grid.ofRows
private theorem box23860_17_gram7_right_eq : splitChild? row23860Orientation.signs box23860_17_gram7_run0 0 0 1 11 (80057595575720) true = box23860_17_gram7_right := by decide +kernel

private def box23860_17_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram7_left.bind (run row23860Orientation.signs 4 0x60526540405154b1))).map Grid.toRows)
private def box23860_17_gram8_run0 : Option (Grid 12) := box23860_17_gram8_run0Rows.map Grid.ofRows
private theorem box23860_17_gram8_run0_eq : (box23860_17_gram7_left.bind (run row23860Orientation.signs 4 0x60526540405154b1)) = box23860_17_gram8_run0 := by decide +kernel

private theorem box23860_17_gram8_run : box23860_17_gram7_left.bind (run row23860Orientation.signs 4 0x60526540405154b1) = box23860_17_gram8_run0 :=
  box23860_17_gram8_run0_eq

private def box23860_17_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram8_run0 0 0 0 5 (176332384382205) false).map Grid.toRows)
private def box23860_17_gram8_left : Option (Grid 12) := box23860_17_gram8_leftRows.map Grid.ofRows
private theorem box23860_17_gram8_left_eq : splitChild? row23860Orientation.signs box23860_17_gram8_run0 0 0 0 5 (176332384382205) false = box23860_17_gram8_left := by decide +kernel

private def box23860_17_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram8_run0 0 0 0 5 (176332384382205) true).map Grid.toRows)
private def box23860_17_gram8_right : Option (Grid 12) := box23860_17_gram8_rightRows.map Grid.ofRows
private theorem box23860_17_gram8_right_eq : splitChild? row23860Orientation.signs box23860_17_gram8_run0 0 0 0 5 (176332384382205) true = box23860_17_gram8_right := by decide +kernel

private def box23860_17_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram8_left.bind (run row23860Orientation.signs 32 0x7385705375327385753273854253753271324321213071203210738542537532432121307385425375329460321064b0213032107385815360524351b0514051215095305310))).map Grid.toRows)
private def box23860_17_gram9_run0 : Option (Grid 12) := box23860_17_gram9_run0Rows.map Grid.ofRows
private theorem box23860_17_gram9_run0_eq : (box23860_17_gram8_left.bind (run row23860Orientation.signs 32 0x7385705375327385753273854253753271324321213071203210738542537532432121307385425375329460321064b0213032107385815360524351b0514051215095305310)) = box23860_17_gram9_run0 := by decide +kernel

private def box23860_17_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram9_run0.bind (run row23860Orientation.signs 3 0x738570537532))).map Grid.toRows)
private def box23860_17_gram9_run32 : Option (Grid 12) := box23860_17_gram9_run32Rows.map Grid.ofRows
private theorem box23860_17_gram9_run32_eq : (box23860_17_gram9_run0.bind (run row23860Orientation.signs 3 0x738570537532)) = box23860_17_gram9_run32 := by decide +kernel

private theorem box23860_17_gram9_run : box23860_17_gram8_left.bind (run row23860Orientation.signs 35 0x7385705375327385753273854253753271324321213071203210738542537532432121307385425375329460321064b0213032107385815360524351b0514051215095305310) = box23860_17_gram9_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x7385705375327385753273854253753271324321213071203210738542537532432121307385425375329460321064b0213032107385815360524351b0514051215095305310 box23860_17_gram9_run0_eq (box23860_17_gram9_run32_eq)

private def box23860_17_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram9_run32 0 0 1 11 (74329233836917) false).map Grid.toRows)
private def box23860_17_gram9_left : Option (Grid 12) := box23860_17_gram9_leftRows.map Grid.ofRows
private theorem box23860_17_gram9_left_eq : splitChild? row23860Orientation.signs box23860_17_gram9_run32 0 0 1 11 (74329233836917) false = box23860_17_gram9_left := by decide +kernel

private def box23860_17_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram9_run32 0 0 1 11 (74329233836917) true).map Grid.toRows)
private def box23860_17_gram9_right : Option (Grid 12) := box23860_17_gram9_rightRows.map Grid.ofRows
private theorem box23860_17_gram9_right_eq : splitChild? row23860Orientation.signs box23860_17_gram9_run32 0 0 1 11 (74329233836917) true = box23860_17_gram9_right := by decide +kernel

private def box23860_17_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram9_left.bind (run row23860Orientation.signs 32 0xb754b78373427532432132402130742070b974a994a7738597a4975342539543753285b143514051432194b0b96032407420b31074a994a7738597a497537453425381539543753285b154b1b781b0517420))).map Grid.toRows)
private def box23860_17_gram10_run0 : Option (Grid 12) := box23860_17_gram10_run0Rows.map Grid.ofRows
private theorem box23860_17_gram10_run0_eq : (box23860_17_gram9_left.bind (run row23860Orientation.signs 32 0xb754b78373427532432132402130742070b974a994a7738597a4975342539543753285b143514051432194b0b96032407420b31074a994a7738597a497537453425381539543753285b154b1b781b0517420)) = box23860_17_gram10_run0 := by decide +kernel

private def box23860_17_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram10_run0.bind (run row23860Orientation.signs 9 0xb754b78373427532432132402130742070b9))).map Grid.toRows)
private def box23860_17_gram10_run32 : Option (Grid 12) := box23860_17_gram10_run32Rows.map Grid.ofRows
private theorem box23860_17_gram10_run32_eq : (box23860_17_gram10_run0.bind (run row23860Orientation.signs 9 0xb754b78373427532432132402130742070b9)) = box23860_17_gram10_run32 := by decide +kernel

private theorem box23860_17_gram10_run : box23860_17_gram9_left.bind (run row23860Orientation.signs 41 0xb754b78373427532432132402130742070b974a994a7738597a4975342539543753285b143514051432194b0b96032407420b31074a994a7738597a497537453425381539543753285b154b1b781b0517420) = box23860_17_gram10_run32 :=
  run_from_eq row23860Orientation.signs 32 9 0xb754b78373427532432132402130742070b974a994a7738597a4975342539543753285b143514051432194b0b96032407420b31074a994a7738597a497537453425381539543753285b154b1b781b0517420 box23860_17_gram10_run0_eq (box23860_17_gram10_run32_eq)

def box23860_17_gram10 : Tree 12 := .close 41 0xb754b78373427532432132402130742070b974a994a7738597a4975342539543753285b143514051432194b0b96032407420b31074a994a7738597a497537453425381539543753285b154b1b781b0517420
private theorem box23860_17_gram10_checked : box23860_17_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram9_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram10_run (by decide +kernel)

private def box23860_17_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram9_right.bind (run row23860Orientation.signs 32 0x539795877395738597a495437532743285b1946074a994a7738597a498b397534253815395437532743285b1432194b064b0b960b31073854253815385b154b1b051))).map Grid.toRows)
private def box23860_17_gram11_run0 : Option (Grid 12) := box23860_17_gram11_run0Rows.map Grid.ofRows
private theorem box23860_17_gram11_run0_eq : (box23860_17_gram9_right.bind (run row23860Orientation.signs 32 0x539795877395738597a495437532743285b1946074a994a7738597a498b397534253815395437532743285b1432194b064b0b960b31073854253815385b154b1b051)) = box23860_17_gram11_run0 := by decide +kernel

private def box23860_17_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram11_run0.bind (run row23860Orientation.signs 1 0x5397))).map Grid.toRows)
private def box23860_17_gram11_run32 : Option (Grid 12) := box23860_17_gram11_run32Rows.map Grid.ofRows
private theorem box23860_17_gram11_run32_eq : (box23860_17_gram11_run0.bind (run row23860Orientation.signs 1 0x5397)) = box23860_17_gram11_run32 := by decide +kernel

private theorem box23860_17_gram11_run : box23860_17_gram9_right.bind (run row23860Orientation.signs 33 0x539795877395738597a495437532743285b1946074a994a7738597a498b397534253815395437532743285b1432194b064b0b960b31073854253815385b154b1b051) = box23860_17_gram11_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x539795877395738597a495437532743285b1946074a994a7738597a498b397534253815395437532743285b1432194b064b0b960b31073854253815385b154b1b051 box23860_17_gram11_run0_eq (box23860_17_gram11_run32_eq)

def box23860_17_gram11 : Tree 12 := .close 33 0x539795877395738597a495437532743285b1946074a994a7738597a498b397534253815395437532743285b1432194b064b0b960b31073854253815385b154b1b051
private theorem box23860_17_gram11_checked : box23860_17_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram9_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram11_run (by decide +kernel)

def box23860_17_gram9 : Tree 12 := .split 35 0x7385705375327385753273854253753271324321213071203210738542537532432121307385425375329460321064b0213032107385815360524351b0514051215095305310 1 11 (74329233836917) box23860_17_gram10 box23860_17_gram11
private theorem box23860_17_gram9_checked : box23860_17_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram9_run box23860_17_gram9_left_eq box23860_17_gram9_right_eq box23860_17_gram10_checked box23860_17_gram11_checked

private def box23860_17_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram8_right.bind (run row23860Orientation.signs 17 0x73857532324073854253753232407385425375323240738542534351405195305310))).map Grid.toRows)
private def box23860_17_gram12_run0 : Option (Grid 12) := box23860_17_gram12_run0Rows.map Grid.ofRows
private theorem box23860_17_gram12_run0_eq : (box23860_17_gram8_right.bind (run row23860Orientation.signs 17 0x73857532324073854253753232407385425375323240738542534351405195305310)) = box23860_17_gram12_run0 := by decide +kernel

private theorem box23860_17_gram12_run : box23860_17_gram8_right.bind (run row23860Orientation.signs 17 0x73857532324073854253753232407385425375323240738542534351405195305310) = box23860_17_gram12_run0 :=
  box23860_17_gram12_run0_eq

private def box23860_17_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram12_run0 0 0 1 11 (74329233836917) false).map Grid.toRows)
private def box23860_17_gram12_left : Option (Grid 12) := box23860_17_gram12_leftRows.map Grid.ofRows
private theorem box23860_17_gram12_left_eq : splitChild? row23860Orientation.signs box23860_17_gram12_run0 0 0 1 11 (74329233836917) false = box23860_17_gram12_left := by decide +kernel

private def box23860_17_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram12_run0 0 0 1 11 (74329233836917) true).map Grid.toRows)
private def box23860_17_gram12_right : Option (Grid 12) := box23860_17_gram12_rightRows.map Grid.ofRows
private theorem box23860_17_gram12_right_eq : splitChild? row23860Orientation.signs box23860_17_gram12_run0 0 0 1 11 (74329233836917) true = box23860_17_gram12_right := by decide +kernel

private def box23860_17_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram12_left.bind (run row23860Orientation.signs 32 0x74a994a797a497539543753294b0b9603240742074a994a7738597a497534253954360427532743243514051953194b064b091b0b960742073854253705385b154b1b051))).map Grid.toRows)
private def box23860_17_gram13_run0 : Option (Grid 12) := box23860_17_gram13_run0Rows.map Grid.ofRows
private theorem box23860_17_gram13_run0_eq : (box23860_17_gram12_left.bind (run row23860Orientation.signs 32 0x74a994a797a497539543753294b0b9603240742074a994a7738597a497534253954360427532743243514051953194b064b091b0b960742073854253705385b154b1b051)) = box23860_17_gram13_run0 := by decide +kernel

private def box23860_17_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram13_run0.bind (run row23860Orientation.signs 2 0x74a994a7))).map Grid.toRows)
private def box23860_17_gram13_run32 : Option (Grid 12) := box23860_17_gram13_run32Rows.map Grid.ofRows
private theorem box23860_17_gram13_run32_eq : (box23860_17_gram13_run0.bind (run row23860Orientation.signs 2 0x74a994a7)) = box23860_17_gram13_run32 := by decide +kernel

private theorem box23860_17_gram13_run : box23860_17_gram12_left.bind (run row23860Orientation.signs 34 0x74a994a797a497539543753294b0b9603240742074a994a7738597a497534253954360427532743243514051953194b064b091b0b960742073854253705385b154b1b051) = box23860_17_gram13_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x74a994a797a497539543753294b0b9603240742074a994a7738597a497534253954360427532743243514051953194b064b091b0b960742073854253705385b154b1b051 box23860_17_gram13_run0_eq (box23860_17_gram13_run32_eq)

def box23860_17_gram13 : Tree 12 := .close 34 0x74a994a797a497539543753294b0b9603240742074a994a7738597a497534253954360427532743243514051953194b064b091b0b960742073854253705385b154b1b051
private theorem box23860_17_gram13_checked : box23860_17_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram12_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram13_run (by decide +kernel)

private def box23860_17_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram12_right.bind (run row23860Orientation.signs 32 0x539795877395738597a498b397539543753294b0b960b9403240742074a994a7738597a497534253954370526042753294b064b0b9603240742074a994a7738597a4975342537053954360427532743243514051953194b064b091b0b96032407420b310738542537053753285b154b1b051))).map Grid.toRows)
private def box23860_17_gram14_run0 : Option (Grid 12) := box23860_17_gram14_run0Rows.map Grid.ofRows
private theorem box23860_17_gram14_run0_eq : (box23860_17_gram12_right.bind (run row23860Orientation.signs 32 0x539795877395738597a498b397539543753294b0b960b9403240742074a994a7738597a497534253954370526042753294b064b0b9603240742074a994a7738597a4975342537053954360427532743243514051953194b064b091b0b96032407420b310738542537053753285b154b1b051)) = box23860_17_gram14_run0 := by decide +kernel

private def box23860_17_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram14_run0.bind (run row23860Orientation.signs 25 0x539795877395738597a498b397539543753294b0b960b9403240742074a994a7738597a497534253954370526042753294b0))).map Grid.toRows)
private def box23860_17_gram14_run32 : Option (Grid 12) := box23860_17_gram14_run32Rows.map Grid.ofRows
private theorem box23860_17_gram14_run32_eq : (box23860_17_gram14_run0.bind (run row23860Orientation.signs 25 0x539795877395738597a498b397539543753294b0b960b9403240742074a994a7738597a497534253954370526042753294b0)) = box23860_17_gram14_run32 := by decide +kernel

private theorem box23860_17_gram14_run : box23860_17_gram12_right.bind (run row23860Orientation.signs 57 0x539795877395738597a498b397539543753294b0b960b9403240742074a994a7738597a497534253954370526042753294b064b0b9603240742074a994a7738597a4975342537053954360427532743243514051953194b064b091b0b96032407420b310738542537053753285b154b1b051) = box23860_17_gram14_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0x539795877395738597a498b397539543753294b0b960b9403240742074a994a7738597a497534253954370526042753294b064b0b9603240742074a994a7738597a4975342537053954360427532743243514051953194b064b091b0b96032407420b310738542537053753285b154b1b051 box23860_17_gram14_run0_eq (box23860_17_gram14_run32_eq)

def box23860_17_gram14 : Tree 12 := .close 57 0x539795877395738597a498b397539543753294b0b960b9403240742074a994a7738597a497534253954370526042753294b064b0b9603240742074a994a7738597a4975342537053954360427532743243514051953194b064b091b0b96032407420b310738542537053753285b154b1b051
private theorem box23860_17_gram14_checked : box23860_17_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram12_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram14_run (by decide +kernel)

def box23860_17_gram12 : Tree 12 := .split 17 0x73857532324073854253753232407385425375323240738542534351405195305310 1 11 (74329233836917) box23860_17_gram13 box23860_17_gram14
private theorem box23860_17_gram12_checked : box23860_17_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram12_run box23860_17_gram12_left_eq box23860_17_gram12_right_eq box23860_17_gram13_checked box23860_17_gram14_checked

def box23860_17_gram8 : Tree 12 := .split 4 0x60526540405154b1 0 5 (176332384382205) box23860_17_gram9 box23860_17_gram12
private theorem box23860_17_gram8_checked : box23860_17_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram8_run box23860_17_gram8_left_eq box23860_17_gram8_right_eq box23860_17_gram9_checked box23860_17_gram12_checked

private def box23860_17_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram7_right.bind (run row23860Orientation.signs 8 0x86b161b06052654161b061b554b1b051))).map Grid.toRows)
private def box23860_17_gram15_run0 : Option (Grid 12) := box23860_17_gram15_run0Rows.map Grid.ofRows
private theorem box23860_17_gram15_run0_eq : (box23860_17_gram7_right.bind (run row23860Orientation.signs 8 0x86b161b06052654161b061b554b1b051)) = box23860_17_gram15_run0 := by decide +kernel

private theorem box23860_17_gram15_run : box23860_17_gram7_right.bind (run row23860Orientation.signs 8 0x86b161b06052654161b061b554b1b051) = box23860_17_gram15_run0 :=
  box23860_17_gram15_run0_eq

private def box23860_17_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram15_run0 0 0 0 5 (176332384382205) false).map Grid.toRows)
private def box23860_17_gram15_left : Option (Grid 12) := box23860_17_gram15_leftRows.map Grid.ofRows
private theorem box23860_17_gram15_left_eq : splitChild? row23860Orientation.signs box23860_17_gram15_run0 0 0 0 5 (176332384382205) false = box23860_17_gram15_left := by decide +kernel

private def box23860_17_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram15_run0 0 0 0 5 (176332384382205) true).map Grid.toRows)
private def box23860_17_gram15_right : Option (Grid 12) := box23860_17_gram15_rightRows.map Grid.ofRows
private theorem box23860_17_gram15_right_eq : splitChild? row23860Orientation.signs box23860_17_gram15_run0 0 0 0 5 (176332384382205) true = box23860_17_gram15_right := by decide +kernel

private def box23860_17_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram15_left.bind (run row23860Orientation.signs 32 0x94709740742070b974a994a797a49753954374a994a797a49753954074a994a7738597a4753285b1b78174a994a797a49753742074a9738597a49753425381537532713285b14251213074207120321074a9738597a4975342538153705375322130742032107385753285b1425194602130321095b67385425381537053753285b164b0b9602130b7204310321073858153605275324351b251b05140513250215095305310))).map Grid.toRows)
private def box23860_17_gram16_run0 : Option (Grid 12) := box23860_17_gram16_run0Rows.map Grid.ofRows
private theorem box23860_17_gram16_run0_eq : (box23860_17_gram15_left.bind (run row23860Orientation.signs 32 0x94709740742070b974a994a797a49753954374a994a797a49753954074a994a7738597a4753285b1b78174a994a797a49753742074a9738597a49753425381537532713285b14251213074207120321074a9738597a4975342538153705375322130742032107385753285b1425194602130321095b67385425381537053753285b164b0b9602130b7204310321073858153605275324351b251b05140513250215095305310)) = box23860_17_gram16_run0 := by decide +kernel

private def box23860_17_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram16_run0.bind (run row23860Orientation.signs 32 0x94709740742070b974a994a797a49753954374a994a797a49753954074a994a7738597a4753285b1b78174a994a797a49753742074a9738597a49753425381537532713285b14251213074207120321074a9738597a497534253815370537532213074203210))).map Grid.toRows)
private def box23860_17_gram16_run32 : Option (Grid 12) := box23860_17_gram16_run32Rows.map Grid.ofRows
private theorem box23860_17_gram16_run32_eq : (box23860_17_gram16_run0.bind (run row23860Orientation.signs 32 0x94709740742070b974a994a797a49753954374a994a797a49753954074a994a7738597a4753285b1b78174a994a797a49753742074a9738597a49753425381537532713285b14251213074207120321074a9738597a497534253815370537532213074203210)) = box23860_17_gram16_run32 := by decide +kernel

private def box23860_17_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram16_run32.bind (run row23860Orientation.signs 19 0x94709740742070b974a994a797a49753954374a994a797a49753954074a994a7738597a47532))).map Grid.toRows)
private def box23860_17_gram16_run64 : Option (Grid 12) := box23860_17_gram16_run64Rows.map Grid.ofRows
private theorem box23860_17_gram16_run64_eq : (box23860_17_gram16_run32.bind (run row23860Orientation.signs 19 0x94709740742070b974a994a797a49753954374a994a797a49753954074a994a7738597a47532)) = box23860_17_gram16_run64 := by decide +kernel

private theorem box23860_17_gram16_run : box23860_17_gram15_left.bind (run row23860Orientation.signs 83 0x94709740742070b974a994a797a49753954374a994a797a49753954074a994a7738597a4753285b1b78174a994a797a49753742074a9738597a49753425381537532713285b14251213074207120321074a9738597a4975342538153705375322130742032107385753285b1425194602130321095b67385425381537053753285b164b0b9602130b7204310321073858153605275324351b251b05140513250215095305310) = box23860_17_gram16_run64 :=
  run_from_eq row23860Orientation.signs 32 51 0x94709740742070b974a994a797a49753954374a994a797a49753954074a994a7738597a4753285b1b78174a994a797a49753742074a9738597a49753425381537532713285b14251213074207120321074a9738597a4975342538153705375322130742032107385753285b1425194602130321095b67385425381537053753285b164b0b9602130b7204310321073858153605275324351b251b05140513250215095305310 box23860_17_gram16_run0_eq (run_from_eq row23860Orientation.signs 32 19 0x94709740742070b974a994a797a49753954374a994a797a49753954074a994a7738597a4753285b1b78174a994a797a49753742074a9738597a49753425381537532713285b14251213074207120321074a9738597a497534253815370537532213074203210 box23860_17_gram16_run32_eq (box23860_17_gram16_run64_eq))

def box23860_17_gram16 : Tree 12 := .close 83 0x94709740742070b974a994a797a49753954374a994a797a49753954074a994a7738597a4753285b1b78174a994a797a49753742074a9738597a49753425381537532713285b14251213074207120321074a9738597a4975342538153705375322130742032107385753285b1425194602130321095b67385425381537053753285b164b0b9602130b7204310321073858153605275324351b251b05140513250215095305310
private theorem box23860_17_gram16_checked : box23860_17_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram15_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram16_run (by decide +kernel)

private def box23860_17_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram15_right.bind (run row23860Orientation.signs 22 0x73857532738575327385753273857532738575327385768161b07120321071534351b0514051215095305310))).map Grid.toRows)
private def box23860_17_gram17_run0 : Option (Grid 12) := box23860_17_gram17_run0Rows.map Grid.ofRows
private theorem box23860_17_gram17_run0_eq : (box23860_17_gram15_right.bind (run row23860Orientation.signs 22 0x73857532738575327385753273857532738575327385768161b07120321071534351b0514051215095305310)) = box23860_17_gram17_run0 := by decide +kernel

private theorem box23860_17_gram17_run : box23860_17_gram15_right.bind (run row23860Orientation.signs 22 0x73857532738575327385753273857532738575327385768161b07120321071534351b0514051215095305310) = box23860_17_gram17_run0 :=
  box23860_17_gram17_run0_eq

private def box23860_17_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram17_run0 0 0 1 11 (85785957314523) false).map Grid.toRows)
private def box23860_17_gram17_left : Option (Grid 12) := box23860_17_gram17_leftRows.map Grid.ofRows
private theorem box23860_17_gram17_left_eq : splitChild? row23860Orientation.signs box23860_17_gram17_run0 0 0 1 11 (85785957314523) false = box23860_17_gram17_left := by decide +kernel

private def box23860_17_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram17_run0 0 0 1 11 (85785957314523) true).map Grid.toRows)
private def box23860_17_gram17_right : Option (Grid 12) := box23860_17_gram17_rightRows.map Grid.ofRows
private theorem box23860_17_gram17_right_eq : splitChild? row23860Orientation.signs box23860_17_gram17_run0 0 0 1 11 (85785957314523) true = box23860_17_gram17_right := by decide +kernel

private def box23860_17_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram17_left.bind (run row23860Orientation.signs 32 0x7432734074a994a797a497537532742074a994a7738597a4975342539543753294b03240742074a9738597a49753425395437532743243514051953194b091b0b96032407420738542537053753285b154b1b051))).map Grid.toRows)
private def box23860_17_gram18_run0 : Option (Grid 12) := box23860_17_gram18_run0Rows.map Grid.ofRows
private theorem box23860_17_gram18_run0_eq : (box23860_17_gram17_left.bind (run row23860Orientation.signs 32 0x7432734074a994a797a497537532742074a994a7738597a4975342539543753294b03240742074a9738597a49753425395437532743243514051953194b091b0b96032407420738542537053753285b154b1b051)) = box23860_17_gram18_run0 := by decide +kernel

private def box23860_17_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram18_run0.bind (run row23860Orientation.signs 10 0x7432734074a994a797a497537532742074a994a7))).map Grid.toRows)
private def box23860_17_gram18_run32 : Option (Grid 12) := box23860_17_gram18_run32Rows.map Grid.ofRows
private theorem box23860_17_gram18_run32_eq : (box23860_17_gram18_run0.bind (run row23860Orientation.signs 10 0x7432734074a994a797a497537532742074a994a7)) = box23860_17_gram18_run32 := by decide +kernel

private theorem box23860_17_gram18_run : box23860_17_gram17_left.bind (run row23860Orientation.signs 42 0x7432734074a994a797a497537532742074a994a7738597a4975342539543753294b03240742074a9738597a49753425395437532743243514051953194b091b0b96032407420738542537053753285b154b1b051) = box23860_17_gram18_run32 :=
  run_from_eq row23860Orientation.signs 32 10 0x7432734074a994a797a497537532742074a994a7738597a4975342539543753294b03240742074a9738597a49753425395437532743243514051953194b091b0b96032407420738542537053753285b154b1b051 box23860_17_gram18_run0_eq (box23860_17_gram18_run32_eq)

def box23860_17_gram18 : Tree 12 := .close 42 0x7432734074a994a797a497537532742074a994a7738597a4975342539543753294b03240742074a9738597a49753425395437532743243514051953194b091b0b96032407420738542537053753285b154b1b051
private theorem box23860_17_gram18_checked : box23860_17_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram17_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram18_run (by decide +kernel)

private def box23860_17_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram17_right.bind (run row23860Orientation.signs 32 0x9387739697857385987575b497a4b75498b3b78397539543764273426342753285b1762164b061b0b94032408130742074a943a994a77385a37580b497a497534253a5437532713284b132408430742074a994a77385a37580b497a4a39497534253a5439543753294b0b9606340324084307420738580b4a394425370536042753243514051953194b064b091b0b9608430b3107385a5b480b44253753285b184b154b1b051))).map Grid.toRows)
private def box23860_17_gram19_run0 : Option (Grid 12) := box23860_17_gram19_run0Rows.map Grid.ofRows
private theorem box23860_17_gram19_run0_eq : (box23860_17_gram17_right.bind (run row23860Orientation.signs 32 0x9387739697857385987575b497a4b75498b3b78397539543764273426342753285b1762164b061b0b94032408130742074a943a994a77385a37580b497a497534253a5437532713284b132408430742074a994a77385a37580b497a4a39497534253a5439543753294b0b9606340324084307420738580b4a394425370536042753243514051953194b064b091b0b9608430b3107385a5b480b44253753285b184b154b1b051)) = box23860_17_gram19_run0 := by decide +kernel

private def box23860_17_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram19_run0.bind (run row23860Orientation.signs 32 0x9387739697857385987575b497a4b75498b3b78397539543764273426342753285b1762164b061b0b94032408130742074a943a994a77385a37580b497a497534253a5437532713284b132408430742074a994a77385a37580b497a4a39497534253a5439543))).map Grid.toRows)
private def box23860_17_gram19_run32 : Option (Grid 12) := box23860_17_gram19_run32Rows.map Grid.ofRows
private theorem box23860_17_gram19_run32_eq : (box23860_17_gram19_run0.bind (run row23860Orientation.signs 32 0x9387739697857385987575b497a4b75498b3b78397539543764273426342753285b1762164b061b0b94032408130742074a943a994a77385a37580b497a497534253a5437532713284b132408430742074a994a77385a37580b497a4a39497534253a5439543)) = box23860_17_gram19_run32 := by decide +kernel

private def box23860_17_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram19_run32.bind (run row23860Orientation.signs 19 0x9387739697857385987575b497a4b75498b3b78397539543764273426342753285b1762164b0))).map Grid.toRows)
private def box23860_17_gram19_run64 : Option (Grid 12) := box23860_17_gram19_run64Rows.map Grid.ofRows
private theorem box23860_17_gram19_run64_eq : (box23860_17_gram19_run32.bind (run row23860Orientation.signs 19 0x9387739697857385987575b497a4b75498b3b78397539543764273426342753285b1762164b0)) = box23860_17_gram19_run64 := by decide +kernel

private theorem box23860_17_gram19_run : box23860_17_gram17_right.bind (run row23860Orientation.signs 83 0x9387739697857385987575b497a4b75498b3b78397539543764273426342753285b1762164b061b0b94032408130742074a943a994a77385a37580b497a497534253a5437532713284b132408430742074a994a77385a37580b497a4a39497534253a5439543753294b0b9606340324084307420738580b4a394425370536042753243514051953194b064b091b0b9608430b3107385a5b480b44253753285b184b154b1b051) = box23860_17_gram19_run64 :=
  run_from_eq row23860Orientation.signs 32 51 0x9387739697857385987575b497a4b75498b3b78397539543764273426342753285b1762164b061b0b94032408130742074a943a994a77385a37580b497a497534253a5437532713284b132408430742074a994a77385a37580b497a4a39497534253a5439543753294b0b9606340324084307420738580b4a394425370536042753243514051953194b064b091b0b9608430b3107385a5b480b44253753285b184b154b1b051 box23860_17_gram19_run0_eq (run_from_eq row23860Orientation.signs 32 19 0x9387739697857385987575b497a4b75498b3b78397539543764273426342753285b1762164b061b0b94032408130742074a943a994a77385a37580b497a497534253a5437532713284b132408430742074a994a77385a37580b497a4a39497534253a5439543 box23860_17_gram19_run32_eq (box23860_17_gram19_run64_eq))

def box23860_17_gram19 : Tree 12 := .close 83 0x9387739697857385987575b497a4b75498b3b78397539543764273426342753285b1762164b061b0b94032408130742074a943a994a77385a37580b497a497534253a5437532713284b132408430742074a994a77385a37580b497a4a39497534253a5439543753294b0b9606340324084307420738580b4a394425370536042753243514051953194b064b091b0b9608430b3107385a5b480b44253753285b184b154b1b051
private theorem box23860_17_gram19_checked : box23860_17_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram17_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram19_run (by decide +kernel)

def box23860_17_gram17 : Tree 12 := .split 22 0x73857532738575327385753273857532738575327385768161b07120321071534351b0514051215095305310 1 11 (85785957314523) box23860_17_gram18 box23860_17_gram19
private theorem box23860_17_gram17_checked : box23860_17_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram15_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram17_run box23860_17_gram17_left_eq box23860_17_gram17_right_eq box23860_17_gram18_checked box23860_17_gram19_checked

def box23860_17_gram15 : Tree 12 := .split 8 0x86b161b06052654161b061b554b1b051 0 5 (176332384382205) box23860_17_gram16 box23860_17_gram17
private theorem box23860_17_gram15_checked : box23860_17_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram15_run box23860_17_gram15_left_eq box23860_17_gram15_right_eq box23860_17_gram16_checked box23860_17_gram17_checked

def box23860_17_gram7 : Tree 12 := .split 2 0x73855310 1 11 (80057595575720) box23860_17_gram8 box23860_17_gram15
theorem box23860_17_gram7_checked : box23860_17_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram7_run box23860_17_gram7_left_eq box23860_17_gram7_right_eq box23860_17_gram8_checked box23860_17_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
