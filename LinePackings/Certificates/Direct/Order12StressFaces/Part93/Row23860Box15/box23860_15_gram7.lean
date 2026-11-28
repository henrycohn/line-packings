module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.Bounds

/-! # Gram checks for row 23860 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram6_left.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_15_gram7_run0 : Option (Grid 12) := box23860_15_gram7_run0Rows.map Grid.ofRows
private theorem box23860_15_gram7_run0_eq : (box23860_15_gram6_left.bind (run row23860Orientation.signs 1 0x5310)) = box23860_15_gram7_run0 := by decide +kernel

private theorem box23860_15_gram7_run : box23860_15_gram6_left.bind (run row23860Orientation.signs 1 0x5310) = box23860_15_gram7_run0 :=
  box23860_15_gram7_run0_eq

private def box23860_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram7_run0 0 0 1 11 (79518198899637) false).map Grid.toRows)
private def box23860_15_gram7_left : Option (Grid 12) := box23860_15_gram7_leftRows.map Grid.ofRows
private theorem box23860_15_gram7_left_eq : splitChild? row23860Orientation.signs box23860_15_gram7_run0 0 0 1 11 (79518198899637) false = box23860_15_gram7_left := by decide +kernel

private def box23860_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram7_run0 0 0 1 11 (79518198899637) true).map Grid.toRows)
private def box23860_15_gram7_right : Option (Grid 12) := box23860_15_gram7_rightRows.map Grid.ofRows
private theorem box23860_15_gram7_right_eq : splitChild? row23860Orientation.signs box23860_15_gram7_run0 0 0 1 11 (79518198899637) true = box23860_15_gram7_right := by decide +kernel

private def box23860_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram7_left.bind (run row23860Orientation.signs 9 0x2130605265403240738542534351405154b1))).map Grid.toRows)
private def box23860_15_gram8_run0 : Option (Grid 12) := box23860_15_gram8_run0Rows.map Grid.ofRows
private theorem box23860_15_gram8_run0_eq : (box23860_15_gram7_left.bind (run row23860Orientation.signs 9 0x2130605265403240738542534351405154b1)) = box23860_15_gram8_run0 := by decide +kernel

private theorem box23860_15_gram8_run : box23860_15_gram7_left.bind (run row23860Orientation.signs 9 0x2130605265403240738542534351405154b1) = box23860_15_gram8_run0 :=
  box23860_15_gram8_run0_eq

private def box23860_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram8_run0 0 0 0 5 (175932531033390) false).map Grid.toRows)
private def box23860_15_gram8_left : Option (Grid 12) := box23860_15_gram8_leftRows.map Grid.ofRows
private theorem box23860_15_gram8_left_eq : splitChild? row23860Orientation.signs box23860_15_gram8_run0 0 0 0 5 (175932531033390) false = box23860_15_gram8_left := by decide +kernel

private def box23860_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram8_run0 0 0 0 5 (175932531033390) true).map Grid.toRows)
private def box23860_15_gram8_right : Option (Grid 12) := box23860_15_gram8_rightRows.map Grid.ofRows
private theorem box23860_15_gram8_right_eq : splitChild? row23860Orientation.signs box23860_15_gram8_run0 0 0 0 5 (175932531033390) true = box23860_15_gram8_right := by decide +kernel

private def box23860_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram8_left.bind (run row23860Orientation.signs 32 0x74a994a797a497539543753274a994a7738597a4975395437532432121307420321074a994a7738597a497534253705395437532743243219460213074203210738542537053753264b0213032107385605275324351b0514051215095305310))).map Grid.toRows)
private def box23860_15_gram9_run0 : Option (Grid 12) := box23860_15_gram9_run0Rows.map Grid.ofRows
private theorem box23860_15_gram9_run0_eq : (box23860_15_gram8_left.bind (run row23860Orientation.signs 32 0x74a994a797a497539543753274a994a7738597a4975395437532432121307420321074a994a7738597a497534253705395437532743243219460213074203210738542537053753264b0213032107385605275324351b0514051215095305310)) = box23860_15_gram9_run0 := by decide +kernel

private def box23860_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram9_run0.bind (run row23860Orientation.signs 16 0x74a994a797a497539543753274a994a7738597a4975395437532432121307420))).map Grid.toRows)
private def box23860_15_gram9_run32 : Option (Grid 12) := box23860_15_gram9_run32Rows.map Grid.ofRows
private theorem box23860_15_gram9_run32_eq : (box23860_15_gram9_run0.bind (run row23860Orientation.signs 16 0x74a994a797a497539543753274a994a7738597a4975395437532432121307420)) = box23860_15_gram9_run32 := by decide +kernel

private theorem box23860_15_gram9_run : box23860_15_gram8_left.bind (run row23860Orientation.signs 48 0x74a994a797a497539543753274a994a7738597a4975395437532432121307420321074a994a7738597a497534253705395437532743243219460213074203210738542537053753264b0213032107385605275324351b0514051215095305310) = box23860_15_gram9_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0x74a994a797a497539543753274a994a7738597a4975395437532432121307420321074a994a7738597a497534253705395437532743243219460213074203210738542537053753264b0213032107385605275324351b0514051215095305310 box23860_15_gram9_run0_eq (box23860_15_gram9_run32_eq)

def box23860_15_gram9 : Tree 12 := .close 48 0x74a994a797a497539543753274a994a7738597a4975395437532432121307420321074a994a7738597a497534253705395437532743243219460213074203210738542537053753264b0213032107385605275324351b0514051215095305310
private theorem box23860_15_gram9_checked : box23860_15_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram9_run (by decide +kernel)

private def box23860_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram8_right.bind (run row23860Orientation.signs 25 0x73857053753273857532738575327385753232407385425375323240953194b091b0b960738542534351b051405195305310))).map Grid.toRows)
private def box23860_15_gram10_run0 : Option (Grid 12) := box23860_15_gram10_run0Rows.map Grid.ofRows
private theorem box23860_15_gram10_run0_eq : (box23860_15_gram8_right.bind (run row23860Orientation.signs 25 0x73857053753273857532738575327385753232407385425375323240953194b091b0b960738542534351b051405195305310)) = box23860_15_gram10_run0 := by decide +kernel

private theorem box23860_15_gram10_run : box23860_15_gram8_right.bind (run row23860Orientation.signs 25 0x73857053753273857532738575327385753232407385425375323240953194b091b0b960738542534351b051405195305310) = box23860_15_gram10_run0 :=
  box23860_15_gram10_run0_eq

private def box23860_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram10_run0 0 0 1 11 (73735236558985) false).map Grid.toRows)
private def box23860_15_gram10_left : Option (Grid 12) := box23860_15_gram10_leftRows.map Grid.ofRows
private theorem box23860_15_gram10_left_eq : splitChild? row23860Orientation.signs box23860_15_gram10_run0 0 0 1 11 (73735236558985) false = box23860_15_gram10_left := by decide +kernel

private def box23860_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram10_run0 0 0 1 11 (73735236558985) true).map Grid.toRows)
private def box23860_15_gram10_right : Option (Grid 12) := box23860_15_gram10_rightRows.map Grid.ofRows
private theorem box23860_15_gram10_right_eq : splitChild? row23860Orientation.signs box23860_15_gram10_run0 0 0 1 11 (73735236558985) true = box23860_15_gram10_right := by decide +kernel

private def box23860_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram10_left.bind (run row23860Orientation.signs 32 0x2074425343727042431074a994a7738597a497534253954375324351405194b0b9603240742074a994a7738597a49753745342539543753285b154b1b0517420))).map Grid.toRows)
private def box23860_15_gram11_run0 : Option (Grid 12) := box23860_15_gram11_run0Rows.map Grid.ofRows
private theorem box23860_15_gram11_run0_eq : (box23860_15_gram10_left.bind (run row23860Orientation.signs 32 0x2074425343727042431074a994a7738597a497534253954375324351405194b0b9603240742074a994a7738597a49753745342539543753285b154b1b0517420)) = box23860_15_gram11_run0 := by decide +kernel

private theorem box23860_15_gram11_run : box23860_15_gram10_left.bind (run row23860Orientation.signs 32 0x2074425343727042431074a994a7738597a497534253954375324351405194b0b9603240742074a994a7738597a49753745342539543753285b154b1b0517420) = box23860_15_gram11_run0 :=
  box23860_15_gram11_run0_eq

def box23860_15_gram11 : Tree 12 := .close 32 0x2074425343727042431074a994a7738597a497534253954375324351405194b0b9603240742074a994a7738597a49753745342539543753285b154b1b0517420
private theorem box23860_15_gram11_checked : box23860_15_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram11_run (by decide +kernel)

private def box23860_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram10_right.bind (run row23860Orientation.signs 27 0x43977395738597a4753294b0b960742074a994a7738597a4975395436042753274324351405194b064b0b9607385425385b154b1b051))).map Grid.toRows)
private def box23860_15_gram12_run0 : Option (Grid 12) := box23860_15_gram12_run0Rows.map Grid.ofRows
private theorem box23860_15_gram12_run0_eq : (box23860_15_gram10_right.bind (run row23860Orientation.signs 27 0x43977395738597a4753294b0b960742074a994a7738597a4975395436042753274324351405194b064b0b9607385425385b154b1b051)) = box23860_15_gram12_run0 := by decide +kernel

private theorem box23860_15_gram12_run : box23860_15_gram10_right.bind (run row23860Orientation.signs 27 0x43977395738597a4753294b0b960742074a994a7738597a4975395436042753274324351405194b064b0b9607385425385b154b1b051) = box23860_15_gram12_run0 :=
  box23860_15_gram12_run0_eq

def box23860_15_gram12 : Tree 12 := .close 27 0x43977395738597a4753294b0b960742074a994a7738597a4975395436042753274324351405194b064b0b9607385425385b154b1b051
private theorem box23860_15_gram12_checked : box23860_15_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram12_run (by decide +kernel)

def box23860_15_gram10 : Tree 12 := .split 25 0x73857053753273857532738575327385753232407385425375323240953194b091b0b960738542534351b051405195305310 1 11 (73735236558985) box23860_15_gram11 box23860_15_gram12
private theorem box23860_15_gram10_checked : box23860_15_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram10_run box23860_15_gram10_left_eq box23860_15_gram10_right_eq box23860_15_gram11_checked box23860_15_gram12_checked

def box23860_15_gram8 : Tree 12 := .split 9 0x2130605265403240738542534351405154b1 0 5 (175932531033390) box23860_15_gram9 box23860_15_gram10
private theorem box23860_15_gram8_checked : box23860_15_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram8_run box23860_15_gram8_left_eq box23860_15_gram8_right_eq box23860_15_gram9_checked box23860_15_gram10_checked

private def box23860_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram7_right.bind (run row23860Orientation.signs 18 0x738575327385753232402130738542537532324061b573854253605243514051654054b1))).map Grid.toRows)
private def box23860_15_gram13_run0 : Option (Grid 12) := box23860_15_gram13_run0Rows.map Grid.ofRows
private theorem box23860_15_gram13_run0_eq : (box23860_15_gram7_right.bind (run row23860Orientation.signs 18 0x738575327385753232402130738542537532324061b573854253605243514051654054b1)) = box23860_15_gram13_run0 := by decide +kernel

private theorem box23860_15_gram13_run : box23860_15_gram7_right.bind (run row23860Orientation.signs 18 0x738575327385753232402130738542537532324061b573854253605243514051654054b1) = box23860_15_gram13_run0 :=
  box23860_15_gram13_run0_eq

private def box23860_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram13_run0 0 0 0 5 (175932531033390) false).map Grid.toRows)
private def box23860_15_gram13_left : Option (Grid 12) := box23860_15_gram13_leftRows.map Grid.ofRows
private theorem box23860_15_gram13_left_eq : splitChild? row23860Orientation.signs box23860_15_gram13_run0 0 0 0 5 (175932531033390) false = box23860_15_gram13_left := by decide +kernel

private def box23860_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram13_run0 0 0 0 5 (175932531033390) true).map Grid.toRows)
private def box23860_15_gram13_right : Option (Grid 12) := box23860_15_gram13_rightRows.map Grid.ofRows
private theorem box23860_15_gram13_right_eq : splitChild? row23860Orientation.signs box23860_15_gram13_run0 0 0 0 5 (175932531033390) true = box23860_15_gram13_right := by decide +kernel

private def box23860_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram13_left.bind (run row23860Orientation.signs 32 0x76427432762164907640734070b974a994a797a49753425375327420321074a994a7738597a4975342537053753285b1b7819460213074207120321095b673854253815370537532713285b164b061b0b9602130b7204310321073858153605275324351b251b05140513250215095305310))).map Grid.toRows)
private def box23860_15_gram14_run0 : Option (Grid 12) := box23860_15_gram14_run0Rows.map Grid.ofRows
private theorem box23860_15_gram14_run0_eq : (box23860_15_gram13_left.bind (run row23860Orientation.signs 32 0x76427432762164907640734070b974a994a797a49753425375327420321074a994a7738597a4975342537053753285b1b7819460213074207120321095b673854253815370537532713285b164b061b0b9602130b7204310321073858153605275324351b251b05140513250215095305310)) = box23860_15_gram14_run0 := by decide +kernel

private def box23860_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram14_run0.bind (run row23860Orientation.signs 25 0x76427432762164907640734070b974a994a797a49753425375327420321074a994a7738597a4975342537053753285b1b781))).map Grid.toRows)
private def box23860_15_gram14_run32 : Option (Grid 12) := box23860_15_gram14_run32Rows.map Grid.ofRows
private theorem box23860_15_gram14_run32_eq : (box23860_15_gram14_run0.bind (run row23860Orientation.signs 25 0x76427432762164907640734070b974a994a797a49753425375327420321074a994a7738597a4975342537053753285b1b781)) = box23860_15_gram14_run32 := by decide +kernel

private theorem box23860_15_gram14_run : box23860_15_gram13_left.bind (run row23860Orientation.signs 57 0x76427432762164907640734070b974a994a797a49753425375327420321074a994a7738597a4975342537053753285b1b7819460213074207120321095b673854253815370537532713285b164b061b0b9602130b7204310321073858153605275324351b251b05140513250215095305310) = box23860_15_gram14_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0x76427432762164907640734070b974a994a797a49753425375327420321074a994a7738597a4975342537053753285b1b7819460213074207120321095b673854253815370537532713285b164b061b0b9602130b7204310321073858153605275324351b251b05140513250215095305310 box23860_15_gram14_run0_eq (box23860_15_gram14_run32_eq)

def box23860_15_gram14 : Tree 12 := .close 57 0x76427432762164907640734070b974a994a797a49753425375327420321074a994a7738597a4975342537053753285b1b7819460213074207120321095b673854253815370537532713285b164b061b0b9602130b7204310321073858153605275324351b251b05140513250215095305310
private theorem box23860_15_gram14_checked : box23860_15_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram14_run (by decide +kernel)

private def box23860_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram13_right.bind (run row23860Orientation.signs 21 0x7385753273857532738575328430738580b475328430738580b4321075324351b0514051215095305310))).map Grid.toRows)
private def box23860_15_gram15_run0 : Option (Grid 12) := box23860_15_gram15_run0Rows.map Grid.ofRows
private theorem box23860_15_gram15_run0_eq : (box23860_15_gram13_right.bind (run row23860Orientation.signs 21 0x7385753273857532738575328430738580b475328430738580b4321075324351b0514051215095305310)) = box23860_15_gram15_run0 := by decide +kernel

private theorem box23860_15_gram15_run : box23860_15_gram13_right.bind (run row23860Orientation.signs 21 0x7385753273857532738575328430738580b475328430738580b4321075324351b0514051215095305310) = box23860_15_gram15_run0 :=
  box23860_15_gram15_run0_eq

private def box23860_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram15_run0 0 0 1 11 (85301161240289) false).map Grid.toRows)
private def box23860_15_gram15_left : Option (Grid 12) := box23860_15_gram15_leftRows.map Grid.ofRows
private theorem box23860_15_gram15_left_eq : splitChild? row23860Orientation.signs box23860_15_gram15_run0 0 0 1 11 (85301161240289) false = box23860_15_gram15_left := by decide +kernel

private def box23860_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram15_run0 0 0 1 11 (85301161240289) true).map Grid.toRows)
private def box23860_15_gram15_right : Option (Grid 12) := box23860_15_gram15_rightRows.map Grid.ofRows
private theorem box23860_15_gram15_right_eq : splitChild? row23860Orientation.signs box23860_15_gram15_run0 0 0 1 11 (85301161240289) true = box23860_15_gram15_right := by decide +kernel

private def box23860_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram15_left.bind (run row23860Orientation.signs 27 0x5397958797a498b3742074a994a7738597a4975342539543753243514051953194b091b0b9607420b31073854253705385b154b1b051))).map Grid.toRows)
private def box23860_15_gram16_run0 : Option (Grid 12) := box23860_15_gram16_run0Rows.map Grid.ofRows
private theorem box23860_15_gram16_run0_eq : (box23860_15_gram15_left.bind (run row23860Orientation.signs 27 0x5397958797a498b3742074a994a7738597a4975342539543753243514051953194b091b0b9607420b31073854253705385b154b1b051)) = box23860_15_gram16_run0 := by decide +kernel

private theorem box23860_15_gram16_run : box23860_15_gram15_left.bind (run row23860Orientation.signs 27 0x5397958797a498b3742074a994a7738597a4975342539543753243514051953194b091b0b9607420b31073854253705385b154b1b051) = box23860_15_gram16_run0 :=
  box23860_15_gram16_run0_eq

def box23860_15_gram16 : Tree 12 := .close 27 0x5397958797a498b3742074a994a7738597a4975342539543753243514051953194b091b0b9607420b31073854253705385b154b1b051
private theorem box23860_15_gram16_checked : box23860_15_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram16_run (by decide +kernel)

private def box23860_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram15_right.bind (run row23860Orientation.signs 32 0x539795877395738597a498b397539543753285b194b0b96032408130742074a994a7738580b497a4975342537053954360427532743243514051953194b064b091b0b9608430b310738580b44253753285b184b154b1b051))).map Grid.toRows)
private def box23860_15_gram17_run0 : Option (Grid 12) := box23860_15_gram17_run0Rows.map Grid.ofRows
private theorem box23860_15_gram17_run0_eq : (box23860_15_gram15_right.bind (run row23860Orientation.signs 32 0x539795877395738597a498b397539543753285b194b0b96032408130742074a994a7738580b497a4975342537053954360427532743243514051953194b064b091b0b9608430b310738580b44253753285b184b154b1b051)) = box23860_15_gram17_run0 := by decide +kernel

private def box23860_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram17_run0.bind (run row23860Orientation.signs 12 0x539795877395738597a498b397539543753285b194b0b960))).map Grid.toRows)
private def box23860_15_gram17_run32 : Option (Grid 12) := box23860_15_gram17_run32Rows.map Grid.ofRows
private theorem box23860_15_gram17_run32_eq : (box23860_15_gram17_run0.bind (run row23860Orientation.signs 12 0x539795877395738597a498b397539543753285b194b0b960)) = box23860_15_gram17_run32 := by decide +kernel

private theorem box23860_15_gram17_run : box23860_15_gram15_right.bind (run row23860Orientation.signs 44 0x539795877395738597a498b397539543753285b194b0b96032408130742074a994a7738580b497a4975342537053954360427532743243514051953194b064b091b0b9608430b310738580b44253753285b184b154b1b051) = box23860_15_gram17_run32 :=
  run_from_eq row23860Orientation.signs 32 12 0x539795877395738597a498b397539543753285b194b0b96032408130742074a994a7738580b497a4975342537053954360427532743243514051953194b064b091b0b9608430b310738580b44253753285b184b154b1b051 box23860_15_gram17_run0_eq (box23860_15_gram17_run32_eq)

def box23860_15_gram17 : Tree 12 := .close 44 0x539795877395738597a498b397539543753285b194b0b96032408130742074a994a7738580b497a4975342537053954360427532743243514051953194b064b091b0b9608430b310738580b44253753285b184b154b1b051
private theorem box23860_15_gram17_checked : box23860_15_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram17_run (by decide +kernel)

def box23860_15_gram15 : Tree 12 := .split 21 0x7385753273857532738575328430738580b475328430738580b4321075324351b0514051215095305310 1 11 (85301161240289) box23860_15_gram16 box23860_15_gram17
private theorem box23860_15_gram15_checked : box23860_15_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram15_run box23860_15_gram15_left_eq box23860_15_gram15_right_eq box23860_15_gram16_checked box23860_15_gram17_checked

def box23860_15_gram13 : Tree 12 := .split 18 0x738575327385753232402130738542537532324061b573854253605243514051654054b1 0 5 (175932531033390) box23860_15_gram14 box23860_15_gram15
private theorem box23860_15_gram13_checked : box23860_15_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram13_run box23860_15_gram13_left_eq box23860_15_gram13_right_eq box23860_15_gram14_checked box23860_15_gram15_checked

def box23860_15_gram7 : Tree 12 := .split 1 0x5310 1 11 (79518198899637) box23860_15_gram8 box23860_15_gram13
theorem box23860_15_gram7_checked : box23860_15_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram7_run box23860_15_gram7_left_eq box23860_15_gram7_right_eq box23860_15_gram8_checked box23860_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
