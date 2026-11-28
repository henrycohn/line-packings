module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.Bounds

/-! # Gram checks for row 23860 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_16_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram6_left.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_16_gram7_run0 : Option (Grid 12) := box23860_16_gram7_run0Rows.map Grid.ofRows
private theorem box23860_16_gram7_run0_eq : (box23860_16_gram6_left.bind (run row23860Orientation.signs 1 0x5310)) = box23860_16_gram7_run0 := by decide +kernel

private theorem box23860_16_gram7_run : box23860_16_gram6_left.bind (run row23860Orientation.signs 1 0x5310) = box23860_16_gram7_run0 :=
  box23860_16_gram7_run0_eq

private def box23860_16_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram7_run0 0 0 1 11 (79823388875705) false).map Grid.toRows)
private def box23860_16_gram7_left : Option (Grid 12) := box23860_16_gram7_leftRows.map Grid.ofRows
private theorem box23860_16_gram7_left_eq : splitChild? row23860Orientation.signs box23860_16_gram7_run0 0 0 1 11 (79823388875705) false = box23860_16_gram7_left := by decide +kernel

private def box23860_16_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram7_run0 0 0 1 11 (79823388875705) true).map Grid.toRows)
private def box23860_16_gram7_right : Option (Grid 12) := box23860_16_gram7_rightRows.map Grid.ofRows
private theorem box23860_16_gram7_right_eq : splitChild? row23860Orientation.signs box23860_16_gram7_run0 0 0 1 11 (79823388875705) true = box23860_16_gram7_right := by decide +kernel

private def box23860_16_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram7_left.bind (run row23860Orientation.signs 30 0x7385753273857532738575327385753232402130738542537532324073854253753232407385425375323240738542536052654043104351405154b1))).map Grid.toRows)
private def box23860_16_gram8_run0 : Option (Grid 12) := box23860_16_gram8_run0Rows.map Grid.ofRows
private theorem box23860_16_gram8_run0_eq : (box23860_16_gram7_left.bind (run row23860Orientation.signs 30 0x7385753273857532738575327385753232402130738542537532324073854253753232407385425375323240738542536052654043104351405154b1)) = box23860_16_gram8_run0 := by decide +kernel

private theorem box23860_16_gram8_run : box23860_16_gram7_left.bind (run row23860Orientation.signs 30 0x7385753273857532738575327385753232402130738542537532324073854253753232407385425375323240738542536052654043104351405154b1) = box23860_16_gram8_run0 :=
  box23860_16_gram8_run0_eq

private def box23860_16_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram8_run0 0 0 0 5 (176132720119127) false).map Grid.toRows)
private def box23860_16_gram8_left : Option (Grid 12) := box23860_16_gram8_leftRows.map Grid.ofRows
private theorem box23860_16_gram8_left_eq : splitChild? row23860Orientation.signs box23860_16_gram8_run0 0 0 0 5 (176132720119127) false = box23860_16_gram8_left := by decide +kernel

private def box23860_16_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram8_run0 0 0 0 5 (176132720119127) true).map Grid.toRows)
private def box23860_16_gram8_right : Option (Grid 12) := box23860_16_gram8_rightRows.map Grid.ofRows
private theorem box23860_16_gram8_right_eq : splitChild? row23860Orientation.signs box23860_16_gram8_run0 0 0 0 5 (176132720119127) true = box23860_16_gram8_right := by decide +kernel

private def box23860_16_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram8_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975395437532742070b974a995b794a7738597a49753425395437532b781432121307420321074a994a7738597a49753425370539543753271324321213074207120321074a994a7738597a497534253705395437532432121307420321074a9738597a4975342537053954375327432432194602130742032107385425370537532432164b0b9602130321073854253605275324351b0514051215095305310))).map Grid.toRows)
private def box23860_16_gram9_run0 : Option (Grid 12) := box23860_16_gram9_run0Rows.map Grid.ofRows
private theorem box23860_16_gram9_run0_eq : (box23860_16_gram8_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975395437532742070b974a995b794a7738597a49753425395437532b781432121307420321074a994a7738597a49753425370539543753271324321213074207120321074a994a7738597a497534253705395437532432121307420321074a9738597a4975342537053954375327432432194602130742032107385425370537532432164b0b9602130321073854253605275324351b0514051215095305310)) = box23860_16_gram9_run0 := by decide +kernel

private def box23860_16_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram9_run0.bind (run row23860Orientation.signs 32 0x74a994a797a4975395437532742070b974a995b794a7738597a49753425395437532b781432121307420321074a994a7738597a49753425370539543753271324321213074207120321074a994a7738597a497534253705395437532432121307420321074a9))).map Grid.toRows)
private def box23860_16_gram9_run32 : Option (Grid 12) := box23860_16_gram9_run32Rows.map Grid.ofRows
private theorem box23860_16_gram9_run32_eq : (box23860_16_gram9_run0.bind (run row23860Orientation.signs 32 0x74a994a797a4975395437532742070b974a995b794a7738597a49753425395437532b781432121307420321074a994a7738597a49753425370539543753271324321213074207120321074a994a7738597a497534253705395437532432121307420321074a9)) = box23860_16_gram9_run32 := by decide +kernel

private def box23860_16_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram9_run32.bind (run row23860Orientation.signs 19 0x74a994a797a4975395437532742070b974a995b794a7738597a49753425395437532b7814321))).map Grid.toRows)
private def box23860_16_gram9_run64 : Option (Grid 12) := box23860_16_gram9_run64Rows.map Grid.ofRows
private theorem box23860_16_gram9_run64_eq : (box23860_16_gram9_run32.bind (run row23860Orientation.signs 19 0x74a994a797a4975395437532742070b974a995b794a7738597a49753425395437532b7814321)) = box23860_16_gram9_run64 := by decide +kernel

private theorem box23860_16_gram9_run : box23860_16_gram8_left.bind (run row23860Orientation.signs 83 0x74a994a797a4975395437532742070b974a995b794a7738597a49753425395437532b781432121307420321074a994a7738597a49753425370539543753271324321213074207120321074a994a7738597a497534253705395437532432121307420321074a9738597a4975342537053954375327432432194602130742032107385425370537532432164b0b9602130321073854253605275324351b0514051215095305310) = box23860_16_gram9_run64 :=
  run_from_eq row23860Orientation.signs 32 51 0x74a994a797a4975395437532742070b974a995b794a7738597a49753425395437532b781432121307420321074a994a7738597a49753425370539543753271324321213074207120321074a994a7738597a497534253705395437532432121307420321074a9738597a4975342537053954375327432432194602130742032107385425370537532432164b0b9602130321073854253605275324351b0514051215095305310 box23860_16_gram9_run0_eq (run_from_eq row23860Orientation.signs 32 19 0x74a994a797a4975395437532742070b974a995b794a7738597a49753425395437532b781432121307420321074a994a7738597a49753425370539543753271324321213074207120321074a994a7738597a497534253705395437532432121307420321074a9 box23860_16_gram9_run32_eq (box23860_16_gram9_run64_eq))

def box23860_16_gram9 : Tree 12 := .close 83 0x74a994a797a4975395437532742070b974a995b794a7738597a49753425395437532b781432121307420321074a994a7738597a49753425370539543753271324321213074207120321074a994a7738597a497534253705395437532432121307420321074a9738597a4975342537053954375327432432194602130742032107385425370537532432164b0b9602130321073854253605275324351b0514051215095305310
private theorem box23860_16_gram9_checked : box23860_16_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram8_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram9_run (by decide +kernel)

private def box23860_16_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram8_right.bind (run row23860Orientation.signs 20 0x3240738542537532324073857532738542537532953191b0b960324073854351b051405195305310))).map Grid.toRows)
private def box23860_16_gram10_run0 : Option (Grid 12) := box23860_16_gram10_run0Rows.map Grid.ofRows
private theorem box23860_16_gram10_run0_eq : (box23860_16_gram8_right.bind (run row23860Orientation.signs 20 0x3240738542537532324073857532738542537532953191b0b960324073854351b051405195305310)) = box23860_16_gram10_run0 := by decide +kernel

private theorem box23860_16_gram10_run : box23860_16_gram8_right.bind (run row23860Orientation.signs 20 0x3240738542537532324073857532738542537532953191b0b960324073854351b051405195305310) = box23860_16_gram10_run0 :=
  box23860_16_gram10_run0_eq

private def box23860_16_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram10_run0 0 0 1 11 (74064153427944) false).map Grid.toRows)
private def box23860_16_gram10_left : Option (Grid 12) := box23860_16_gram10_leftRows.map Grid.ofRows
private theorem box23860_16_gram10_left_eq : splitChild? row23860Orientation.signs box23860_16_gram10_run0 0 0 1 11 (74064153427944) false = box23860_16_gram10_left := by decide +kernel

private def box23860_16_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram10_run0 0 0 1 11 (74064153427944) true).map Grid.toRows)
private def box23860_16_gram10_right : Option (Grid 12) := box23860_16_gram10_rightRows.map Grid.ofRows
private theorem box23860_16_gram10_right_eq : splitChild? row23860Orientation.signs box23860_16_gram10_run0 0 0 1 11 (74064153427944) true = box23860_16_gram10_right := by decide +kernel

private def box23860_16_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram10_left.bind (run row23860Orientation.signs 32 0x43977395738597a4975395437342753294b0b96032407420431074a994a7738597a49753425395439043705260427532743270324351405194b064b0b96032407420738542537053753285b154b1b051))).map Grid.toRows)
private def box23860_16_gram11_run0 : Option (Grid 12) := box23860_16_gram11_run0Rows.map Grid.ofRows
private theorem box23860_16_gram11_run0_eq : (box23860_16_gram10_left.bind (run row23860Orientation.signs 32 0x43977395738597a4975395437342753294b0b96032407420431074a994a7738597a49753425395439043705260427532743270324351405194b064b0b96032407420738542537053753285b154b1b051)) = box23860_16_gram11_run0 := by decide +kernel

private def box23860_16_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram11_run0.bind (run row23860Orientation.signs 8 0x43977395738597a49753954373427532))).map Grid.toRows)
private def box23860_16_gram11_run32 : Option (Grid 12) := box23860_16_gram11_run32Rows.map Grid.ofRows
private theorem box23860_16_gram11_run32_eq : (box23860_16_gram11_run0.bind (run row23860Orientation.signs 8 0x43977395738597a49753954373427532)) = box23860_16_gram11_run32 := by decide +kernel

private theorem box23860_16_gram11_run : box23860_16_gram10_left.bind (run row23860Orientation.signs 40 0x43977395738597a4975395437342753294b0b96032407420431074a994a7738597a49753425395439043705260427532743270324351405194b064b0b96032407420738542537053753285b154b1b051) = box23860_16_gram11_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x43977395738597a4975395437342753294b0b96032407420431074a994a7738597a49753425395439043705260427532743270324351405194b064b0b96032407420738542537053753285b154b1b051 box23860_16_gram11_run0_eq (box23860_16_gram11_run32_eq)

def box23860_16_gram11 : Tree 12 := .close 40 0x43977395738597a4975395437342753294b0b96032407420431074a994a7738597a49753425395439043705260427532743270324351405194b064b0b96032407420738542537053753285b154b1b051
private theorem box23860_16_gram11_checked : box23860_16_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram11_run (by decide +kernel)

private def box23860_16_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram10_right.bind (run row23860Orientation.signs 28 0x74a994a797a497539543753294b0742074a994a7738597a497539543753274324351405194b0b9603240742073854253705385b154b1b051))).map Grid.toRows)
private def box23860_16_gram12_run0 : Option (Grid 12) := box23860_16_gram12_run0Rows.map Grid.ofRows
private theorem box23860_16_gram12_run0_eq : (box23860_16_gram10_right.bind (run row23860Orientation.signs 28 0x74a994a797a497539543753294b0742074a994a7738597a497539543753274324351405194b0b9603240742073854253705385b154b1b051)) = box23860_16_gram12_run0 := by decide +kernel

private theorem box23860_16_gram12_run : box23860_16_gram10_right.bind (run row23860Orientation.signs 28 0x74a994a797a497539543753294b0742074a994a7738597a497539543753274324351405194b0b9603240742073854253705385b154b1b051) = box23860_16_gram12_run0 :=
  box23860_16_gram12_run0_eq

def box23860_16_gram12 : Tree 12 := .close 28 0x74a994a797a497539543753294b0742074a994a7738597a497539543753274324351405194b0b9603240742073854253705385b154b1b051
private theorem box23860_16_gram12_checked : box23860_16_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram12_run (by decide +kernel)

def box23860_16_gram10 : Tree 12 := .split 20 0x3240738542537532324073857532738542537532953191b0b960324073854351b051405195305310 1 11 (74064153427944) box23860_16_gram11 box23860_16_gram12
private theorem box23860_16_gram10_checked : box23860_16_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram10_run box23860_16_gram10_left_eq box23860_16_gram10_right_eq box23860_16_gram11_checked box23860_16_gram12_checked

def box23860_16_gram8 : Tree 12 := .split 30 0x7385753273857532738575327385753232402130738542537532324073854253753232407385425375323240738542536052654043104351405154b1 0 5 (176132720119127) box23860_16_gram9 box23860_16_gram10
private theorem box23860_16_gram8_checked : box23860_16_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram8_run box23860_16_gram8_left_eq box23860_16_gram8_right_eq box23860_16_gram9_checked box23860_16_gram10_checked

private def box23860_16_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram7_right.bind (run row23860Orientation.signs 13 0x2130324042533240431061b573854253605243514051654054b1))).map Grid.toRows)
private def box23860_16_gram13_run0 : Option (Grid 12) := box23860_16_gram13_run0Rows.map Grid.ofRows
private theorem box23860_16_gram13_run0_eq : (box23860_16_gram7_right.bind (run row23860Orientation.signs 13 0x2130324042533240431061b573854253605243514051654054b1)) = box23860_16_gram13_run0 := by decide +kernel

private theorem box23860_16_gram13_run : box23860_16_gram7_right.bind (run row23860Orientation.signs 13 0x2130324042533240431061b573854253605243514051654054b1) = box23860_16_gram13_run0 :=
  box23860_16_gram13_run0_eq

private def box23860_16_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram13_run0 0 0 0 5 (176132720119127) false).map Grid.toRows)
private def box23860_16_gram13_left : Option (Grid 12) := box23860_16_gram13_leftRows.map Grid.ofRows
private theorem box23860_16_gram13_left_eq : splitChild? row23860Orientation.signs box23860_16_gram13_run0 0 0 0 5 (176132720119127) false = box23860_16_gram13_left := by decide +kernel

private def box23860_16_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram13_run0 0 0 0 5 (176132720119127) true).map Grid.toRows)
private def box23860_16_gram13_right : Option (Grid 12) := box23860_16_gram13_rightRows.map Grid.ofRows
private theorem box23860_16_gram13_right_eq : splitChild? row23860Orientation.signs box23860_16_gram13_run0 0 0 0 5 (176132720119127) true = box23860_16_gram13_right := by decide +kernel

private def box23860_16_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram13_left.bind (run row23860Orientation.signs 32 0x647276216490764070b974a994a797a4975375329540742074a994a7738597a4975342537053753285b1b78174207120321074a9738597a497534253815370537532713285b1946021307420321095b67385425381537053753285b164b061b0b9602130b7204310321073858153605275324351b251b05140513250215095305310))).map Grid.toRows)
private def box23860_16_gram14_run0 : Option (Grid 12) := box23860_16_gram14_run0Rows.map Grid.ofRows
private theorem box23860_16_gram14_run0_eq : (box23860_16_gram13_left.bind (run row23860Orientation.signs 32 0x647276216490764070b974a994a797a4975375329540742074a994a7738597a4975342537053753285b1b78174207120321074a9738597a497534253815370537532713285b1946021307420321095b67385425381537053753285b164b061b0b9602130b7204310321073858153605275324351b251b05140513250215095305310)) = box23860_16_gram14_run0 := by decide +kernel

private def box23860_16_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram14_run0.bind (run row23860Orientation.signs 32 0x647276216490764070b974a994a797a4975375329540742074a994a7738597a4975342537053753285b1b78174207120321074a9738597a497534253815370537532))).map Grid.toRows)
private def box23860_16_gram14_run32 : Option (Grid 12) := box23860_16_gram14_run32Rows.map Grid.ofRows
private theorem box23860_16_gram14_run32_eq : (box23860_16_gram14_run0.bind (run row23860Orientation.signs 32 0x647276216490764070b974a994a797a4975375329540742074a994a7738597a4975342537053753285b1b78174207120321074a9738597a497534253815370537532)) = box23860_16_gram14_run32 := by decide +kernel

private def box23860_16_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram14_run32.bind (run row23860Orientation.signs 1 0x6472))).map Grid.toRows)
private def box23860_16_gram14_run64 : Option (Grid 12) := box23860_16_gram14_run64Rows.map Grid.ofRows
private theorem box23860_16_gram14_run64_eq : (box23860_16_gram14_run32.bind (run row23860Orientation.signs 1 0x6472)) = box23860_16_gram14_run64 := by decide +kernel

private theorem box23860_16_gram14_run : box23860_16_gram13_left.bind (run row23860Orientation.signs 65 0x647276216490764070b974a994a797a4975375329540742074a994a7738597a4975342537053753285b1b78174207120321074a9738597a497534253815370537532713285b1946021307420321095b67385425381537053753285b164b061b0b9602130b7204310321073858153605275324351b251b05140513250215095305310) = box23860_16_gram14_run64 :=
  run_from_eq row23860Orientation.signs 32 33 0x647276216490764070b974a994a797a4975375329540742074a994a7738597a4975342537053753285b1b78174207120321074a9738597a497534253815370537532713285b1946021307420321095b67385425381537053753285b164b061b0b9602130b7204310321073858153605275324351b251b05140513250215095305310 box23860_16_gram14_run0_eq (run_from_eq row23860Orientation.signs 32 1 0x647276216490764070b974a994a797a4975375329540742074a994a7738597a4975342537053753285b1b78174207120321074a9738597a497534253815370537532 box23860_16_gram14_run32_eq (box23860_16_gram14_run64_eq))

def box23860_16_gram14 : Tree 12 := .close 65 0x647276216490764070b974a994a797a4975375329540742074a994a7738597a4975342537053753285b1b78174207120321074a9738597a497534253815370537532713285b1946021307420321095b67385425381537053753285b164b061b0b9602130b7204310321073858153605275324351b251b05140513250215095305310
private theorem box23860_16_gram14_checked : box23860_16_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram14_run (by decide +kernel)

private def box23860_16_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram13_right.bind (run row23860Orientation.signs 16 0x7385753273857532738575327385753273857532321043514051215095305310))).map Grid.toRows)
private def box23860_16_gram15_run0 : Option (Grid 12) := box23860_16_gram15_run0Rows.map Grid.ofRows
private theorem box23860_16_gram15_run0_eq : (box23860_16_gram13_right.bind (run row23860Orientation.signs 16 0x7385753273857532738575327385753273857532321043514051215095305310)) = box23860_16_gram15_run0 := by decide +kernel

private theorem box23860_16_gram15_run : box23860_16_gram13_right.bind (run row23860Orientation.signs 16 0x7385753273857532738575327385753273857532321043514051215095305310) = box23860_16_gram15_run0 :=
  box23860_16_gram15_run0_eq

private def box23860_16_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram15_run0 0 0 1 11 (85582624323466) false).map Grid.toRows)
private def box23860_16_gram15_left : Option (Grid 12) := box23860_16_gram15_leftRows.map Grid.ofRows
private theorem box23860_16_gram15_left_eq : splitChild? row23860Orientation.signs box23860_16_gram15_run0 0 0 1 11 (85582624323466) false = box23860_16_gram15_left := by decide +kernel

private def box23860_16_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram15_run0 0 0 1 11 (85582624323466) true).map Grid.toRows)
private def box23860_16_gram15_right : Option (Grid 12) := box23860_16_gram15_rightRows.map Grid.ofRows
private theorem box23860_16_gram15_right_eq : splitChild? row23860Orientation.signs box23860_16_gram15_run0 0 0 1 11 (85582624323466) true = box23860_16_gram15_right := by decide +kernel

private def box23860_16_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram15_left.bind (run row23860Orientation.signs 32 0x7432734074a994a797a4975342539543753294b03240742074a994a7738597a4975342539543753243514051953194b091b0b96032407420738542537053753285b154b1b051))).map Grid.toRows)
private def box23860_16_gram16_run0 : Option (Grid 12) := box23860_16_gram16_run0Rows.map Grid.ofRows
private theorem box23860_16_gram16_run0_eq : (box23860_16_gram15_left.bind (run row23860Orientation.signs 32 0x7432734074a994a797a4975342539543753294b03240742074a994a7738597a4975342539543753243514051953194b091b0b96032407420738542537053753285b154b1b051)) = box23860_16_gram16_run0 := by decide +kernel

private def box23860_16_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram16_run0.bind (run row23860Orientation.signs 3 0x7432734074a9))).map Grid.toRows)
private def box23860_16_gram16_run32 : Option (Grid 12) := box23860_16_gram16_run32Rows.map Grid.ofRows
private theorem box23860_16_gram16_run32_eq : (box23860_16_gram16_run0.bind (run row23860Orientation.signs 3 0x7432734074a9)) = box23860_16_gram16_run32 := by decide +kernel

private theorem box23860_16_gram16_run : box23860_16_gram15_left.bind (run row23860Orientation.signs 35 0x7432734074a994a797a4975342539543753294b03240742074a994a7738597a4975342539543753243514051953194b091b0b96032407420738542537053753285b154b1b051) = box23860_16_gram16_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x7432734074a994a797a4975342539543753294b03240742074a994a7738597a4975342539543753243514051953194b091b0b96032407420738542537053753285b154b1b051 box23860_16_gram16_run0_eq (box23860_16_gram16_run32_eq)

def box23860_16_gram16 : Tree 12 := .close 35 0x7432734074a994a797a4975342539543753294b03240742074a994a7738597a4975342539543753243514051953194b091b0b96032407420738542537053753285b154b1b051
private theorem box23860_16_gram16_checked : box23860_16_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram15_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram16_run (by decide +kernel)

private def box23860_16_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram15_right.bind (run row23860Orientation.signs 32 0xb475b754b783734274a994a797a4975342539543753294b03240742074a9738597a4975342539543753243514051953194b091b0b9607420b310738542537053753285b154b1b051))).map Grid.toRows)
private def box23860_16_gram17_run0 : Option (Grid 12) := box23860_16_gram17_run0Rows.map Grid.ofRows
private theorem box23860_16_gram17_run0_eq : (box23860_16_gram15_right.bind (run row23860Orientation.signs 32 0xb475b754b783734274a994a797a4975342539543753294b03240742074a9738597a4975342539543753243514051953194b091b0b9607420b310738542537053753285b154b1b051)) = box23860_16_gram17_run0 := by decide +kernel

private def box23860_16_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram17_run0.bind (run row23860Orientation.signs 4 0xb475b754b7837342))).map Grid.toRows)
private def box23860_16_gram17_run32 : Option (Grid 12) := box23860_16_gram17_run32Rows.map Grid.ofRows
private theorem box23860_16_gram17_run32_eq : (box23860_16_gram17_run0.bind (run row23860Orientation.signs 4 0xb475b754b7837342)) = box23860_16_gram17_run32 := by decide +kernel

private theorem box23860_16_gram17_run : box23860_16_gram15_right.bind (run row23860Orientation.signs 36 0xb475b754b783734274a994a797a4975342539543753294b03240742074a9738597a4975342539543753243514051953194b091b0b9607420b310738542537053753285b154b1b051) = box23860_16_gram17_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0xb475b754b783734274a994a797a4975342539543753294b03240742074a9738597a4975342539543753243514051953194b091b0b9607420b310738542537053753285b154b1b051 box23860_16_gram17_run0_eq (box23860_16_gram17_run32_eq)

def box23860_16_gram17 : Tree 12 := .close 36 0xb475b754b783734274a994a797a4975342539543753294b03240742074a9738597a4975342539543753243514051953194b091b0b9607420b310738542537053753285b154b1b051
private theorem box23860_16_gram17_checked : box23860_16_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram15_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram17_run (by decide +kernel)

def box23860_16_gram15 : Tree 12 := .split 16 0x7385753273857532738575327385753273857532321043514051215095305310 1 11 (85582624323466) box23860_16_gram16 box23860_16_gram17
private theorem box23860_16_gram15_checked : box23860_16_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram13_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram15_run box23860_16_gram15_left_eq box23860_16_gram15_right_eq box23860_16_gram16_checked box23860_16_gram17_checked

def box23860_16_gram13 : Tree 12 := .split 13 0x2130324042533240431061b573854253605243514051654054b1 0 5 (176132720119127) box23860_16_gram14 box23860_16_gram15
private theorem box23860_16_gram13_checked : box23860_16_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram13_run box23860_16_gram13_left_eq box23860_16_gram13_right_eq box23860_16_gram14_checked box23860_16_gram15_checked

def box23860_16_gram7 : Tree 12 := .split 1 0x5310 1 11 (79823388875705) box23860_16_gram8 box23860_16_gram13
theorem box23860_16_gram7_checked : box23860_16_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram7_run box23860_16_gram7_left_eq box23860_16_gram7_right_eq box23860_16_gram8_checked box23860_16_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
