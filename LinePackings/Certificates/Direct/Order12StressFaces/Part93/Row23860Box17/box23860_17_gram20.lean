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
private def box23860_17_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram6_right.bind (run row23860Orientation.signs 1 0x9530))).map Grid.toRows)
private def box23860_17_gram20_run0 : Option (Grid 12) := box23860_17_gram20_run0Rows.map Grid.ofRows
private theorem box23860_17_gram20_run0_eq : (box23860_17_gram6_right.bind (run row23860Orientation.signs 1 0x9530)) = box23860_17_gram20_run0 := by decide +kernel

private theorem box23860_17_gram20_run : box23860_17_gram6_right.bind (run row23860Orientation.signs 1 0x9530) = box23860_17_gram20_run0 :=
  box23860_17_gram20_run0_eq

private def box23860_17_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram20_run0 0 0 1 11 (80057595575720) false).map Grid.toRows)
private def box23860_17_gram20_left : Option (Grid 12) := box23860_17_gram20_leftRows.map Grid.ofRows
private theorem box23860_17_gram20_left_eq : splitChild? row23860Orientation.signs box23860_17_gram20_run0 0 0 1 11 (80057595575720) false = box23860_17_gram20_left := by decide +kernel

private def box23860_17_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram20_run0 0 0 1 11 (80057595575720) true).map Grid.toRows)
private def box23860_17_gram20_right : Option (Grid 12) := box23860_17_gram20_rightRows.map Grid.ofRows
private theorem box23860_17_gram20_right_eq : splitChild? row23860Orientation.signs box23860_17_gram20_run0 0 0 1 11 (80057595575720) true = box23860_17_gram20_right := by decide +kernel

private def box23860_17_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram20_left.bind (run row23860Orientation.signs 5 0x634091b0b96054b1b051))).map Grid.toRows)
private def box23860_17_gram21_run0 : Option (Grid 12) := box23860_17_gram21_run0Rows.map Grid.ofRows
private theorem box23860_17_gram21_run0_eq : (box23860_17_gram20_left.bind (run row23860Orientation.signs 5 0x634091b0b96054b1b051)) = box23860_17_gram21_run0 := by decide +kernel

private theorem box23860_17_gram21_run : box23860_17_gram20_left.bind (run row23860Orientation.signs 5 0x634091b0b96054b1b051) = box23860_17_gram21_run0 :=
  box23860_17_gram21_run0_eq

private def box23860_17_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram21_run0 0 0 0 5 (196852665661340) false).map Grid.toRows)
private def box23860_17_gram21_left : Option (Grid 12) := box23860_17_gram21_leftRows.map Grid.ofRows
private theorem box23860_17_gram21_left_eq : splitChild? row23860Orientation.signs box23860_17_gram21_run0 0 0 0 5 (196852665661340) false = box23860_17_gram21_left := by decide +kernel

private def box23860_17_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram21_run0 0 0 0 5 (196852665661340) true).map Grid.toRows)
private def box23860_17_gram21_right : Option (Grid 12) := box23860_17_gram21_rightRows.map Grid.ofRows
private theorem box23860_17_gram21_right_eq : splitChild? row23860Orientation.signs box23860_17_gram21_run0 0 0 0 5 (196852665661340) true = box23860_17_gram21_right := by decide +kernel

private def box23860_17_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram21_left.bind (run row23860Orientation.signs 22 0x9043604294b064b0b960604264b0604264b0604264b04253604232404253324042534351b051405195315310))).map Grid.toRows)
private def box23860_17_gram22_run0 : Option (Grid 12) := box23860_17_gram22_run0Rows.map Grid.ofRows
private theorem box23860_17_gram22_run0_eq : (box23860_17_gram21_left.bind (run row23860Orientation.signs 22 0x9043604294b064b0b960604264b0604264b0604264b04253604232404253324042534351b051405195315310)) = box23860_17_gram22_run0 := by decide +kernel

private theorem box23860_17_gram22_run : box23860_17_gram21_left.bind (run row23860Orientation.signs 22 0x9043604294b064b0b960604264b0604264b0604264b04253604232404253324042534351b051405195315310) = box23860_17_gram22_run0 :=
  box23860_17_gram22_run0_eq

private def box23860_17_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram22_run0 0 0 1 11 (74329233836917) false).map Grid.toRows)
private def box23860_17_gram22_left : Option (Grid 12) := box23860_17_gram22_leftRows.map Grid.ofRows
private theorem box23860_17_gram22_left_eq : splitChild? row23860Orientation.signs box23860_17_gram22_run0 0 0 1 11 (74329233836917) false = box23860_17_gram22_left := by decide +kernel

private def box23860_17_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram22_run0 0 0 1 11 (74329233836917) true).map Grid.toRows)
private def box23860_17_gram22_right : Option (Grid 12) := box23860_17_gram22_rightRows.map Grid.ofRows
private theorem box23860_17_gram22_right_eq : splitChild? row23860Orientation.signs box23860_17_gram22_run0 0 0 1 11 (74329233836917) true = box23860_17_gram22_right := by decide +kernel

private def box23860_17_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram22_left.bind (run row23860Orientation.signs 32 0x40b994a797a497539543904394b0b96074a994a7739597a497539543904360427532743294b064b0b960324074207385945342539043604270324351405194b064b0b9603240425385b154b1b051))).map Grid.toRows)
private def box23860_17_gram23_run0 : Option (Grid 12) := box23860_17_gram23_run0Rows.map Grid.ofRows
private theorem box23860_17_gram23_run0_eq : (box23860_17_gram22_left.bind (run row23860Orientation.signs 32 0x40b994a797a497539543904394b0b96074a994a7739597a497539543904360427532743294b064b0b960324074207385945342539043604270324351405194b064b0b9603240425385b154b1b051)) = box23860_17_gram23_run0 := by decide +kernel

private def box23860_17_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram23_run0.bind (run row23860Orientation.signs 7 0x40b994a797a497539543904394b0))).map Grid.toRows)
private def box23860_17_gram23_run32 : Option (Grid 12) := box23860_17_gram23_run32Rows.map Grid.ofRows
private theorem box23860_17_gram23_run32_eq : (box23860_17_gram23_run0.bind (run row23860Orientation.signs 7 0x40b994a797a497539543904394b0)) = box23860_17_gram23_run32 := by decide +kernel

private theorem box23860_17_gram23_run : box23860_17_gram22_left.bind (run row23860Orientation.signs 39 0x40b994a797a497539543904394b0b96074a994a7739597a497539543904360427532743294b064b0b960324074207385945342539043604270324351405194b064b0b9603240425385b154b1b051) = box23860_17_gram23_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x40b994a797a497539543904394b0b96074a994a7739597a497539543904360427532743294b064b0b960324074207385945342539043604270324351405194b064b0b9603240425385b154b1b051 box23860_17_gram23_run0_eq (box23860_17_gram23_run32_eq)

def box23860_17_gram23 : Tree 12 := .close 39 0x40b994a797a497539543904394b0b96074a994a7739597a497539543904360427532743294b064b0b960324074207385945342539043604270324351405194b064b0b9603240425385b154b1b051
private theorem box23860_17_gram23_checked : box23860_17_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram22_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram23_run (by decide +kernel)

private def box23860_17_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram22_right.bind (run row23860Orientation.signs 32 0x974343727342743274a973b894a7b79597a497539543734294b0b96074a994a797a4975395439043604294b064b0b960742074a994a797a49753425395439043604294b064b0b9603240742074a9738597a4975342539543904360427532743294b064b0b960324074207385425390436042753270324351405194b064b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_17_gram24_run0 : Option (Grid 12) := box23860_17_gram24_run0Rows.map Grid.ofRows
private theorem box23860_17_gram24_run0_eq : (box23860_17_gram22_right.bind (run row23860Orientation.signs 32 0x974343727342743274a973b894a7b79597a497539543734294b0b96074a994a797a4975395439043604294b064b0b960742074a994a797a49753425395439043604294b064b0b9603240742074a9738597a4975342539543904360427532743294b064b0b960324074207385425390436042753270324351405194b064b0b9603240b3107385425385b154b1b051)) = box23860_17_gram24_run0 := by decide +kernel

private def box23860_17_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram24_run0.bind (run row23860Orientation.signs 32 0x974343727342743274a973b894a7b79597a497539543734294b0b96074a994a797a4975395439043604294b064b0b960742074a994a797a49753425395439043604294b064b0b9603240742074a9))).map Grid.toRows)
private def box23860_17_gram24_run32 : Option (Grid 12) := box23860_17_gram24_run32Rows.map Grid.ofRows
private theorem box23860_17_gram24_run32_eq : (box23860_17_gram24_run0.bind (run row23860Orientation.signs 32 0x974343727342743274a973b894a7b79597a497539543734294b0b96074a994a797a4975395439043604294b064b0b960742074a994a797a49753425395439043604294b064b0b9603240742074a9)) = box23860_17_gram24_run32 := by decide +kernel

private def box23860_17_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram24_run32.bind (run row23860Orientation.signs 7 0x974343727342743274a973b894a7))).map Grid.toRows)
private def box23860_17_gram24_run64 : Option (Grid 12) := box23860_17_gram24_run64Rows.map Grid.ofRows
private theorem box23860_17_gram24_run64_eq : (box23860_17_gram24_run32.bind (run row23860Orientation.signs 7 0x974343727342743274a973b894a7)) = box23860_17_gram24_run64 := by decide +kernel

private theorem box23860_17_gram24_run : box23860_17_gram22_right.bind (run row23860Orientation.signs 71 0x974343727342743274a973b894a7b79597a497539543734294b0b96074a994a797a4975395439043604294b064b0b960742074a994a797a49753425395439043604294b064b0b9603240742074a9738597a4975342539543904360427532743294b064b0b960324074207385425390436042753270324351405194b064b0b9603240b3107385425385b154b1b051) = box23860_17_gram24_run64 :=
  run_from_eq row23860Orientation.signs 32 39 0x974343727342743274a973b894a7b79597a497539543734294b0b96074a994a797a4975395439043604294b064b0b960742074a994a797a49753425395439043604294b064b0b9603240742074a9738597a4975342539543904360427532743294b064b0b960324074207385425390436042753270324351405194b064b0b9603240b3107385425385b154b1b051 box23860_17_gram24_run0_eq (run_from_eq row23860Orientation.signs 32 7 0x974343727342743274a973b894a7b79597a497539543734294b0b96074a994a797a4975395439043604294b064b0b960742074a994a797a49753425395439043604294b064b0b9603240742074a9 box23860_17_gram24_run32_eq (box23860_17_gram24_run64_eq))

def box23860_17_gram24 : Tree 12 := .close 71 0x974343727342743274a973b894a7b79597a497539543734294b0b96074a994a797a4975395439043604294b064b0b960742074a994a797a49753425395439043604294b064b0b9603240742074a9738597a4975342539543904360427532743294b064b0b960324074207385425390436042753270324351405194b064b0b9603240b3107385425385b154b1b051
private theorem box23860_17_gram24_checked : box23860_17_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram22_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram24_run (by decide +kernel)

def box23860_17_gram22 : Tree 12 := .split 22 0x9043604294b064b0b960604264b0604264b0604264b04253604232404253324042534351b051405195315310 1 11 (74329233836917) box23860_17_gram23 box23860_17_gram24
private theorem box23860_17_gram22_checked : box23860_17_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram21_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram22_run box23860_17_gram22_left_eq box23860_17_gram22_right_eq box23860_17_gram23_checked box23860_17_gram24_checked

private def box23860_17_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram21_right.bind (run row23860Orientation.signs 32 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395a5439543a2439043604294b064b0b960a395a543954394b0a39542532153a543954390436042703294b064b0b9603240a3954253a5439543604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a394604294b042539043ba41a54194b064b0b9603240945342536543a1434351b0514051953121505310))).map Grid.toRows)
private def box23860_17_gram25_run0 : Option (Grid 12) := box23860_17_gram25_run0Rows.map Grid.ofRows
private theorem box23860_17_gram25_run0_eq : (box23860_17_gram21_right.bind (run row23860Orientation.signs 32 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395a5439543a2439043604294b064b0b960a395a543954394b0a39542532153a543954390436042703294b064b0b9603240a3954253a5439543604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a394604294b042539043ba41a54194b064b0b9603240945342536543a1434351b0514051953121505310)) = box23860_17_gram25_run0 := by decide +kernel

private def box23860_17_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram25_run0.bind (run row23860Orientation.signs 32 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395a5439543a2439043604294b064b0b960a395a543954394b0a39542532153a543954390436042703294b064b0b9603240a3954253a5439543604294b064b0b960))).map Grid.toRows)
private def box23860_17_gram25_run32 : Option (Grid 12) := box23860_17_gram25_run32Rows.map Grid.ofRows
private theorem box23860_17_gram25_run32_eq : (box23860_17_gram25_run0.bind (run row23860Orientation.signs 32 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395a5439543a2439043604294b064b0b960a395a543954394b0a39542532153a543954390436042703294b064b0b9603240a3954253a5439543604294b064b0b960)) = box23860_17_gram25_run32 := by decide +kernel

private def box23860_17_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram25_run32.bind (run row23860Orientation.signs 32 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395))).map Grid.toRows)
private def box23860_17_gram25_run64 : Option (Grid 12) := box23860_17_gram25_run64Rows.map Grid.ofRows
private theorem box23860_17_gram25_run64_eq : (box23860_17_gram25_run32.bind (run row23860Orientation.signs 32 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395)) = box23860_17_gram25_run64 := by decide +kernel

private def box23860_17_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram25_run64.bind (run row23860Orientation.signs 2 0xa3956193))).map Grid.toRows)
private def box23860_17_gram25_run96 : Option (Grid 12) := box23860_17_gram25_run96Rows.map Grid.ofRows
private theorem box23860_17_gram25_run96_eq : (box23860_17_gram25_run64.bind (run row23860Orientation.signs 2 0xa3956193)) = box23860_17_gram25_run96 := by decide +kernel

private theorem box23860_17_gram25_run : box23860_17_gram21_right.bind (run row23860Orientation.signs 98 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395a5439543a2439043604294b064b0b960a395a543954394b0a39542532153a543954390436042703294b064b0b9603240a3954253a5439543604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a394604294b042539043ba41a54194b064b0b9603240945342536543a1434351b0514051953121505310) = box23860_17_gram25_run96 :=
  run_from_eq row23860Orientation.signs 32 66 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395a5439543a2439043604294b064b0b960a395a543954394b0a39542532153a543954390436042703294b064b0b9603240a3954253a5439543604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a394604294b042539043ba41a54194b064b0b9603240945342536543a1434351b0514051953121505310 box23860_17_gram25_run0_eq (run_from_eq row23860Orientation.signs 32 34 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395a5439543a2439043604294b064b0b960a395a543954394b0a39542532153a543954390436042703294b064b0b9603240a3954253a5439543604294b064b0b960 box23860_17_gram25_run32_eq (run_from_eq row23860Orientation.signs 32 2 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395 box23860_17_gram25_run64_eq (box23860_17_gram25_run96_eq)))

private def box23860_17_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram25_run96 0 0 1 11 (74329233836917) false).map Grid.toRows)
private def box23860_17_gram25_left : Option (Grid 12) := box23860_17_gram25_leftRows.map Grid.ofRows
private theorem box23860_17_gram25_left_eq : splitChild? row23860Orientation.signs box23860_17_gram25_run96 0 0 1 11 (74329233836917) false = box23860_17_gram25_left := by decide +kernel

private def box23860_17_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram25_run96 0 0 1 11 (74329233836917) true).map Grid.toRows)
private def box23860_17_gram25_right : Option (Grid 12) := box23860_17_gram25_rightRows.map Grid.ofRows
private theorem box23860_17_gram25_right_eq : splitChild? row23860Orientation.signs box23860_17_gram25_run96 0 0 1 11 (74329233836917) true = box23860_17_gram25_right := by decide +kernel

private def box23860_17_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram25_left.bind (run row23860Orientation.signs 32 0xb387b79597a473a4a39494a374a3a37275327432b78194b0b9603240712071b974a973b8b79898a597a573a5b795a395a87598b3975394534253a5439543a243904360427532813271324351405194b064b0b9603240b310a3b882a797a573a5a895a3957385a87598b34253a5439543a2439043605285b165b154b140b1b351b05194b061b0b960ba40))).map Grid.toRows)
private def box23860_17_gram26_run0 : Option (Grid 12) := box23860_17_gram26_run0Rows.map Grid.ofRows
private theorem box23860_17_gram26_run0_eq : (box23860_17_gram25_left.bind (run row23860Orientation.signs 32 0xb387b79597a473a4a39494a374a3a37275327432b78194b0b9603240712071b974a973b8b79898a597a573a5b795a395a87598b3975394534253a5439543a243904360427532813271324351405194b064b0b9603240b310a3b882a797a573a5a895a3957385a87598b34253a5439543a2439043605285b165b154b140b1b351b05194b061b0b960ba40)) = box23860_17_gram26_run0 := by decide +kernel

private def box23860_17_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram26_run0.bind (run row23860Orientation.signs 32 0xb387b79597a473a4a39494a374a3a37275327432b78194b0b9603240712071b974a973b8b79898a597a573a5b795a395a87598b3975394534253a5439543a24390436042753281327132))).map Grid.toRows)
private def box23860_17_gram26_run32 : Option (Grid 12) := box23860_17_gram26_run32Rows.map Grid.ofRows
private theorem box23860_17_gram26_run32_eq : (box23860_17_gram26_run0.bind (run row23860Orientation.signs 32 0xb387b79597a473a4a39494a374a3a37275327432b78194b0b9603240712071b974a973b8b79898a597a573a5b795a395a87598b3975394534253a5439543a24390436042753281327132)) = box23860_17_gram26_run32 := by decide +kernel

private def box23860_17_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram26_run32.bind (run row23860Orientation.signs 5 0xb387b79597a473a4a394))).map Grid.toRows)
private def box23860_17_gram26_run64 : Option (Grid 12) := box23860_17_gram26_run64Rows.map Grid.ofRows
private theorem box23860_17_gram26_run64_eq : (box23860_17_gram26_run32.bind (run row23860Orientation.signs 5 0xb387b79597a473a4a394)) = box23860_17_gram26_run64 := by decide +kernel

private theorem box23860_17_gram26_run : box23860_17_gram25_left.bind (run row23860Orientation.signs 69 0xb387b79597a473a4a39494a374a3a37275327432b78194b0b9603240712071b974a973b8b79898a597a573a5b795a395a87598b3975394534253a5439543a243904360427532813271324351405194b064b0b9603240b310a3b882a797a573a5a895a3957385a87598b34253a5439543a2439043605285b165b154b140b1b351b05194b061b0b960ba40) = box23860_17_gram26_run64 :=
  run_from_eq row23860Orientation.signs 32 37 0xb387b79597a473a4a39494a374a3a37275327432b78194b0b9603240712071b974a973b8b79898a597a573a5b795a395a87598b3975394534253a5439543a243904360427532813271324351405194b064b0b9603240b310a3b882a797a573a5a895a3957385a87598b34253a5439543a2439043605285b165b154b140b1b351b05194b061b0b960ba40 box23860_17_gram26_run0_eq (run_from_eq row23860Orientation.signs 32 5 0xb387b79597a473a4a39494a374a3a37275327432b78194b0b9603240712071b974a973b8b79898a597a573a5b795a395a87598b3975394534253a5439543a24390436042753281327132 box23860_17_gram26_run32_eq (box23860_17_gram26_run64_eq))

def box23860_17_gram26 : Tree 12 := .close 69 0xb387b79597a473a4a39494a374a3a37275327432b78194b0b9603240712071b974a973b8b79898a597a573a5b795a395a87598b3975394534253a5439543a243904360427532813271324351405194b064b0b9603240b310a3b882a797a573a5a895a3957385a87598b34253a5439543a2439043605285b165b154b140b1b351b05194b061b0b960ba40
private theorem box23860_17_gram26_checked : box23860_17_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram25_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram26_run (by decide +kernel)

private def box23860_17_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram25_right.bind (run row23860Orientation.signs 24 0x43a9a3b8a895a87598b3a54385b194b0ba90b960ba40a395a5439543a07260424351405194b064b0a24354b1b351b051))).map Grid.toRows)
private def box23860_17_gram27_run0 : Option (Grid 12) := box23860_17_gram27_run0Rows.map Grid.ofRows
private theorem box23860_17_gram27_run0_eq : (box23860_17_gram25_right.bind (run row23860Orientation.signs 24 0x43a9a3b8a895a87598b3a54385b194b0ba90b960ba40a395a5439543a07260424351405194b064b0a24354b1b351b051)) = box23860_17_gram27_run0 := by decide +kernel

private theorem box23860_17_gram27_run : box23860_17_gram25_right.bind (run row23860Orientation.signs 24 0x43a9a3b8a895a87598b3a54385b194b0ba90b960ba40a395a5439543a07260424351405194b064b0a24354b1b351b051) = box23860_17_gram27_run0 :=
  box23860_17_gram27_run0_eq

def box23860_17_gram27 : Tree 12 := .close 24 0x43a9a3b8a895a87598b3a54385b194b0ba90b960ba40a395a5439543a07260424351405194b064b0a24354b1b351b051
private theorem box23860_17_gram27_checked : box23860_17_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram25_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram27_run (by decide +kernel)

def box23860_17_gram25 : Tree 12 := .split 98 0xa3956193a54395436342604294b064b0b960a395a54395439043604294b064b0b960a395a5439543604294b064b0b960a395a54395439043a072604294b064b0b960a395a5439543a2439043604294b064b0b960a395a543954394b0a39542532153a543954390436042703294b064b0b9603240a3954253a5439543604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a394604294b042539043ba41a54194b064b0b9603240945342536543a1434351b0514051953121505310 1 11 (74329233836917) box23860_17_gram26 box23860_17_gram27
private theorem box23860_17_gram25_checked : box23860_17_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram21_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram25_run box23860_17_gram25_left_eq box23860_17_gram25_right_eq box23860_17_gram26_checked box23860_17_gram27_checked

def box23860_17_gram21 : Tree 12 := .split 5 0x634091b0b96054b1b051 0 5 (196852665661340) box23860_17_gram22 box23860_17_gram25
private theorem box23860_17_gram21_checked : box23860_17_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram20_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram21_run box23860_17_gram21_left_eq box23860_17_gram21_right_eq box23860_17_gram22_checked box23860_17_gram25_checked

private def box23860_17_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram20_right.bind (run row23860Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23860_17_gram28_run0 : Option (Grid 12) := box23860_17_gram28_run0Rows.map Grid.ofRows
private theorem box23860_17_gram28_run0_eq : (box23860_17_gram20_right.bind (run row23860Orientation.signs 2 0x405154b1)) = box23860_17_gram28_run0 := by decide +kernel

private theorem box23860_17_gram28_run : box23860_17_gram20_right.bind (run row23860Orientation.signs 2 0x405154b1) = box23860_17_gram28_run0 :=
  box23860_17_gram28_run0_eq

private def box23860_17_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram28_run0 0 0 0 5 (196852665661340) false).map Grid.toRows)
private def box23860_17_gram28_left : Option (Grid 12) := box23860_17_gram28_leftRows.map Grid.ofRows
private theorem box23860_17_gram28_left_eq : splitChild? row23860Orientation.signs box23860_17_gram28_run0 0 0 0 5 (196852665661340) false = box23860_17_gram28_left := by decide +kernel

private def box23860_17_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram28_run0 0 0 0 5 (196852665661340) true).map Grid.toRows)
private def box23860_17_gram28_right : Option (Grid 12) := box23860_17_gram28_rightRows.map Grid.ofRows
private theorem box23860_17_gram28_right_eq : splitChild? row23860Orientation.signs box23860_17_gram28_run0 0 0 0 5 (196852665661340) true = box23860_17_gram28_right := by decide +kernel

private def box23860_17_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram28_left.bind (run row23860Orientation.signs 9 0x32404253a541a14360524351405165405310))).map Grid.toRows)
private def box23860_17_gram29_run0 : Option (Grid 12) := box23860_17_gram29_run0Rows.map Grid.ofRows
private theorem box23860_17_gram29_run0_eq : (box23860_17_gram28_left.bind (run row23860Orientation.signs 9 0x32404253a541a14360524351405165405310)) = box23860_17_gram29_run0 := by decide +kernel

private theorem box23860_17_gram29_run : box23860_17_gram28_left.bind (run row23860Orientation.signs 9 0x32404253a541a14360524351405165405310) = box23860_17_gram29_run0 :=
  box23860_17_gram29_run0_eq

private def box23860_17_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram29_run0 0 0 1 11 (85785957314523) false).map Grid.toRows)
private def box23860_17_gram29_left : Option (Grid 12) := box23860_17_gram29_leftRows.map Grid.ofRows
private theorem box23860_17_gram29_left_eq : splitChild? row23860Orientation.signs box23860_17_gram29_run0 0 0 1 11 (85785957314523) false = box23860_17_gram29_left := by decide +kernel

private def box23860_17_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram29_run0 0 0 1 11 (85785957314523) true).map Grid.toRows)
private def box23860_17_gram29_right : Option (Grid 12) := box23860_17_gram29_rightRows.map Grid.ofRows
private theorem box23860_17_gram29_right_eq : splitChild? row23860Orientation.signs box23860_17_gram29_run0 0 0 1 11 (85785957314523) true = box23860_17_gram29_right := by decide +kernel

private def box23860_17_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram29_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a5439543753294b0ba90b960ba40a3b9a3b8a8957385a87598b3a5439543a0726042753294b064b0b960ba40a3957385a5439543a243a0439043a0726042753294b064b0b960a39573854253a543a243604275323240a39573854253a543954394b064b0b9603240a39460427532703243514051953194b064b091b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_17_gram30_run0 : Option (Grid 12) := box23860_17_gram30_run0Rows.map Grid.ofRows
private theorem box23860_17_gram30_run0_eq : (box23860_17_gram29_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a5439543753294b0ba90b960ba40a3b9a3b8a8957385a87598b3a5439543a0726042753294b064b0b960ba40a3957385a5439543a243a0439043a0726042753294b064b0b960a39573854253a543a243604275323240a39573854253a543954394b064b0b9603240a39460427532703243514051953194b064b091b0b9603240b3107385425385b154b1b051)) = box23860_17_gram30_run0 := by decide +kernel

private def box23860_17_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram30_run0.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a5439543753294b0ba90b960ba40a3b9a3b8a8957385a87598b3a5439543a0726042753294b064b0b960ba40a3957385a5439543a243a0439043a0726042753294b064b0b960a39573854253))).map Grid.toRows)
private def box23860_17_gram30_run32 : Option (Grid 12) := box23860_17_gram30_run32Rows.map Grid.ofRows
private theorem box23860_17_gram30_run32_eq : (box23860_17_gram30_run0.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a5439543753294b0ba90b960ba40a3b9a3b8a8957385a87598b3a5439543a0726042753294b064b0b960ba40a3957385a5439543a243a0439043a0726042753294b064b0b960a39573854253)) = box23860_17_gram30_run32 := by decide +kernel

private def box23860_17_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram30_run32.bind (run row23860Orientation.signs 11 0x43a9a3b8a895a87598b3a5439543753294b0ba90b960))).map Grid.toRows)
private def box23860_17_gram30_run64 : Option (Grid 12) := box23860_17_gram30_run64Rows.map Grid.ofRows
private theorem box23860_17_gram30_run64_eq : (box23860_17_gram30_run32.bind (run row23860Orientation.signs 11 0x43a9a3b8a895a87598b3a5439543753294b0ba90b960)) = box23860_17_gram30_run64 := by decide +kernel

private theorem box23860_17_gram30_run : box23860_17_gram29_left.bind (run row23860Orientation.signs 75 0x43a9a3b8a895a87598b3a5439543753294b0ba90b960ba40a3b9a3b8a8957385a87598b3a5439543a0726042753294b064b0b960ba40a3957385a5439543a243a0439043a0726042753294b064b0b960a39573854253a543a243604275323240a39573854253a543954394b064b0b9603240a39460427532703243514051953194b064b091b0b9603240b3107385425385b154b1b051) = box23860_17_gram30_run64 :=
  run_from_eq row23860Orientation.signs 32 43 0x43a9a3b8a895a87598b3a5439543753294b0ba90b960ba40a3b9a3b8a8957385a87598b3a5439543a0726042753294b064b0b960ba40a3957385a5439543a243a0439043a0726042753294b064b0b960a39573854253a543a243604275323240a39573854253a543954394b064b0b9603240a39460427532703243514051953194b064b091b0b9603240b3107385425385b154b1b051 box23860_17_gram30_run0_eq (run_from_eq row23860Orientation.signs 32 11 0x43a9a3b8a895a87598b3a5439543753294b0ba90b960ba40a3b9a3b8a8957385a87598b3a5439543a0726042753294b064b0b960ba40a3957385a5439543a243a0439043a0726042753294b064b0b960a39573854253 box23860_17_gram30_run32_eq (box23860_17_gram30_run64_eq))

def box23860_17_gram30 : Tree 12 := .close 75 0x43a9a3b8a895a87598b3a5439543753294b0ba90b960ba40a3b9a3b8a8957385a87598b3a5439543a0726042753294b064b0b960ba40a3957385a5439543a243a0439043a0726042753294b064b0b960a39573854253a543a243604275323240a39573854253a543954394b064b0b9603240a39460427532703243514051953194b064b091b0b9603240b3107385425385b154b1b051
private theorem box23860_17_gram30_checked : box23860_17_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram29_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram30_run (by decide +kernel)

private def box23860_17_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram29_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a5437532a3b9a3957385a5437532ba40a3957385a0727532a543a2433240a3954253a5437385a3949543703294b0324043514051953191b0b960b31085b154b1b051))).map Grid.toRows)
private def box23860_17_gram31_run0 : Option (Grid 12) := box23860_17_gram31_run0Rows.map Grid.ofRows
private theorem box23860_17_gram31_run0_eq : (box23860_17_gram29_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a5437532a3b9a3957385a5437532ba40a3957385a0727532a543a2433240a3954253a5437385a3949543703294b0324043514051953191b0b960b31085b154b1b051)) = box23860_17_gram31_run0 := by decide +kernel

private def box23860_17_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram31_run0.bind (run row23860Orientation.signs 6 0x43a9a3b8a895a87598b3a543))).map Grid.toRows)
private def box23860_17_gram31_run32 : Option (Grid 12) := box23860_17_gram31_run32Rows.map Grid.ofRows
private theorem box23860_17_gram31_run32_eq : (box23860_17_gram31_run0.bind (run row23860Orientation.signs 6 0x43a9a3b8a895a87598b3a543)) = box23860_17_gram31_run32 := by decide +kernel

private theorem box23860_17_gram31_run : box23860_17_gram29_right.bind (run row23860Orientation.signs 38 0x43a9a3b8a895a87598b3a5437532a3b9a3957385a5437532ba40a3957385a0727532a543a2433240a3954253a5437385a3949543703294b0324043514051953191b0b960b31085b154b1b051) = box23860_17_gram31_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x43a9a3b8a895a87598b3a5437532a3b9a3957385a5437532ba40a3957385a0727532a543a2433240a3954253a5437385a3949543703294b0324043514051953191b0b960b31085b154b1b051 box23860_17_gram31_run0_eq (box23860_17_gram31_run32_eq)

def box23860_17_gram31 : Tree 12 := .close 38 0x43a9a3b8a895a87598b3a5437532a3b9a3957385a5437532ba40a3957385a0727532a543a2433240a3954253a5437385a3949543703294b0324043514051953191b0b960b31085b154b1b051
private theorem box23860_17_gram31_checked : box23860_17_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram29_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram31_run (by decide +kernel)

def box23860_17_gram29 : Tree 12 := .split 9 0x32404253a541a14360524351405165405310 1 11 (85785957314523) box23860_17_gram30 box23860_17_gram31
private theorem box23860_17_gram29_checked : box23860_17_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram28_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram29_run box23860_17_gram29_left_eq box23860_17_gram29_right_eq box23860_17_gram30_checked box23860_17_gram31_checked

private def box23860_17_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram28_right.bind (run row23860Orientation.signs 7 0x32404253a541a143435140515310))).map Grid.toRows)
private def box23860_17_gram32_run0 : Option (Grid 12) := box23860_17_gram32_run0Rows.map Grid.ofRows
private theorem box23860_17_gram32_run0_eq : (box23860_17_gram28_right.bind (run row23860Orientation.signs 7 0x32404253a541a143435140515310)) = box23860_17_gram32_run0 := by decide +kernel

private theorem box23860_17_gram32_run : box23860_17_gram28_right.bind (run row23860Orientation.signs 7 0x32404253a541a143435140515310) = box23860_17_gram32_run0 :=
  box23860_17_gram32_run0_eq

private def box23860_17_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram32_run0 0 0 1 11 (85785957314523) false).map Grid.toRows)
private def box23860_17_gram32_left : Option (Grid 12) := box23860_17_gram32_leftRows.map Grid.ofRows
private theorem box23860_17_gram32_left_eq : splitChild? row23860Orientation.signs box23860_17_gram32_run0 0 0 1 11 (85785957314523) false = box23860_17_gram32_left := by decide +kernel

private def box23860_17_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram32_run0 0 0 1 11 (85785957314523) true).map Grid.toRows)
private def box23860_17_gram32_right : Option (Grid 12) := box23860_17_gram32_rightRows.map Grid.ofRows
private theorem box23860_17_gram32_right_eq : splitChild? row23860Orientation.signs box23860_17_gram32_run0 0 0 1 11 (85785957314523) true = box23860_17_gram32_right := by decide +kernel

private def box23860_17_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram32_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543ba40a395a5439543a043a03294b0b960a395a5439543a2439043604294b064b0b9603240a39494534253604243514051953194b064b091b0b9603240425385b154b1b351b051ba41))).map Grid.toRows)
private def box23860_17_gram33_run0 : Option (Grid 12) := box23860_17_gram33_run0Rows.map Grid.ofRows
private theorem box23860_17_gram33_run0_eq : (box23860_17_gram32_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543ba40a395a5439543a043a03294b0b960a395a5439543a2439043604294b064b0b9603240a39494534253604243514051953194b064b091b0b9603240425385b154b1b351b051ba41)) = box23860_17_gram33_run0 := by decide +kernel

private def box23860_17_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram33_run0.bind (run row23860Orientation.signs 10 0x43a9a3b8a895a87598b3a543ba40a395a5439543))).map Grid.toRows)
private def box23860_17_gram33_run32 : Option (Grid 12) := box23860_17_gram33_run32Rows.map Grid.ofRows
private theorem box23860_17_gram33_run32_eq : (box23860_17_gram33_run0.bind (run row23860Orientation.signs 10 0x43a9a3b8a895a87598b3a543ba40a395a5439543)) = box23860_17_gram33_run32 := by decide +kernel

private theorem box23860_17_gram33_run : box23860_17_gram32_left.bind (run row23860Orientation.signs 42 0x43a9a3b8a895a87598b3a543ba40a395a5439543a043a03294b0b960a395a5439543a2439043604294b064b0b9603240a39494534253604243514051953194b064b091b0b9603240425385b154b1b351b051ba41) = box23860_17_gram33_run32 :=
  run_from_eq row23860Orientation.signs 32 10 0x43a9a3b8a895a87598b3a543ba40a395a5439543a043a03294b0b960a395a5439543a2439043604294b064b0b9603240a39494534253604243514051953194b064b091b0b9603240425385b154b1b351b051ba41 box23860_17_gram33_run0_eq (box23860_17_gram33_run32_eq)

def box23860_17_gram33 : Tree 12 := .close 42 0x43a9a3b8a895a87598b3a543ba40a395a5439543a043a03294b0b960a395a5439543a2439043604294b064b0b9603240a39494534253604243514051953194b064b091b0b9603240425385b154b1b351b051ba41
private theorem box23860_17_gram33_checked : box23860_17_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram32_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram33_run (by decide +kernel)

private def box23860_17_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram32_right.bind (run row23860Orientation.signs 32 0x403143a9a3b8a895a87598b3a54394b0b960ba40a395a5439543a043a0726042703294b064b0b960a395a5439543a243604294b064b0b960a3954253a54395439043a372604294b064b0b96032404253a2439043a372604243514051953194b064b091b0b96032407385425385b154b140b1b351b051))).map Grid.toRows)
private def box23860_17_gram34_run0 : Option (Grid 12) := box23860_17_gram34_run0Rows.map Grid.ofRows
private theorem box23860_17_gram34_run0_eq : (box23860_17_gram32_right.bind (run row23860Orientation.signs 32 0x403143a9a3b8a895a87598b3a54394b0b960ba40a395a5439543a043a0726042703294b064b0b960a395a5439543a243604294b064b0b960a3954253a54395439043a372604294b064b0b96032404253a2439043a372604243514051953194b064b091b0b96032407385425385b154b140b1b351b051)) = box23860_17_gram34_run0 := by decide +kernel

private def box23860_17_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram34_run0.bind (run row23860Orientation.signs 27 0x403143a9a3b8a895a87598b3a54394b0b960ba40a395a5439543a043a0726042703294b064b0b960a395a5439543a243604294b064b0))).map Grid.toRows)
private def box23860_17_gram34_run32 : Option (Grid 12) := box23860_17_gram34_run32Rows.map Grid.ofRows
private theorem box23860_17_gram34_run32_eq : (box23860_17_gram34_run0.bind (run row23860Orientation.signs 27 0x403143a9a3b8a895a87598b3a54394b0b960ba40a395a5439543a043a0726042703294b064b0b960a395a5439543a243604294b064b0)) = box23860_17_gram34_run32 := by decide +kernel

private theorem box23860_17_gram34_run : box23860_17_gram32_right.bind (run row23860Orientation.signs 59 0x403143a9a3b8a895a87598b3a54394b0b960ba40a395a5439543a043a0726042703294b064b0b960a395a5439543a243604294b064b0b960a3954253a54395439043a372604294b064b0b96032404253a2439043a372604243514051953194b064b091b0b96032407385425385b154b140b1b351b051) = box23860_17_gram34_run32 :=
  run_from_eq row23860Orientation.signs 32 27 0x403143a9a3b8a895a87598b3a54394b0b960ba40a395a5439543a043a0726042703294b064b0b960a395a5439543a243604294b064b0b960a3954253a54395439043a372604294b064b0b96032404253a2439043a372604243514051953194b064b091b0b96032407385425385b154b140b1b351b051 box23860_17_gram34_run0_eq (box23860_17_gram34_run32_eq)

def box23860_17_gram34 : Tree 12 := .close 59 0x403143a9a3b8a895a87598b3a54394b0b960ba40a395a5439543a043a0726042703294b064b0b960a395a5439543a243604294b064b0b960a3954253a54395439043a372604294b064b0b96032404253a2439043a372604243514051953194b064b091b0b96032407385425385b154b140b1b351b051
private theorem box23860_17_gram34_checked : box23860_17_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram32_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram34_run (by decide +kernel)

def box23860_17_gram32 : Tree 12 := .split 7 0x32404253a541a143435140515310 1 11 (85785957314523) box23860_17_gram33 box23860_17_gram34
private theorem box23860_17_gram32_checked : box23860_17_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram28_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram32_run box23860_17_gram32_left_eq box23860_17_gram32_right_eq box23860_17_gram33_checked box23860_17_gram34_checked

def box23860_17_gram28 : Tree 12 := .split 2 0x405154b1 0 5 (196852665661340) box23860_17_gram29 box23860_17_gram32
private theorem box23860_17_gram28_checked : box23860_17_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram20_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram28_run box23860_17_gram28_left_eq box23860_17_gram28_right_eq box23860_17_gram29_checked box23860_17_gram32_checked

def box23860_17_gram20 : Tree 12 := .split 1 0x9530 1 11 (80057595575720) box23860_17_gram21 box23860_17_gram28
theorem box23860_17_gram20_checked : box23860_17_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram20_run box23860_17_gram20_left_eq box23860_17_gram20_right_eq box23860_17_gram21_checked box23860_17_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
