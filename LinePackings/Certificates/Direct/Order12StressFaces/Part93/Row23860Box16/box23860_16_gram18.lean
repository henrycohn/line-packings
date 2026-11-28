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
private def box23860_16_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram6_right.bind (run row23860Orientation.signs 1 0x9530))).map Grid.toRows)
private def box23860_16_gram18_run0 : Option (Grid 12) := box23860_16_gram18_run0Rows.map Grid.ofRows
private theorem box23860_16_gram18_run0_eq : (box23860_16_gram6_right.bind (run row23860Orientation.signs 1 0x9530)) = box23860_16_gram18_run0 := by decide +kernel

private theorem box23860_16_gram18_run : box23860_16_gram6_right.bind (run row23860Orientation.signs 1 0x9530) = box23860_16_gram18_run0 :=
  box23860_16_gram18_run0_eq

private def box23860_16_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram18_run0 0 0 1 11 (79823388875705) false).map Grid.toRows)
private def box23860_16_gram18_left : Option (Grid 12) := box23860_16_gram18_leftRows.map Grid.ofRows
private theorem box23860_16_gram18_left_eq : splitChild? row23860Orientation.signs box23860_16_gram18_run0 0 0 1 11 (79823388875705) false = box23860_16_gram18_left := by decide +kernel

private def box23860_16_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram18_run0 0 0 1 11 (79823388875705) true).map Grid.toRows)
private def box23860_16_gram18_right : Option (Grid 12) := box23860_16_gram18_rightRows.map Grid.ofRows
private theorem box23860_16_gram18_right_eq : splitChild? row23860Orientation.signs box23860_16_gram18_run0 0 0 1 11 (79823388875705) true = box23860_16_gram18_right := by decide +kernel

private def box23860_16_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram18_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_16_gram19_run0 : Option (Grid 12) := box23860_16_gram19_run0Rows.map Grid.ofRows
private theorem box23860_16_gram19_run0_eq : (box23860_16_gram18_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_16_gram19_run0 := by decide +kernel

private theorem box23860_16_gram19_run : box23860_16_gram18_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_16_gram19_run0 :=
  box23860_16_gram19_run0_eq

private def box23860_16_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram19_run0 0 0 0 5 (196662965604670) false).map Grid.toRows)
private def box23860_16_gram19_left : Option (Grid 12) := box23860_16_gram19_leftRows.map Grid.ofRows
private theorem box23860_16_gram19_left_eq : splitChild? row23860Orientation.signs box23860_16_gram19_run0 0 0 0 5 (196662965604670) false = box23860_16_gram19_left := by decide +kernel

private def box23860_16_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram19_run0 0 0 0 5 (196662965604670) true).map Grid.toRows)
private def box23860_16_gram19_right : Option (Grid 12) := box23860_16_gram19_rightRows.map Grid.ofRows
private theorem box23860_16_gram19_right_eq : splitChild? row23860Orientation.signs box23860_16_gram19_run0 0 0 0 5 (196662965604670) true = box23860_16_gram19_right := by decide +kernel

private def box23860_16_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram19_left.bind (run row23860Orientation.signs 16 0x604264b04253604232404253953164b091b0b960324042534351b05140515310))).map Grid.toRows)
private def box23860_16_gram20_run0 : Option (Grid 12) := box23860_16_gram20_run0Rows.map Grid.ofRows
private theorem box23860_16_gram20_run0_eq : (box23860_16_gram19_left.bind (run row23860Orientation.signs 16 0x604264b04253604232404253953164b091b0b960324042534351b05140515310)) = box23860_16_gram20_run0 := by decide +kernel

private theorem box23860_16_gram20_run : box23860_16_gram19_left.bind (run row23860Orientation.signs 16 0x604264b04253604232404253953164b091b0b960324042534351b05140515310) = box23860_16_gram20_run0 :=
  box23860_16_gram20_run0_eq

private def box23860_16_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram20_run0 0 0 1 11 (74064153427944) false).map Grid.toRows)
private def box23860_16_gram20_left : Option (Grid 12) := box23860_16_gram20_leftRows.map Grid.ofRows
private theorem box23860_16_gram20_left_eq : splitChild? row23860Orientation.signs box23860_16_gram20_run0 0 0 1 11 (74064153427944) false = box23860_16_gram20_left := by decide +kernel

private def box23860_16_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram20_run0 0 0 1 11 (74064153427944) true).map Grid.toRows)
private def box23860_16_gram20_right : Option (Grid 12) := box23860_16_gram20_rightRows.map Grid.ofRows
private theorem box23860_16_gram20_right_eq : splitChild? row23860Orientation.signs box23860_16_gram20_run0 0 0 1 11 (74064153427944) true = box23860_16_gram20_right := by decide +kernel

private def box23860_16_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram20_left.bind (run row23860Orientation.signs 32 0x80978096987597a47042604298b186b194b064b0b96074a994a797a46193975395439043634260427532743294b064b061b0b96032407420738598b36193945342539043604270324351405194b064b0b9603240425354b1b351b051))).map Grid.toRows)
private def box23860_16_gram21_run0 : Option (Grid 12) := box23860_16_gram21_run0Rows.map Grid.ofRows
private theorem box23860_16_gram21_run0_eq : (box23860_16_gram20_left.bind (run row23860Orientation.signs 32 0x80978096987597a47042604298b186b194b064b0b96074a994a797a46193975395439043634260427532743294b064b061b0b96032407420738598b36193945342539043604270324351405194b064b0b9603240425354b1b351b051)) = box23860_16_gram21_run0 := by decide +kernel

private def box23860_16_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram21_run0.bind (run row23860Orientation.signs 14 0x80978096987597a47042604298b186b194b064b0b96074a994a797a4))).map Grid.toRows)
private def box23860_16_gram21_run32 : Option (Grid 12) := box23860_16_gram21_run32Rows.map Grid.ofRows
private theorem box23860_16_gram21_run32_eq : (box23860_16_gram21_run0.bind (run row23860Orientation.signs 14 0x80978096987597a47042604298b186b194b064b0b96074a994a797a4)) = box23860_16_gram21_run32 := by decide +kernel

private theorem box23860_16_gram21_run : box23860_16_gram20_left.bind (run row23860Orientation.signs 46 0x80978096987597a47042604298b186b194b064b0b96074a994a797a46193975395439043634260427532743294b064b061b0b96032407420738598b36193945342539043604270324351405194b064b0b9603240425354b1b351b051) = box23860_16_gram21_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0x80978096987597a47042604298b186b194b064b0b96074a994a797a46193975395439043634260427532743294b064b061b0b96032407420738598b36193945342539043604270324351405194b064b0b9603240425354b1b351b051 box23860_16_gram21_run0_eq (box23860_16_gram21_run32_eq)

def box23860_16_gram21 : Tree 12 := .close 46 0x80978096987597a47042604298b186b194b064b0b96074a994a797a46193975395439043634260427532743294b064b061b0b96032407420738598b36193945342539043604270324351405194b064b0b9603240425354b1b351b051
private theorem box23860_16_gram21_checked : box23860_16_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram21_run (by decide +kernel)

private def box23860_16_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram20_right.bind (run row23860Orientation.signs 32 0xb387b795739575b497a4b78395437342753294b0b96074a973b894a7b79597a49753954390436042753294b064b0b960742074a994a7738597a4975342539543904360427532743294b064b0b960324074207385425390436042753270324351405194b064b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_16_gram22_run0 : Option (Grid 12) := box23860_16_gram22_run0Rows.map Grid.ofRows
private theorem box23860_16_gram22_run0_eq : (box23860_16_gram20_right.bind (run row23860Orientation.signs 32 0xb387b795739575b497a4b78395437342753294b0b96074a973b894a7b79597a49753954390436042753294b064b0b960742074a994a7738597a4975342539543904360427532743294b064b0b960324074207385425390436042753270324351405194b064b0b9603240b3107385425385b154b1b051)) = box23860_16_gram22_run0 := by decide +kernel

private def box23860_16_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram22_run0.bind (run row23860Orientation.signs 27 0xb387b795739575b497a4b78395437342753294b0b96074a973b894a7b79597a49753954390436042753294b064b0b960742074a994a7))).map Grid.toRows)
private def box23860_16_gram22_run32 : Option (Grid 12) := box23860_16_gram22_run32Rows.map Grid.ofRows
private theorem box23860_16_gram22_run32_eq : (box23860_16_gram22_run0.bind (run row23860Orientation.signs 27 0xb387b795739575b497a4b78395437342753294b0b96074a973b894a7b79597a49753954390436042753294b064b0b960742074a994a7)) = box23860_16_gram22_run32 := by decide +kernel

private theorem box23860_16_gram22_run : box23860_16_gram20_right.bind (run row23860Orientation.signs 59 0xb387b795739575b497a4b78395437342753294b0b96074a973b894a7b79597a49753954390436042753294b064b0b960742074a994a7738597a4975342539543904360427532743294b064b0b960324074207385425390436042753270324351405194b064b0b9603240b3107385425385b154b1b051) = box23860_16_gram22_run32 :=
  run_from_eq row23860Orientation.signs 32 27 0xb387b795739575b497a4b78395437342753294b0b96074a973b894a7b79597a49753954390436042753294b064b0b960742074a994a7738597a4975342539543904360427532743294b064b0b960324074207385425390436042753270324351405194b064b0b9603240b3107385425385b154b1b051 box23860_16_gram22_run0_eq (box23860_16_gram22_run32_eq)

def box23860_16_gram22 : Tree 12 := .close 59 0xb387b795739575b497a4b78395437342753294b0b96074a973b894a7b79597a49753954390436042753294b064b0b960742074a994a7738597a4975342539543904360427532743294b064b0b960324074207385425390436042753270324351405194b064b0b9603240b3107385425385b154b1b051
private theorem box23860_16_gram22_checked : box23860_16_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram20_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram22_run (by decide +kernel)

def box23860_16_gram20 : Tree 12 := .split 16 0x604264b04253604232404253953164b091b0b960324042534351b05140515310 1 11 (74064153427944) box23860_16_gram21 box23860_16_gram22
private theorem box23860_16_gram20_checked : box23860_16_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram19_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram20_run box23860_16_gram20_left_eq box23860_16_gram20_right_eq box23860_16_gram21_checked box23860_16_gram22_checked

private def box23860_16_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram19_right.bind (run row23860Orientation.signs 32 0xa395a543a243a072a395a543a243a395a543a395a543a395a543a3957385a543954394b0b96090436042ba4194b064b0b960604264b0a39442536042703294b0b9603240425390436042a541953194b064b091b0b960324094534253a1434351b051405195305310))).map Grid.toRows)
private def box23860_16_gram23_run0 : Option (Grid 12) := box23860_16_gram23_run0Rows.map Grid.ofRows
private theorem box23860_16_gram23_run0_eq : (box23860_16_gram19_right.bind (run row23860Orientation.signs 32 0xa395a543a243a072a395a543a243a395a543a395a543a395a543a3957385a543954394b0b96090436042ba4194b064b0b960604264b0a39442536042703294b0b9603240425390436042a541953194b064b091b0b960324094534253a1434351b051405195305310)) = box23860_16_gram23_run0 := by decide +kernel

private def box23860_16_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram23_run0.bind (run row23860Orientation.signs 20 0xa395a543a243a072a395a543a243a395a543a395a543a395a543a3957385a543954394b0b9609043))).map Grid.toRows)
private def box23860_16_gram23_run32 : Option (Grid 12) := box23860_16_gram23_run32Rows.map Grid.ofRows
private theorem box23860_16_gram23_run32_eq : (box23860_16_gram23_run0.bind (run row23860Orientation.signs 20 0xa395a543a243a072a395a543a243a395a543a395a543a395a543a3957385a543954394b0b9609043)) = box23860_16_gram23_run32 := by decide +kernel

private theorem box23860_16_gram23_run : box23860_16_gram19_right.bind (run row23860Orientation.signs 52 0xa395a543a243a072a395a543a243a395a543a395a543a395a543a3957385a543954394b0b96090436042ba4194b064b0b960604264b0a39442536042703294b0b9603240425390436042a541953194b064b091b0b960324094534253a1434351b051405195305310) = box23860_16_gram23_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0xa395a543a243a072a395a543a243a395a543a395a543a395a543a3957385a543954394b0b96090436042ba4194b064b0b960604264b0a39442536042703294b0b9603240425390436042a541953194b064b091b0b960324094534253a1434351b051405195305310 box23860_16_gram23_run0_eq (box23860_16_gram23_run32_eq)

private def box23860_16_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram23_run32 0 0 1 11 (74064153427944) false).map Grid.toRows)
private def box23860_16_gram23_left : Option (Grid 12) := box23860_16_gram23_leftRows.map Grid.ofRows
private theorem box23860_16_gram23_left_eq : splitChild? row23860Orientation.signs box23860_16_gram23_run32 0 0 1 11 (74064153427944) false = box23860_16_gram23_left := by decide +kernel

private def box23860_16_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram23_run32 0 0 1 11 (74064153427944) true).map Grid.toRows)
private def box23860_16_gram23_right : Option (Grid 12) := box23860_16_gram23_rightRows.map Grid.ofRows
private theorem box23860_16_gram23_right_eq : splitChild? row23860Orientation.signs box23860_16_gram23_run32 0 0 1 11 (74064153427944) true = box23860_16_gram23_right := by decide +kernel

private def box23860_16_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram23_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a87585b4a5438432435194b0ba90b960ba403240a0b9a3b882a7a895a395a87598b34253a5439543a2439043a072703285b154b140b1b351b051ba40))).map Grid.toRows)
private def box23860_16_gram24_run0 : Option (Grid 12) := box23860_16_gram24_run0Rows.map Grid.ofRows
private theorem box23860_16_gram24_run0_eq : (box23860_16_gram23_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a87585b4a5438432435194b0ba90b960ba403240a0b9a3b882a7a895a395a87598b34253a5439543a2439043a072703285b154b140b1b351b051ba40)) = box23860_16_gram24_run0 := by decide +kernel

private theorem box23860_16_gram24_run : box23860_16_gram23_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a87585b4a5438432435194b0ba90b960ba403240a0b9a3b882a7a895a395a87598b34253a5439543a2439043a072703285b154b140b1b351b051ba40) = box23860_16_gram24_run0 :=
  box23860_16_gram24_run0_eq

def box23860_16_gram24 : Tree 12 := .close 32 0x43a9a3b8a87585b4a5438432435194b0ba90b960ba403240a0b9a3b882a7a895a395a87598b34253a5439543a2439043a072703285b154b140b1b351b051ba40
private theorem box23860_16_gram24_checked : box23860_16_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram23_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram24_run (by decide +kernel)

private def box23860_16_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram23_right.bind (run row23860Orientation.signs 20 0x43a9a3b8a895a87598b3a543435194b0ba90b960ba40a395a5439543a072703285b154b1b351b051))).map Grid.toRows)
private def box23860_16_gram25_run0 : Option (Grid 12) := box23860_16_gram25_run0Rows.map Grid.ofRows
private theorem box23860_16_gram25_run0_eq : (box23860_16_gram23_right.bind (run row23860Orientation.signs 20 0x43a9a3b8a895a87598b3a543435194b0ba90b960ba40a395a5439543a072703285b154b1b351b051)) = box23860_16_gram25_run0 := by decide +kernel

private theorem box23860_16_gram25_run : box23860_16_gram23_right.bind (run row23860Orientation.signs 20 0x43a9a3b8a895a87598b3a543435194b0ba90b960ba40a395a5439543a072703285b154b1b351b051) = box23860_16_gram25_run0 :=
  box23860_16_gram25_run0_eq

def box23860_16_gram25 : Tree 12 := .close 20 0x43a9a3b8a895a87598b3a543435194b0ba90b960ba40a395a5439543a072703285b154b1b351b051
private theorem box23860_16_gram25_checked : box23860_16_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram23_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram25_run (by decide +kernel)

def box23860_16_gram23 : Tree 12 := .split 52 0xa395a543a243a072a395a543a243a395a543a395a543a395a543a3957385a543954394b0b96090436042ba4194b064b0b960604264b0a39442536042703294b0b9603240425390436042a541953194b064b091b0b960324094534253a1434351b051405195305310 1 11 (74064153427944) box23860_16_gram24 box23860_16_gram25
private theorem box23860_16_gram23_checked : box23860_16_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram19_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram23_run box23860_16_gram23_left_eq box23860_16_gram23_right_eq box23860_16_gram24_checked box23860_16_gram25_checked

def box23860_16_gram19 : Tree 12 := .split 1 0x54b1 0 5 (196662965604670) box23860_16_gram20 box23860_16_gram23
private theorem box23860_16_gram19_checked : box23860_16_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram18_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram19_run box23860_16_gram19_left_eq box23860_16_gram19_right_eq box23860_16_gram20_checked box23860_16_gram23_checked

private def box23860_16_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram18_right.bind (run row23860Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23860_16_gram26_run0 : Option (Grid 12) := box23860_16_gram26_run0Rows.map Grid.ofRows
private theorem box23860_16_gram26_run0_eq : (box23860_16_gram18_right.bind (run row23860Orientation.signs 2 0x405154b1)) = box23860_16_gram26_run0 := by decide +kernel

private theorem box23860_16_gram26_run : box23860_16_gram18_right.bind (run row23860Orientation.signs 2 0x405154b1) = box23860_16_gram26_run0 :=
  box23860_16_gram26_run0_eq

private def box23860_16_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram26_run0 0 0 0 5 (196662965604670) false).map Grid.toRows)
private def box23860_16_gram26_left : Option (Grid 12) := box23860_16_gram26_leftRows.map Grid.ofRows
private theorem box23860_16_gram26_left_eq : splitChild? row23860Orientation.signs box23860_16_gram26_run0 0 0 0 5 (196662965604670) false = box23860_16_gram26_left := by decide +kernel

private def box23860_16_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram26_run0 0 0 0 5 (196662965604670) true).map Grid.toRows)
private def box23860_16_gram26_right : Option (Grid 12) := box23860_16_gram26_rightRows.map Grid.ofRows
private theorem box23860_16_gram26_right_eq : splitChild? row23860Orientation.signs box23860_16_gram26_run0 0 0 0 5 (196662965604670) true = box23860_16_gram26_right := by decide +kernel

private def box23860_16_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram26_left.bind (run row23860Orientation.signs 11 0x32404253a5413210a143605243514051215065405310))).map Grid.toRows)
private def box23860_16_gram27_run0 : Option (Grid 12) := box23860_16_gram27_run0Rows.map Grid.ofRows
private theorem box23860_16_gram27_run0_eq : (box23860_16_gram26_left.bind (run row23860Orientation.signs 11 0x32404253a5413210a143605243514051215065405310)) = box23860_16_gram27_run0 := by decide +kernel

private theorem box23860_16_gram27_run : box23860_16_gram26_left.bind (run row23860Orientation.signs 11 0x32404253a5413210a143605243514051215065405310) = box23860_16_gram27_run0 :=
  box23860_16_gram27_run0_eq

private def box23860_16_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram27_run0 0 0 1 11 (85582624323466) false).map Grid.toRows)
private def box23860_16_gram27_left : Option (Grid 12) := box23860_16_gram27_leftRows.map Grid.ofRows
private theorem box23860_16_gram27_left_eq : splitChild? row23860Orientation.signs box23860_16_gram27_run0 0 0 1 11 (85582624323466) false = box23860_16_gram27_left := by decide +kernel

private def box23860_16_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram27_run0 0 0 1 11 (85582624323466) true).map Grid.toRows)
private def box23860_16_gram27_right : Option (Grid 12) := box23860_16_gram27_rightRows.map Grid.ofRows
private theorem box23860_16_gram27_right_eq : splitChild? row23860Orientation.signs box23860_16_gram27_run0 0 0 1 11 (85582624323466) true = box23860_16_gram27_right := by decide +kernel

private def box23860_16_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram27_left.bind (run row23860Orientation.signs 32 0x92644273924343727342734074a994a797a4975395437042753294b064b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4975342539543904360427532743294b064b0b9603240742073854253904360427532703243514051953194b064b091b0b96032407385425385b154b1b051))).map Grid.toRows)
private def box23860_16_gram28_run0 : Option (Grid 12) := box23860_16_gram28_run0Rows.map Grid.ofRows
private theorem box23860_16_gram28_run0_eq : (box23860_16_gram27_left.bind (run row23860Orientation.signs 32 0x92644273924343727342734074a994a797a4975395437042753294b064b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4975342539543904360427532743294b064b0b9603240742073854253904360427532703243514051953194b064b091b0b96032407385425385b154b1b051)) = box23860_16_gram28_run0 := by decide +kernel

private def box23860_16_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram28_run0.bind (run row23860Orientation.signs 31 0x92644273924343727342734074a994a797a4975395437042753294b064b0b96074a994a7738597a49753954390436042753294b064b0b960742074a97385))).map Grid.toRows)
private def box23860_16_gram28_run32 : Option (Grid 12) := box23860_16_gram28_run32Rows.map Grid.ofRows
private theorem box23860_16_gram28_run32_eq : (box23860_16_gram28_run0.bind (run row23860Orientation.signs 31 0x92644273924343727342734074a994a797a4975395437042753294b064b0b96074a994a7738597a49753954390436042753294b064b0b960742074a97385)) = box23860_16_gram28_run32 := by decide +kernel

private theorem box23860_16_gram28_run : box23860_16_gram27_left.bind (run row23860Orientation.signs 63 0x92644273924343727342734074a994a797a4975395437042753294b064b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4975342539543904360427532743294b064b0b9603240742073854253904360427532703243514051953194b064b091b0b96032407385425385b154b1b051) = box23860_16_gram28_run32 :=
  run_from_eq row23860Orientation.signs 32 31 0x92644273924343727342734074a994a797a4975395437042753294b064b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4975342539543904360427532743294b064b0b9603240742073854253904360427532703243514051953194b064b091b0b96032407385425385b154b1b051 box23860_16_gram28_run0_eq (box23860_16_gram28_run32_eq)

def box23860_16_gram28 : Tree 12 := .close 63 0x92644273924343727342734074a994a797a4975395437042753294b064b0b96074a994a7738597a49753954390436042753294b064b0b960742074a9738597a4975342539543904360427532743294b064b0b9603240742073854253904360427532703243514051953194b064b091b0b96032407385425385b154b1b051
private theorem box23860_16_gram28_checked : box23860_16_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram27_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram28_run (by decide +kernel)

private def box23860_16_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram27_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5437532ba90ba403240a3957385a375a543a0727532a395a543a243a39573854253a543a395a54395437532703294b032407385a39498b343514051953194b091b0b96085b154b1b351b051))).map Grid.toRows)
private def box23860_16_gram29_run0 : Option (Grid 12) := box23860_16_gram29_run0Rows.map Grid.ofRows
private theorem box23860_16_gram29_run0_eq : (box23860_16_gram27_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5437532ba90ba403240a3957385a375a543a0727532a395a543a243a39573854253a543a395a54395437532703294b032407385a39498b343514051953194b091b0b96085b154b1b351b051)) = box23860_16_gram29_run0 := by decide +kernel

private def box23860_16_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram29_run0.bind (run row23860Orientation.signs 10 0x43a9a3b8a895a875a5437532ba90ba403240a395))).map Grid.toRows)
private def box23860_16_gram29_run32 : Option (Grid 12) := box23860_16_gram29_run32Rows.map Grid.ofRows
private theorem box23860_16_gram29_run32_eq : (box23860_16_gram29_run0.bind (run row23860Orientation.signs 10 0x43a9a3b8a895a875a5437532ba90ba403240a395)) = box23860_16_gram29_run32 := by decide +kernel

private theorem box23860_16_gram29_run : box23860_16_gram27_right.bind (run row23860Orientation.signs 42 0x43a9a3b8a895a875a5437532ba90ba403240a3957385a375a543a0727532a395a543a243a39573854253a543a395a54395437532703294b032407385a39498b343514051953194b091b0b96085b154b1b351b051) = box23860_16_gram29_run32 :=
  run_from_eq row23860Orientation.signs 32 10 0x43a9a3b8a895a875a5437532ba90ba403240a3957385a375a543a0727532a395a543a243a39573854253a543a395a54395437532703294b032407385a39498b343514051953194b091b0b96085b154b1b351b051 box23860_16_gram29_run0_eq (box23860_16_gram29_run32_eq)

def box23860_16_gram29 : Tree 12 := .close 42 0x43a9a3b8a895a875a5437532ba90ba403240a3957385a375a543a0727532a395a543a243a39573854253a543a395a54395437532703294b032407385a39498b343514051953194b091b0b96085b154b1b351b051
private theorem box23860_16_gram29_checked : box23860_16_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram27_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram29_run (by decide +kernel)

def box23860_16_gram27 : Tree 12 := .split 11 0x32404253a5413210a143605243514051215065405310 1 11 (85582624323466) box23860_16_gram28 box23860_16_gram29
private theorem box23860_16_gram27_checked : box23860_16_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram26_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram27_run box23860_16_gram27_left_eq box23860_16_gram27_right_eq box23860_16_gram28_checked box23860_16_gram29_checked

private def box23860_16_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram26_right.bind (run row23860Orientation.signs 7 0xa54132404253a143435140515310))).map Grid.toRows)
private def box23860_16_gram30_run0 : Option (Grid 12) := box23860_16_gram30_run0Rows.map Grid.ofRows
private theorem box23860_16_gram30_run0_eq : (box23860_16_gram26_right.bind (run row23860Orientation.signs 7 0xa54132404253a143435140515310)) = box23860_16_gram30_run0 := by decide +kernel

private theorem box23860_16_gram30_run : box23860_16_gram26_right.bind (run row23860Orientation.signs 7 0xa54132404253a143435140515310) = box23860_16_gram30_run0 :=
  box23860_16_gram30_run0_eq

private def box23860_16_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram30_run0 0 0 1 11 (85582624323466) false).map Grid.toRows)
private def box23860_16_gram30_left : Option (Grid 12) := box23860_16_gram30_leftRows.map Grid.ofRows
private theorem box23860_16_gram30_left_eq : splitChild? row23860Orientation.signs box23860_16_gram30_run0 0 0 1 11 (85582624323466) false = box23860_16_gram30_left := by decide +kernel

private def box23860_16_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram30_run0 0 0 1 11 (85582624323466) true).map Grid.toRows)
private def box23860_16_gram30_right : Option (Grid 12) := box23860_16_gram30_rightRows.map Grid.ofRows
private theorem box23860_16_gram30_right_eq : splitChild? row23860Orientation.signs box23860_16_gram30_run0 0 0 1 11 (85582624323466) true = box23860_16_gram30_right := by decide +kernel

private def box23860_16_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram30_left.bind (run row23860Orientation.signs 32 0xa098a0b798a7ba97a8978097b987a895b795a875987580b497a4a094ba7498b3b7839753a5439543734270427532843294b0b960b94074a994a782a797a573a5a895b795a3959753a5439543a2439043a0726042753294b064b0b960742074a9a395738597a497534253a5439543a2439043604275327432703294b064b0b960324074207385a39498b39453425390436042703243514051953194b064b091b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_16_gram31_run0 : Option (Grid 12) := box23860_16_gram31_run0Rows.map Grid.ofRows
private theorem box23860_16_gram31_run0_eq : (box23860_16_gram30_left.bind (run row23860Orientation.signs 32 0xa098a0b798a7ba97a8978097b987a895b795a875987580b497a4a094ba7498b3b7839753a5439543734270427532843294b0b960b94074a994a782a797a573a5a895b795a3959753a5439543a2439043a0726042753294b064b0b960742074a9a395738597a497534253a5439543a2439043604275327432703294b064b0b960324074207385a39498b39453425390436042703243514051953194b064b091b0b9603240425385b154b1b351b051)) = box23860_16_gram31_run0 := by decide +kernel

private def box23860_16_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram31_run0.bind (run row23860Orientation.signs 32 0xa098a0b798a7ba97a8978097b987a895b795a875987580b497a4a094ba7498b3b7839753a5439543734270427532843294b0b960b94074a994a782a797a573a5a895b795a3959753a5439543a2439043a0726042753294b064b0b960742074a9a395738597a497534253a5439543))).map Grid.toRows)
private def box23860_16_gram31_run32 : Option (Grid 12) := box23860_16_gram31_run32Rows.map Grid.ofRows
private theorem box23860_16_gram31_run32_eq : (box23860_16_gram31_run0.bind (run row23860Orientation.signs 32 0xa098a0b798a7ba97a8978097b987a895b795a875987580b497a4a094ba7498b3b7839753a5439543734270427532843294b0b960b94074a994a782a797a573a5a895b795a3959753a5439543a2439043a0726042753294b064b0b960742074a9a395738597a497534253a5439543)) = box23860_16_gram31_run32 := by decide +kernel

private def box23860_16_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram31_run32.bind (run row23860Orientation.signs 23 0xa098a0b798a7ba97a8978097b987a895b795a875987580b497a4a094ba7498b3b7839753a5439543734270427532))).map Grid.toRows)
private def box23860_16_gram31_run64 : Option (Grid 12) := box23860_16_gram31_run64Rows.map Grid.ofRows
private theorem box23860_16_gram31_run64_eq : (box23860_16_gram31_run32.bind (run row23860Orientation.signs 23 0xa098a0b798a7ba97a8978097b987a895b795a875987580b497a4a094ba7498b3b7839753a5439543734270427532)) = box23860_16_gram31_run64 := by decide +kernel

private theorem box23860_16_gram31_run : box23860_16_gram30_left.bind (run row23860Orientation.signs 87 0xa098a0b798a7ba97a8978097b987a895b795a875987580b497a4a094ba7498b3b7839753a5439543734270427532843294b0b960b94074a994a782a797a573a5a895b795a3959753a5439543a2439043a0726042753294b064b0b960742074a9a395738597a497534253a5439543a2439043604275327432703294b064b0b960324074207385a39498b39453425390436042703243514051953194b064b091b0b9603240425385b154b1b351b051) = box23860_16_gram31_run64 :=
  run_from_eq row23860Orientation.signs 32 55 0xa098a0b798a7ba97a8978097b987a895b795a875987580b497a4a094ba7498b3b7839753a5439543734270427532843294b0b960b94074a994a782a797a573a5a895b795a3959753a5439543a2439043a0726042753294b064b0b960742074a9a395738597a497534253a5439543a2439043604275327432703294b064b0b960324074207385a39498b39453425390436042703243514051953194b064b091b0b9603240425385b154b1b351b051 box23860_16_gram31_run0_eq (run_from_eq row23860Orientation.signs 32 23 0xa098a0b798a7ba97a8978097b987a895b795a875987580b497a4a094ba7498b3b7839753a5439543734270427532843294b0b960b94074a994a782a797a573a5a895b795a3959753a5439543a2439043a0726042753294b064b0b960742074a9a395738597a497534253a5439543 box23860_16_gram31_run32_eq (box23860_16_gram31_run64_eq))

def box23860_16_gram31 : Tree 12 := .close 87 0xa098a0b798a7ba97a8978097b987a895b795a875987580b497a4a094ba7498b3b7839753a5439543734270427532843294b0b960b94074a994a782a797a573a5a895b795a3959753a5439543a2439043a0726042753294b064b0b960742074a9a395738597a497534253a5439543a2439043604275327432703294b064b0b960324074207385a39498b39453425390436042703243514051953194b064b091b0b9603240425385b154b1b351b051
private theorem box23860_16_gram31_checked : box23860_16_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram30_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram31_run (by decide +kernel)

private def box23860_16_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram30_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543954394b0b960ba40a395a09498b3a543a0439043a0726042a032a395a5439543a24394b064b0b960a395a3944253a54395436042703294b064b03240a394425390434351405194b0b96085b154b140b1b351b051))).map Grid.toRows)
private def box23860_16_gram32_run0 : Option (Grid 12) := box23860_16_gram32_run0Rows.map Grid.ofRows
private theorem box23860_16_gram32_run0_eq : (box23860_16_gram30_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543954394b0b960ba40a395a09498b3a543a0439043a0726042a032a395a5439543a24394b064b0b960a395a3944253a54395436042703294b064b03240a394425390434351405194b0b96085b154b140b1b351b051)) = box23860_16_gram32_run0 := by decide +kernel

private def box23860_16_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram32_run0.bind (run row23860Orientation.signs 15 0x43a9a3b8a895a875a543954394b0b960ba40a395a09498b3a543a0439043))).map Grid.toRows)
private def box23860_16_gram32_run32 : Option (Grid 12) := box23860_16_gram32_run32Rows.map Grid.ofRows
private theorem box23860_16_gram32_run32_eq : (box23860_16_gram32_run0.bind (run row23860Orientation.signs 15 0x43a9a3b8a895a875a543954394b0b960ba40a395a09498b3a543a0439043)) = box23860_16_gram32_run32 := by decide +kernel

private theorem box23860_16_gram32_run : box23860_16_gram30_right.bind (run row23860Orientation.signs 47 0x43a9a3b8a895a875a543954394b0b960ba40a395a09498b3a543a0439043a0726042a032a395a5439543a24394b064b0b960a395a3944253a54395436042703294b064b03240a394425390434351405194b0b96085b154b140b1b351b051) = box23860_16_gram32_run32 :=
  run_from_eq row23860Orientation.signs 32 15 0x43a9a3b8a895a875a543954394b0b960ba40a395a09498b3a543a0439043a0726042a032a395a5439543a24394b064b0b960a395a3944253a54395436042703294b064b03240a394425390434351405194b0b96085b154b140b1b351b051 box23860_16_gram32_run0_eq (box23860_16_gram32_run32_eq)

def box23860_16_gram32 : Tree 12 := .close 47 0x43a9a3b8a895a875a543954394b0b960ba40a395a09498b3a543a0439043a0726042a032a395a5439543a24394b064b0b960a395a3944253a54395436042703294b064b03240a394425390434351405194b0b96085b154b140b1b351b051
private theorem box23860_16_gram32_checked : box23860_16_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram30_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram32_run (by decide +kernel)

def box23860_16_gram30 : Tree 12 := .split 7 0xa54132404253a143435140515310 1 11 (85582624323466) box23860_16_gram31 box23860_16_gram32
private theorem box23860_16_gram30_checked : box23860_16_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram26_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram30_run box23860_16_gram30_left_eq box23860_16_gram30_right_eq box23860_16_gram31_checked box23860_16_gram32_checked

def box23860_16_gram26 : Tree 12 := .split 2 0x405154b1 0 5 (196662965604670) box23860_16_gram27 box23860_16_gram30
private theorem box23860_16_gram26_checked : box23860_16_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram18_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram26_run box23860_16_gram26_left_eq box23860_16_gram26_right_eq box23860_16_gram27_checked box23860_16_gram30_checked

def box23860_16_gram18 : Tree 12 := .split 1 0x9530 1 11 (79823388875705) box23860_16_gram19 box23860_16_gram26
theorem box23860_16_gram18_checked : box23860_16_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram18_run box23860_16_gram18_left_eq box23860_16_gram18_right_eq box23860_16_gram19_checked box23860_16_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
