module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram104_right.bind (run row36647Orientation.signs 3 0x21a6a2656152))).map Grid.toRows)
private def box36647_12_gram110_run0 : Option (Grid 11) := box36647_12_gram110_run0Rows.map Grid.ofRows
private theorem box36647_12_gram110_run0_eq : (box36647_12_gram104_right.bind (run row36647Orientation.signs 3 0x21a6a2656152)) = box36647_12_gram110_run0 := by decide +kernel

private theorem box36647_12_gram110_run : box36647_12_gram104_right.bind (run row36647Orientation.signs 3 0x21a6a2656152) = box36647_12_gram110_run0 :=
  box36647_12_gram110_run0_eq

private def box36647_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram110_run0 0 0 4 5 (25825980293135) false).map Grid.toRows)
private def box36647_12_gram110_left : Option (Grid 11) := box36647_12_gram110_leftRows.map Grid.ofRows
private theorem box36647_12_gram110_left_eq : splitChild? row36647Orientation.signs box36647_12_gram110_run0 0 0 4 5 (25825980293135) false = box36647_12_gram110_left := by decide +kernel

private def box36647_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram110_run0 0 0 4 5 (25825980293135) true).map Grid.toRows)
private def box36647_12_gram110_right : Option (Grid 11) := box36647_12_gram110_rightRows.map Grid.ofRows
private theorem box36647_12_gram110_right_eq : splitChild? row36647Orientation.signs box36647_12_gram110_run0 0 0 4 5 (25825980293135) true = box36647_12_gram110_right := by decide +kernel

private def box36647_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram110_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_12_gram111_run0 : Option (Grid 11) := box36647_12_gram111_run0Rows.map Grid.ofRows
private theorem box36647_12_gram111_run0_eq : (box36647_12_gram110_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_12_gram111_run0 := by decide +kernel

private theorem box36647_12_gram111_run : box36647_12_gram110_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_12_gram111_run0 :=
  box36647_12_gram111_run0_eq

private def box36647_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram111_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram111_left : Option (Grid 11) := box36647_12_gram111_leftRows.map Grid.ofRows
private theorem box36647_12_gram111_left_eq : splitChild? row36647Orientation.signs box36647_12_gram111_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram111_left := by decide +kernel

private def box36647_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram111_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram111_right : Option (Grid 11) := box36647_12_gram111_rightRows.map Grid.ofRows
private theorem box36647_12_gram111_right_eq : splitChild? row36647Orientation.signs box36647_12_gram111_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram111_right := by decide +kernel

private def box36647_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram111_left.bind (run row36647Orientation.signs 2 0x98646194))).map Grid.toRows)
private def box36647_12_gram112_run0 : Option (Grid 11) := box36647_12_gram112_run0Rows.map Grid.ofRows
private theorem box36647_12_gram112_run0_eq : (box36647_12_gram111_left.bind (run row36647Orientation.signs 2 0x98646194)) = box36647_12_gram112_run0 := by decide +kernel

private theorem box36647_12_gram112_run : box36647_12_gram111_left.bind (run row36647Orientation.signs 2 0x98646194) = box36647_12_gram112_run0 :=
  box36647_12_gram112_run0_eq

private def box36647_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram112_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram112_left : Option (Grid 11) := box36647_12_gram112_leftRows.map Grid.ofRows
private theorem box36647_12_gram112_left_eq : splitChild? row36647Orientation.signs box36647_12_gram112_run0 0 0 5 6 (75534551577465) false = box36647_12_gram112_left := by decide +kernel

private def box36647_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram112_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram112_right : Option (Grid 11) := box36647_12_gram112_rightRows.map Grid.ofRows
private theorem box36647_12_gram112_right_eq : splitChild? row36647Orientation.signs box36647_12_gram112_run0 0 0 5 6 (75534551577465) true = box36647_12_gram112_right := by decide +kernel

private def box36647_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram112_left.bind (run row36647Orientation.signs 8 0x86a18164502186a582a5a26521658194856491646152))).map Grid.toRows)
private def box36647_12_gram113_run0 : Option (Grid 11) := box36647_12_gram113_run0Rows.map Grid.ofRows
private theorem box36647_12_gram113_run0_eq : (box36647_12_gram112_left.bind (run row36647Orientation.signs 8 0x86a18164502186a582a5a26521658194856491646152)) = box36647_12_gram113_run0 := by decide +kernel

private def box36647_12_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram113_run0.bind (run row36647Orientation.signs 3 0x86a181645021))).map Grid.toRows)
private def box36647_12_gram113_run8 : Option (Grid 11) := box36647_12_gram113_run8Rows.map Grid.ofRows
private theorem box36647_12_gram113_run8_eq : (box36647_12_gram113_run0.bind (run row36647Orientation.signs 3 0x86a181645021)) = box36647_12_gram113_run8 := by decide +kernel

private theorem box36647_12_gram113_run : box36647_12_gram112_left.bind (run row36647Orientation.signs 11 0x86a18164502186a582a5a26521658194856491646152) = box36647_12_gram113_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x86a18164502186a582a5a26521658194856491646152 box36647_12_gram113_run0_eq (box36647_12_gram113_run8_eq)

private def box36647_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram113_run8 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram113_left : Option (Grid 11) := box36647_12_gram113_leftRows.map Grid.ofRows
private theorem box36647_12_gram113_left_eq : splitChild? row36647Orientation.signs box36647_12_gram113_run8 0 0 4 5 (13398837472052) false = box36647_12_gram113_left := by decide +kernel

private def box36647_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram113_run8 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram113_right : Option (Grid 11) := box36647_12_gram113_rightRows.map Grid.ofRows
private theorem box36647_12_gram113_right_eq : splitChild? row36647Orientation.signs box36647_12_gram113_run8 0 0 4 5 (13398837472052) true = box36647_12_gram113_right := by decide +kernel

private def box36647_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram113_left.bind (run row36647Orientation.signs 8 0x749676547496769286a176549254725481547495a46542659564856440519541))).map Grid.toRows)
private def box36647_12_gram114_run0 : Option (Grid 11) := box36647_12_gram114_run0Rows.map Grid.ofRows
private theorem box36647_12_gram114_run0_eq : (box36647_12_gram113_left.bind (run row36647Orientation.signs 8 0x749676547496769286a176549254725481547495a46542659564856440519541)) = box36647_12_gram114_run0 := by decide +kernel

private def box36647_12_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram114_run0.bind (run row36647Orientation.signs 8 0x749676547496769286a1765492547254))).map Grid.toRows)
private def box36647_12_gram114_run8 : Option (Grid 11) := box36647_12_gram114_run8Rows.map Grid.ofRows
private theorem box36647_12_gram114_run8_eq : (box36647_12_gram114_run0.bind (run row36647Orientation.signs 8 0x749676547496769286a1765492547254)) = box36647_12_gram114_run8 := by decide +kernel

private theorem box36647_12_gram114_run : box36647_12_gram113_left.bind (run row36647Orientation.signs 16 0x749676547496769286a176549254725481547495a46542659564856440519541) = box36647_12_gram114_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x749676547496769286a176549254725481547495a46542659564856440519541 box36647_12_gram114_run0_eq (box36647_12_gram114_run8_eq)

private def box36647_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram114_run8 0 0 4 6 (-137670265682879) false).map Grid.toRows)
private def box36647_12_gram114_left : Option (Grid 11) := box36647_12_gram114_leftRows.map Grid.ofRows
private theorem box36647_12_gram114_left_eq : splitChild? row36647Orientation.signs box36647_12_gram114_run8 0 0 4 6 (-137670265682879) false = box36647_12_gram114_left := by decide +kernel

private def box36647_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram114_run8 0 0 4 6 (-137670265682879) true).map Grid.toRows)
private def box36647_12_gram114_right : Option (Grid 11) := box36647_12_gram114_rightRows.map Grid.ofRows
private theorem box36647_12_gram114_right_eq : splitChild? row36647Orientation.signs box36647_12_gram114_run8 0 0 4 6 (-137670265682879) true = box36647_12_gram114_right := by decide +kernel

private def box36647_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram114_left.bind (run row36647Orientation.signs 8 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a19041502192a6749682a5a465426521656194a964986495648564916476547254))).map Grid.toRows)
private def box36647_12_gram115_run0 : Option (Grid 11) := box36647_12_gram115_run0Rows.map Grid.ofRows
private theorem box36647_12_gram115_run0_eq : (box36647_12_gram114_left.bind (run row36647Orientation.signs 8 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a19041502192a6749682a5a465426521656194a964986495648564916476547254)) = box36647_12_gram115_run0 := by decide +kernel

private def box36647_12_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram115_run0.bind (run row36647Orientation.signs 8 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a19041502192a6749682a5a46542652165))).map Grid.toRows)
private def box36647_12_gram115_run8 : Option (Grid 11) := box36647_12_gram115_run8Rows.map Grid.ofRows
private theorem box36647_12_gram115_run8_eq : (box36647_12_gram115_run0.bind (run row36647Orientation.signs 8 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a19041502192a6749682a5a46542652165)) = box36647_12_gram115_run8 := by decide +kernel

private def box36647_12_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram115_run8.bind (run row36647Orientation.signs 8 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a1))).map Grid.toRows)
private def box36647_12_gram115_run16 : Option (Grid 11) := box36647_12_gram115_run16Rows.map Grid.ofRows
private theorem box36647_12_gram115_run16_eq : (box36647_12_gram115_run8.bind (run row36647Orientation.signs 8 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a1)) = box36647_12_gram115_run16 := by decide +kernel

private def box36647_12_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram115_run16.bind (run row36647Orientation.signs 8 0x2150509770838073809290728742904182a97496a964986476549254))).map Grid.toRows)
private def box36647_12_gram115_run24 : Option (Grid 11) := box36647_12_gram115_run24Rows.map Grid.ofRows
private theorem box36647_12_gram115_run24_eq : (box36647_12_gram115_run16.bind (run row36647Orientation.signs 8 0x2150509770838073809290728742904182a97496a964986476549254)) = box36647_12_gram115_run24 := by decide +kernel

private def box36647_12_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram115_run24.bind (run row36647Orientation.signs 6 0x215050977083807380929072))).map Grid.toRows)
private def box36647_12_gram115_run32 : Option (Grid 11) := box36647_12_gram115_run32Rows.map Grid.ofRows
private theorem box36647_12_gram115_run32_eq : (box36647_12_gram115_run24.bind (run row36647Orientation.signs 6 0x215050977083807380929072)) = box36647_12_gram115_run32 := by decide +kernel

private theorem box36647_12_gram115_run : box36647_12_gram114_left.bind (run row36647Orientation.signs 38 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a19041502192a6749682a5a465426521656194a964986495648564916476547254) = box36647_12_gram115_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a19041502192a6749682a5a465426521656194a964986495648564916476547254 box36647_12_gram115_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a19041502192a6749682a5a46542652165 box36647_12_gram115_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a1 box36647_12_gram115_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x2150509770838073809290728742904182a97496a964986476549254 box36647_12_gram115_run24_eq (box36647_12_gram115_run32_eq))))

def box36647_12_gram115 : Tree 11 := .close 38 0x2150509770838073809290728742904182a97496a964986476549254725491547083827376928092874286a19041502192a6749682a5a465426521656194a964986495648564916476547254
private theorem box36647_12_gram115_checked : box36647_12_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram114_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram115_run (by decide +kernel)

private def box36647_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram114_right.bind (run row36647Orientation.signs 8 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692809286a1904192a6749682a5a4656194a9649864956485649164816476547254))).map Grid.toRows)
private def box36647_12_gram116_run0 : Option (Grid 11) := box36647_12_gram116_run0Rows.map Grid.ofRows
private theorem box36647_12_gram116_run0_eq : (box36647_12_gram114_right.bind (run row36647Orientation.signs 8 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692809286a1904192a6749682a5a4656194a9649864956485649164816476547254)) = box36647_12_gram116_run0 := by decide +kernel

private def box36647_12_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram116_run0.bind (run row36647Orientation.signs 8 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692809286a1904192a6749682a5a4656194))).map Grid.toRows)
private def box36647_12_gram116_run8 : Option (Grid 11) := box36647_12_gram116_run8Rows.map Grid.ofRows
private theorem box36647_12_gram116_run8_eq : (box36647_12_gram116_run0.bind (run row36647Orientation.signs 8 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692809286a1904192a6749682a5a4656194)) = box36647_12_gram116_run8 := by decide +kernel

private def box36647_12_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram116_run8.bind (run row36647Orientation.signs 8 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692))).map Grid.toRows)
private def box36647_12_gram116_run16 : Option (Grid 11) := box36647_12_gram116_run16Rows.map Grid.ofRows
private theorem box36647_12_gram116_run16_eq : (box36647_12_gram116_run8.bind (run row36647Orientation.signs 8 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692)) = box36647_12_gram116_run16 := by decide +kernel

private def box36647_12_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram116_run16.bind (run row36647Orientation.signs 8 0x70547083807387928092709290725062605290516051509792a67496))).map Grid.toRows)
private def box36647_12_gram116_run24 : Option (Grid 11) := box36647_12_gram116_run24Rows.map Grid.ofRows
private theorem box36647_12_gram116_run24_eq : (box36647_12_gram116_run16.bind (run row36647Orientation.signs 8 0x70547083807387928092709290725062605290516051509792a67496)) = box36647_12_gram116_run24 := by decide +kernel

private def box36647_12_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram116_run24.bind (run row36647Orientation.signs 6 0x705470838073879280927092))).map Grid.toRows)
private def box36647_12_gram116_run32 : Option (Grid 11) := box36647_12_gram116_run32Rows.map Grid.ofRows
private theorem box36647_12_gram116_run32_eq : (box36647_12_gram116_run24.bind (run row36647Orientation.signs 6 0x705470838073879280927092)) = box36647_12_gram116_run32 := by decide +kernel

private theorem box36647_12_gram116_run : box36647_12_gram114_right.bind (run row36647Orientation.signs 38 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692809286a1904192a6749682a5a4656194a9649864956485649164816476547254) = box36647_12_gram116_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692809286a1904192a6749682a5a4656194a9649864956485649164816476547254 box36647_12_gram116_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692809286a1904192a6749682a5a4656194 box36647_12_gram116_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692 box36647_12_gram116_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x70547083807387928092709290725062605290516051509792a67496 box36647_12_gram116_run24_eq (box36647_12_gram116_run32_eq))))

def box36647_12_gram116 : Tree 11 := .close 38 0x70547083807387928092709290725062605290516051509792a67496a9649864765472547083827387927692809286a1904192a6749682a5a4656194a9649864956485649164816476547254
private theorem box36647_12_gram116_checked : box36647_12_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram114_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram116_run (by decide +kernel)

def box36647_12_gram114 : Tree 11 := .split 16 0x749676547496769286a176549254725481547495a46542659564856440519541 4 6 (-137670265682879) box36647_12_gram115 box36647_12_gram116
private theorem box36647_12_gram114_checked : box36647_12_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram113_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram114_run box36647_12_gram114_left_eq box36647_12_gram114_right_eq box36647_12_gram115_checked box36647_12_gram116_checked

private def box36647_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram113_right.bind (run row36647Orientation.signs 8 0x725482737492874272547492725474927254749240515021926492542154a465426595644251))).map Grid.toRows)
private def box36647_12_gram117_run0 : Option (Grid 11) := box36647_12_gram117_run0Rows.map Grid.ofRows
private theorem box36647_12_gram117_run0_eq : (box36647_12_gram113_right.bind (run row36647Orientation.signs 8 0x725482737492874272547492725474927254749240515021926492542154a465426595644251)) = box36647_12_gram117_run0 := by decide +kernel

private def box36647_12_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram117_run0.bind (run row36647Orientation.signs 8 0x72548273749287427254749272547492725474924051))).map Grid.toRows)
private def box36647_12_gram117_run8 : Option (Grid 11) := box36647_12_gram117_run8Rows.map Grid.ofRows
private theorem box36647_12_gram117_run8_eq : (box36647_12_gram117_run0.bind (run row36647Orientation.signs 8 0x72548273749287427254749272547492725474924051)) = box36647_12_gram117_run8 := by decide +kernel

private def box36647_12_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram117_run8.bind (run row36647Orientation.signs 3 0x725482737492))).map Grid.toRows)
private def box36647_12_gram117_run16 : Option (Grid 11) := box36647_12_gram117_run16Rows.map Grid.ofRows
private theorem box36647_12_gram117_run16_eq : (box36647_12_gram117_run8.bind (run row36647Orientation.signs 3 0x725482737492)) = box36647_12_gram117_run16 := by decide +kernel

private theorem box36647_12_gram117_run : box36647_12_gram113_right.bind (run row36647Orientation.signs 19 0x725482737492874272547492725474927254749240515021926492542154a465426595644251) = box36647_12_gram117_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x725482737492874272547492725474927254749240515021926492542154a465426595644251 box36647_12_gram117_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x72548273749287427254749272547492725474924051 box36647_12_gram117_run8_eq (box36647_12_gram117_run16_eq))

private def box36647_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram117_run16 0 0 4 6 (-137670265682879) false).map Grid.toRows)
private def box36647_12_gram117_left : Option (Grid 11) := box36647_12_gram117_leftRows.map Grid.ofRows
private theorem box36647_12_gram117_left_eq : splitChild? row36647Orientation.signs box36647_12_gram117_run16 0 0 4 6 (-137670265682879) false = box36647_12_gram117_left := by decide +kernel

private def box36647_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram117_run16 0 0 4 6 (-137670265682879) true).map Grid.toRows)
private def box36647_12_gram117_right : Option (Grid 11) := box36647_12_gram117_rightRows.map Grid.ofRows
private theorem box36647_12_gram117_right_eq : splitChild? row36647Orientation.signs box36647_12_gram117_run16 0 0 4 6 (-137670265682879) true = box36647_12_gram117_right := by decide +kernel

private def box36647_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram117_left.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a97496a46521656194a96498649564926491648164765472548273769274928742))).map Grid.toRows)
private def box36647_12_gram118_run0 : Option (Grid 11) := box36647_12_gram118_run0Rows.map Grid.ofRows
private theorem box36647_12_gram118_run0_eq : (box36647_12_gram117_left.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a97496a46521656194a96498649564926491648164765472548273769274928742)) = box36647_12_gram118_run0 := by decide +kernel

private def box36647_12_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram118_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a97496a46521656194a964986495649264))).map Grid.toRows)
private def box36647_12_gram118_run8 : Option (Grid 11) := box36647_12_gram118_run8Rows.map Grid.ofRows
private theorem box36647_12_gram118_run8_eq : (box36647_12_gram118_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a97496a46521656194a964986495649264)) = box36647_12_gram118_run8 := by decide +kernel

private def box36647_12_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram118_run8.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a9))).map Grid.toRows)
private def box36647_12_gram118_run16 : Option (Grid 11) := box36647_12_gram118_run16Rows.map Grid.ofRows
private theorem box36647_12_gram118_run16_eq : (box36647_12_gram118_run8.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a9)) = box36647_12_gram118_run16 := by decide +kernel

private def box36647_12_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram118_run16.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745170519041712082a950977496a9649864765472547154708382737692))).map Grid.toRows)
private def box36647_12_gram118_run24 : Option (Grid 11) := box36647_12_gram118_run24Rows.map Grid.ofRows
private theorem box36647_12_gram118_run24_eq : (box36647_12_gram118_run16.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745170519041712082a950977496a9649864765472547154708382737692)) = box36647_12_gram118_run24 := by decide +kernel

private def box36647_12_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram118_run24.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745170519041712082a950977496))).map Grid.toRows)
private def box36647_12_gram118_run32 : Option (Grid 11) := box36647_12_gram118_run32Rows.map Grid.ofRows
private theorem box36647_12_gram118_run32_eq : (box36647_12_gram118_run24.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745170519041712082a950977496)) = box36647_12_gram118_run32 := by decide +kernel

private def box36647_12_gram118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram118_run32.bind (run row36647Orientation.signs 7 0x7210715470838073749280929072))).map Grid.toRows)
private def box36647_12_gram118_run40 : Option (Grid 11) := box36647_12_gram118_run40Rows.map Grid.ofRows
private theorem box36647_12_gram118_run40_eq : (box36647_12_gram118_run32.bind (run row36647Orientation.signs 7 0x7210715470838073749280929072)) = box36647_12_gram118_run40 := by decide +kernel

private theorem box36647_12_gram118_run : box36647_12_gram117_left.bind (run row36647Orientation.signs 47 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a97496a46521656194a96498649564926491648164765472548273769274928742) = box36647_12_gram118_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a97496a46521656194a96498649564926491648164765472548273769274928742 box36647_12_gram118_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a97496a46521656194a964986495649264 box36647_12_gram118_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a9 box36647_12_gram118_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x72107154708380737492809290728742745170519041712082a950977496a9649864765472547154708382737692 box36647_12_gram118_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x72107154708380737492809290728742745170519041712082a950977496 box36647_12_gram118_run32_eq (box36647_12_gram118_run40_eq)))))

def box36647_12_gram118 : Tree 11 := .close 47 0x72107154708380737492809290728742745170519041712082a950977496a964986476547254715470838273769274928092874286a140519041502182a97496a46521656194a96498649564926491648164765472548273769274928742
private theorem box36647_12_gram118_checked : box36647_12_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram117_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram118_run (by decide +kernel)

private def box36647_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram117_right.bind (run row36647Orientation.signs 8 0x72107154708374928092709287429041749682a598648564926491647654))).map Grid.toRows)
private def box36647_12_gram119_run0 : Option (Grid 11) := box36647_12_gram119_run0Rows.map Grid.ofRows
private theorem box36647_12_gram119_run0_eq : (box36647_12_gram117_right.bind (run row36647Orientation.signs 8 0x72107154708374928092709287429041749682a598648564926491647654)) = box36647_12_gram119_run0 := by decide +kernel

private def box36647_12_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram119_run0.bind (run row36647Orientation.signs 7 0x7210715470837492809270928742))).map Grid.toRows)
private def box36647_12_gram119_run8 : Option (Grid 11) := box36647_12_gram119_run8Rows.map Grid.ofRows
private theorem box36647_12_gram119_run8_eq : (box36647_12_gram119_run0.bind (run row36647Orientation.signs 7 0x7210715470837492809270928742)) = box36647_12_gram119_run8 := by decide +kernel

private theorem box36647_12_gram119_run : box36647_12_gram117_right.bind (run row36647Orientation.signs 15 0x72107154708374928092709287429041749682a598648564926491647654) = box36647_12_gram119_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x72107154708374928092709287429041749682a598648564926491647654 box36647_12_gram119_run0_eq (box36647_12_gram119_run8_eq)

def box36647_12_gram119 : Tree 11 := .close 15 0x72107154708374928092709287429041749682a598648564926491647654
private theorem box36647_12_gram119_checked : box36647_12_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram117_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram119_run (by decide +kernel)

def box36647_12_gram117 : Tree 11 := .split 19 0x725482737492874272547492725474927254749240515021926492542154a465426595644251 4 6 (-137670265682879) box36647_12_gram118 box36647_12_gram119
private theorem box36647_12_gram117_checked : box36647_12_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram113_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram117_run box36647_12_gram117_left_eq box36647_12_gram117_right_eq box36647_12_gram118_checked box36647_12_gram119_checked

def box36647_12_gram113 : Tree 11 := .split 11 0x86a18164502186a582a5a26521658194856491646152 4 5 (13398837472052) box36647_12_gram114 box36647_12_gram117
private theorem box36647_12_gram113_checked : box36647_12_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram112_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram113_run box36647_12_gram113_left_eq box36647_12_gram113_right_eq box36647_12_gram114_checked box36647_12_gram117_checked

private def box36647_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram112_right.bind (run row36647Orientation.signs 7 0x5021a26542652165819491646152))).map Grid.toRows)
private def box36647_12_gram120_run0 : Option (Grid 11) := box36647_12_gram120_run0Rows.map Grid.ofRows
private theorem box36647_12_gram120_run0_eq : (box36647_12_gram112_right.bind (run row36647Orientation.signs 7 0x5021a26542652165819491646152)) = box36647_12_gram120_run0 := by decide +kernel

private theorem box36647_12_gram120_run : box36647_12_gram112_right.bind (run row36647Orientation.signs 7 0x5021a26542652165819491646152) = box36647_12_gram120_run0 :=
  box36647_12_gram120_run0_eq

private def box36647_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram120_run0 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram120_left : Option (Grid 11) := box36647_12_gram120_leftRows.map Grid.ofRows
private theorem box36647_12_gram120_left_eq : splitChild? row36647Orientation.signs box36647_12_gram120_run0 0 0 4 5 (13398837472052) false = box36647_12_gram120_left := by decide +kernel

private def box36647_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram120_run0 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram120_right : Option (Grid 11) := box36647_12_gram120_rightRows.map Grid.ofRows
private theorem box36647_12_gram120_right_eq : splitChild? row36647Orientation.signs box36647_12_gram120_run0 0 0 4 5 (13398837472052) true = box36647_12_gram120_right := by decide +kernel

private def box36647_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram120_left.bind (run row36647Orientation.signs 5 0x86a4a465605240515041))).map Grid.toRows)
private def box36647_12_gram121_run0 : Option (Grid 11) := box36647_12_gram121_run0Rows.map Grid.ofRows
private theorem box36647_12_gram121_run0_eq : (box36647_12_gram120_left.bind (run row36647Orientation.signs 5 0x86a4a465605240515041)) = box36647_12_gram121_run0 := by decide +kernel

private theorem box36647_12_gram121_run : box36647_12_gram120_left.bind (run row36647Orientation.signs 5 0x86a4a465605240515041) = box36647_12_gram121_run0 :=
  box36647_12_gram121_run0_eq

private def box36647_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram121_run0 0 0 4 6 (-137670265682879) false).map Grid.toRows)
private def box36647_12_gram121_left : Option (Grid 11) := box36647_12_gram121_leftRows.map Grid.ofRows
private theorem box36647_12_gram121_left_eq : splitChild? row36647Orientation.signs box36647_12_gram121_run0 0 0 4 6 (-137670265682879) false = box36647_12_gram121_left := by decide +kernel

private def box36647_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram121_run0 0 0 4 6 (-137670265682879) true).map Grid.toRows)
private def box36647_12_gram121_right : Option (Grid 11) := box36647_12_gram121_rightRows.map Grid.ofRows
private theorem box36647_12_gram121_right_eq : splitChild? row36647Orientation.signs box36647_12_gram121_run0 0 0 4 6 (-137670265682879) true = box36647_12_gram121_right := by decide +kernel

private def box36647_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram121_left.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964986476549254725470838092874280614061904182a992a682a57495a465426586a46194a96498649564856491648164))).map Grid.toRows)
private def box36647_12_gram122_run0 : Option (Grid 11) := box36647_12_gram122_run0Rows.map Grid.ofRows
private theorem box36647_12_gram122_run0_eq : (box36647_12_gram121_left.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964986476549254725470838092874280614061904182a992a682a57495a465426586a46194a96498649564856491648164)) = box36647_12_gram122_run0 := by decide +kernel

private def box36647_12_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram122_run0.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964986476549254725470838092874280614061904182a992a682a57495a4654265))).map Grid.toRows)
private def box36647_12_gram122_run8 : Option (Grid 11) := box36647_12_gram122_run8Rows.map Grid.ofRows
private theorem box36647_12_gram122_run8_eq : (box36647_12_gram122_run0.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964986476549254725470838092874280614061904182a992a682a57495a4654265)) = box36647_12_gram122_run8 := by decide +kernel

private def box36647_12_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram122_run8.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a96498647654925472547083809287428061))).map Grid.toRows)
private def box36647_12_gram122_run16 : Option (Grid 11) := box36647_12_gram122_run16Rows.map Grid.ofRows
private theorem box36647_12_gram122_run16_eq : (box36647_12_gram122_run8.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a96498647654925472547083809287428061)) = box36647_12_gram122_run16 := by decide +kernel

private def box36647_12_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram122_run16.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964))).map Grid.toRows)
private def box36647_12_gram122_run24 : Option (Grid 11) := box36647_12_gram122_run24Rows.map Grid.ofRows
private theorem box36647_12_gram122_run24_eq : (box36647_12_gram122_run16.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964)) = box36647_12_gram122_run24 := by decide +kernel

private def box36647_12_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram122_run24.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a998647083))).map Grid.toRows)
private def box36647_12_gram122_run32 : Option (Grid 11) := box36647_12_gram122_run32Rows.map Grid.ofRows
private theorem box36647_12_gram122_run32_eq : (box36647_12_gram122_run24.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a998647083)) = box36647_12_gram122_run32 := by decide +kernel

private def box36647_12_gram122_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram122_run32.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a0625062605287426051829095705097749690757083809290728742506176908290809260525097708382738092907287427083))).map Grid.toRows)
private def box36647_12_gram122_run40 : Option (Grid 11) := box36647_12_gram122_run40Rows.map Grid.ofRows
private theorem box36647_12_gram122_run40_eq : (box36647_12_gram122_run32.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a0625062605287426051829095705097749690757083809290728742506176908290809260525097708382738092907287427083)) = box36647_12_gram122_run40 := by decide +kernel

private def box36647_12_gram122_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram122_run40.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092))).map Grid.toRows)
private def box36647_12_gram122_run48 : Option (Grid 11) := box36647_12_gram122_run48Rows.map Grid.ofRows
private theorem box36647_12_gram122_run48_eq : (box36647_12_gram122_run40.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092)) = box36647_12_gram122_run48 := by decide +kernel

private def box36647_12_gram122_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram122_run48.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a062506260528742605182909570509774969075))).map Grid.toRows)
private def box36647_12_gram122_run56 : Option (Grid 11) := box36647_12_gram122_run56Rows.map Grid.ofRows
private theorem box36647_12_gram122_run56_eq : (box36647_12_gram122_run48.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a062506260528742605182909570509774969075)) = box36647_12_gram122_run56 := by decide +kernel

private def box36647_12_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram122_run56.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a0625062))).map Grid.toRows)
private def box36647_12_gram122_run64 : Option (Grid 11) := box36647_12_gram122_run64Rows.map Grid.ofRows
private theorem box36647_12_gram122_run64_eq : (box36647_12_gram122_run56.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a0625062)) = box36647_12_gram122_run64 := by decide +kernel

private def box36647_12_gram122_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram122_run64.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097))).map Grid.toRows)
private def box36647_12_gram122_run72 : Option (Grid 11) := box36647_12_gram122_run72Rows.map Grid.ofRows
private theorem box36647_12_gram122_run72_eq : (box36647_12_gram122_run64.bind (run row36647Orientation.signs 8 0x7054708380738742506140617051425061508730712080a9a0985097)) = box36647_12_gram122_run72 := by decide +kernel

private def box36647_12_gram122_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram122_run72.bind (run row36647Orientation.signs 6 0x705470838073874250614061))).map Grid.toRows)
private def box36647_12_gram122_run80 : Option (Grid 11) := box36647_12_gram122_run80Rows.map Grid.ofRows
private theorem box36647_12_gram122_run80_eq : (box36647_12_gram122_run72.bind (run row36647Orientation.signs 6 0x705470838073874250614061)) = box36647_12_gram122_run80 := by decide +kernel

private theorem box36647_12_gram122_run : box36647_12_gram121_left.bind (run row36647Orientation.signs 86 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964986476549254725470838092874280614061904182a992a682a57495a465426586a46194a96498649564856491648164) = box36647_12_gram122_run80 :=
  run_from_eq row36647Orientation.signs 8 78 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964986476549254725470838092874280614061904182a992a682a57495a465426586a46194a96498649564856491648164 box36647_12_gram122_run0_eq (run_from_eq row36647Orientation.signs 8 70 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964986476549254725470838092874280614061904182a992a682a57495a4654265 box36647_12_gram122_run8_eq (run_from_eq row36647Orientation.signs 8 62 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a96498647654925472547083809287428061 box36647_12_gram122_run16_eq (run_from_eq row36647Orientation.signs 8 54 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964 box36647_12_gram122_run24_eq (run_from_eq row36647Orientation.signs 8 46 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a998647083 box36647_12_gram122_run32_eq (run_from_eq row36647Orientation.signs 8 38 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a0625062605287426051829095705097749690757083809290728742506176908290809260525097708382738092907287427083 box36647_12_gram122_run40_eq (run_from_eq row36647Orientation.signs 8 30 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092 box36647_12_gram122_run48_eq (run_from_eq row36647Orientation.signs 8 22 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a062506260528742605182909570509774969075 box36647_12_gram122_run56_eq (run_from_eq row36647Orientation.signs 8 14 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a0625062 box36647_12_gram122_run64_eq (run_from_eq row36647Orientation.signs 8 6 0x7054708380738742506140617051425061508730712080a9a0985097 box36647_12_gram122_run72_eq (box36647_12_gram122_run80_eq))))))))))

def box36647_12_gram122 : Tree 11 := .close 86 0x7054708380738742506140617051425061508730712080a9a0985097749571957095907540657083a06250626052874260518290957050977496907570838092907287425061769082908092605250977083827380929072874270838273809290728742327082a9986470838273809287429041327082a986a4a964986476549254725470838092874280614061904182a992a682a57495a465426586a46194a96498649564856491648164
private theorem box36647_12_gram122_checked : box36647_12_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram121_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram122_run (by decide +kernel)

private def box36647_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram121_right.bind (run row36647Orientation.signs 8 0x6521215050977083807387928092829092a682a5a964986485647254506286a180619041604142107495a46521656194956491648164))).map Grid.toRows)
private def box36647_12_gram123_run0 : Option (Grid 11) := box36647_12_gram123_run0Rows.map Grid.ofRows
private theorem box36647_12_gram123_run0_eq : (box36647_12_gram121_right.bind (run row36647Orientation.signs 8 0x6521215050977083807387928092829092a682a5a964986485647254506286a180619041604142107495a46521656194956491648164)) = box36647_12_gram123_run0 := by decide +kernel

private def box36647_12_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram123_run0.bind (run row36647Orientation.signs 8 0x6521215050977083807387928092829092a682a5a964986485647254506286a1806190416041))).map Grid.toRows)
private def box36647_12_gram123_run8 : Option (Grid 11) := box36647_12_gram123_run8Rows.map Grid.ofRows
private theorem box36647_12_gram123_run8_eq : (box36647_12_gram123_run0.bind (run row36647Orientation.signs 8 0x6521215050977083807387928092829092a682a5a964986485647254506286a1806190416041)) = box36647_12_gram123_run8 := by decide +kernel

private def box36647_12_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram123_run8.bind (run row36647Orientation.signs 8 0x6521215050977083807387928092829092a682a5a964))).map Grid.toRows)
private def box36647_12_gram123_run16 : Option (Grid 11) := box36647_12_gram123_run16Rows.map Grid.ofRows
private theorem box36647_12_gram123_run16_eq : (box36647_12_gram123_run8.bind (run row36647Orientation.signs 8 0x6521215050977083807387928092829092a682a5a964)) = box36647_12_gram123_run16 := by decide +kernel

private def box36647_12_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram123_run16.bind (run row36647Orientation.signs 3 0x652121505097))).map Grid.toRows)
private def box36647_12_gram123_run24 : Option (Grid 11) := box36647_12_gram123_run24Rows.map Grid.ofRows
private theorem box36647_12_gram123_run24_eq : (box36647_12_gram123_run16.bind (run row36647Orientation.signs 3 0x652121505097)) = box36647_12_gram123_run24 := by decide +kernel

private theorem box36647_12_gram123_run : box36647_12_gram121_right.bind (run row36647Orientation.signs 27 0x6521215050977083807387928092829092a682a5a964986485647254506286a180619041604142107495a46521656194956491648164) = box36647_12_gram123_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x6521215050977083807387928092829092a682a5a964986485647254506286a180619041604142107495a46521656194956491648164 box36647_12_gram123_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x6521215050977083807387928092829092a682a5a964986485647254506286a1806190416041 box36647_12_gram123_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x6521215050977083807387928092829092a682a5a964 box36647_12_gram123_run16_eq (box36647_12_gram123_run24_eq)))

def box36647_12_gram123 : Tree 11 := .close 27 0x6521215050977083807387928092829092a682a5a964986485647254506286a180619041604142107495a46521656194956491648164
private theorem box36647_12_gram123_checked : box36647_12_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram121_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram123_run (by decide +kernel)

def box36647_12_gram121 : Tree 11 := .split 5 0x86a4a465605240515041 4 6 (-137670265682879) box36647_12_gram122 box36647_12_gram123
private theorem box36647_12_gram121_checked : box36647_12_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram120_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram121_run box36647_12_gram121_left_eq box36647_12_gram121_right_eq box36647_12_gram122_checked box36647_12_gram123_checked

private def box36647_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram120_right.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a9648564926491648164925472542154a4526452405150217495426521659564615464524251))).map Grid.toRows)
private def box36647_12_gram124_run0 : Option (Grid 11) := box36647_12_gram124_run0Rows.map Grid.ofRows
private theorem box36647_12_gram124_run0_eq : (box36647_12_gram120_right.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a9648564926491648164925472542154a4526452405150217495426521659564615464524251)) = box36647_12_gram124_run0 := by decide +kernel

private def box36647_12_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram124_run0.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a9648564926491648164925472542154a45264524051))).map Grid.toRows)
private def box36647_12_gram124_run8 : Option (Grid 11) := box36647_12_gram124_run8Rows.map Grid.ofRows
private theorem box36647_12_gram124_run8_eq : (box36647_12_gram124_run0.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a9648564926491648164925472542154a45264524051)) = box36647_12_gram124_run8 := by decide +kernel

private def box36647_12_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram124_run8.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a96485649264))).map Grid.toRows)
private def box36647_12_gram124_run16 : Option (Grid 11) := box36647_12_gram124_run16Rows.map Grid.ofRows
private theorem box36647_12_gram124_run16_eq : (box36647_12_gram124_run8.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a96485649264)) = box36647_12_gram124_run16 := by decide +kernel

private def box36647_12_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram124_run16.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a9986472547492))).map Grid.toRows)
private def box36647_12_gram124_run24 : Option (Grid 11) := box36647_12_gram124_run24Rows.map Grid.ofRows
private theorem box36647_12_gram124_run24_eq : (box36647_12_gram124_run16.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a9986472547492)) = box36647_12_gram124_run24 := by decide +kernel

private def box36647_12_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram124_run24.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092437287423270312043a8a384328472547054))).map Grid.toRows)
private def box36647_12_gram124_run32 : Option (Grid 11) := box36647_12_gram124_run32Rows.map Grid.ofRows
private theorem box36647_12_gram124_run32_eq : (box36647_12_gram124_run24.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092437287423270312043a8a384328472547054)) = box36647_12_gram124_run32 := by decide +kernel

private def box36647_12_gram124_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram124_run32.bind (run row36647Orientation.signs 8 0x1075507471547183708380738143749280924372))).map Grid.toRows)
private def box36647_12_gram124_run40 : Option (Grid 11) := box36647_12_gram124_run40Rows.map Grid.ofRows
private theorem box36647_12_gram124_run40_eq : (box36647_12_gram124_run32.bind (run row36647Orientation.signs 8 0x1075507471547183708380738143749280924372)) = box36647_12_gram124_run40 := by decide +kernel

private def box36647_12_gram124_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram124_run40.bind (run row36647Orientation.signs 2 0x10755074))).map Grid.toRows)
private def box36647_12_gram124_run48 : Option (Grid 11) := box36647_12_gram124_run48Rows.map Grid.ofRows
private theorem box36647_12_gram124_run48_eq : (box36647_12_gram124_run40.bind (run row36647Orientation.signs 2 0x10755074)) = box36647_12_gram124_run48 := by decide +kernel

private theorem box36647_12_gram124_run : box36647_12_gram120_right.bind (run row36647Orientation.signs 50 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a9648564926491648164925472542154a4526452405150217495426521659564615464524251) = box36647_12_gram124_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a9648564926491648164925472542154a4526452405150217495426521659564615464524251 box36647_12_gram124_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a9648564926491648164925472542154a45264524051 box36647_12_gram124_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a96485649264 box36647_12_gram124_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a9986472547492 box36647_12_gram124_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x107550747154718370838073814374928092437287423270312043a8a384328472547054 box36647_12_gram124_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x1075507471547183708380738143749280924372 box36647_12_gram124_run40_eq (box36647_12_gram124_run48_eq))))))

def box36647_12_gram124 : Tree 11 := .close 50 0x107550747154718370838073814374928092437287423270312043a8a384328472547054827374924372874282a998647254749286a190415021402182a5a9648564926491648164925472542154a4526452405150217495426521659564615464524251
private theorem box36647_12_gram124_checked : box36647_12_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram120_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram124_run (by decide +kernel)

def box36647_12_gram120 : Tree 11 := .split 7 0x5021a26542652165819491646152 4 5 (13398837472052) box36647_12_gram121 box36647_12_gram124
private theorem box36647_12_gram120_checked : box36647_12_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram120_run box36647_12_gram120_left_eq box36647_12_gram120_right_eq box36647_12_gram121_checked box36647_12_gram124_checked

def box36647_12_gram112 : Tree 11 := .split 2 0x98646194 5 6 (75534551577465) box36647_12_gram113 box36647_12_gram120
private theorem box36647_12_gram112_checked : box36647_12_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram111_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram112_run box36647_12_gram112_left_eq box36647_12_gram112_right_eq box36647_12_gram113_checked box36647_12_gram120_checked

private def box36647_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram111_right.bind (run row36647Orientation.signs 8 0x986486a18564816486a186a4a4614051502121a68194619498649164))).map Grid.toRows)
private def box36647_12_gram125_run0 : Option (Grid 11) := box36647_12_gram125_run0Rows.map Grid.ofRows
private theorem box36647_12_gram125_run0_eq : (box36647_12_gram111_right.bind (run row36647Orientation.signs 8 0x986486a18564816486a186a4a4614051502121a68194619498649164)) = box36647_12_gram125_run0 := by decide +kernel

private def box36647_12_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram125_run0.bind (run row36647Orientation.signs 6 0x986486a18564816486a186a4))).map Grid.toRows)
private def box36647_12_gram125_run8 : Option (Grid 11) := box36647_12_gram125_run8Rows.map Grid.ofRows
private theorem box36647_12_gram125_run8_eq : (box36647_12_gram125_run0.bind (run row36647Orientation.signs 6 0x986486a18564816486a186a4)) = box36647_12_gram125_run8 := by decide +kernel

private theorem box36647_12_gram125_run : box36647_12_gram111_right.bind (run row36647Orientation.signs 14 0x986486a18564816486a186a4a4614051502121a68194619498649164) = box36647_12_gram125_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x986486a18564816486a186a4a4614051502121a68194619498649164 box36647_12_gram125_run0_eq (box36647_12_gram125_run8_eq)

private def box36647_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram125_run8 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram125_left : Option (Grid 11) := box36647_12_gram125_leftRows.map Grid.ofRows
private theorem box36647_12_gram125_left_eq : splitChild? row36647Orientation.signs box36647_12_gram125_run8 0 0 5 6 (75534551577465) false = box36647_12_gram125_left := by decide +kernel

private def box36647_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram125_run8 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram125_right : Option (Grid 11) := box36647_12_gram125_rightRows.map Grid.ofRows
private theorem box36647_12_gram125_right_eq : splitChild? row36647Orientation.signs box36647_12_gram125_run8 0 0 5 6 (75534551577465) true = box36647_12_gram125_right := by decide +kernel

private def box36647_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram125_left.bind (run row36647Orientation.signs 8 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072421074969286986476547083879276927492809286a1405190415021928682a5a2654265216595648564916481646152))).map Grid.toRows)
private def box36647_12_gram126_run0 : Option (Grid 11) := box36647_12_gram126_run0Rows.map Grid.ofRows
private theorem box36647_12_gram126_run0_eq : (box36647_12_gram125_left.bind (run row36647Orientation.signs 8 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072421074969286986476547083879276927492809286a1405190415021928682a5a2654265216595648564916481646152)) = box36647_12_gram126_run0 := by decide +kernel

private def box36647_12_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram126_run0.bind (run row36647Orientation.signs 8 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072421074969286986476547083879276927492809286a1405190415021928682a5))).map Grid.toRows)
private def box36647_12_gram126_run8 : Option (Grid 11) := box36647_12_gram126_run8Rows.map Grid.ofRows
private theorem box36647_12_gram126_run8_eq : (box36647_12_gram126_run0.bind (run row36647Orientation.signs 8 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072421074969286986476547083879276927492809286a1405190415021928682a5)) = box36647_12_gram126_run8 := by decide +kernel

private def box36647_12_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram126_run8.bind (run row36647Orientation.signs 8 0x2061605161502150609750977083807387926052806150618290509792867254708380738792907260528290421050977496765472547083809290724072904142107496765470838792769280929072407242107496928698647654708387927692))).map Grid.toRows)
private def box36647_12_gram126_run16 : Option (Grid 11) := box36647_12_gram126_run16Rows.map Grid.ofRows
private theorem box36647_12_gram126_run16_eq : (box36647_12_gram126_run8.bind (run row36647Orientation.signs 8 0x2061605161502150609750977083807387926052806150618290509792867254708380738792907260528290421050977496765472547083809290724072904142107496765470838792769280929072407242107496928698647654708387927692)) = box36647_12_gram126_run16 := by decide +kernel

private def box36647_12_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram126_run16.bind (run row36647Orientation.signs 8 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072))).map Grid.toRows)
private def box36647_12_gram126_run24 : Option (Grid 11) := box36647_12_gram126_run24Rows.map Grid.ofRows
private theorem box36647_12_gram126_run24_eq : (box36647_12_gram126_run16.bind (run row36647Orientation.signs 8 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072)) = box36647_12_gram126_run24 := by decide +kernel

private def box36647_12_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram126_run24.bind (run row36647Orientation.signs 8 0x206160516150215060975097708380738792605280615061829050979286725470838073879290726052829042105097749676547254708380929072407290414210))).map Grid.toRows)
private def box36647_12_gram126_run32 : Option (Grid 11) := box36647_12_gram126_run32Rows.map Grid.ofRows
private theorem box36647_12_gram126_run32_eq : (box36647_12_gram126_run24.bind (run row36647Orientation.signs 8 0x206160516150215060975097708380738792605280615061829050979286725470838073879290726052829042105097749676547254708380929072407290414210)) = box36647_12_gram126_run32 := by decide +kernel

private def box36647_12_gram126_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram126_run32.bind (run row36647Orientation.signs 8 0x2061605161502150609750977083807387926052806150618290509792867254708380738792907260528290421050977496))).map Grid.toRows)
private def box36647_12_gram126_run40 : Option (Grid 11) := box36647_12_gram126_run40Rows.map Grid.ofRows
private theorem box36647_12_gram126_run40_eq : (box36647_12_gram126_run32.bind (run row36647Orientation.signs 8 0x2061605161502150609750977083807387926052806150618290509792867254708380738792907260528290421050977496)) = box36647_12_gram126_run40 := by decide +kernel

private def box36647_12_gram126_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram126_run40.bind (run row36647Orientation.signs 8 0x20616051615021506097509770838073879260528061506182905097928672547083))).map Grid.toRows)
private def box36647_12_gram126_run48 : Option (Grid 11) := box36647_12_gram126_run48Rows.map Grid.ofRows
private theorem box36647_12_gram126_run48_eq : (box36647_12_gram126_run40.bind (run row36647Orientation.signs 8 0x20616051615021506097509770838073879260528061506182905097928672547083)) = box36647_12_gram126_run48 := by decide +kernel

private def box36647_12_gram126_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram126_run48.bind (run row36647Orientation.signs 8 0x206160516150215060975097708380738792))).map Grid.toRows)
private def box36647_12_gram126_run56 : Option (Grid 11) := box36647_12_gram126_run56Rows.map Grid.ofRows
private theorem box36647_12_gram126_run56_eq : (box36647_12_gram126_run48.bind (run row36647Orientation.signs 8 0x206160516150215060975097708380738792)) = box36647_12_gram126_run56 := by decide +kernel

private def box36647_12_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram126_run56.bind (run row36647Orientation.signs 1 0x2061))).map Grid.toRows)
private def box36647_12_gram126_run64 : Option (Grid 11) := box36647_12_gram126_run64Rows.map Grid.ofRows
private theorem box36647_12_gram126_run64_eq : (box36647_12_gram126_run56.bind (run row36647Orientation.signs 1 0x2061)) = box36647_12_gram126_run64 := by decide +kernel

private theorem box36647_12_gram126_run : box36647_12_gram125_left.bind (run row36647Orientation.signs 65 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072421074969286986476547083879276927492809286a1405190415021928682a5a2654265216595648564916481646152) = box36647_12_gram126_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072421074969286986476547083879276927492809286a1405190415021928682a5a2654265216595648564916481646152 box36647_12_gram126_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072421074969286986476547083879276927492809286a1405190415021928682a5 box36647_12_gram126_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x2061605161502150609750977083807387926052806150618290509792867254708380738792907260528290421050977496765472547083809290724072904142107496765470838792769280929072407242107496928698647654708387927692 box36647_12_gram126_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072 box36647_12_gram126_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x206160516150215060975097708380738792605280615061829050979286725470838073879290726052829042105097749676547254708380929072407290414210 box36647_12_gram126_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x2061605161502150609750977083807387926052806150618290509792867254708380738792907260528290421050977496 box36647_12_gram126_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x20616051615021506097509770838073879260528061506182905097928672547083 box36647_12_gram126_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x206160516150215060975097708380738792 box36647_12_gram126_run56_eq (box36647_12_gram126_run64_eq))))))))

def box36647_12_gram126 : Tree 11 := .close 65 0x20616051615021506097509770838073879260528061506182905097928672547083807387929072605282904210509774967654725470838092907240729041421074967654708387927692809290724072421074969286986476547083879276927492809286a1405190415021928682a5a2654265216595648564916481646152
private theorem box36647_12_gram126_checked : box36647_12_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram125_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram126_run (by decide +kernel)

private def box36647_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram125_right.bind (run row36647Orientation.signs 8 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065a96498645062605286a15061604182a5a465a265426521659564916481646152))).map Grid.toRows)
private def box36647_12_gram127_run0 : Option (Grid 11) := box36647_12_gram127_run0Rows.map Grid.ofRows
private theorem box36647_12_gram127_run0_eq : (box36647_12_gram125_right.bind (run row36647Orientation.signs 8 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065a96498645062605286a15061604182a5a465a265426521659564916481646152)) = box36647_12_gram127_run0 := by decide +kernel

private def box36647_12_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram127_run0.bind (run row36647Orientation.signs 8 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065a96498645062605286a15061604182a5))).map Grid.toRows)
private def box36647_12_gram127_run8 : Option (Grid 11) := box36647_12_gram127_run8Rows.map Grid.ofRows
private theorem box36647_12_gram127_run8_eq : (box36647_12_gram127_run0.bind (run row36647Orientation.signs 8 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065a96498645062605286a15061604182a5)) = box36647_12_gram127_run8 := by decide +kernel

private def box36647_12_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram127_run8.bind (run row36647Orientation.signs 8 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065))).map Grid.toRows)
private def box36647_12_gram127_run16 : Option (Grid 11) := box36647_12_gram127_run16Rows.map Grid.ofRows
private theorem box36647_12_gram127_run16_eq : (box36647_12_gram127_run8.bind (run row36647Orientation.signs 8 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065)) = box36647_12_gram127_run16 := by decide +kernel

private def box36647_12_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram127_run16.bind (run row36647Orientation.signs 8 0x7652654276907290427092866495907572549054705470838073879274928092407260528290957050979286907572547083807387927492809282904210928640619041829080925062))).map Grid.toRows)
private def box36647_12_gram127_run24 : Option (Grid 11) := box36647_12_gram127_run24Rows.map Grid.ofRows
private theorem box36647_12_gram127_run24_eq : (box36647_12_gram127_run16.bind (run row36647Orientation.signs 8 0x7652654276907290427092866495907572549054705470838073879274928092407260528290957050979286907572547083807387927492809282904210928640619041829080925062)) = box36647_12_gram127_run24 := by decide +kernel

private def box36647_12_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram127_run24.bind (run row36647Orientation.signs 8 0x76526542769072904270928664959075725490547054708380738792749280924072605282909570509792869075725470838073879274928092))).map Grid.toRows)
private def box36647_12_gram127_run32 : Option (Grid 11) := box36647_12_gram127_run32Rows.map Grid.ofRows
private theorem box36647_12_gram127_run32_eq : (box36647_12_gram127_run24.bind (run row36647Orientation.signs 8 0x76526542769072904270928664959075725490547054708380738792749280924072605282909570509792869075725470838073879274928092)) = box36647_12_gram127_run32 := by decide +kernel

private def box36647_12_gram127_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram127_run32.bind (run row36647Orientation.signs 8 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097))).map Grid.toRows)
private def box36647_12_gram127_run40 : Option (Grid 11) := box36647_12_gram127_run40Rows.map Grid.ofRows
private theorem box36647_12_gram127_run40_eq : (box36647_12_gram127_run32.bind (run row36647Orientation.signs 8 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097)) = box36647_12_gram127_run40 := by decide +kernel

private def box36647_12_gram127_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram127_run40.bind (run row36647Orientation.signs 8 0x7652654276907290427092866495907572549054705470838073))).map Grid.toRows)
private def box36647_12_gram127_run48 : Option (Grid 11) := box36647_12_gram127_run48Rows.map Grid.ofRows
private theorem box36647_12_gram127_run48_eq : (box36647_12_gram127_run40.bind (run row36647Orientation.signs 8 0x7652654276907290427092866495907572549054705470838073)) = box36647_12_gram127_run48 := by decide +kernel

private def box36647_12_gram127_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram127_run48.bind (run row36647Orientation.signs 5 0x76526542769072904270))).map Grid.toRows)
private def box36647_12_gram127_run56 : Option (Grid 11) := box36647_12_gram127_run56Rows.map Grid.ofRows
private theorem box36647_12_gram127_run56_eq : (box36647_12_gram127_run48.bind (run row36647Orientation.signs 5 0x76526542769072904270)) = box36647_12_gram127_run56 := by decide +kernel

private theorem box36647_12_gram127_run : box36647_12_gram125_right.bind (run row36647Orientation.signs 61 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065a96498645062605286a15061604182a5a465a265426521659564916481646152) = box36647_12_gram127_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065a96498645062605286a15061604182a5a465a265426521659564916481646152 box36647_12_gram127_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065a96498645062605286a15061604182a5 box36647_12_gram127_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065 box36647_12_gram127_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x7652654276907290427092866495907572549054705470838073879274928092407260528290957050979286907572547083807387927492809282904210928640619041829080925062 box36647_12_gram127_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x76526542769072904270928664959075725490547054708380738792749280924072605282909570509792869075725470838073879274928092 box36647_12_gram127_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097 box36647_12_gram127_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x7652654276907290427092866495907572549054705470838073 box36647_12_gram127_run48_eq (box36647_12_gram127_run56_eq)))))))

def box36647_12_gram127 : Tree 11 := .close 61 0x765265427690729042709286649590757254905470547083807387927492809240726052829095705097928690757254708380738792749280928290421092864061904182908092506260525061406190416041402192a64065a96498645062605286a15061604182a5a465a265426521659564916481646152
private theorem box36647_12_gram127_checked : box36647_12_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram125_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram127_run (by decide +kernel)

def box36647_12_gram125 : Tree 11 := .split 14 0x986486a18564816486a186a4a4614051502121a68194619498649164 5 6 (75534551577465) box36647_12_gram126 box36647_12_gram127
private theorem box36647_12_gram125_checked : box36647_12_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram111_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram125_run box36647_12_gram125_left_eq box36647_12_gram125_right_eq box36647_12_gram126_checked box36647_12_gram127_checked

def box36647_12_gram111 : Tree 11 := .split 2 0x9154a451 4 6 (-125243122861796) box36647_12_gram112 box36647_12_gram125
private theorem box36647_12_gram111_checked : box36647_12_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram110_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram111_run box36647_12_gram111_left_eq box36647_12_gram111_right_eq box36647_12_gram112_checked box36647_12_gram125_checked

private def box36647_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram110_right.bind (run row36647Orientation.signs 8 0x9541426586a48194a461916491546154a4526452615265424265956465424251))).map Grid.toRows)
private def box36647_12_gram128_run0 : Option (Grid 11) := box36647_12_gram128_run0Rows.map Grid.ofRows
private theorem box36647_12_gram128_run0_eq : (box36647_12_gram110_right.bind (run row36647Orientation.signs 8 0x9541426586a48194a461916491546154a4526452615265424265956465424251)) = box36647_12_gram128_run0 := by decide +kernel

private def box36647_12_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram128_run0.bind (run row36647Orientation.signs 8 0x9541426586a48194a461916491546154))).map Grid.toRows)
private def box36647_12_gram128_run8 : Option (Grid 11) := box36647_12_gram128_run8Rows.map Grid.ofRows
private theorem box36647_12_gram128_run8_eq : (box36647_12_gram128_run0.bind (run row36647Orientation.signs 8 0x9541426586a48194a461916491546154)) = box36647_12_gram128_run8 := by decide +kernel

private theorem box36647_12_gram128_run : box36647_12_gram110_right.bind (run row36647Orientation.signs 16 0x9541426586a48194a461916491546154a4526452615265424265956465424251) = box36647_12_gram128_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x9541426586a48194a461916491546154a4526452615265424265956465424251 box36647_12_gram128_run0_eq (box36647_12_gram128_run8_eq)

private def box36647_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram128_run8 0 0 4 6 (-134716556705572) false).map Grid.toRows)
private def box36647_12_gram128_left : Option (Grid 11) := box36647_12_gram128_leftRows.map Grid.ofRows
private theorem box36647_12_gram128_left_eq : splitChild? row36647Orientation.signs box36647_12_gram128_run8 0 0 4 6 (-134716556705572) false = box36647_12_gram128_left := by decide +kernel

private def box36647_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram128_run8 0 0 4 6 (-134716556705572) true).map Grid.toRows)
private def box36647_12_gram128_right : Option (Grid 11) := box36647_12_gram128_rightRows.map Grid.ofRows
private theorem box36647_12_gram128_right_eq : splitChild? row36647Orientation.signs box36647_12_gram128_run8 0 0 4 6 (-134716556705572) true = box36647_12_gram128_right := by decide +kernel

private def box36647_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram128_left.bind (run row36647Orientation.signs 8 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a2659164816472546154749261522165a964986485649264925486a495646542a461))).map Grid.toRows)
private def box36647_12_gram129_run0 : Option (Grid 11) := box36647_12_gram129_run0Rows.map Grid.ofRows
private theorem box36647_12_gram129_run0_eq : (box36647_12_gram128_left.bind (run row36647Orientation.signs 8 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a2659164816472546154749261522165a964986485649264925486a495646542a461)) = box36647_12_gram129_run0 := by decide +kernel

private def box36647_12_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram129_run0.bind (run row36647Orientation.signs 8 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a2659164816472546154749261522165a964))).map Grid.toRows)
private def box36647_12_gram129_run8 : Option (Grid 11) := box36647_12_gram129_run8Rows.map Grid.ofRows
private theorem box36647_12_gram129_run8_eq : (box36647_12_gram129_run0.bind (run row36647Orientation.signs 8 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a2659164816472546154749261522165a964)) = box36647_12_gram129_run8 := by decide +kernel

private def box36647_12_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram129_run8.bind (run row36647Orientation.signs 8 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a265))).map Grid.toRows)
private def box36647_12_gram129_run16 : Option (Grid 11) := box36647_12_gram129_run16Rows.map Grid.ofRows
private theorem box36647_12_gram129_run16_eq : (box36647_12_gram129_run8.bind (run row36647Orientation.signs 8 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a265)) = box36647_12_gram129_run16 := by decide +kernel

private def box36647_12_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram129_run16.bind (run row36647Orientation.signs 8 0x7210725470838073809287429041702182a942652165986471548273))).map Grid.toRows)
private def box36647_12_gram129_run24 : Option (Grid 11) := box36647_12_gram129_run24Rows.map Grid.ofRows
private theorem box36647_12_gram129_run24_eq : (box36647_12_gram129_run16.bind (run row36647Orientation.signs 8 0x7210725470838073809287429041702182a942652165986471548273)) = box36647_12_gram129_run24 := by decide +kernel

private def box36647_12_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram129_run24.bind (run row36647Orientation.signs 6 0x721072547083807380928742))).map Grid.toRows)
private def box36647_12_gram129_run32 : Option (Grid 11) := box36647_12_gram129_run32Rows.map Grid.ofRows
private theorem box36647_12_gram129_run32_eq : (box36647_12_gram129_run24.bind (run row36647Orientation.signs 6 0x721072547083807380928742)) = box36647_12_gram129_run32 := by decide +kernel

private theorem box36647_12_gram129_run : box36647_12_gram128_left.bind (run row36647Orientation.signs 38 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a2659164816472546154749261522165a964986485649264925486a495646542a461) = box36647_12_gram129_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a2659164816472546154749261522165a964986485649264925486a495646542a461 box36647_12_gram129_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a2659164816472546154749261522165a964 box36647_12_gram129_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a265 box36647_12_gram129_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x7210725470838073809287429041702182a942652165986471548273 box36647_12_gram129_run24_eq (box36647_12_gram129_run32_eq))))

def box36647_12_gram129 : Tree 11 := .close 38 0x7210725470838073809287429041702182a9426521659864715482737492874286a14051502182a982a5a2659164816472546154749261522165a964986485649264925486a495646542a461
private theorem box36647_12_gram129_checked : box36647_12_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram128_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram129_run (by decide +kernel)

private def box36647_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram128_right.bind (run row36647Orientation.signs 8 0x7054708387927492809298429042406142519051605140519541502182a5a26542652165956485649264916492546154546264526152654254616541))).map Grid.toRows)
private def box36647_12_gram130_run0 : Option (Grid 11) := box36647_12_gram130_run0Rows.map Grid.ofRows
private theorem box36647_12_gram130_run0_eq : (box36647_12_gram128_right.bind (run row36647Orientation.signs 8 0x7054708387927492809298429042406142519051605140519541502182a5a26542652165956485649264916492546154546264526152654254616541)) = box36647_12_gram130_run0 := by decide +kernel

private def box36647_12_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram130_run0.bind (run row36647Orientation.signs 8 0x7054708387927492809298429042406142519051605140519541502182a5a265426521659564856492649164))).map Grid.toRows)
private def box36647_12_gram130_run8 : Option (Grid 11) := box36647_12_gram130_run8Rows.map Grid.ofRows
private theorem box36647_12_gram130_run8_eq : (box36647_12_gram130_run0.bind (run row36647Orientation.signs 8 0x7054708387927492809298429042406142519051605140519541502182a5a265426521659564856492649164)) = box36647_12_gram130_run8 := by decide +kernel

private def box36647_12_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram130_run8.bind (run row36647Orientation.signs 8 0x70547083879274928092984290424061425190516051405195415021))).map Grid.toRows)
private def box36647_12_gram130_run16 : Option (Grid 11) := box36647_12_gram130_run16Rows.map Grid.ofRows
private theorem box36647_12_gram130_run16_eq : (box36647_12_gram130_run8.bind (run row36647Orientation.signs 8 0x70547083879274928092984290424061425190516051405195415021)) = box36647_12_gram130_run16 := by decide +kernel

private def box36647_12_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram130_run16.bind (run row36647Orientation.signs 6 0x705470838792749280929842))).map Grid.toRows)
private def box36647_12_gram130_run24 : Option (Grid 11) := box36647_12_gram130_run24Rows.map Grid.ofRows
private theorem box36647_12_gram130_run24_eq : (box36647_12_gram130_run16.bind (run row36647Orientation.signs 6 0x705470838792749280929842)) = box36647_12_gram130_run24 := by decide +kernel

private theorem box36647_12_gram130_run : box36647_12_gram128_right.bind (run row36647Orientation.signs 30 0x7054708387927492809298429042406142519051605140519541502182a5a26542652165956485649264916492546154546264526152654254616541) = box36647_12_gram130_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x7054708387927492809298429042406142519051605140519541502182a5a26542652165956485649264916492546154546264526152654254616541 box36647_12_gram130_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x7054708387927492809298429042406142519051605140519541502182a5a265426521659564856492649164 box36647_12_gram130_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x70547083879274928092984290424061425190516051405195415021 box36647_12_gram130_run16_eq (box36647_12_gram130_run24_eq)))

def box36647_12_gram130 : Tree 11 := .close 30 0x7054708387927492809298429042406142519051605140519541502182a5a26542652165956485649264916492546154546264526152654254616541
private theorem box36647_12_gram130_checked : box36647_12_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram130_run (by decide +kernel)

def box36647_12_gram128 : Tree 11 := .split 16 0x9541426586a48194a461916491546154a4526452615265424265956465424251 4 6 (-134716556705572) box36647_12_gram129 box36647_12_gram130
private theorem box36647_12_gram128_checked : box36647_12_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram110_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram128_run box36647_12_gram128_left_eq box36647_12_gram128_right_eq box36647_12_gram129_checked box36647_12_gram130_checked

def box36647_12_gram110 : Tree 11 := .split 3 0x21a6a2656152 4 5 (25825980293135) box36647_12_gram111 box36647_12_gram128
theorem box36647_12_gram110_checked : box36647_12_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram104_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram110_run box36647_12_gram110_left_eq box36647_12_gram110_right_eq box36647_12_gram111_checked box36647_12_gram128_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
