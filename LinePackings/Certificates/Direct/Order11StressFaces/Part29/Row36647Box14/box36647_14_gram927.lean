module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram926_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_14_gram927_run0 : Option (Grid 11) := box36647_14_gram927_run0Rows.map Grid.ofRows
private theorem box36647_14_gram927_run0_eq : (box36647_14_gram926_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265)) = box36647_14_gram927_run0 := by decide +kernel

private def box36647_14_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram927_run0.bind (run row36647Orientation.signs 4 0xa26565a2a26565a2))).map Grid.toRows)
private def box36647_14_gram927_run8 : Option (Grid 11) := box36647_14_gram927_run8Rows.map Grid.ofRows
private theorem box36647_14_gram927_run8_eq : (box36647_14_gram927_run0.bind (run row36647Orientation.signs 4 0xa26565a2a26565a2)) = box36647_14_gram927_run8 := by decide +kernel

private theorem box36647_14_gram927_run : box36647_14_gram926_left.bind (run row36647Orientation.signs 12 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265) = box36647_14_gram927_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265 box36647_14_gram927_run0_eq (box36647_14_gram927_run8_eq)

private def box36647_14_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram927_run8 0 0 4 5 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram927_left : Option (Grid 11) := box36647_14_gram927_leftRows.map Grid.ofRows
private theorem box36647_14_gram927_left_eq : splitChild? row36647Orientation.signs box36647_14_gram927_run8 0 0 4 5 (126695877778564) false = box36647_14_gram927_left := by decide +kernel

private def box36647_14_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram927_run8 0 0 4 5 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram927_right : Option (Grid 11) := box36647_14_gram927_rightRows.map Grid.ofRows
private theorem box36647_14_gram927_right_eq : splitChild? row36647Orientation.signs box36647_14_gram927_run8 0 0 4 5 (126695877778564) true = box36647_14_gram927_right := by decide +kernel

private def box36647_14_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram927_left.bind (run row36647Orientation.signs 4 0xa26565a2a26565a2))).map Grid.toRows)
private def box36647_14_gram928_run0 : Option (Grid 11) := box36647_14_gram928_run0Rows.map Grid.ofRows
private theorem box36647_14_gram928_run0_eq : (box36647_14_gram927_left.bind (run row36647Orientation.signs 4 0xa26565a2a26565a2)) = box36647_14_gram928_run0 := by decide +kernel

private theorem box36647_14_gram928_run : box36647_14_gram927_left.bind (run row36647Orientation.signs 4 0xa26565a2a26565a2) = box36647_14_gram928_run0 :=
  box36647_14_gram928_run0_eq

private def box36647_14_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram928_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
private def box36647_14_gram928_left : Option (Grid 11) := box36647_14_gram928_leftRows.map Grid.ofRows
private theorem box36647_14_gram928_left_eq : splitChild? row36647Orientation.signs box36647_14_gram928_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram928_left := by decide +kernel

private def box36647_14_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram928_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
private def box36647_14_gram928_right : Option (Grid 11) := box36647_14_gram928_rightRows.map Grid.ofRows
private theorem box36647_14_gram928_right_eq : splitChild? row36647Orientation.signs box36647_14_gram928_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram928_right := by decide +kernel

private def box36647_14_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram928_left.bind (run row36647Orientation.signs 8 0x21a66194a964915442a6a496a46586949564))).map Grid.toRows)
private def box36647_14_gram929_run0 : Option (Grid 11) := box36647_14_gram929_run0Rows.map Grid.ofRows
private theorem box36647_14_gram929_run0_eq : (box36647_14_gram928_left.bind (run row36647Orientation.signs 8 0x21a66194a964915442a6a496a46586949564)) = box36647_14_gram929_run0 := by decide +kernel

private def box36647_14_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram929_run0.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_14_gram929_run8 : Option (Grid 11) := box36647_14_gram929_run8Rows.map Grid.ofRows
private theorem box36647_14_gram929_run8_eq : (box36647_14_gram929_run0.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_14_gram929_run8 := by decide +kernel

private theorem box36647_14_gram929_run : box36647_14_gram928_left.bind (run row36647Orientation.signs 9 0x21a66194a964915442a6a496a46586949564) = box36647_14_gram929_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a66194a964915442a6a496a46586949564 box36647_14_gram929_run0_eq (box36647_14_gram929_run8_eq)

private def box36647_14_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram929_run8 0 0 4 5 (114367572421611) false).map Grid.toRows)
private def box36647_14_gram929_left : Option (Grid 11) := box36647_14_gram929_leftRows.map Grid.ofRows
private theorem box36647_14_gram929_left_eq : splitChild? row36647Orientation.signs box36647_14_gram929_run8 0 0 4 5 (114367572421611) false = box36647_14_gram929_left := by decide +kernel

private def box36647_14_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram929_run8 0 0 4 5 (114367572421611) true).map Grid.toRows)
private def box36647_14_gram929_right : Option (Grid 11) := box36647_14_gram929_rightRows.map Grid.ofRows
private theorem box36647_14_gram929_right_eq : splitChild? row36647Orientation.signs box36647_14_gram929_run8 0 0 4 5 (114367572421611) true = box36647_14_gram929_right := by decide +kernel

private def box36647_14_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram929_left.bind (run row36647Orientation.signs 8 0x90a1a06260525042a96190514051502121659154425121a5a4654265a16595646154))).map Grid.toRows)
private def box36647_14_gram930_run0 : Option (Grid 11) := box36647_14_gram930_run0Rows.map Grid.ofRows
private theorem box36647_14_gram930_run0_eq : (box36647_14_gram929_left.bind (run row36647Orientation.signs 8 0x90a1a06260525042a96190514051502121659154425121a5a4654265a16595646154)) = box36647_14_gram930_run0 := by decide +kernel

private def box36647_14_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram930_run0.bind (run row36647Orientation.signs 8 0x90a1a06260525042a9619051405150212165))).map Grid.toRows)
private def box36647_14_gram930_run8 : Option (Grid 11) := box36647_14_gram930_run8Rows.map Grid.ofRows
private theorem box36647_14_gram930_run8_eq : (box36647_14_gram930_run0.bind (run row36647Orientation.signs 8 0x90a1a06260525042a9619051405150212165)) = box36647_14_gram930_run8 := by decide +kernel

private def box36647_14_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram930_run8.bind (run row36647Orientation.signs 1 0x90a1))).map Grid.toRows)
private def box36647_14_gram930_run16 : Option (Grid 11) := box36647_14_gram930_run16Rows.map Grid.ofRows
private theorem box36647_14_gram930_run16_eq : (box36647_14_gram930_run8.bind (run row36647Orientation.signs 1 0x90a1)) = box36647_14_gram930_run16 := by decide +kernel

private theorem box36647_14_gram930_run : box36647_14_gram929_left.bind (run row36647Orientation.signs 17 0x90a1a06260525042a96190514051502121659154425121a5a4654265a16595646154) = box36647_14_gram930_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x90a1a06260525042a96190514051502121659154425121a5a4654265a16595646154 box36647_14_gram930_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x90a1a06260525042a9619051405150212165 box36647_14_gram930_run8_eq (box36647_14_gram930_run16_eq))

private def box36647_14_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram930_run16 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram930_left : Option (Grid 11) := box36647_14_gram930_leftRows.map Grid.ofRows
private theorem box36647_14_gram930_left_eq : splitChild? row36647Orientation.signs box36647_14_gram930_run16 0 0 4 6 (-188337404563329) false = box36647_14_gram930_left := by decide +kernel

private def box36647_14_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram930_run16 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram930_right : Option (Grid 11) := box36647_14_gram930_rightRows.map Grid.ofRows
private theorem box36647_14_gram930_right_eq : splitChild? row36647Orientation.signs box36647_14_gram930_run16 0 0 4 6 (-188337404563329) true = box36647_14_gram930_right := by decide +kernel

private def box36647_14_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram930_left.bind (run row36647Orientation.signs 8 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a17691405192a686a4a964765491547154749250424051502192a67495a465216595646154))).map Grid.toRows)
private def box36647_14_gram931_run0 : Option (Grid 11) := box36647_14_gram931_run0Rows.map Grid.ofRows
private theorem box36647_14_gram931_run0_eq : (box36647_14_gram930_left.bind (run row36647Orientation.signs 8 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a17691405192a686a4a964765491547154749250424051502192a67495a465216595646154)) = box36647_14_gram931_run0 := by decide +kernel

private def box36647_14_gram931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram931_run0.bind (run row36647Orientation.signs 8 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a17691405192a686a4a96476549154715474925042))).map Grid.toRows)
private def box36647_14_gram931_run8 : Option (Grid 11) := box36647_14_gram931_run8Rows.map Grid.ofRows
private theorem box36647_14_gram931_run8_eq : (box36647_14_gram931_run0.bind (run row36647Orientation.signs 8 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a17691405192a686a4a96476549154715474925042)) = box36647_14_gram931_run8 := by decide +kernel

private def box36647_14_gram931_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram931_run8.bind (run row36647Orientation.signs 8 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a176914051))).map Grid.toRows)
private def box36647_14_gram931_run16 : Option (Grid 11) := box36647_14_gram931_run16Rows.map Grid.ofRows
private theorem box36647_14_gram931_run16_eq : (box36647_14_gram931_run8.bind (run row36647Orientation.signs 8 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a176914051)) = box36647_14_gram931_run16 := by decide +kernel

private def box36647_14_gram931_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram931_run16.bind (run row36647Orientation.signs 8 0x5497957676949574765474927451712072a5a76570838742804270427691a761))).map Grid.toRows)
private def box36647_14_gram931_run24 : Option (Grid 11) := box36647_14_gram931_run24Rows.map Grid.ofRows
private theorem box36647_14_gram931_run24_eq : (box36647_14_gram931_run16.bind (run row36647Orientation.signs 8 0x5497957676949574765474927451712072a5a76570838742804270427691a761)) = box36647_14_gram931_run24 := by decide +kernel

private def box36647_14_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram931_run24.bind (run row36647Orientation.signs 8 0x54979576769495747654749274517120))).map Grid.toRows)
private def box36647_14_gram931_run32 : Option (Grid 11) := box36647_14_gram931_run32Rows.map Grid.ofRows
private theorem box36647_14_gram931_run32_eq : (box36647_14_gram931_run24.bind (run row36647Orientation.signs 8 0x54979576769495747654749274517120)) = box36647_14_gram931_run32 := by decide +kernel

private theorem box36647_14_gram931_run : box36647_14_gram930_left.bind (run row36647Orientation.signs 40 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a17691405192a686a4a964765491547154749250424051502192a67495a465216595646154) = box36647_14_gram931_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a17691405192a686a4a964765491547154749250424051502192a67495a465216595646154 box36647_14_gram931_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a17691405192a686a4a96476549154715474925042 box36647_14_gram931_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a176914051 box36647_14_gram931_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x5497957676949574765474927451712072a5a76570838742804270427691a761 box36647_14_gram931_run24_eq (box36647_14_gram931_run32_eq))))

def box36647_14_gram931 : Tree 11 := .close 40 0x5497957676949574765474927451712072a5a76570838742804270427691a76182a980a971659864749290a17691405192a686a4a964765491547154749250424051502192a67495a465216595646154
private theorem box36647_14_gram931_checked : box36647_14_gram931.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram930_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram931_run (by decide +kernel)

private def box36647_14_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram930_right.bind (run row36647Orientation.signs 8 0x70434382437270423240431040a882a480a480737492a062605287427042504240a140515021312082a980a97495a465926542652165a964986495646154))).map Grid.toRows)
private def box36647_14_gram932_run0 : Option (Grid 11) := box36647_14_gram932_run0Rows.map Grid.ofRows
private theorem box36647_14_gram932_run0_eq : (box36647_14_gram930_right.bind (run row36647Orientation.signs 8 0x70434382437270423240431040a882a480a480737492a062605287427042504240a140515021312082a980a97495a465926542652165a964986495646154)) = box36647_14_gram932_run0 := by decide +kernel

private def box36647_14_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram932_run0.bind (run row36647Orientation.signs 8 0x70434382437270423240431040a882a480a480737492a062605287427042504240a140515021312082a980a97495))).map Grid.toRows)
private def box36647_14_gram932_run8 : Option (Grid 11) := box36647_14_gram932_run8Rows.map Grid.ofRows
private theorem box36647_14_gram932_run8_eq : (box36647_14_gram932_run0.bind (run row36647Orientation.signs 8 0x70434382437270423240431040a882a480a480737492a062605287427042504240a140515021312082a980a97495)) = box36647_14_gram932_run8 := by decide +kernel

private def box36647_14_gram932_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram932_run8.bind (run row36647Orientation.signs 8 0x70434382437270423240431040a882a480a480737492a062605287427042))).map Grid.toRows)
private def box36647_14_gram932_run16 : Option (Grid 11) := box36647_14_gram932_run16Rows.map Grid.ofRows
private theorem box36647_14_gram932_run16_eq : (box36647_14_gram932_run8.bind (run row36647Orientation.signs 8 0x70434382437270423240431040a882a480a480737492a062605287427042)) = box36647_14_gram932_run16 := by decide +kernel

private def box36647_14_gram932_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram932_run16.bind (run row36647Orientation.signs 7 0x70434382437270423240431040a8))).map Grid.toRows)
private def box36647_14_gram932_run24 : Option (Grid 11) := box36647_14_gram932_run24Rows.map Grid.ofRows
private theorem box36647_14_gram932_run24_eq : (box36647_14_gram932_run16.bind (run row36647Orientation.signs 7 0x70434382437270423240431040a8)) = box36647_14_gram932_run24 := by decide +kernel

private theorem box36647_14_gram932_run : box36647_14_gram930_right.bind (run row36647Orientation.signs 31 0x70434382437270423240431040a882a480a480737492a062605287427042504240a140515021312082a980a97495a465926542652165a964986495646154) = box36647_14_gram932_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x70434382437270423240431040a882a480a480737492a062605287427042504240a140515021312082a980a97495a465926542652165a964986495646154 box36647_14_gram932_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x70434382437270423240431040a882a480a480737492a062605287427042504240a140515021312082a980a97495 box36647_14_gram932_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x70434382437270423240431040a882a480a480737492a062605287427042 box36647_14_gram932_run16_eq (box36647_14_gram932_run24_eq)))

def box36647_14_gram932 : Tree 11 := .close 31 0x70434382437270423240431040a882a480a480737492a062605287427042504240a140515021312082a980a97495a465926542652165a964986495646154
private theorem box36647_14_gram932_checked : box36647_14_gram932.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram930_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram932_run (by decide +kernel)

def box36647_14_gram930 : Tree 11 := .split 17 0x90a1a06260525042a96190514051502121659154425121a5a4654265a16595646154 4 6 (-188337404563329) box36647_14_gram931 box36647_14_gram932
private theorem box36647_14_gram930_checked : box36647_14_gram930.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram929_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram930_run box36647_14_gram930_left_eq box36647_14_gram930_right_eq box36647_14_gram931_checked box36647_14_gram932_checked

private def box36647_14_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram929_right.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a682a6216592a491a49154a961425121a6a4654265a16598649564865491546154))).map Grid.toRows)
private def box36647_14_gram933_run0 : Option (Grid 11) := box36647_14_gram933_run0Rows.map Grid.ofRows
private theorem box36647_14_gram933_run0_eq : (box36647_14_gram929_right.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a682a6216592a491a49154a961425121a6a4654265a16598649564865491546154)) = box36647_14_gram933_run0 := by decide +kernel

private def box36647_14_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram933_run0.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a682a6216592a491a49154a961425121a6))).map Grid.toRows)
private def box36647_14_gram933_run8 : Option (Grid 11) := box36647_14_gram933_run8Rows.map Grid.ofRows
private theorem box36647_14_gram933_run8_eq : (box36647_14_gram933_run0.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a682a6216592a491a49154a961425121a6)) = box36647_14_gram933_run8 := by decide +kernel

private def box36647_14_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram933_run8.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a6))).map Grid.toRows)
private def box36647_14_gram933_run16 : Option (Grid 11) := box36647_14_gram933_run16Rows.map Grid.ofRows
private theorem box36647_14_gram933_run16_eq : (box36647_14_gram933_run8.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a6)) = box36647_14_gram933_run16 := by decide +kernel

private def box36647_14_gram933_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram933_run16.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a6))).map Grid.toRows)
private def box36647_14_gram933_run24 : Option (Grid 11) := box36647_14_gram933_run24Rows.map Grid.ofRows
private theorem box36647_14_gram933_run24_eq : (box36647_14_gram933_run16.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a6)) = box36647_14_gram933_run24 := by decide +kernel

private def box36647_14_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram933_run24.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a742874270427691))).map Grid.toRows)
private def box36647_14_gram933_run32 : Option (Grid 11) := box36647_14_gram933_run32Rows.map Grid.ofRows
private theorem box36647_14_gram933_run32_eq : (box36647_14_gram933_run24.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a742874270427691)) = box36647_14_gram933_run32 := by decide +kernel

private def box36647_14_gram933_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram933_run32.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5))).map Grid.toRows)
private def box36647_14_gram933_run40 : Option (Grid 11) := box36647_14_gram933_run40Rows.map Grid.ofRows
private theorem box36647_14_gram933_run40_eq : (box36647_14_gram933_run32.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5)) = box36647_14_gram933_run40 := by decide +kernel

private def box36647_14_gram933_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram933_run40.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a9))).map Grid.toRows)
private def box36647_14_gram933_run48 : Option (Grid 11) := box36647_14_gram933_run48Rows.map Grid.ofRows
private theorem box36647_14_gram933_run48_eq : (box36647_14_gram933_run40.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a9)) = box36647_14_gram933_run48 := by decide +kernel

private def box36647_14_gram933_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram933_run48.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a7657165769463847654827374824382867263724372874285428732824082303210))).map Grid.toRows)
private def box36647_14_gram933_run56 : Option (Grid 11) := box36647_14_gram933_run56Rows.map Grid.ofRows
private theorem box36647_14_gram933_run56_eq : (box36647_14_gram933_run48.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a7657165769463847654827374824382867263724372874285428732824082303210)) = box36647_14_gram933_run56 := by decide +kernel

private def box36647_14_gram933_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram933_run56.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a76571657694638476548273748243828672))).map Grid.toRows)
private def box36647_14_gram933_run64 : Option (Grid 11) := box36647_14_gram933_run64Rows.map Grid.ofRows
private theorem box36647_14_gram933_run64_eq : (box36647_14_gram933_run56.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a76571657694638476548273748243828672)) = box36647_14_gram933_run64 := by decide +kernel

private def box36647_14_gram933_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram933_run64.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765))).map Grid.toRows)
private def box36647_14_gram933_run72 : Option (Grid 11) := box36647_14_gram933_run72Rows.map Grid.ofRows
private theorem box36647_14_gram933_run72_eq : (box36647_14_gram933_run64.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765)) = box36647_14_gram933_run72 := by decide +kernel

private theorem box36647_14_gram933_run : box36647_14_gram929_right.bind (run row36647Orientation.signs 80 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a682a6216592a491a49154a961425121a6a4654265a16598649564865491546154) = box36647_14_gram933_run72 :=
  run_from_eq row36647Orientation.signs 8 72 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a682a6216592a491a49154a961425121a6a4654265a16598649564865491546154 box36647_14_gram933_run0_eq (run_from_eq row36647Orientation.signs 8 64 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a682a6216592a491a49154a961425121a6 box36647_14_gram933_run8_eq (run_from_eq row36647Orientation.signs 8 56 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a6 box36647_14_gram933_run16_eq (run_from_eq row36647Orientation.signs 8 48 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a6 box36647_14_gram933_run24_eq (run_from_eq row36647Orientation.signs 8 40 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a742874270427691 box36647_14_gram933_run32_eq (run_from_eq row36647Orientation.signs 8 32 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5 box36647_14_gram933_run40_eq (run_from_eq row36647Orientation.signs 8 24 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a9 box36647_14_gram933_run48_eq (run_from_eq row36647Orientation.signs 8 16 0x31203210328782a6317672a58675a7657165769463847654827374824382867263724372874285428732824082303210 box36647_14_gram933_run56_eq (run_from_eq row36647Orientation.signs 8 8 0x31203210328782a6317672a58675a76571657694638476548273748243828672 box36647_14_gram933_run64_eq (box36647_14_gram933_run72_eq)))))))))

def box36647_14_gram933 : Tree 11 := .close 80 0x31203210328782a6317672a58675a765716576946384765482737482438286726372437287428542873282408230321082a980733172984287423120321082a97165749298427691318082a981a972a5a765716580739842a74287427042769182a97654715474929842405182a992a698425042a96140515021312082a992a682a6216592a491a49154a961425121a6a4654265a16598649564865491546154
private theorem box36647_14_gram933_checked : box36647_14_gram933.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram929_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram933_run (by decide +kernel)

def box36647_14_gram929 : Tree 11 := .split 9 0x21a66194a964915442a6a496a46586949564 4 5 (114367572421611) box36647_14_gram930 box36647_14_gram933
private theorem box36647_14_gram929_checked : box36647_14_gram929.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram928_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram929_run box36647_14_gram929_left_eq box36647_14_gram929_right_eq box36647_14_gram930_checked box36647_14_gram933_checked

private def box36647_14_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram928_right.bind (run row36647Orientation.signs 8 0x54625461425121a642656194915442a69564))).map Grid.toRows)
private def box36647_14_gram934_run0 : Option (Grid 11) := box36647_14_gram934_run0Rows.map Grid.ofRows
private theorem box36647_14_gram934_run0_eq : (box36647_14_gram928_right.bind (run row36647Orientation.signs 8 0x54625461425121a642656194915442a69564)) = box36647_14_gram934_run0 := by decide +kernel

private def box36647_14_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram934_run0.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_14_gram934_run8 : Option (Grid 11) := box36647_14_gram934_run8Rows.map Grid.ofRows
private theorem box36647_14_gram934_run8_eq : (box36647_14_gram934_run0.bind (run row36647Orientation.signs 1 0x5462)) = box36647_14_gram934_run8 := by decide +kernel

private theorem box36647_14_gram934_run : box36647_14_gram928_right.bind (run row36647Orientation.signs 9 0x54625461425121a642656194915442a69564) = box36647_14_gram934_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x54625461425121a642656194915442a69564 box36647_14_gram934_run0_eq (box36647_14_gram934_run8_eq)

def box36647_14_gram934 : Tree 11 := .close 9 0x54625461425121a642656194915442a69564
private theorem box36647_14_gram934_checked : box36647_14_gram934.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram928_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram934_run (by decide +kernel)

def box36647_14_gram928 : Tree 11 := .split 4 0xa26565a2a26565a2 4 6 (-176009099206376) box36647_14_gram929 box36647_14_gram934
private theorem box36647_14_gram928_checked : box36647_14_gram928.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram927_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram928_run box36647_14_gram928_left_eq box36647_14_gram928_right_eq box36647_14_gram929_checked box36647_14_gram934_checked

private def box36647_14_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram927_right.bind (run row36647Orientation.signs 6 0x65a2a26565a2a26565a27451))).map Grid.toRows)
private def box36647_14_gram935_run0 : Option (Grid 11) := box36647_14_gram935_run0Rows.map Grid.ofRows
private theorem box36647_14_gram935_run0_eq : (box36647_14_gram927_right.bind (run row36647Orientation.signs 6 0x65a2a26565a2a26565a27451)) = box36647_14_gram935_run0 := by decide +kernel

private theorem box36647_14_gram935_run : box36647_14_gram927_right.bind (run row36647Orientation.signs 6 0x65a2a26565a2a26565a27451) = box36647_14_gram935_run0 :=
  box36647_14_gram935_run0_eq

private def box36647_14_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram935_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
private def box36647_14_gram935_left : Option (Grid 11) := box36647_14_gram935_leftRows.map Grid.ofRows
private theorem box36647_14_gram935_left_eq : splitChild? row36647Orientation.signs box36647_14_gram935_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram935_left := by decide +kernel

private def box36647_14_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram935_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
private def box36647_14_gram935_right : Option (Grid 11) := box36647_14_gram935_rightRows.map Grid.ofRows
private theorem box36647_14_gram935_right_eq : splitChild? row36647Orientation.signs box36647_14_gram935_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram935_right := by decide +kernel

private def box36647_14_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram935_left.bind (run row36647Orientation.signs 8 0x618481a995a6a961618481a9a961618481a9a96121a6618481a986a491a4a964a496a46598648654))).map Grid.toRows)
private def box36647_14_gram936_run0 : Option (Grid 11) := box36647_14_gram936_run0Rows.map Grid.ofRows
private theorem box36647_14_gram936_run0_eq : (box36647_14_gram935_left.bind (run row36647Orientation.signs 8 0x618481a995a6a961618481a9a961618481a9a96121a6618481a986a491a4a964a496a46598648654)) = box36647_14_gram936_run0 := by decide +kernel

private def box36647_14_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram936_run0.bind (run row36647Orientation.signs 8 0x618481a995a6a961618481a9a961618481a9a96121a66184))).map Grid.toRows)
private def box36647_14_gram936_run8 : Option (Grid 11) := box36647_14_gram936_run8Rows.map Grid.ofRows
private theorem box36647_14_gram936_run8_eq : (box36647_14_gram936_run0.bind (run row36647Orientation.signs 8 0x618481a995a6a961618481a9a961618481a9a96121a66184)) = box36647_14_gram936_run8 := by decide +kernel

private def box36647_14_gram936_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram936_run8.bind (run row36647Orientation.signs 4 0x618481a995a6a961))).map Grid.toRows)
private def box36647_14_gram936_run16 : Option (Grid 11) := box36647_14_gram936_run16Rows.map Grid.ofRows
private theorem box36647_14_gram936_run16_eq : (box36647_14_gram936_run8.bind (run row36647Orientation.signs 4 0x618481a995a6a961)) = box36647_14_gram936_run16 := by decide +kernel

private theorem box36647_14_gram936_run : box36647_14_gram935_left.bind (run row36647Orientation.signs 20 0x618481a995a6a961618481a9a961618481a9a96121a6618481a986a491a4a964a496a46598648654) = box36647_14_gram936_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x618481a995a6a961618481a9a961618481a9a96121a6618481a986a491a4a964a496a46598648654 box36647_14_gram936_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x618481a995a6a961618481a9a961618481a9a96121a66184 box36647_14_gram936_run8_eq (box36647_14_gram936_run16_eq))

private def box36647_14_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram936_run16 0 0 4 5 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram936_left : Option (Grid 11) := box36647_14_gram936_leftRows.map Grid.ofRows
private theorem box36647_14_gram936_left_eq : splitChild? row36647Orientation.signs box36647_14_gram936_run16 0 0 4 5 (139024183135517) false = box36647_14_gram936_left := by decide +kernel

private def box36647_14_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram936_run16 0 0 4 5 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram936_right : Option (Grid 11) := box36647_14_gram936_rightRows.map Grid.ofRows
private theorem box36647_14_gram936_right_eq : splitChild? row36647Orientation.signs box36647_14_gram936_run16 0 0 4 5 (139024183135517) true = box36647_14_gram936_right := by decide +kernel

private def box36647_14_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram936_left.bind (run row36647Orientation.signs 8 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a961405182a992a6426592a491a49154a062a961425150213120a465a165216595646154))).map Grid.toRows)
private def box36647_14_gram937_run0 : Option (Grid 11) := box36647_14_gram937_run0Rows.map Grid.ofRows
private theorem box36647_14_gram937_run0_eq : (box36647_14_gram936_left.bind (run row36647Orientation.signs 8 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a961405182a992a6426592a491a49154a062a961425150213120a465a165216595646154)) = box36647_14_gram937_run0 := by decide +kernel

private def box36647_14_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram937_run0.bind (run row36647Orientation.signs 8 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a961405182a992a6426592a491a49154a062a961))).map Grid.toRows)
private def box36647_14_gram937_run8 : Option (Grid 11) := box36647_14_gram937_run8Rows.map Grid.ofRows
private theorem box36647_14_gram937_run8_eq : (box36647_14_gram937_run0.bind (run row36647Orientation.signs 8 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a961405182a992a6426592a491a49154a062a961)) = box36647_14_gram937_run8 := by decide +kernel

private def box36647_14_gram937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram937_run8.bind (run row36647Orientation.signs 8 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a9614051))).map Grid.toRows)
private def box36647_14_gram937_run16 : Option (Grid 11) := box36647_14_gram937_run16Rows.map Grid.ofRows
private theorem box36647_14_gram937_run16_eq : (box36647_14_gram937_run8.bind (run row36647Orientation.signs 8 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a9614051)) = box36647_14_gram937_run16 := by decide +kernel

private def box36647_14_gram937_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram937_run16.bind (run row36647Orientation.signs 8 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a9))).map Grid.toRows)
private def box36647_14_gram937_run24 : Option (Grid 11) := box36647_14_gram937_run24Rows.map Grid.ofRows
private theorem box36647_14_gram937_run24_eq : (box36647_14_gram937_run16.bind (run row36647Orientation.signs 8 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a9)) = box36647_14_gram937_run24 := by decide +kernel

private def box36647_14_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram937_run24.bind (run row36647Orientation.signs 8 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a762))).map Grid.toRows)
private def box36647_14_gram937_run32 : Option (Grid 11) := box36647_14_gram937_run32Rows.map Grid.ofRows
private theorem box36647_14_gram937_run32_eq : (box36647_14_gram937_run24.bind (run row36647Orientation.signs 8 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a762)) = box36647_14_gram937_run32 := by decide +kernel

private def box36647_14_gram937_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram937_run32.bind (run row36647Orientation.signs 8 0x2084408380734073749243824372874280427042824032404310))).map Grid.toRows)
private def box36647_14_gram937_run40 : Option (Grid 11) := box36647_14_gram937_run40Rows.map Grid.ofRows
private theorem box36647_14_gram937_run40_eq : (box36647_14_gram937_run32.bind (run row36647Orientation.signs 8 0x2084408380734073749243824372874280427042824032404310)) = box36647_14_gram937_run40 := by decide +kernel

private def box36647_14_gram937_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram937_run40.bind (run row36647Orientation.signs 5 0x20844083807340737492))).map Grid.toRows)
private def box36647_14_gram937_run48 : Option (Grid 11) := box36647_14_gram937_run48Rows.map Grid.ofRows
private theorem box36647_14_gram937_run48_eq : (box36647_14_gram937_run40.bind (run row36647Orientation.signs 5 0x20844083807340737492)) = box36647_14_gram937_run48 := by decide +kernel

private theorem box36647_14_gram937_run : box36647_14_gram936_left.bind (run row36647Orientation.signs 53 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a961405182a992a6426592a491a49154a062a961425150213120a465a165216595646154) = box36647_14_gram937_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a961405182a992a6426592a491a49154a062a961425150213120a465a165216595646154 box36647_14_gram937_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a961405182a992a6426592a491a49154a062a961 box36647_14_gram937_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a9614051 box36647_14_gram937_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a9 box36647_14_gram937_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a762 box36647_14_gram937_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x2084408380734073749243824372874280427042824032404310 box36647_14_gram937_run40_eq (box36647_14_gram937_run48_eq))))))

def box36647_14_gram937 : Tree 11 := .close 53 0x208440838073407374924382437287428042704282403240431082a940a872a5a765708380737492a76298428742a042804270427691405182a992a676547154749298425042a961405182a992a6426592a491a49154a062a961425150213120a465a165216595646154
private theorem box36647_14_gram937_checked : box36647_14_gram937.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram936_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram937_run (by decide +kernel)

private def box36647_14_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram936_right.bind (run row36647Orientation.signs 8 0x72a5a765716576917165769171657042769171547492a79192a6749671657691a961405191a450424251312042a6a46521657694715461547451))).map Grid.toRows)
private def box36647_14_gram938_run0 : Option (Grid 11) := box36647_14_gram938_run0Rows.map Grid.ofRows
private theorem box36647_14_gram938_run0_eq : (box36647_14_gram936_right.bind (run row36647Orientation.signs 8 0x72a5a765716576917165769171657042769171547492a79192a6749671657691a961405191a450424251312042a6a46521657694715461547451)) = box36647_14_gram938_run0 := by decide +kernel

private def box36647_14_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram938_run0.bind (run row36647Orientation.signs 8 0x72a5a765716576917165769171657042769171547492a79192a6749671657691a961405191a450424251))).map Grid.toRows)
private def box36647_14_gram938_run8 : Option (Grid 11) := box36647_14_gram938_run8Rows.map Grid.ofRows
private theorem box36647_14_gram938_run8_eq : (box36647_14_gram938_run0.bind (run row36647Orientation.signs 8 0x72a5a765716576917165769171657042769171547492a79192a6749671657691a961405191a450424251)) = box36647_14_gram938_run8 := by decide +kernel

private def box36647_14_gram938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram938_run8.bind (run row36647Orientation.signs 8 0x72a5a765716576917165769171657042769171547492a79192a6))).map Grid.toRows)
private def box36647_14_gram938_run16 : Option (Grid 11) := box36647_14_gram938_run16Rows.map Grid.ofRows
private theorem box36647_14_gram938_run16_eq : (box36647_14_gram938_run8.bind (run row36647Orientation.signs 8 0x72a5a765716576917165769171657042769171547492a79192a6)) = box36647_14_gram938_run16 := by decide +kernel

private def box36647_14_gram938_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram938_run16.bind (run row36647Orientation.signs 5 0x72a5a765716576917165))).map Grid.toRows)
private def box36647_14_gram938_run24 : Option (Grid 11) := box36647_14_gram938_run24Rows.map Grid.ofRows
private theorem box36647_14_gram938_run24_eq : (box36647_14_gram938_run16.bind (run row36647Orientation.signs 5 0x72a5a765716576917165)) = box36647_14_gram938_run24 := by decide +kernel

private theorem box36647_14_gram938_run : box36647_14_gram936_right.bind (run row36647Orientation.signs 29 0x72a5a765716576917165769171657042769171547492a79192a6749671657691a961405191a450424251312042a6a46521657694715461547451) = box36647_14_gram938_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x72a5a765716576917165769171657042769171547492a79192a6749671657691a961405191a450424251312042a6a46521657694715461547451 box36647_14_gram938_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x72a5a765716576917165769171657042769171547492a79192a6749671657691a961405191a450424251 box36647_14_gram938_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x72a5a765716576917165769171657042769171547492a79192a6 box36647_14_gram938_run16_eq (box36647_14_gram938_run24_eq)))

private def box36647_14_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram938_run24 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram938_left : Option (Grid 11) := box36647_14_gram938_leftRows.map Grid.ofRows
private theorem box36647_14_gram938_left_eq : splitChild? row36647Orientation.signs box36647_14_gram938_run24 0 0 4 6 (-188337404563329) false = box36647_14_gram938_left := by decide +kernel

private def box36647_14_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram938_run24 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram938_right : Option (Grid 11) := box36647_14_gram938_rightRows.map Grid.ofRows
private theorem box36647_14_gram938_right_eq : splitChild? row36647Orientation.signs box36647_14_gram938_run24 0 0 4 6 (-188337404563329) true = box36647_14_gram938_right := by decide +kernel

private def box36647_14_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram938_left.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a96480738742a0427042425182a982a642a6a496a4652165986486546154))).map Grid.toRows)
private def box36647_14_gram939_run0 : Option (Grid 11) := box36647_14_gram939_run0Rows.map Grid.ofRows
private theorem box36647_14_gram939_run0_eq : (box36647_14_gram938_left.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a96480738742a0427042425182a982a642a6a496a4652165986486546154)) = box36647_14_gram939_run0 := by decide +kernel

private def box36647_14_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram939_run0.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a96480738742a0427042425182a9))).map Grid.toRows)
private def box36647_14_gram939_run8 : Option (Grid 11) := box36647_14_gram939_run8Rows.map Grid.ofRows
private theorem box36647_14_gram939_run8_eq : (box36647_14_gram939_run0.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a96480738742a0427042425182a9)) = box36647_14_gram939_run8 := by decide +kernel

private def box36647_14_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram939_run8.bind (run row36647Orientation.signs 4 0x87323240431082a9))).map Grid.toRows)
private def box36647_14_gram939_run16 : Option (Grid 11) := box36647_14_gram939_run16Rows.map Grid.ofRows
private theorem box36647_14_gram939_run16_eq : (box36647_14_gram939_run8.bind (run row36647Orientation.signs 4 0x87323240431082a9)) = box36647_14_gram939_run16 := by decide +kernel

private theorem box36647_14_gram939_run : box36647_14_gram938_left.bind (run row36647Orientation.signs 20 0x87323240431082a940a8a96480738742a0427042425182a982a642a6a496a4652165986486546154) = box36647_14_gram939_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x87323240431082a940a8a96480738742a0427042425182a982a642a6a496a4652165986486546154 box36647_14_gram939_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x87323240431082a940a8a96480738742a0427042425182a9 box36647_14_gram939_run8_eq (box36647_14_gram939_run16_eq))

def box36647_14_gram939 : Tree 11 := .close 20 0x87323240431082a940a8a96480738742a0427042425182a982a642a6a496a4652165986486546154
private theorem box36647_14_gram939_checked : box36647_14_gram939.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram938_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram939_run (by decide +kernel)

private def box36647_14_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram938_right.bind (run row36647Orientation.signs 8 0x7321724021303120321040a83176426571656384708380734382637243728742a0428042704276914251321082a942a63176a4657165216598646154637276913270))).map Grid.toRows)
private def box36647_14_gram940_run0 : Option (Grid 11) := box36647_14_gram940_run0Rows.map Grid.ofRows
private theorem box36647_14_gram940_run0_eq : (box36647_14_gram938_right.bind (run row36647Orientation.signs 8 0x7321724021303120321040a83176426571656384708380734382637243728742a0428042704276914251321082a942a63176a4657165216598646154637276913270)) = box36647_14_gram940_run0 := by decide +kernel

private def box36647_14_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram940_run0.bind (run row36647Orientation.signs 8 0x7321724021303120321040a83176426571656384708380734382637243728742a0428042704276914251321082a942a63176))).map Grid.toRows)
private def box36647_14_gram940_run8 : Option (Grid 11) := box36647_14_gram940_run8Rows.map Grid.ofRows
private theorem box36647_14_gram940_run8_eq : (box36647_14_gram940_run0.bind (run row36647Orientation.signs 8 0x7321724021303120321040a83176426571656384708380734382637243728742a0428042704276914251321082a942a63176)) = box36647_14_gram940_run8 := by decide +kernel

private def box36647_14_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram940_run8.bind (run row36647Orientation.signs 8 0x7321724021303120321040a83176426571656384708380734382637243728742a042))).map Grid.toRows)
private def box36647_14_gram940_run16 : Option (Grid 11) := box36647_14_gram940_run16Rows.map Grid.ofRows
private theorem box36647_14_gram940_run16_eq : (box36647_14_gram940_run8.bind (run row36647Orientation.signs 8 0x7321724021303120321040a83176426571656384708380734382637243728742a042)) = box36647_14_gram940_run16 := by decide +kernel

private def box36647_14_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram940_run16.bind (run row36647Orientation.signs 8 0x7321724021303120321040a8317642657165))).map Grid.toRows)
private def box36647_14_gram940_run24 : Option (Grid 11) := box36647_14_gram940_run24Rows.map Grid.ofRows
private theorem box36647_14_gram940_run24_eq : (box36647_14_gram940_run16.bind (run row36647Orientation.signs 8 0x7321724021303120321040a8317642657165)) = box36647_14_gram940_run24 := by decide +kernel

private def box36647_14_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram940_run24.bind (run row36647Orientation.signs 1 0x7321))).map Grid.toRows)
private def box36647_14_gram940_run32 : Option (Grid 11) := box36647_14_gram940_run32Rows.map Grid.ofRows
private theorem box36647_14_gram940_run32_eq : (box36647_14_gram940_run24.bind (run row36647Orientation.signs 1 0x7321)) = box36647_14_gram940_run32 := by decide +kernel

private theorem box36647_14_gram940_run : box36647_14_gram938_right.bind (run row36647Orientation.signs 33 0x7321724021303120321040a83176426571656384708380734382637243728742a0428042704276914251321082a942a63176a4657165216598646154637276913270) = box36647_14_gram940_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x7321724021303120321040a83176426571656384708380734382637243728742a0428042704276914251321082a942a63176a4657165216598646154637276913270 box36647_14_gram940_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x7321724021303120321040a83176426571656384708380734382637243728742a0428042704276914251321082a942a63176 box36647_14_gram940_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x7321724021303120321040a83176426571656384708380734382637243728742a042 box36647_14_gram940_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x7321724021303120321040a8317642657165 box36647_14_gram940_run24_eq (box36647_14_gram940_run32_eq))))

def box36647_14_gram940 : Tree 11 := .close 33 0x7321724021303120321040a83176426571656384708380734382637243728742a0428042704276914251321082a942a63176a4657165216598646154637276913270
private theorem box36647_14_gram940_checked : box36647_14_gram940.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram938_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram940_run (by decide +kernel)

def box36647_14_gram938 : Tree 11 := .split 29 0x72a5a765716576917165769171657042769171547492a79192a6749671657691a961405191a450424251312042a6a46521657694715461547451 4 6 (-188337404563329) box36647_14_gram939 box36647_14_gram940
private theorem box36647_14_gram938_checked : box36647_14_gram938.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram936_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram938_run box36647_14_gram938_left_eq box36647_14_gram938_right_eq box36647_14_gram939_checked box36647_14_gram940_checked

def box36647_14_gram936 : Tree 11 := .split 20 0x618481a995a6a961618481a9a961618481a9a96121a6618481a986a491a4a964a496a46598648654 4 5 (139024183135517) box36647_14_gram937 box36647_14_gram938
private theorem box36647_14_gram936_checked : box36647_14_gram936.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram935_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram936_run box36647_14_gram936_left_eq box36647_14_gram936_right_eq box36647_14_gram937_checked box36647_14_gram938_checked

private def box36647_14_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram935_right.bind (run row36647Orientation.signs 8 0xa652654254616451425121656154618481a921a992a6426586a491a4a964986442a6a465))).map Grid.toRows)
private def box36647_14_gram941_run0 : Option (Grid 11) := box36647_14_gram941_run0Rows.map Grid.ofRows
private theorem box36647_14_gram941_run0_eq : (box36647_14_gram935_right.bind (run row36647Orientation.signs 8 0xa652654254616451425121656154618481a921a992a6426586a491a4a964986442a6a465)) = box36647_14_gram941_run0 := by decide +kernel

private def box36647_14_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram941_run0.bind (run row36647Orientation.signs 8 0xa652654254616451425121656154618481a921a9))).map Grid.toRows)
private def box36647_14_gram941_run8 : Option (Grid 11) := box36647_14_gram941_run8Rows.map Grid.ofRows
private theorem box36647_14_gram941_run8_eq : (box36647_14_gram941_run0.bind (run row36647Orientation.signs 8 0xa652654254616451425121656154618481a921a9)) = box36647_14_gram941_run8 := by decide +kernel

private def box36647_14_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram941_run8.bind (run row36647Orientation.signs 2 0xa6526542))).map Grid.toRows)
private def box36647_14_gram941_run16 : Option (Grid 11) := box36647_14_gram941_run16Rows.map Grid.ofRows
private theorem box36647_14_gram941_run16_eq : (box36647_14_gram941_run8.bind (run row36647Orientation.signs 2 0xa6526542)) = box36647_14_gram941_run16 := by decide +kernel

private theorem box36647_14_gram941_run : box36647_14_gram935_right.bind (run row36647Orientation.signs 18 0xa652654254616451425121656154618481a921a992a6426586a491a4a964986442a6a465) = box36647_14_gram941_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0xa652654254616451425121656154618481a921a992a6426586a491a4a964986442a6a465 box36647_14_gram941_run0_eq (run_from_eq row36647Orientation.signs 8 2 0xa652654254616451425121656154618481a921a9 box36647_14_gram941_run8_eq (box36647_14_gram941_run16_eq))

def box36647_14_gram941 : Tree 11 := .close 18 0xa652654254616451425121656154618481a921a992a6426586a491a4a964986442a6a465
private theorem box36647_14_gram941_checked : box36647_14_gram941.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram935_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram941_run (by decide +kernel)

def box36647_14_gram935 : Tree 11 := .split 6 0x65a2a26565a2a26565a27451 4 6 (-176009099206376) box36647_14_gram936 box36647_14_gram941
private theorem box36647_14_gram935_checked : box36647_14_gram935.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram927_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram935_run box36647_14_gram935_left_eq box36647_14_gram935_right_eq box36647_14_gram936_checked box36647_14_gram941_checked

def box36647_14_gram927 : Tree 11 := .split 12 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265 4 5 (126695877778564) box36647_14_gram928 box36647_14_gram935
theorem box36647_14_gram927_checked : box36647_14_gram927.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram926_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram927_run box36647_14_gram927_left_eq box36647_14_gram927_right_eq box36647_14_gram928_checked box36647_14_gram935_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
