module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram786_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_13_gram787_run0 : Option (Grid 11) := box36647_13_gram787_run0Rows.map Grid.ofRows
private theorem box36647_13_gram787_run0_eq : (box36647_13_gram786_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a261a5a265)) = box36647_13_gram787_run0 := by decide +kernel

private def box36647_13_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram787_run0.bind (run row36647Orientation.signs 2 0xa26565a2))).map Grid.toRows)
private def box36647_13_gram787_run8 : Option (Grid 11) := box36647_13_gram787_run8Rows.map Grid.ofRows
private theorem box36647_13_gram787_run8_eq : (box36647_13_gram787_run0.bind (run row36647Orientation.signs 2 0xa26565a2)) = box36647_13_gram787_run8 := by decide +kernel

private theorem box36647_13_gram787_run : box36647_13_gram786_left.bind (run row36647Orientation.signs 10 0xa26565a2a26565a2a26565a2a26565a261a5a265) = box36647_13_gram787_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa26565a2a26565a2a26565a2a26565a261a5a265 box36647_13_gram787_run0_eq (box36647_13_gram787_run8_eq)

private def box36647_13_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram787_run8 0 0 4 5 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram787_left : Option (Grid 11) := box36647_13_gram787_leftRows.map Grid.ofRows
private theorem box36647_13_gram787_left_eq : splitChild? row36647Orientation.signs box36647_13_gram787_run8 0 0 4 5 (125969007956762) false = box36647_13_gram787_left := by decide +kernel

private def box36647_13_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram787_run8 0 0 4 5 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram787_right : Option (Grid 11) := box36647_13_gram787_rightRows.map Grid.ofRows
private theorem box36647_13_gram787_right_eq : splitChild? row36647Orientation.signs box36647_13_gram787_run8 0 0 4 5 (125969007956762) true = box36647_13_gram787_right := by decide +kernel

private theorem box36647_13_gram788_run : box36647_13_gram787_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram787_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram787_left

private def box36647_13_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram787_left 0 0 4 6 (-175480232555113) false).map Grid.toRows)
private def box36647_13_gram788_left : Option (Grid 11) := box36647_13_gram788_leftRows.map Grid.ofRows
private theorem box36647_13_gram788_left_eq : splitChild? row36647Orientation.signs box36647_13_gram787_left 0 0 4 6 (-175480232555113) false = box36647_13_gram788_left := by decide +kernel

private def box36647_13_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram787_left 0 0 4 6 (-175480232555113) true).map Grid.toRows)
private def box36647_13_gram788_right : Option (Grid 11) := box36647_13_gram788_rightRows.map Grid.ofRows
private theorem box36647_13_gram788_right_eq : splitChild? row36647Orientation.signs box36647_13_gram787_left 0 0 4 6 (-175480232555113) true = box36647_13_gram788_right := by decide +kernel

private def box36647_13_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram788_left.bind (run row36647Orientation.signs 8 0x9051502121a6a96461546194915482a642a6a496a46595648654))).map Grid.toRows)
private def box36647_13_gram789_run0 : Option (Grid 11) := box36647_13_gram789_run0Rows.map Grid.ofRows
private theorem box36647_13_gram789_run0_eq : (box36647_13_gram788_left.bind (run row36647Orientation.signs 8 0x9051502121a6a96461546194915482a642a6a496a46595648654)) = box36647_13_gram789_run0 := by decide +kernel

private def box36647_13_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram789_run0.bind (run row36647Orientation.signs 5 0x9051502121a6a9646154))).map Grid.toRows)
private def box36647_13_gram789_run8 : Option (Grid 11) := box36647_13_gram789_run8Rows.map Grid.ofRows
private theorem box36647_13_gram789_run8_eq : (box36647_13_gram789_run0.bind (run row36647Orientation.signs 5 0x9051502121a6a9646154)) = box36647_13_gram789_run8 := by decide +kernel

private theorem box36647_13_gram789_run : box36647_13_gram788_left.bind (run row36647Orientation.signs 13 0x9051502121a6a96461546194915482a642a6a496a46595648654) = box36647_13_gram789_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x9051502121a6a96461546194915482a642a6a496a46595648654 box36647_13_gram789_run0_eq (box36647_13_gram789_run8_eq)

private def box36647_13_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram789_run8 0 0 4 5 (113591201807175) false).map Grid.toRows)
private def box36647_13_gram789_left : Option (Grid 11) := box36647_13_gram789_leftRows.map Grid.ofRows
private theorem box36647_13_gram789_left_eq : splitChild? row36647Orientation.signs box36647_13_gram789_run8 0 0 4 5 (113591201807175) false = box36647_13_gram789_left := by decide +kernel

private def box36647_13_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram789_run8 0 0 4 5 (113591201807175) true).map Grid.toRows)
private def box36647_13_gram789_right : Option (Grid 11) := box36647_13_gram789_rightRows.map Grid.ofRows
private theorem box36647_13_gram789_right_eq : splitChild? row36647Orientation.signs box36647_13_gram789_run8 0 0 4 5 (113591201807175) true = box36647_13_gram789_right := by decide +kernel

private def box36647_13_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram789_left.bind (run row36647Orientation.signs 8 0x749292a6a96198a49154a06260525042405150217495a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_13_gram790_run0 : Option (Grid 11) := box36647_13_gram790_run0Rows.map Grid.ofRows
private theorem box36647_13_gram790_run0_eq : (box36647_13_gram789_left.bind (run row36647Orientation.signs 8 0x749292a6a96198a49154a06260525042405150217495a4654265a1652165956461544251)) = box36647_13_gram790_run0 := by decide +kernel

private def box36647_13_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram790_run0.bind (run row36647Orientation.signs 8 0x749292a6a96198a49154a0626052504240515021))).map Grid.toRows)
private def box36647_13_gram790_run8 : Option (Grid 11) := box36647_13_gram790_run8Rows.map Grid.ofRows
private theorem box36647_13_gram790_run8_eq : (box36647_13_gram790_run0.bind (run row36647Orientation.signs 8 0x749292a6a96198a49154a0626052504240515021)) = box36647_13_gram790_run8 := by decide +kernel

private def box36647_13_gram790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram790_run8.bind (run row36647Orientation.signs 2 0x749292a6))).map Grid.toRows)
private def box36647_13_gram790_run16 : Option (Grid 11) := box36647_13_gram790_run16Rows.map Grid.ofRows
private theorem box36647_13_gram790_run16_eq : (box36647_13_gram790_run8.bind (run row36647Orientation.signs 2 0x749292a6)) = box36647_13_gram790_run16 := by decide +kernel

private theorem box36647_13_gram790_run : box36647_13_gram789_left.bind (run row36647Orientation.signs 18 0x749292a6a96198a49154a06260525042405150217495a4654265a1652165956461544251) = box36647_13_gram790_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x749292a6a96198a49154a06260525042405150217495a4654265a1652165956461544251 box36647_13_gram790_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x749292a6a96198a49154a0626052504240515021 box36647_13_gram790_run8_eq (box36647_13_gram790_run16_eq))

private def box36647_13_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram790_run16 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram790_left : Option (Grid 11) := box36647_13_gram790_leftRows.map Grid.ofRows
private theorem box36647_13_gram790_left_eq : splitChild? row36647Orientation.signs box36647_13_gram790_run16 0 0 4 6 (-187858038704700) false = box36647_13_gram790_left := by decide +kernel

private def box36647_13_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram790_run16 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram790_right : Option (Grid 11) := box36647_13_gram790_rightRows.map Grid.ofRows
private theorem box36647_13_gram790_right_eq : splitChild? row36647Orientation.signs box36647_13_gram790_run16 0 0 4 6 (-187858038704700) true = box36647_13_gram790_right := by decide +kernel

private def box36647_13_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram790_left.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742804270424051312082a980a992a6a9649864a0626052504290a140515021a465a165216586946154))).map Grid.toRows)
private def box36647_13_gram791_run0 : Option (Grid 11) := box36647_13_gram791_run0Rows.map Grid.ofRows
private theorem box36647_13_gram791_run0_eq : (box36647_13_gram790_left.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742804270424051312082a980a992a6a9649864a0626052504290a140515021a465a165216586946154)) = box36647_13_gram791_run0 := by decide +kernel

private def box36647_13_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram791_run0.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742804270424051312082a980a992a6a9649864a06260525042))).map Grid.toRows)
private def box36647_13_gram791_run8 : Option (Grid 11) := box36647_13_gram791_run8Rows.map Grid.ofRows
private theorem box36647_13_gram791_run8_eq : (box36647_13_gram791_run0.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742804270424051312082a980a992a6a9649864a06260525042)) = box36647_13_gram791_run8 := by decide +kernel

private def box36647_13_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram791_run8.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a870838073749287428042704240513120))).map Grid.toRows)
private def box36647_13_gram791_run16 : Option (Grid 11) := box36647_13_gram791_run16Rows.map Grid.ofRows
private theorem box36647_13_gram791_run16_eq : (box36647_13_gram791_run8.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a870838073749287428042704240513120)) = box36647_13_gram791_run16 := by decide +kernel

private def box36647_13_gram791_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram791_run16.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a8))).map Grid.toRows)
private def box36647_13_gram791_run24 : Option (Grid 11) := box36647_13_gram791_run24Rows.map Grid.ofRows
private theorem box36647_13_gram791_run24_eq : (box36647_13_gram791_run16.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a8)) = box36647_13_gram791_run24 := by decide +kernel

private theorem box36647_13_gram791_run : box36647_13_gram790_left.bind (run row36647Orientation.signs 32 0x874287324270824072403240431040a87083807374928742804270424051312082a980a992a6a9649864a0626052504290a140515021a465a165216586946154) = box36647_13_gram791_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x874287324270824072403240431040a87083807374928742804270424051312082a980a992a6a9649864a0626052504290a140515021a465a165216586946154 box36647_13_gram791_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x874287324270824072403240431040a87083807374928742804270424051312082a980a992a6a9649864a06260525042 box36647_13_gram791_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x874287324270824072403240431040a870838073749287428042704240513120 box36647_13_gram791_run16_eq (box36647_13_gram791_run24_eq)))

def box36647_13_gram791 : Tree 11 := .close 32 0x874287324270824072403240431040a87083807374928742804270424051312082a980a992a6a9649864a0626052504290a140515021a465a165216586946154
private theorem box36647_13_gram791_checked : box36647_13_gram791.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram790_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram791_run (by decide +kernel)

private def box36647_13_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram790_right.bind (run row36647Orientation.signs 8 0x40a880a48073a462a062a45260528742704260514051502182a942652165a9646154))).map Grid.toRows)
private def box36647_13_gram792_run0 : Option (Grid 11) := box36647_13_gram792_run0Rows.map Grid.ofRows
private theorem box36647_13_gram792_run0_eq : (box36647_13_gram790_right.bind (run row36647Orientation.signs 8 0x40a880a48073a462a062a45260528742704260514051502182a942652165a9646154)) = box36647_13_gram792_run0 := by decide +kernel

private def box36647_13_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram792_run0.bind (run row36647Orientation.signs 8 0x40a880a48073a462a062a452605287427042))).map Grid.toRows)
private def box36647_13_gram792_run8 : Option (Grid 11) := box36647_13_gram792_run8Rows.map Grid.ofRows
private theorem box36647_13_gram792_run8_eq : (box36647_13_gram792_run0.bind (run row36647Orientation.signs 8 0x40a880a48073a462a062a452605287427042)) = box36647_13_gram792_run8 := by decide +kernel

private def box36647_13_gram792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram792_run8.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_13_gram792_run16 : Option (Grid 11) := box36647_13_gram792_run16Rows.map Grid.ofRows
private theorem box36647_13_gram792_run16_eq : (box36647_13_gram792_run8.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_13_gram792_run16 := by decide +kernel

private theorem box36647_13_gram792_run : box36647_13_gram790_right.bind (run row36647Orientation.signs 17 0x40a880a48073a462a062a45260528742704260514051502182a942652165a9646154) = box36647_13_gram792_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x40a880a48073a462a062a45260528742704260514051502182a942652165a9646154 box36647_13_gram792_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x40a880a48073a462a062a452605287427042 box36647_13_gram792_run8_eq (box36647_13_gram792_run16_eq))

def box36647_13_gram792 : Tree 11 := .close 17 0x40a880a48073a462a062a45260528742704260514051502182a942652165a9646154
private theorem box36647_13_gram792_checked : box36647_13_gram792.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram790_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram792_run (by decide +kernel)

def box36647_13_gram790 : Tree 11 := .split 18 0x749292a6a96198a49154a06260525042405150217495a4654265a1652165956461544251 4 6 (-187858038704700) box36647_13_gram791 box36647_13_gram792
private theorem box36647_13_gram790_checked : box36647_13_gram790.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram789_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram790_run box36647_13_gram790_left_eq box36647_13_gram790_right_eq box36647_13_gram791_checked box36647_13_gram792_checked

private def box36647_13_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram789_right.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a698a491a4a06260525042a961405150213120a4654265a1652165915461544251))).map Grid.toRows)
private def box36647_13_gram793_run0 : Option (Grid 11) := box36647_13_gram793_run0Rows.map Grid.ofRows
private theorem box36647_13_gram793_run0_eq : (box36647_13_gram789_right.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a698a491a4a06260525042a961405150213120a4654265a1652165915461544251)) = box36647_13_gram793_run0 := by decide +kernel

private def box36647_13_gram793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram793_run0.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a698a491a4a06260525042a96140515021))).map Grid.toRows)
private def box36647_13_gram793_run8 : Option (Grid 11) := box36647_13_gram793_run8Rows.map Grid.ofRows
private theorem box36647_13_gram793_run8_eq : (box36647_13_gram793_run0.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a698a491a4a06260525042a96140515021)) = box36647_13_gram793_run8 := by decide +kernel

private def box36647_13_gram793_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram793_run8.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a6))).map Grid.toRows)
private def box36647_13_gram793_run16 : Option (Grid 11) := box36647_13_gram793_run16Rows.map Grid.ofRows
private theorem box36647_13_gram793_run16_eq : (box36647_13_gram793_run8.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a6)) = box36647_13_gram793_run16 := by decide +kernel

private def box36647_13_gram793_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram793_run16.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a0848073984287427042))).map Grid.toRows)
private def box36647_13_gram793_run24 : Option (Grid 11) := box36647_13_gram793_run24Rows.map Grid.ofRows
private theorem box36647_13_gram793_run24_eq : (box36647_13_gram793_run16.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a0848073984287427042)) = box36647_13_gram793_run24 := by decide +kernel

private def box36647_13_gram793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram793_run24.bind (run row36647Orientation.signs 2 0x87323240))).map Grid.toRows)
private def box36647_13_gram793_run32 : Option (Grid 11) := box36647_13_gram793_run32Rows.map Grid.ofRows
private theorem box36647_13_gram793_run32_eq : (box36647_13_gram793_run24.bind (run row36647Orientation.signs 2 0x87323240)) = box36647_13_gram793_run32 := by decide +kernel

private theorem box36647_13_gram793_run : box36647_13_gram789_right.bind (run row36647Orientation.signs 34 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a698a491a4a06260525042a961405150213120a4654265a1652165915461544251) = box36647_13_gram793_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a698a491a4a06260525042a961405150213120a4654265a1652165915461544251 box36647_13_gram793_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a698a491a4a06260525042a96140515021 box36647_13_gram793_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a6 box36647_13_gram793_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x87323240431082a940a8a0848073984287427042 box36647_13_gram793_run24_eq (box36647_13_gram793_run32_eq))))

def box36647_13_gram793 : Tree 11 := .close 34 0x87323240431082a940a8a084807398428742704282a992a674929842a961405182a992a698a491a4a06260525042a961405150213120a4654265a1652165915461544251
private theorem box36647_13_gram793_checked : box36647_13_gram793.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram789_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram793_run (by decide +kernel)

def box36647_13_gram789 : Tree 11 := .split 13 0x9051502121a6a96461546194915482a642a6a496a46595648654 4 5 (113591201807175) box36647_13_gram790 box36647_13_gram793
private theorem box36647_13_gram789_checked : box36647_13_gram789.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram788_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram789_run box36647_13_gram789_left_eq box36647_13_gram789_right_eq box36647_13_gram790_checked box36647_13_gram793_checked

private def box36647_13_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram788_right.bind (run row36647Orientation.signs 8 0x5462425121a642656194915442a69564))).map Grid.toRows)
private def box36647_13_gram794_run0 : Option (Grid 11) := box36647_13_gram794_run0Rows.map Grid.ofRows
private theorem box36647_13_gram794_run0_eq : (box36647_13_gram788_right.bind (run row36647Orientation.signs 8 0x5462425121a642656194915442a69564)) = box36647_13_gram794_run0 := by decide +kernel

private theorem box36647_13_gram794_run : box36647_13_gram788_right.bind (run row36647Orientation.signs 8 0x5462425121a642656194915442a69564) = box36647_13_gram794_run0 :=
  box36647_13_gram794_run0_eq

def box36647_13_gram794 : Tree 11 := .close 8 0x5462425121a642656194915442a69564
private theorem box36647_13_gram794_checked : box36647_13_gram794.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram788_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram794_run (by decide +kernel)

def box36647_13_gram788 : Tree 11 := .split 0 0x0 4 6 (-175480232555113) box36647_13_gram789 box36647_13_gram794
private theorem box36647_13_gram788_checked : box36647_13_gram788.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram787_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram788_run box36647_13_gram788_left_eq box36647_13_gram788_right_eq box36647_13_gram789_checked box36647_13_gram794_checked

private def box36647_13_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram787_right.bind (run row36647Orientation.signs 4 0x65a2a465a26565a2))).map Grid.toRows)
private def box36647_13_gram795_run0 : Option (Grid 11) := box36647_13_gram795_run0Rows.map Grid.ofRows
private theorem box36647_13_gram795_run0_eq : (box36647_13_gram787_right.bind (run row36647Orientation.signs 4 0x65a2a465a26565a2)) = box36647_13_gram795_run0 := by decide +kernel

private theorem box36647_13_gram795_run : box36647_13_gram787_right.bind (run row36647Orientation.signs 4 0x65a2a465a26565a2) = box36647_13_gram795_run0 :=
  box36647_13_gram795_run0_eq

private def box36647_13_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram795_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
private def box36647_13_gram795_left : Option (Grid 11) := box36647_13_gram795_leftRows.map Grid.ofRows
private theorem box36647_13_gram795_left_eq : splitChild? row36647Orientation.signs box36647_13_gram795_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram795_left := by decide +kernel

private def box36647_13_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram795_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
private def box36647_13_gram795_right : Option (Grid 11) := box36647_13_gram795_rightRows.map Grid.ofRows
private theorem box36647_13_gram795_right_eq : splitChild? row36647Orientation.signs box36647_13_gram795_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram795_right := by decide +kernel

private def box36647_13_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram795_left.bind (run row36647Orientation.signs 8 0x618481a9a96121a66184986481a986a491a4a964a496a46598648654))).map Grid.toRows)
private def box36647_13_gram796_run0 : Option (Grid 11) := box36647_13_gram796_run0Rows.map Grid.ofRows
private theorem box36647_13_gram796_run0_eq : (box36647_13_gram795_left.bind (run row36647Orientation.signs 8 0x618481a9a96121a66184986481a986a491a4a964a496a46598648654)) = box36647_13_gram796_run0 := by decide +kernel

private def box36647_13_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram796_run0.bind (run row36647Orientation.signs 6 0x618481a9a96121a661849864))).map Grid.toRows)
private def box36647_13_gram796_run8 : Option (Grid 11) := box36647_13_gram796_run8Rows.map Grid.ofRows
private theorem box36647_13_gram796_run8_eq : (box36647_13_gram796_run0.bind (run row36647Orientation.signs 6 0x618481a9a96121a661849864)) = box36647_13_gram796_run8 := by decide +kernel

private theorem box36647_13_gram796_run : box36647_13_gram795_left.bind (run row36647Orientation.signs 14 0x618481a9a96121a66184986481a986a491a4a964a496a46598648654) = box36647_13_gram796_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x618481a9a96121a66184986481a986a491a4a964a496a46598648654 box36647_13_gram796_run0_eq (box36647_13_gram796_run8_eq)

private def box36647_13_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram796_run8 0 0 4 5 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram796_left : Option (Grid 11) := box36647_13_gram796_leftRows.map Grid.ofRows
private theorem box36647_13_gram796_left_eq : splitChild? row36647Orientation.signs box36647_13_gram796_run8 0 0 4 5 (138346814106349) false = box36647_13_gram796_left := by decide +kernel

private def box36647_13_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram796_run8 0 0 4 5 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram796_right : Option (Grid 11) := box36647_13_gram796_rightRows.map Grid.ofRows
private theorem box36647_13_gram796_right_eq : splitChild? row36647Orientation.signs box36647_13_gram796_run8 0 0 4 5 (138346814106349) true = box36647_13_gram796_right := by decide +kernel

private def box36647_13_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram796_left.bind (run row36647Orientation.signs 8 0x742040a8708380738742a0428042704240517492504282a992a64265a062a961425121656154))).map Grid.toRows)
private def box36647_13_gram797_run0 : Option (Grid 11) := box36647_13_gram797_run0Rows.map Grid.ofRows
private theorem box36647_13_gram797_run0_eq : (box36647_13_gram796_left.bind (run row36647Orientation.signs 8 0x742040a8708380738742a0428042704240517492504282a992a64265a062a961425121656154)) = box36647_13_gram797_run0 := by decide +kernel

private def box36647_13_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram797_run0.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042405174925042))).map Grid.toRows)
private def box36647_13_gram797_run8 : Option (Grid 11) := box36647_13_gram797_run8Rows.map Grid.ofRows
private theorem box36647_13_gram797_run8_eq : (box36647_13_gram797_run0.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042405174925042)) = box36647_13_gram797_run8 := by decide +kernel

private def box36647_13_gram797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram797_run8.bind (run row36647Orientation.signs 3 0x742040a87083))).map Grid.toRows)
private def box36647_13_gram797_run16 : Option (Grid 11) := box36647_13_gram797_run16Rows.map Grid.ofRows
private theorem box36647_13_gram797_run16_eq : (box36647_13_gram797_run8.bind (run row36647Orientation.signs 3 0x742040a87083)) = box36647_13_gram797_run16 := by decide +kernel

private theorem box36647_13_gram797_run : box36647_13_gram796_left.bind (run row36647Orientation.signs 19 0x742040a8708380738742a0428042704240517492504282a992a64265a062a961425121656154) = box36647_13_gram797_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x742040a8708380738742a0428042704240517492504282a992a64265a062a961425121656154 box36647_13_gram797_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x742040a8708380738742a04280427042405174925042 box36647_13_gram797_run8_eq (box36647_13_gram797_run16_eq))

def box36647_13_gram797 : Tree 11 := .close 19 0x742040a8708380738742a0428042704240517492504282a992a64265a062a961425121656154
private theorem box36647_13_gram797_checked : box36647_13_gram797.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram796_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram797_run (by decide +kernel)

private def box36647_13_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram796_right.bind (run row36647Orientation.signs 8 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a981a992a674967691a9614051854191a450424251a46521657694715461547451))).map Grid.toRows)
private def box36647_13_gram798_run0 : Option (Grid 11) := box36647_13_gram798_run0Rows.map Grid.ofRows
private theorem box36647_13_gram798_run0_eq : (box36647_13_gram796_right.bind (run row36647Orientation.signs 8 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a981a992a674967691a9614051854191a450424251a46521657694715461547451)) = box36647_13_gram798_run0 := by decide +kernel

private def box36647_13_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram798_run0.bind (run row36647Orientation.signs 8 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a981a992a674967691a9614051854191a4))).map Grid.toRows)
private def box36647_13_gram798_run8 : Option (Grid 11) := box36647_13_gram798_run8Rows.map Grid.ofRows
private theorem box36647_13_gram798_run8_eq : (box36647_13_gram798_run0.bind (run row36647Orientation.signs 8 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a981a992a674967691a9614051854191a4)) = box36647_13_gram798_run8 := by decide +kernel

private def box36647_13_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram798_run8.bind (run row36647Orientation.signs 8 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a9))).map Grid.toRows)
private def box36647_13_gram798_run16 : Option (Grid 11) := box36647_13_gram798_run16Rows.map Grid.ofRows
private theorem box36647_13_gram798_run16_eq : (box36647_13_gram798_run8.bind (run row36647Orientation.signs 8 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a9)) = box36647_13_gram798_run16 := by decide +kernel

private def box36647_13_gram798_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram798_run16.bind (run row36647Orientation.signs 8 0x874287328230321082a6317686757165638443826372437287327691321031803120))).map Grid.toRows)
private def box36647_13_gram798_run24 : Option (Grid 11) := box36647_13_gram798_run24Rows.map Grid.ofRows
private theorem box36647_13_gram798_run24_eq : (box36647_13_gram798_run16.bind (run row36647Orientation.signs 8 0x874287328230321082a6317686757165638443826372437287327691321031803120)) = box36647_13_gram798_run24 := by decide +kernel

private def box36647_13_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram798_run24.bind (run row36647Orientation.signs 8 0x874287328230321082a63176867571656384))).map Grid.toRows)
private def box36647_13_gram798_run32 : Option (Grid 11) := box36647_13_gram798_run32Rows.map Grid.ofRows
private theorem box36647_13_gram798_run32_eq : (box36647_13_gram798_run24.bind (run row36647Orientation.signs 8 0x874287328230321082a63176867571656384)) = box36647_13_gram798_run32 := by decide +kernel

private def box36647_13_gram798_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram798_run32.bind (run row36647Orientation.signs 1 0x8742))).map Grid.toRows)
private def box36647_13_gram798_run40 : Option (Grid 11) := box36647_13_gram798_run40Rows.map Grid.ofRows
private theorem box36647_13_gram798_run40_eq : (box36647_13_gram798_run32.bind (run row36647Orientation.signs 1 0x8742)) = box36647_13_gram798_run40 := by decide +kernel

private theorem box36647_13_gram798_run : box36647_13_gram796_right.bind (run row36647Orientation.signs 41 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a981a992a674967691a9614051854191a450424251a46521657694715461547451) = box36647_13_gram798_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a981a992a674967691a9614051854191a450424251a46521657694715461547451 box36647_13_gram798_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a981a992a674967691a9614051854191a4 box36647_13_gram798_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a9 box36647_13_gram798_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x874287328230321082a6317686757165638443826372437287327691321031803120 box36647_13_gram798_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x874287328230321082a63176867571656384 box36647_13_gram798_run32_eq (box36647_13_gram798_run40_eq)))))

def box36647_13_gram798 : Tree 11 := .close 41 0x874287328230321082a6317686757165638443826372437287327691321031803120716580738742704276917154749282a981a992a674967691a9614051854191a450424251a46521657694715461547451
private theorem box36647_13_gram798_checked : box36647_13_gram798.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram796_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram798_run (by decide +kernel)

def box36647_13_gram796 : Tree 11 := .split 14 0x618481a9a96121a66184986481a986a491a4a964a496a46598648654 4 5 (138346814106349) box36647_13_gram797 box36647_13_gram798
private theorem box36647_13_gram796_checked : box36647_13_gram796.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram795_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram796_run box36647_13_gram796_left_eq box36647_13_gram796_right_eq box36647_13_gram797_checked box36647_13_gram798_checked

private def box36647_13_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram795_right.bind (run row36647Orientation.signs 8 0x6541615454626451425161842154425181a921a992a6426586a491a4a964986442a6a46586a4))).map Grid.toRows)
private def box36647_13_gram799_run0 : Option (Grid 11) := box36647_13_gram799_run0Rows.map Grid.ofRows
private theorem box36647_13_gram799_run0_eq : (box36647_13_gram795_right.bind (run row36647Orientation.signs 8 0x6541615454626451425161842154425181a921a992a6426586a491a4a964986442a6a46586a4)) = box36647_13_gram799_run0 := by decide +kernel

private def box36647_13_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram799_run0.bind (run row36647Orientation.signs 8 0x6541615454626451425161842154425181a921a992a6))).map Grid.toRows)
private def box36647_13_gram799_run8 : Option (Grid 11) := box36647_13_gram799_run8Rows.map Grid.ofRows
private theorem box36647_13_gram799_run8_eq : (box36647_13_gram799_run0.bind (run row36647Orientation.signs 8 0x6541615454626451425161842154425181a921a992a6)) = box36647_13_gram799_run8 := by decide +kernel

private def box36647_13_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram799_run8.bind (run row36647Orientation.signs 3 0x654161545462))).map Grid.toRows)
private def box36647_13_gram799_run16 : Option (Grid 11) := box36647_13_gram799_run16Rows.map Grid.ofRows
private theorem box36647_13_gram799_run16_eq : (box36647_13_gram799_run8.bind (run row36647Orientation.signs 3 0x654161545462)) = box36647_13_gram799_run16 := by decide +kernel

private theorem box36647_13_gram799_run : box36647_13_gram795_right.bind (run row36647Orientation.signs 19 0x6541615454626451425161842154425181a921a992a6426586a491a4a964986442a6a46586a4) = box36647_13_gram799_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x6541615454626451425161842154425181a921a992a6426586a491a4a964986442a6a46586a4 box36647_13_gram799_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x6541615454626451425161842154425181a921a992a6 box36647_13_gram799_run8_eq (box36647_13_gram799_run16_eq))

def box36647_13_gram799 : Tree 11 := .close 19 0x6541615454626451425161842154425181a921a992a6426586a491a4a964986442a6a46586a4
private theorem box36647_13_gram799_checked : box36647_13_gram799.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram795_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram799_run (by decide +kernel)

def box36647_13_gram795 : Tree 11 := .split 4 0x65a2a465a26565a2 4 6 (-175480232555113) box36647_13_gram796 box36647_13_gram799
private theorem box36647_13_gram795_checked : box36647_13_gram795.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram787_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram795_run box36647_13_gram795_left_eq box36647_13_gram795_right_eq box36647_13_gram796_checked box36647_13_gram799_checked

def box36647_13_gram787 : Tree 11 := .split 10 0xa26565a2a26565a2a26565a2a26565a261a5a265 4 5 (125969007956762) box36647_13_gram788 box36647_13_gram795
theorem box36647_13_gram787_checked : box36647_13_gram787.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram786_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram787_run box36647_13_gram787_left_eq box36647_13_gram787_right_eq box36647_13_gram788_checked box36647_13_gram795_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
