module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram331_run : box36647_8_gram330_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram330_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram330_left

private def box36647_8_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram330_left 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram331_left : Option (Grid 11) := box36647_8_gram331_leftRows.map Grid.ofRows
private theorem box36647_8_gram331_left_eq : splitChild? row36647Orientation.signs box36647_8_gram330_left 0 0 4 6 (-172840822932960) false = box36647_8_gram331_left := by decide +kernel

private def box36647_8_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram330_left 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram331_right : Option (Grid 11) := box36647_8_gram331_rightRows.map Grid.ofRows
private theorem box36647_8_gram331_right_eq : splitChild? row36647Orientation.signs box36647_8_gram330_left 0 0 4 6 (-172840822932960) true = box36647_8_gram331_right := by decide +kernel

private def box36647_8_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram331_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_8_gram332_run0 : Option (Grid 11) := box36647_8_gram332_run0Rows.map Grid.ofRows
private theorem box36647_8_gram332_run0_eq : (box36647_8_gram331_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_8_gram332_run0 := by decide +kernel

private theorem box36647_8_gram332_run : box36647_8_gram331_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_8_gram332_run0 :=
  box36647_8_gram332_run0_eq

private def box36647_8_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram332_run0 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram332_left : Option (Grid 11) := box36647_8_gram332_leftRows.map Grid.ofRows
private theorem box36647_8_gram332_left_eq : splitChild? row36647Orientation.signs box36647_8_gram332_run0 0 0 5 6 (122349429750258) false = box36647_8_gram332_left := by decide +kernel

private def box36647_8_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram332_run0 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram332_right : Option (Grid 11) := box36647_8_gram332_rightRows.map Grid.ofRows
private theorem box36647_8_gram332_right_eq : splitChild? row36647Orientation.signs box36647_8_gram332_run0 0 0 5 6 (122349429750258) true = box36647_8_gram332_right := by decide +kernel

private def box36647_8_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram332_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_8_gram333_run0 : Option (Grid 11) := box36647_8_gram333_run0Rows.map Grid.ofRows
private theorem box36647_8_gram333_run0_eq : (box36647_8_gram332_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_8_gram333_run0 := by decide +kernel

private theorem box36647_8_gram333_run : box36647_8_gram332_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_8_gram333_run0 :=
  box36647_8_gram333_run0_eq

private def box36647_8_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram333_run0 0 0 4 5 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram333_left : Option (Grid 11) := box36647_8_gram333_leftRows.map Grid.ofRows
private theorem box36647_8_gram333_left_eq : splitChild? row36647Orientation.signs box36647_8_gram333_run0 0 0 4 5 (59235188271882) false = box36647_8_gram333_left := by decide +kernel

private def box36647_8_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram333_run0 0 0 4 5 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram333_right : Option (Grid 11) := box36647_8_gram333_rightRows.map Grid.ofRows
private theorem box36647_8_gram333_right_eq : splitChild? row36647Orientation.signs box36647_8_gram333_run0 0 0 4 5 (59235188271882) true = box36647_8_gram333_right := by decide +kernel

private def box36647_8_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram333_left.bind (run row36647Orientation.signs 8 0x312032103120215442a6425121a661949154a4659564))).map Grid.toRows)
private def box36647_8_gram334_run0 : Option (Grid 11) := box36647_8_gram334_run0Rows.map Grid.ofRows
private theorem box36647_8_gram334_run0_eq : (box36647_8_gram333_left.bind (run row36647Orientation.signs 8 0x312032103120215442a6425121a661949154a4659564)) = box36647_8_gram334_run0 := by decide +kernel

private def box36647_8_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram334_run0.bind (run row36647Orientation.signs 3 0x312032103120))).map Grid.toRows)
private def box36647_8_gram334_run8 : Option (Grid 11) := box36647_8_gram334_run8Rows.map Grid.ofRows
private theorem box36647_8_gram334_run8_eq : (box36647_8_gram334_run0.bind (run row36647Orientation.signs 3 0x312032103120)) = box36647_8_gram334_run8 := by decide +kernel

private theorem box36647_8_gram334_run : box36647_8_gram333_left.bind (run row36647Orientation.signs 11 0x312032103120215442a6425121a661949154a4659564) = box36647_8_gram334_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x312032103120215442a6425121a661949154a4659564 box36647_8_gram334_run0_eq (box36647_8_gram334_run8_eq)

private def box36647_8_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram334_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram334_left : Option (Grid 11) := box36647_8_gram334_leftRows.map Grid.ofRows
private theorem box36647_8_gram334_left_eq : splitChild? row36647Orientation.signs box36647_8_gram334_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram334_left := by decide +kernel

private def box36647_8_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram334_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram334_right : Option (Grid 11) := box36647_8_gram334_rightRows.map Grid.ofRows
private theorem box36647_8_gram334_right_eq : splitChild? row36647Orientation.signs box36647_8_gram334_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram334_right := by decide +kernel

private def box36647_8_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram334_left.bind (run row36647Orientation.signs 8 0x50212154a45242a6a45242a686943210))).map Grid.toRows)
private def box36647_8_gram335_run0 : Option (Grid 11) := box36647_8_gram335_run0Rows.map Grid.ofRows
private theorem box36647_8_gram335_run0_eq : (box36647_8_gram334_left.bind (run row36647Orientation.signs 8 0x50212154a45242a6a45242a686943210)) = box36647_8_gram335_run0 := by decide +kernel

private theorem box36647_8_gram335_run : box36647_8_gram334_left.bind (run row36647Orientation.signs 8 0x50212154a45242a6a45242a686943210) = box36647_8_gram335_run0 :=
  box36647_8_gram335_run0_eq

private def box36647_8_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram335_run0 0 0 5 6 (109726581454583) false).map Grid.toRows)
private def box36647_8_gram335_left : Option (Grid 11) := box36647_8_gram335_leftRows.map Grid.ofRows
private theorem box36647_8_gram335_left_eq : splitChild? row36647Orientation.signs box36647_8_gram335_run0 0 0 5 6 (109726581454583) false = box36647_8_gram335_left := by decide +kernel

private def box36647_8_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram335_run0 0 0 5 6 (109726581454583) true).map Grid.toRows)
private def box36647_8_gram335_right : Option (Grid 11) := box36647_8_gram335_rightRows.map Grid.ofRows
private theorem box36647_8_gram335_right_eq : splitChild? row36647Orientation.signs box36647_8_gram335_run0 0 0 5 6 (109726581454583) true = box36647_8_gram335_right := by decide +kernel

private def box36647_8_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram335_left.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052506140518041502142a681a67495a465a265a165216595646154615260524051))).map Grid.toRows)
private def box36647_8_gram336_run0 : Option (Grid 11) := box36647_8_gram336_run0Rows.map Grid.ofRows
private theorem box36647_8_gram336_run0_eq : (box36647_8_gram335_left.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052506140518041502142a681a67495a465a265a165216595646154615260524051)) = box36647_8_gram336_run0 := by decide +kernel

private def box36647_8_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram336_run0.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052506140518041502142a681a67495a465))).map Grid.toRows)
private def box36647_8_gram336_run8 : Option (Grid 11) := box36647_8_gram336_run8Rows.map Grid.ofRows
private theorem box36647_8_gram336_run8_eq : (box36647_8_gram336_run0.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052506140518041502142a681a67495a465)) = box36647_8_gram336_run8 := by decide +kernel

private def box36647_8_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram336_run8.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052))).map Grid.toRows)
private def box36647_8_gram336_run16 : Option (Grid 11) := box36647_8_gram336_run16Rows.map Grid.ofRows
private theorem box36647_8_gram336_run16_eq : (box36647_8_gram336_run8.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052)) = box36647_8_gram336_run16 := by decide +kernel

private def box36647_8_gram336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram336_run16.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708387427061765180418210))).map Grid.toRows)
private def box36647_8_gram336_run24 : Option (Grid 11) := box36647_8_gram336_run24Rows.map Grid.ofRows
private theorem box36647_8_gram336_run24_eq : (box36647_8_gram336_run16.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708387427061765180418210)) = box36647_8_gram336_run24 := by decide +kernel

private def box36647_8_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram336_run24.bind (run row36647Orientation.signs 5 0x65949574749274517120))).map Grid.toRows)
private def box36647_8_gram336_run32 : Option (Grid 11) := box36647_8_gram336_run32Rows.map Grid.ofRows
private theorem box36647_8_gram336_run32_eq : (box36647_8_gram336_run24.bind (run row36647Orientation.signs 5 0x65949574749274517120)) = box36647_8_gram336_run32 := by decide +kernel

private theorem box36647_8_gram336_run : box36647_8_gram335_left.bind (run row36647Orientation.signs 37 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052506140518041502142a681a67495a465a265a165216595646154615260524051) = box36647_8_gram336_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052506140518041502142a681a67495a465a265a165216595646154615260524051 box36647_8_gram336_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052506140518041502142a681a67495a465 box36647_8_gram336_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052 box36647_8_gram336_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x6594957474927451712092547254708387427061765180418210 box36647_8_gram336_run24_eq (box36647_8_gram336_run32_eq))))

def box36647_8_gram336 : Tree 11 := .close 37 0x659495747492745171209254725470838742706176518041821082a642a681a686a472547154a4526052506140518041502142a681a67495a465a265a165216595646154615260524051
private theorem box36647_8_gram336_checked : box36647_8_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram335_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram336_run (by decide +kernel)

private def box36647_8_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram335_right.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a491547154a45276514051502143a842a67495a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_8_gram337_run0 : Option (Grid 11) := box36647_8_gram337_run0Rows.map Grid.ofRows
private theorem box36647_8_gram337_run0_eq : (box36647_8_gram335_right.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a491547154a45276514051502143a842a67495a465a265a16571652165956461546152)) = box36647_8_gram337_run0 := by decide +kernel

private def box36647_8_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram337_run0.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a491547154a45276514051502143a842a67495))).map Grid.toRows)
private def box36647_8_gram337_run8 : Option (Grid 11) := box36647_8_gram337_run8Rows.map Grid.ofRows
private theorem box36647_8_gram337_run8_eq : (box36647_8_gram337_run0.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a491547154a45276514051502143a842a67495)) = box36647_8_gram337_run8 := by decide +kernel

private def box36647_8_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram337_run8.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a49154))).map Grid.toRows)
private def box36647_8_gram337_run16 : Option (Grid 11) := box36647_8_gram337_run16Rows.map Grid.ofRows
private theorem box36647_8_gram337_run16_eq : (box36647_8_gram337_run8.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a49154)) = box36647_8_gram337_run16 := by decide +kernel

private def box36647_8_gram337_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram337_run16.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691))).map Grid.toRows)
private def box36647_8_gram337_run24 : Option (Grid 11) := box36647_8_gram337_run24Rows.map Grid.ofRows
private theorem box36647_8_gram337_run24_eq : (box36647_8_gram337_run16.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691)) = box36647_8_gram337_run24 := by decide +kernel

private def box36647_8_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram337_run24.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a9))).map Grid.toRows)
private def box36647_8_gram337_run32 : Option (Grid 11) := box36647_8_gram337_run32Rows.map Grid.ofRows
private theorem box36647_8_gram337_run32_eq : (box36647_8_gram337_run24.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a9)) = box36647_8_gram337_run32 := by decide +kernel

private def box36647_8_gram337_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram337_run32.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9))).map Grid.toRows)
private def box36647_8_gram337_run40 : Option (Grid 11) := box36647_8_gram337_run40Rows.map Grid.ofRows
private theorem box36647_8_gram337_run40_eq : (box36647_8_gram337_run32.bind (run row36647Orientation.signs 8 0x5431312043a8539793543254a342539793544382821082a981a9)) = box36647_8_gram337_run40 := by decide +kernel

private def box36647_8_gram337_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram337_run40.bind (run row36647Orientation.signs 5 0x5431312043a853979354))).map Grid.toRows)
private def box36647_8_gram337_run48 : Option (Grid 11) := box36647_8_gram337_run48Rows.map Grid.ofRows
private theorem box36647_8_gram337_run48_eq : (box36647_8_gram337_run40.bind (run row36647Orientation.signs 5 0x5431312043a853979354)) = box36647_8_gram337_run48 := by decide +kernel

private theorem box36647_8_gram337_run : box36647_8_gram335_right.bind (run row36647Orientation.signs 53 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a491547154a45276514051502143a842a67495a465a265a16571652165956461546152) = box36647_8_gram337_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a491547154a45276514051502143a842a67495a465a265a16571652165956461546152 box36647_8_gram337_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a491547154a45276514051502143a842a67495 box36647_8_gram337_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a49154 box36647_8_gram337_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691 box36647_8_gram337_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a9 box36647_8_gram337_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x5431312043a8539793543254a342539793544382821082a981a9 box36647_8_gram337_run40_eq (box36647_8_gram337_run48_eq))))))

def box36647_8_gram337 : Tree 11 := .close 53 0x5431312043a8539793543254a342539793544382821082a981a9539742a698549382a4528041821082a981a985a642a6927698548654a4527691a961804185a682a642a681a686a491547154a45276514051502143a842a67495a465a265a16571652165956461546152
private theorem box36647_8_gram337_checked : box36647_8_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram335_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram337_run (by decide +kernel)

def box36647_8_gram335 : Tree 11 := .split 8 0x50212154a45242a6a45242a686943210 5 6 (109726581454583) box36647_8_gram336 box36647_8_gram337
private theorem box36647_8_gram335_checked : box36647_8_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram334_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram335_run box36647_8_gram335_left_eq box36647_8_gram335_right_eq box36647_8_gram336_checked box36647_8_gram337_checked

private def box36647_8_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram334_right.bind (run row36647Orientation.signs 3 0x654161546152))).map Grid.toRows)
private def box36647_8_gram338_run0 : Option (Grid 11) := box36647_8_gram338_run0Rows.map Grid.ofRows
private theorem box36647_8_gram338_run0_eq : (box36647_8_gram334_right.bind (run row36647Orientation.signs 3 0x654161546152)) = box36647_8_gram338_run0 := by decide +kernel

private theorem box36647_8_gram338_run : box36647_8_gram334_right.bind (run row36647Orientation.signs 3 0x654161546152) = box36647_8_gram338_run0 :=
  box36647_8_gram338_run0_eq

def box36647_8_gram338 : Tree 11 := .close 3 0x654161546152
private theorem box36647_8_gram338_checked : box36647_8_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram334_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram338_run (by decide +kernel)

def box36647_8_gram334 : Tree 11 := .split 11 0x312032103120215442a6425121a661949154a4659564 4 6 (-185463671228635) box36647_8_gram335 box36647_8_gram338
private theorem box36647_8_gram334_checked : box36647_8_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram333_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram334_run box36647_8_gram334_left_eq box36647_8_gram334_right_eq box36647_8_gram335_checked box36647_8_gram338_checked

private def box36647_8_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram333_right.bind (run row36647Orientation.signs 8 0x31203210312032108254a052425140515021312042a62154a452425142a621a661949154a4659564))).map Grid.toRows)
private def box36647_8_gram339_run0 : Option (Grid 11) := box36647_8_gram339_run0Rows.map Grid.ofRows
private theorem box36647_8_gram339_run0_eq : (box36647_8_gram333_right.bind (run row36647Orientation.signs 8 0x31203210312032108254a052425140515021312042a62154a452425142a621a661949154a4659564)) = box36647_8_gram339_run0 := by decide +kernel

private def box36647_8_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram339_run0.bind (run row36647Orientation.signs 8 0x31203210312032108254a052425140515021312042a62154))).map Grid.toRows)
private def box36647_8_gram339_run8 : Option (Grid 11) := box36647_8_gram339_run8Rows.map Grid.ofRows
private theorem box36647_8_gram339_run8_eq : (box36647_8_gram339_run0.bind (run row36647Orientation.signs 8 0x31203210312032108254a052425140515021312042a62154)) = box36647_8_gram339_run8 := by decide +kernel

private def box36647_8_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram339_run8.bind (run row36647Orientation.signs 4 0x3120321031203210))).map Grid.toRows)
private def box36647_8_gram339_run16 : Option (Grid 11) := box36647_8_gram339_run16Rows.map Grid.ofRows
private theorem box36647_8_gram339_run16_eq : (box36647_8_gram339_run8.bind (run row36647Orientation.signs 4 0x3120321031203210)) = box36647_8_gram339_run16 := by decide +kernel

private theorem box36647_8_gram339_run : box36647_8_gram333_right.bind (run row36647Orientation.signs 20 0x31203210312032108254a052425140515021312042a62154a452425142a621a661949154a4659564) = box36647_8_gram339_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x31203210312032108254a052425140515021312042a62154a452425142a621a661949154a4659564 box36647_8_gram339_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x31203210312032108254a052425140515021312042a62154 box36647_8_gram339_run8_eq (box36647_8_gram339_run16_eq))

private def box36647_8_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram339_run16 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram339_left : Option (Grid 11) := box36647_8_gram339_leftRows.map Grid.ofRows
private theorem box36647_8_gram339_left_eq : splitChild? row36647Orientation.signs box36647_8_gram339_run16 0 0 4 6 (-185463671228635) false = box36647_8_gram339_left := by decide +kernel

private def box36647_8_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram339_run16 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram339_right : Option (Grid 11) := box36647_8_gram339_rightRows.map Grid.ofRows
private theorem box36647_8_gram339_right_eq : splitChild? row36647Orientation.signs box36647_8_gram339_run16 0 0 4 6 (-185463671228635) true = box36647_8_gram339_right := by decide +kernel

private def box36647_8_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram339_left.bind (run row36647Orientation.signs 8 0x90419154a45242a6a4658694956431203210))).map Grid.toRows)
private def box36647_8_gram340_run0 : Option (Grid 11) := box36647_8_gram340_run0Rows.map Grid.ofRows
private theorem box36647_8_gram340_run0_eq : (box36647_8_gram339_left.bind (run row36647Orientation.signs 8 0x90419154a45242a6a4658694956431203210)) = box36647_8_gram340_run0 := by decide +kernel

private def box36647_8_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram340_run0.bind (run row36647Orientation.signs 1 0x9041))).map Grid.toRows)
private def box36647_8_gram340_run8 : Option (Grid 11) := box36647_8_gram340_run8Rows.map Grid.ofRows
private theorem box36647_8_gram340_run8_eq : (box36647_8_gram340_run0.bind (run row36647Orientation.signs 1 0x9041)) = box36647_8_gram340_run8 := by decide +kernel

private theorem box36647_8_gram340_run : box36647_8_gram339_left.bind (run row36647Orientation.signs 9 0x90419154a45242a6a4658694956431203210) = box36647_8_gram340_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x90419154a45242a6a4658694956431203210 box36647_8_gram340_run0_eq (box36647_8_gram340_run8_eq)

private def box36647_8_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram340_run8 0 0 5 6 (109726581454583) false).map Grid.toRows)
private def box36647_8_gram340_left : Option (Grid 11) := box36647_8_gram340_leftRows.map Grid.ofRows
private theorem box36647_8_gram340_left_eq : splitChild? row36647Orientation.signs box36647_8_gram340_run8 0 0 5 6 (109726581454583) false = box36647_8_gram340_left := by decide +kernel

private def box36647_8_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram340_run8 0 0 5 6 (109726581454583) true).map Grid.toRows)
private def box36647_8_gram340_right : Option (Grid 11) := box36647_8_gram340_rightRows.map Grid.ofRows
private theorem box36647_8_gram340_right_eq : splitChild? row36647Orientation.signs box36647_8_gram340_run8 0 0 5 6 (109726581454583) true = box36647_8_gram340_right := by decide +kernel

private def box36647_8_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram340_left.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154a452a96176514051502185a642a67495a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_8_gram341_run0 : Option (Grid 11) := box36647_8_gram341_run0Rows.map Grid.ofRows
private theorem box36647_8_gram341_run0_eq : (box36647_8_gram340_left.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154a452a96176514051502185a642a67495a465a265a16571652165956461546152)) = box36647_8_gram341_run0 := by decide +kernel

private def box36647_8_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram341_run0.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154a452a96176514051502185a642a67495))).map Grid.toRows)
private def box36647_8_gram341_run8 : Option (Grid 11) := box36647_8_gram341_run8Rows.map Grid.ofRows
private theorem box36647_8_gram341_run8_eq : (box36647_8_gram341_run0.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154a452a96176514051502185a642a67495)) = box36647_8_gram341_run8 := by decide +kernel

private def box36647_8_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram341_run8.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154))).map Grid.toRows)
private def box36647_8_gram341_run16 : Option (Grid 11) := box36647_8_gram341_run16Rows.map Grid.ofRows
private theorem box36647_8_gram341_run16_eq : (box36647_8_gram341_run8.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154)) = box36647_8_gram341_run16 := by decide +kernel

private def box36647_8_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram341_run16.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a6))).map Grid.toRows)
private def box36647_8_gram341_run24 : Option (Grid 11) := box36647_8_gram341_run24Rows.map Grid.ofRows
private theorem box36647_8_gram341_run24_eq : (box36647_8_gram341_run16.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a6)) = box36647_8_gram341_run24 := by decide +kernel

private def box36647_8_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram341_run24.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a452))).map Grid.toRows)
private def box36647_8_gram341_run32 : Option (Grid 11) := box36647_8_gram341_run32Rows.map Grid.ofRows
private theorem box36647_8_gram341_run32_eq : (box36647_8_gram341_run24.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a452)) = box36647_8_gram341_run32 := by decide +kernel

private def box36647_8_gram341_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram341_run32.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a9))).map Grid.toRows)
private def box36647_8_gram341_run40 : Option (Grid 11) := box36647_8_gram341_run40Rows.map Grid.ofRows
private theorem box36647_8_gram341_run40_eq : (box36647_8_gram341_run32.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a9)) = box36647_8_gram341_run40 := by decide +kernel

private def box36647_8_gram341_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram341_run40.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1))).map Grid.toRows)
private def box36647_8_gram341_run48 : Option (Grid 11) := box36647_8_gram341_run48Rows.map Grid.ofRows
private theorem box36647_8_gram341_run48_eq : (box36647_8_gram341_run40.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1)) = box36647_8_gram341_run48 := by decide +kernel

private def box36647_8_gram341_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram341_run48.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a084))).map Grid.toRows)
private def box36647_8_gram341_run56 : Option (Grid 11) := box36647_8_gram341_run56Rows.map Grid.ofRows
private theorem box36647_8_gram341_run56_eq : (box36647_8_gram341_run48.bind (run row36647Orientation.signs 8 0x8742873282703270873080a972a5a76582a47694a084)) = box36647_8_gram341_run56 := by decide +kernel

private def box36647_8_gram341_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram341_run56.bind (run row36647Orientation.signs 3 0x874287328270))).map Grid.toRows)
private def box36647_8_gram341_run64 : Option (Grid 11) := box36647_8_gram341_run64Rows.map Grid.ofRows
private theorem box36647_8_gram341_run64_eq : (box36647_8_gram341_run56.bind (run row36647Orientation.signs 3 0x874287328270)) = box36647_8_gram341_run64 := by decide +kernel

private theorem box36647_8_gram341_run : box36647_8_gram340_left.bind (run row36647Orientation.signs 67 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154a452a96176514051502185a642a67495a465a265a16571652165956461546152) = box36647_8_gram341_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154a452a96176514051502185a642a67495a465a265a16571652165956461546152 box36647_8_gram341_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154a452a96176514051502185a642a67495 box36647_8_gram341_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154 box36647_8_gram341_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a6 box36647_8_gram341_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a452 box36647_8_gram341_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a9 box36647_8_gram341_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1 box36647_8_gram341_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x8742873282703270873080a972a5a76582a47694a084 box36647_8_gram341_run56_eq (box36647_8_gram341_run64_eq))))))))

def box36647_8_gram341 : Tree 11 := .close 67 0x8742873282703270873080a972a5a76582a47694a08470547083749290724072a452874290a1745140518041a02150217120821081a942a6927672a5a084985421547083a4528742a791769140518041502181a985a682a642a686a498547254915471542154a452a96176514051502185a642a67495a465a265a16571652165956461546152
private theorem box36647_8_gram341_checked : box36647_8_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram340_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram341_run (by decide +kernel)

private def box36647_8_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram340_right.bind (run row36647Orientation.signs 8 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a992769854765491542154a452a96185a642a67495a465a265a165956461546152))).map Grid.toRows)
private def box36647_8_gram342_run0 : Option (Grid 11) := box36647_8_gram342_run0Rows.map Grid.ofRows
private theorem box36647_8_gram342_run0_eq : (box36647_8_gram340_right.bind (run row36647Orientation.signs 8 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a992769854765491542154a452a96185a642a67495a465a265a165956461546152)) = box36647_8_gram342_run0 := by decide +kernel

private def box36647_8_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram342_run0.bind (run row36647Orientation.signs 8 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a992769854765491542154a452a96185a6))).map Grid.toRows)
private def box36647_8_gram342_run8 : Option (Grid 11) := box36647_8_gram342_run8Rows.map Grid.ofRows
private theorem box36647_8_gram342_run8_eq : (box36647_8_gram342_run0.bind (run row36647Orientation.signs 8 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a992769854765491542154a452a96185a6)) = box36647_8_gram342_run8 := by decide +kernel

private def box36647_8_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram342_run8.bind (run row36647Orientation.signs 8 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a9))).map Grid.toRows)
private def box36647_8_gram342_run16 : Option (Grid 11) := box36647_8_gram342_run16Rows.map Grid.ofRows
private theorem box36647_8_gram342_run16_eq : (box36647_8_gram342_run8.bind (run row36647Orientation.signs 8 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a9)) = box36647_8_gram342_run16 := by decide +kernel

private def box36647_8_gram342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram342_run16.bind (run row36647Orientation.signs 8 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a8))).map Grid.toRows)
private def box36647_8_gram342_run24 : Option (Grid 11) := box36647_8_gram342_run24Rows.map Grid.ofRows
private theorem box36647_8_gram342_run24_eq : (box36647_8_gram342_run16.bind (run row36647Orientation.signs 8 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a8)) = box36647_8_gram342_run24 := by decide +kernel

private def box36647_8_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram342_run24.bind (run row36647Orientation.signs 7 0xa051502121a0a120a083a3428041))).map Grid.toRows)
private def box36647_8_gram342_run32 : Option (Grid 11) := box36647_8_gram342_run32Rows.map Grid.ofRows
private theorem box36647_8_gram342_run32_eq : (box36647_8_gram342_run24.bind (run row36647Orientation.signs 7 0xa051502121a0a120a083a3428041)) = box36647_8_gram342_run32 := by decide +kernel

private theorem box36647_8_gram342_run : box36647_8_gram340_right.bind (run row36647Orientation.signs 39 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a992769854765491542154a452a96185a642a67495a465a265a165956461546152) = box36647_8_gram342_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a992769854765491542154a452a96185a642a67495a465a265a165956461546152 box36647_8_gram342_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a992769854765491542154a452a96185a6 box36647_8_gram342_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a9 box36647_8_gram342_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a8 box36647_8_gram342_run24_eq (box36647_8_gram342_run32_eq))))

def box36647_8_gram342 : Tree 11 := .close 39 0xa051502121a0a120a083a3428041324043a8a34240814051804181a943a89854a39293a192a1a961a021502185a992769854765491542154a452a96185a642a67495a465a265a165956461546152
private theorem box36647_8_gram342_checked : box36647_8_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram340_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram342_run (by decide +kernel)

def box36647_8_gram340 : Tree 11 := .split 9 0x90419154a45242a6a4658694956431203210 5 6 (109726581454583) box36647_8_gram341 box36647_8_gram342
private theorem box36647_8_gram340_checked : box36647_8_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram339_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram340_run box36647_8_gram340_left_eq box36647_8_gram340_right_eq box36647_8_gram341_checked box36647_8_gram342_checked

private def box36647_8_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram339_right.bind (run row36647Orientation.signs 4 0x6541615461526542))).map Grid.toRows)
private def box36647_8_gram343_run0 : Option (Grid 11) := box36647_8_gram343_run0Rows.map Grid.ofRows
private theorem box36647_8_gram343_run0_eq : (box36647_8_gram339_right.bind (run row36647Orientation.signs 4 0x6541615461526542)) = box36647_8_gram343_run0 := by decide +kernel

private theorem box36647_8_gram343_run : box36647_8_gram339_right.bind (run row36647Orientation.signs 4 0x6541615461526542) = box36647_8_gram343_run0 :=
  box36647_8_gram343_run0_eq

def box36647_8_gram343 : Tree 11 := .close 4 0x6541615461526542
private theorem box36647_8_gram343_checked : box36647_8_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram339_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram343_run (by decide +kernel)

def box36647_8_gram339 : Tree 11 := .split 20 0x31203210312032108254a052425140515021312042a62154a452425142a621a661949154a4659564 4 6 (-185463671228635) box36647_8_gram340 box36647_8_gram343
private theorem box36647_8_gram339_checked : box36647_8_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram333_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram339_run box36647_8_gram339_left_eq box36647_8_gram339_right_eq box36647_8_gram340_checked box36647_8_gram343_checked

def box36647_8_gram333 : Tree 11 := .split 1 0xa265 4 5 (59235188271882) box36647_8_gram334 box36647_8_gram339
private theorem box36647_8_gram333_checked : box36647_8_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram332_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram333_run box36647_8_gram333_left_eq box36647_8_gram333_right_eq box36647_8_gram334_checked box36647_8_gram339_checked

private theorem box36647_8_gram344_run : box36647_8_gram332_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram332_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram332_right

private def box36647_8_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram332_right 0 0 5 6 (134972278045933) false).map Grid.toRows)
private def box36647_8_gram344_left : Option (Grid 11) := box36647_8_gram344_leftRows.map Grid.ofRows
private theorem box36647_8_gram344_left_eq : splitChild? row36647Orientation.signs box36647_8_gram332_right 0 0 5 6 (134972278045933) false = box36647_8_gram344_left := by decide +kernel

private def box36647_8_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram332_right 0 0 5 6 (134972278045933) true).map Grid.toRows)
private def box36647_8_gram344_right : Option (Grid 11) := box36647_8_gram344_rightRows.map Grid.ofRows
private theorem box36647_8_gram344_right_eq : splitChild? row36647Orientation.signs box36647_8_gram332_right 0 0 5 6 (134972278045933) true = box36647_8_gram344_right := by decide +kernel

private def box36647_8_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram344_left.bind (run row36647Orientation.signs 7 0x615282a642a6927621a5a2657652))).map Grid.toRows)
private def box36647_8_gram345_run0 : Option (Grid 11) := box36647_8_gram345_run0Rows.map Grid.ofRows
private theorem box36647_8_gram345_run0_eq : (box36647_8_gram344_left.bind (run row36647Orientation.signs 7 0x615282a642a6927621a5a2657652)) = box36647_8_gram345_run0 := by decide +kernel

private theorem box36647_8_gram345_run : box36647_8_gram344_left.bind (run row36647Orientation.signs 7 0x615282a642a6927621a5a2657652) = box36647_8_gram345_run0 :=
  box36647_8_gram345_run0_eq

private def box36647_8_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram345_run0 0 0 4 5 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram345_left : Option (Grid 11) := box36647_8_gram345_leftRows.map Grid.ofRows
private theorem box36647_8_gram345_left_eq : splitChild? row36647Orientation.signs box36647_8_gram345_run0 0 0 4 5 (59235188271882) false = box36647_8_gram345_left := by decide +kernel

private def box36647_8_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram345_run0 0 0 4 5 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram345_right : Option (Grid 11) := box36647_8_gram345_rightRows.map Grid.ofRows
private theorem box36647_8_gram345_right_eq : splitChild? row36647Orientation.signs box36647_8_gram345_run0 0 0 4 5 (59235188271882) true = box36647_8_gram345_right := by decide +kernel

private def box36647_8_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram345_left.bind (run row36647Orientation.signs 8 0x312061522154425121a66194915442659564))).map Grid.toRows)
private def box36647_8_gram346_run0 : Option (Grid 11) := box36647_8_gram346_run0Rows.map Grid.ofRows
private theorem box36647_8_gram346_run0_eq : (box36647_8_gram345_left.bind (run row36647Orientation.signs 8 0x312061522154425121a66194915442659564)) = box36647_8_gram346_run0 := by decide +kernel

private def box36647_8_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram346_run0.bind (run row36647Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36647_8_gram346_run8 : Option (Grid 11) := box36647_8_gram346_run8Rows.map Grid.ofRows
private theorem box36647_8_gram346_run8_eq : (box36647_8_gram346_run0.bind (run row36647Orientation.signs 1 0x3120)) = box36647_8_gram346_run8 := by decide +kernel

private theorem box36647_8_gram346_run : box36647_8_gram345_left.bind (run row36647Orientation.signs 9 0x312061522154425121a66194915442659564) = box36647_8_gram346_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x312061522154425121a66194915442659564 box36647_8_gram346_run0_eq (box36647_8_gram346_run8_eq)

private def box36647_8_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram346_run8 0 0 4 6 (-185647094071381) false).map Grid.toRows)
private def box36647_8_gram346_left : Option (Grid 11) := box36647_8_gram346_leftRows.map Grid.ofRows
private theorem box36647_8_gram346_left_eq : splitChild? row36647Orientation.signs box36647_8_gram346_run8 0 0 4 6 (-185647094071381) false = box36647_8_gram346_left := by decide +kernel

private def box36647_8_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram346_run8 0 0 4 6 (-185647094071381) true).map Grid.toRows)
private def box36647_8_gram346_right : Option (Grid 11) := box36647_8_gram346_rightRows.map Grid.ofRows
private theorem box36647_8_gram346_right_eq : splitChild? row36647Orientation.signs box36647_8_gram346_run8 0 0 4 6 (-185647094071381) true = box36647_8_gram346_right := by decide +kernel

private def box36647_8_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram346_left.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a961804185a981a998549154a9614051502185a6a465a165216586949564615431203210))).map Grid.toRows)
private def box36647_8_gram347_run0 : Option (Grid 11) := box36647_8_gram347_run0Rows.map Grid.ofRows
private theorem box36647_8_gram347_run0_eq : (box36647_8_gram346_left.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a961804185a981a998549154a9614051502185a6a465a165216586949564615431203210)) = box36647_8_gram347_run0 := by decide +kernel

private def box36647_8_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram347_run0.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a961804185a981a998549154a9614051502185a6))).map Grid.toRows)
private def box36647_8_gram347_run8 : Option (Grid 11) := box36647_8_gram347_run8Rows.map Grid.ofRows
private theorem box36647_8_gram347_run8_eq : (box36647_8_gram347_run0.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a961804185a981a998549154a9614051502185a6)) = box36647_8_gram347_run8 := by decide +kernel

private def box36647_8_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram347_run8.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a9618041))).map Grid.toRows)
private def box36647_8_gram347_run16 : Option (Grid 11) := box36647_8_gram347_run16Rows.map Grid.ofRows
private theorem box36647_8_gram347_run16_eq : (box36647_8_gram347_run8.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a9618041)) = box36647_8_gram347_run16 := by decide +kernel

private def box36647_8_gram347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram347_run16.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243825061821082a981a943a8))).map Grid.toRows)
private def box36647_8_gram347_run24 : Option (Grid 11) := box36647_8_gram347_run24Rows.map Grid.ofRows
private theorem box36647_8_gram347_run24_eq : (box36647_8_gram347_run16.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243825061821082a981a943a8)) = box36647_8_gram347_run24 := by decide +kernel

private def box36647_8_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram347_run24.bind (run row36647Orientation.signs 4 0xa120a065a083a062))).map Grid.toRows)
private def box36647_8_gram347_run32 : Option (Grid 11) := box36647_8_gram347_run32Rows.map Grid.ofRows
private theorem box36647_8_gram347_run32_eq : (box36647_8_gram347_run24.bind (run row36647Orientation.signs 4 0xa120a065a083a062)) = box36647_8_gram347_run32 := by decide +kernel

private theorem box36647_8_gram347_run : box36647_8_gram346_left.bind (run row36647Orientation.signs 36 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a961804185a981a998549154a9614051502185a6a465a165216586949564615431203210) = box36647_8_gram347_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a961804185a981a998549154a9614051502185a6a465a165216586949564615431203210 box36647_8_gram347_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a961804185a981a998549154a9614051502185a6 box36647_8_gram347_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a9618041 box36647_8_gram347_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a065a083a0626052a34243825061821082a981a943a8 box36647_8_gram347_run24_eq (box36647_8_gram347_run32_eq))))

def box36647_8_gram347 : Tree 11 := .close 36 0xa120a065a083a0626052a34243825061821082a981a943a842a69854a392a45293a192a1a961804185a981a998549154a9614051502185a6a465a165216586949564615431203210
private theorem box36647_8_gram347_checked : box36647_8_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram346_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram347_run (by decide +kernel)

private def box36647_8_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram346_right.bind (run row36647Orientation.signs 2 0x54616154))).map Grid.toRows)
private def box36647_8_gram348_run0 : Option (Grid 11) := box36647_8_gram348_run0Rows.map Grid.ofRows
private theorem box36647_8_gram348_run0_eq : (box36647_8_gram346_right.bind (run row36647Orientation.signs 2 0x54616154)) = box36647_8_gram348_run0 := by decide +kernel

private theorem box36647_8_gram348_run : box36647_8_gram346_right.bind (run row36647Orientation.signs 2 0x54616154) = box36647_8_gram348_run0 :=
  box36647_8_gram348_run0_eq

def box36647_8_gram348 : Tree 11 := .close 2 0x54616154
private theorem box36647_8_gram348_checked : box36647_8_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram346_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram348_run (by decide +kernel)

def box36647_8_gram346 : Tree 11 := .split 9 0x312061522154425121a66194915442659564 4 6 (-185647094071381) box36647_8_gram347 box36647_8_gram348
private theorem box36647_8_gram346_checked : box36647_8_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram345_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram346_run box36647_8_gram346_left_eq box36647_8_gram346_right_eq box36647_8_gram347_checked box36647_8_gram348_checked

private def box36647_8_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram345_right.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194825491542154a062615260529542425121a9429692a1a96161949154a9649564))).map Grid.toRows)
private def box36647_8_gram349_run0 : Option (Grid 11) := box36647_8_gram349_run0Rows.map Grid.ofRows
private theorem box36647_8_gram349_run0_eq : (box36647_8_gram345_right.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194825491542154a062615260529542425121a9429692a1a96161949154a9649564)) = box36647_8_gram349_run0 := by decide +kernel

private def box36647_8_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram349_run0.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194825491542154a0626152605295424251))).map Grid.toRows)
private def box36647_8_gram349_run8 : Option (Grid 11) := box36647_8_gram349_run8Rows.map Grid.ofRows
private theorem box36647_8_gram349_run8_eq : (box36647_8_gram349_run0.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194825491542154a0626152605295424251)) = box36647_8_gram349_run8 := by decide +kernel

private def box36647_8_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram349_run8.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194))).map Grid.toRows)
private def box36647_8_gram349_run16 : Option (Grid 11) := box36647_8_gram349_run16Rows.map Grid.ofRows
private theorem box36647_8_gram349_run16_eq : (box36647_8_gram349_run8.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194)) = box36647_8_gram349_run16 := by decide +kernel

private def box36647_8_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram349_run16.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961))).map Grid.toRows)
private def box36647_8_gram349_run24 : Option (Grid 11) := box36647_8_gram349_run24Rows.map Grid.ofRows
private theorem box36647_8_gram349_run24_eq : (box36647_8_gram349_run16.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961)) = box36647_8_gram349_run24 := by decide +kernel

private def box36647_8_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram349_run24.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961))).map Grid.toRows)
private def box36647_8_gram349_run32 : Option (Grid 11) := box36647_8_gram349_run32Rows.map Grid.ofRows
private theorem box36647_8_gram349_run32_eq : (box36647_8_gram349_run24.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961)) = box36647_8_gram349_run32 := by decide +kernel

private def box36647_8_gram349_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram349_run32.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a9))).map Grid.toRows)
private def box36647_8_gram349_run40 : Option (Grid 11) := box36647_8_gram349_run40Rows.map Grid.ofRows
private theorem box36647_8_gram349_run40_eq : (box36647_8_gram349_run32.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a9)) = box36647_8_gram349_run40 := by decide +kernel

private def box36647_8_gram349_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram349_run40.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a942969854))).map Grid.toRows)
private def box36647_8_gram349_run48 : Option (Grid 11) := box36647_8_gram349_run48Rows.map Grid.ofRows
private theorem box36647_8_gram349_run48_eq : (box36647_8_gram349_run40.bind (run row36647Orientation.signs 8 0x85a942969854915421549562615292a1a9613120321085a942969854)) = box36647_8_gram349_run48 := by decide +kernel

private def box36647_8_gram349_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram349_run48.bind (run row36647Orientation.signs 6 0x85a942969854915421549562))).map Grid.toRows)
private def box36647_8_gram349_run56 : Option (Grid 11) := box36647_8_gram349_run56Rows.map Grid.ofRows
private theorem box36647_8_gram349_run56_eq : (box36647_8_gram349_run48.bind (run row36647Orientation.signs 6 0x85a942969854915421549562)) = box36647_8_gram349_run56 := by decide +kernel

private theorem box36647_8_gram349_run : box36647_8_gram345_right.bind (run row36647Orientation.signs 62 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194825491542154a062615260529542425121a9429692a1a96161949154a9649564) = box36647_8_gram349_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194825491542154a062615260529542425121a9429692a1a96161949154a9649564 box36647_8_gram349_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194825491542154a0626152605295424251 box36647_8_gram349_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194 box36647_8_gram349_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961 box36647_8_gram349_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961 box36647_8_gram349_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a9 box36647_8_gram349_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x85a942969854915421549562615292a1a9613120321085a942969854 box36647_8_gram349_run48_eq (box36647_8_gram349_run56_eq)))))))

private def box36647_8_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram349_run56 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram349_left : Option (Grid 11) := box36647_8_gram349_leftRows.map Grid.ofRows
private theorem box36647_8_gram349_left_eq : splitChild? row36647Orientation.signs box36647_8_gram349_run56 0 0 4 6 (-185463671228635) false = box36647_8_gram349_left := by decide +kernel

private def box36647_8_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram349_run56 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram349_right : Option (Grid 11) := box36647_8_gram349_rightRows.map Grid.ofRows
private theorem box36647_8_gram349_right_eq : splitChild? row36647Orientation.signs box36647_8_gram349_run56 0 0 4 6 (-185463671228635) true = box36647_8_gram349_right := by decide +kernel

private def box36647_8_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram349_left.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a1659854925491549562615292a1a961321085a9a46595649854915421549562a452615292a1a96131203210))).map Grid.toRows)
private def box36647_8_gram350_run0 : Option (Grid 11) := box36647_8_gram350_run0Rows.map Grid.ofRows
private theorem box36647_8_gram350_run0_eq : (box36647_8_gram349_left.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a1659854925491549562615292a1a961321085a9a46595649854915421549562a452615292a1a96131203210)) = box36647_8_gram350_run0 := by decide +kernel

private def box36647_8_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram350_run0.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a1659854925491549562615292a1a961321085a9a465956498549154))).map Grid.toRows)
private def box36647_8_gram350_run8 : Option (Grid 11) := box36647_8_gram350_run8Rows.map Grid.ofRows
private theorem box36647_8_gram350_run8_eq : (box36647_8_gram350_run0.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a1659854925491549562615292a1a961321085a9a465956498549154)) = box36647_8_gram350_run8 := by decide +kernel

private def box36647_8_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram350_run8.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a16598549254915495626152))).map Grid.toRows)
private def box36647_8_gram350_run16 : Option (Grid 11) := box36647_8_gram350_run16Rows.map Grid.ofRows
private theorem box36647_8_gram350_run16_eq : (box36647_8_gram350_run8.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a16598549254915495626152)) = box36647_8_gram350_run16 := by decide +kernel

private def box36647_8_gram350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram350_run16.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a9))).map Grid.toRows)
private def box36647_8_gram350_run24 : Option (Grid 11) := box36647_8_gram350_run24Rows.map Grid.ofRows
private theorem box36647_8_gram350_run24_eq : (box36647_8_gram350_run16.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a9)) = box36647_8_gram350_run24 := by decide +kernel

private def box36647_8_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram350_run24.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296))).map Grid.toRows)
private def box36647_8_gram350_run32 : Option (Grid 11) := box36647_8_gram350_run32Rows.map Grid.ofRows
private theorem box36647_8_gram350_run32_eq : (box36647_8_gram350_run24.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296)) = box36647_8_gram350_run32 := by decide +kernel

private def box36647_8_gram350_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram350_run32.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041))).map Grid.toRows)
private def box36647_8_gram350_run40 : Option (Grid 11) := box36647_8_gram350_run40Rows.map Grid.ofRows
private theorem box36647_8_gram350_run40_eq : (box36647_8_gram350_run32.bind (run row36647Orientation.signs 8 0xa120a210a1656154a0836152a3428041)) = box36647_8_gram350_run40 := by decide +kernel

private theorem box36647_8_gram350_run : box36647_8_gram349_left.bind (run row36647Orientation.signs 48 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a1659854925491549562615292a1a961321085a9a46595649854915421549562a452615292a1a96131203210) = box36647_8_gram350_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a1659854925491549562615292a1a961321085a9a46595649854915421549562a452615292a1a96131203210 box36647_8_gram350_run0_eq (run_from_eq row36647Orientation.signs 8 32 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a1659854925491549562615292a1a961321085a9a465956498549154 box36647_8_gram350_run8_eq (run_from_eq row36647Orientation.signs 8 24 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a16598549254915495626152 box36647_8_gram350_run16_eq (run_from_eq row36647Orientation.signs 8 16 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a9 box36647_8_gram350_run24_eq (run_from_eq row36647Orientation.signs 8 8 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296 box36647_8_gram350_run32_eq (box36647_8_gram350_run40_eq)))))

def box36647_8_gram350 : Tree 11 := .close 48 0xa120a210a1656154a0836152a3428041a02143a881542154a452a34243a84296a3929382a45292a1a9614051502185a982a94296a1659854925491549562615292a1a961321085a9a46595649854915421549562a452615292a1a96131203210
private theorem box36647_8_gram350_checked : box36647_8_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram349_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram350_run (by decide +kernel)

private def box36647_8_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram349_right.bind (run row36647Orientation.signs 8 0x6154645261526542546142a6a4656154a462a452))).map Grid.toRows)
private def box36647_8_gram351_run0 : Option (Grid 11) := box36647_8_gram351_run0Rows.map Grid.ofRows
private theorem box36647_8_gram351_run0_eq : (box36647_8_gram349_right.bind (run row36647Orientation.signs 8 0x6154645261526542546142a6a4656154a462a452)) = box36647_8_gram351_run0 := by decide +kernel

private def box36647_8_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram351_run0.bind (run row36647Orientation.signs 2 0x61546452))).map Grid.toRows)
private def box36647_8_gram351_run8 : Option (Grid 11) := box36647_8_gram351_run8Rows.map Grid.ofRows
private theorem box36647_8_gram351_run8_eq : (box36647_8_gram351_run0.bind (run row36647Orientation.signs 2 0x61546452)) = box36647_8_gram351_run8 := by decide +kernel

private theorem box36647_8_gram351_run : box36647_8_gram349_right.bind (run row36647Orientation.signs 10 0x6154645261526542546142a6a4656154a462a452) = box36647_8_gram351_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6154645261526542546142a6a4656154a462a452 box36647_8_gram351_run0_eq (box36647_8_gram351_run8_eq)

def box36647_8_gram351 : Tree 11 := .close 10 0x6154645261526542546142a6a4656154a462a452
private theorem box36647_8_gram351_checked : box36647_8_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram349_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram351_run (by decide +kernel)

def box36647_8_gram349 : Tree 11 := .split 62 0x85a942969854915421549562615292a1a9613120321085a94296985491542154956292a1a9613120321085a942969154956292a19154956292a1a961312081a9915495626152854292a1a961915421549562615292a1a96142656194825491542154a062615260529542425121a9429692a1a96161949154a9649564 4 6 (-185463671228635) box36647_8_gram350 box36647_8_gram351
private theorem box36647_8_gram349_checked : box36647_8_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram345_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram349_run box36647_8_gram349_left_eq box36647_8_gram349_right_eq box36647_8_gram350_checked box36647_8_gram351_checked

def box36647_8_gram345 : Tree 11 := .split 7 0x615282a642a6927621a5a2657652 4 5 (59235188271882) box36647_8_gram346 box36647_8_gram349
private theorem box36647_8_gram345_checked : box36647_8_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram344_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram345_run box36647_8_gram345_left_eq box36647_8_gram345_right_eq box36647_8_gram346_checked box36647_8_gram349_checked

private def box36647_8_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram344_right.bind (run row36647Orientation.signs 8 0xa964615282a642a6927621a5a26595647652))).map Grid.toRows)
private def box36647_8_gram352_run0 : Option (Grid 11) := box36647_8_gram352_run0Rows.map Grid.ofRows
private theorem box36647_8_gram352_run0_eq : (box36647_8_gram344_right.bind (run row36647Orientation.signs 8 0xa964615282a642a6927621a5a26595647652)) = box36647_8_gram352_run0 := by decide +kernel

private def box36647_8_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram352_run0.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_8_gram352_run8 : Option (Grid 11) := box36647_8_gram352_run8Rows.map Grid.ofRows
private theorem box36647_8_gram352_run8_eq : (box36647_8_gram352_run0.bind (run row36647Orientation.signs 1 0xa964)) = box36647_8_gram352_run8 := by decide +kernel

private theorem box36647_8_gram352_run : box36647_8_gram344_right.bind (run row36647Orientation.signs 9 0xa964615282a642a6927621a5a26595647652) = box36647_8_gram352_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa964615282a642a6927621a5a26595647652 box36647_8_gram352_run0_eq (box36647_8_gram352_run8_eq)

private def box36647_8_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram352_run8 0 0 4 5 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram352_left : Option (Grid 11) := box36647_8_gram352_leftRows.map Grid.ofRows
private theorem box36647_8_gram352_left_eq : splitChild? row36647Orientation.signs box36647_8_gram352_run8 0 0 4 5 (59235188271882) false = box36647_8_gram352_left := by decide +kernel

private def box36647_8_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram352_run8 0 0 4 5 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram352_right : Option (Grid 11) := box36647_8_gram352_rightRows.map Grid.ofRows
private theorem box36647_8_gram352_right_eq : splitChild? row36647Orientation.signs box36647_8_gram352_run8 0 0 4 5 (59235188271882) true = box36647_8_gram352_right := by decide +kernel

private def box36647_8_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram352_left.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a4929562615292a1a961425121a9429661949154615292a1a96121a6619495649154))).map Grid.toRows)
private def box36647_8_gram353_run0 : Option (Grid 11) := box36647_8_gram353_run0Rows.map Grid.ofRows
private theorem box36647_8_gram353_run0_eq : (box36647_8_gram352_left.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a4929562615292a1a961425121a9429661949154615292a1a96121a6619495649154)) = box36647_8_gram353_run0 := by decide +kernel

private def box36647_8_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run0.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a4929562615292a1a961425121a942966194))).map Grid.toRows)
private def box36647_8_gram353_run8 : Option (Grid 11) := box36647_8_gram353_run8Rows.map Grid.ofRows
private theorem box36647_8_gram353_run8_eq : (box36647_8_gram353_run0.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a4929562615292a1a961425121a942966194)) = box36647_8_gram353_run8 := by decide +kernel

private def box36647_8_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run8.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a492))).map Grid.toRows)
private def box36647_8_gram353_run16 : Option (Grid 11) := box36647_8_gram353_run16Rows.map Grid.ofRows
private theorem box36647_8_gram353_run16_eq : (box36647_8_gram353_run8.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a492)) = box36647_8_gram353_run16 := by decide +kernel

private def box36647_8_gram353_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run16.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a06261526052))).map Grid.toRows)
private def box36647_8_gram353_run24 : Option (Grid 11) := box36647_8_gram353_run24Rows.map Grid.ofRows
private theorem box36647_8_gram353_run24_eq : (box36647_8_gram353_run16.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a06261526052)) = box36647_8_gram353_run24 := by decide +kernel

private def box36647_8_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run24.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a96142969154956261528542))).map Grid.toRows)
private def box36647_8_gram353_run32 : Option (Grid 11) := box36647_8_gram353_run32Rows.map Grid.ofRows
private theorem box36647_8_gram353_run32_eq : (box36647_8_gram353_run24.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a96142969154956261528542)) = box36647_8_gram353_run32 := by decide +kernel

private def box36647_8_gram353_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run32.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154))).map Grid.toRows)
private def box36647_8_gram353_run40 : Option (Grid 11) := box36647_8_gram353_run40Rows.map Grid.ofRows
private theorem box36647_8_gram353_run40_eq : (box36647_8_gram353_run32.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154)) = box36647_8_gram353_run40 := by decide +kernel

private def box36647_8_gram353_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run40.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1))).map Grid.toRows)
private def box36647_8_gram353_run48 : Option (Grid 11) := box36647_8_gram353_run48Rows.map Grid.ofRows
private theorem box36647_8_gram353_run48_eq : (box36647_8_gram353_run40.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1)) = box36647_8_gram353_run48 := by decide +kernel

private def box36647_8_gram353_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run48.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9))).map Grid.toRows)
private def box36647_8_gram353_run56 : Option (Grid 11) := box36647_8_gram353_run56Rows.map Grid.ofRows
private theorem box36647_8_gram353_run56_eq : (box36647_8_gram353_run48.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9)) = box36647_8_gram353_run56 := by decide +kernel

private def box36647_8_gram353_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run56.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a99854815421549562))).map Grid.toRows)
private def box36647_8_gram353_run64 : Option (Grid 11) := box36647_8_gram353_run64Rows.map Grid.ofRows
private theorem box36647_8_gram353_run64_eq : (box36647_8_gram353_run56.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a99854815421549562)) = box36647_8_gram353_run64 := by decide +kernel

private def box36647_8_gram353_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run64.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a942969854915481546152))).map Grid.toRows)
private def box36647_8_gram353_run72 : Option (Grid 11) := box36647_8_gram353_run72Rows.map Grid.ofRows
private theorem box36647_8_gram353_run72_eq : (box36647_8_gram353_run64.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a942969854915481546152)) = box36647_8_gram353_run72 := by decide +kernel

private def box36647_8_gram353_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run72.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a961))).map Grid.toRows)
private def box36647_8_gram353_run80 : Option (Grid 11) := box36647_8_gram353_run80Rows.map Grid.ofRows
private theorem box36647_8_gram353_run80_eq : (box36647_8_gram353_run72.bind (run row36647Orientation.signs 8 0xa083a34243a8a34243a84296a3929382a45292a1a961)) = box36647_8_gram353_run80 := by decide +kernel

private def box36647_8_gram353_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_run80.bind (run row36647Orientation.signs 3 0xa083a34243a8))).map Grid.toRows)
private def box36647_8_gram353_run88 : Option (Grid 11) := box36647_8_gram353_run88Rows.map Grid.ofRows
private theorem box36647_8_gram353_run88_eq : (box36647_8_gram353_run80.bind (run row36647Orientation.signs 3 0xa083a34243a8)) = box36647_8_gram353_run88 := by decide +kernel

private theorem box36647_8_gram353_run : box36647_8_gram352_left.bind (run row36647Orientation.signs 91 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a4929562615292a1a961425121a9429661949154615292a1a96121a6619495649154) = box36647_8_gram353_run88 :=
  run_from_eq row36647Orientation.signs 8 83 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a4929562615292a1a961425121a9429661949154615292a1a96121a6619495649154 box36647_8_gram353_run0_eq (run_from_eq row36647Orientation.signs 8 75 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a4929562615292a1a961425121a942966194 box36647_8_gram353_run8_eq (run_from_eq row36647Orientation.signs 8 67 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a492 box36647_8_gram353_run16_eq (run_from_eq row36647Orientation.signs 8 59 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a06261526052 box36647_8_gram353_run24_eq (run_from_eq row36647Orientation.signs 8 51 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a96142969154956261528542 box36647_8_gram353_run32_eq (run_from_eq row36647Orientation.signs 8 43 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154 box36647_8_gram353_run40_eq (run_from_eq row36647Orientation.signs 8 35 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1 box36647_8_gram353_run48_eq (run_from_eq row36647Orientation.signs 8 27 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9 box36647_8_gram353_run56_eq (run_from_eq row36647Orientation.signs 8 19 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a99854815421549562 box36647_8_gram353_run64_eq (run_from_eq row36647Orientation.signs 8 11 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a942969854915481546152 box36647_8_gram353_run72_eq (run_from_eq row36647Orientation.signs 8 3 0xa083a34243a8a34243a84296a3929382a45292a1a961 box36647_8_gram353_run80_eq (box36647_8_gram353_run88_eq)))))))))))

private def box36647_8_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram353_run88 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram353_left : Option (Grid 11) := box36647_8_gram353_leftRows.map Grid.ofRows
private theorem box36647_8_gram353_left_eq : splitChild? row36647Orientation.signs box36647_8_gram353_run88 0 0 4 6 (-185463671228635) false = box36647_8_gram353_left := by decide +kernel

private def box36647_8_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram353_run88 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram353_right : Option (Grid 11) := box36647_8_gram353_rightRows.map Grid.ofRows
private theorem box36647_8_gram353_right_eq : splitChild? row36647Orientation.signs box36647_8_gram353_run88 0 0 4 6 (-185463671228635) true = box36647_8_gram353_right := by decide +kernel

private def box36647_8_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_left.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_8_gram354_run0 : Option (Grid 11) := box36647_8_gram354_run0Rows.map Grid.ofRows
private theorem box36647_8_gram354_run0_eq : (box36647_8_gram353_left.bind (run row36647Orientation.signs 1 0xa120)) = box36647_8_gram354_run0 := by decide +kernel

private theorem box36647_8_gram354_run : box36647_8_gram353_left.bind (run row36647Orientation.signs 1 0xa120) = box36647_8_gram354_run0 :=
  box36647_8_gram354_run0_eq

def box36647_8_gram354 : Tree 11 := .close 1 0xa120
private theorem box36647_8_gram354_checked : box36647_8_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram353_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram354_run (by decide +kernel)

private def box36647_8_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram353_right.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_8_gram355_run0 : Option (Grid 11) := box36647_8_gram355_run0Rows.map Grid.ofRows
private theorem box36647_8_gram355_run0_eq : (box36647_8_gram353_right.bind (run row36647Orientation.signs 1 0xa120)) = box36647_8_gram355_run0 := by decide +kernel

private theorem box36647_8_gram355_run : box36647_8_gram353_right.bind (run row36647Orientation.signs 1 0xa120) = box36647_8_gram355_run0 :=
  box36647_8_gram355_run0_eq

def box36647_8_gram355 : Tree 11 := .close 1 0xa120
private theorem box36647_8_gram355_checked : box36647_8_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram353_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram355_run (by decide +kernel)

def box36647_8_gram353 : Tree 11 := .split 91 0xa083a34243a8a34243a84296a3929382a45292a1a9618210321082a94296985491548154615280413120321085a9985481542154956292a1a9614051a02150213120321085a9429698549154215495626152954292a1a9613120321085a981a9429691542154956292a1a9614296915495626152854292a1a961915421549562a0626152605292a1a9613120a465426591542154a4929562615292a1a961425121a9429661949154615292a1a96121a6619495649154 4 6 (-185463671228635) box36647_8_gram354 box36647_8_gram355
private theorem box36647_8_gram353_checked : box36647_8_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram352_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram353_run box36647_8_gram353_left_eq box36647_8_gram353_right_eq box36647_8_gram354_checked box36647_8_gram355_checked

private def box36647_8_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram352_right.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a942966194915491a2615292a1a96121a985a66194a964956486549154a4524251))).map Grid.toRows)
private def box36647_8_gram356_run0 : Option (Grid 11) := box36647_8_gram356_run0Rows.map Grid.ofRows
private theorem box36647_8_gram356_run0_eq : (box36647_8_gram352_right.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a942966194915491a2615292a1a96121a985a66194a964956486549154a4524251)) = box36647_8_gram356_run0 := by decide +kernel

private def box36647_8_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram356_run0.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a942966194915491a2615292a1a96121a9))).map Grid.toRows)
private def box36647_8_gram356_run8 : Option (Grid 11) := box36647_8_gram356_run8Rows.map Grid.ofRows
private theorem box36647_8_gram356_run8_eq : (box36647_8_gram356_run0.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a942966194915491a2615292a1a96121a9)) = box36647_8_gram356_run8 := by decide +kernel

private def box36647_8_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram356_run8.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a9))).map Grid.toRows)
private def box36647_8_gram356_run16 : Option (Grid 11) := box36647_8_gram356_run16Rows.map Grid.ofRows
private theorem box36647_8_gram356_run16_eq : (box36647_8_gram356_run8.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a9)) = box36647_8_gram356_run16 := by decide +kernel

private def box36647_8_gram356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram356_run16.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154))).map Grid.toRows)
private def box36647_8_gram356_run24 : Option (Grid 11) := box36647_8_gram356_run24Rows.map Grid.ofRows
private theorem box36647_8_gram356_run24_eq : (box36647_8_gram356_run16.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154)) = box36647_8_gram356_run24 := by decide +kernel

private def box36647_8_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram356_run24.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a961506174514051))).map Grid.toRows)
private def box36647_8_gram356_run32 : Option (Grid 11) := box36647_8_gram356_run32Rows.map Grid.ofRows
private theorem box36647_8_gram356_run32_eq : (box36647_8_gram356_run24.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a961506174514051)) = box36647_8_gram356_run32 := by decide +kernel

private def box36647_8_gram356_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram356_run32.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a4924372))).map Grid.toRows)
private def box36647_8_gram356_run40 : Option (Grid 11) := box36647_8_gram356_run40Rows.map Grid.ofRows
private theorem box36647_8_gram356_run40_eq : (box36647_8_gram356_run32.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a4924372)) = box36647_8_gram356_run40 := by decide +kernel

private def box36647_8_gram356_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram356_run40.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a96140518041502131203210))).map Grid.toRows)
private def box36647_8_gram356_run48 : Option (Grid 11) := box36647_8_gram356_run48Rows.map Grid.ofRows
private theorem box36647_8_gram356_run48_eq : (box36647_8_gram356_run40.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a96140518041502131203210)) = box36647_8_gram356_run48 := by decide +kernel

private def box36647_8_gram356_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram356_run48.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152))).map Grid.toRows)
private def box36647_8_gram356_run56 : Option (Grid 11) := box36647_8_gram356_run56Rows.map Grid.ofRows
private theorem box36647_8_gram356_run56_eq : (box36647_8_gram356_run48.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152)) = box36647_8_gram356_run56 := by decide +kernel

private def box36647_8_gram356_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram356_run56.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8))).map Grid.toRows)
private def box36647_8_gram356_run64 : Option (Grid 11) := box36647_8_gram356_run64Rows.map Grid.ofRows
private theorem box36647_8_gram356_run64_eq : (box36647_8_gram356_run56.bind (run row36647Orientation.signs 8 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8)) = box36647_8_gram356_run64 := by decide +kernel

private def box36647_8_gram356_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram356_run64.bind (run row36647Orientation.signs 7 0x521050a660a5a08350826052a342))).map Grid.toRows)
private def box36647_8_gram356_run72 : Option (Grid 11) := box36647_8_gram356_run72Rows.map Grid.ofRows
private theorem box36647_8_gram356_run72_eq : (box36647_8_gram356_run64.bind (run row36647Orientation.signs 7 0x521050a660a5a08350826052a342)) = box36647_8_gram356_run72 := by decide +kernel

private theorem box36647_8_gram356_run : box36647_8_gram352_right.bind (run row36647Orientation.signs 79 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a942966194915491a2615292a1a96121a985a66194a964956486549154a4524251) = box36647_8_gram356_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a942966194915491a2615292a1a96121a985a66194a964956486549154a4524251 box36647_8_gram356_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a942966194915491a2615292a1a96121a9 box36647_8_gram356_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a9 box36647_8_gram356_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154 box36647_8_gram356_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a961506174514051 box36647_8_gram356_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a4924372 box36647_8_gram356_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a96140518041502131203210 box36647_8_gram356_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152 box36647_8_gram356_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8 box36647_8_gram356_run64_eq (box36647_8_gram356_run72_eq)))))))))

def box36647_8_gram356 : Tree 11 := .close 79 0x521050a660a5a08350826052a3425061802150218210321085a982a943a8318498548154215480549562a4526152a34292a1a9614051804150213120321085a981a94296985491542154a49243729562a452615292a1a9615061745140515021312085a942967165619498549154215491a29562615292a1a961425121a942966194915491a2615292a1a96121a985a66194a964956486549154a4524251
private theorem box36647_8_gram356_checked : box36647_8_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram352_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram356_run (by decide +kernel)

def box36647_8_gram352 : Tree 11 := .split 9 0xa964615282a642a6927621a5a26595647652 4 5 (59235188271882) box36647_8_gram353 box36647_8_gram356
private theorem box36647_8_gram352_checked : box36647_8_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram344_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram352_run box36647_8_gram352_left_eq box36647_8_gram352_right_eq box36647_8_gram353_checked box36647_8_gram356_checked

def box36647_8_gram344 : Tree 11 := .split 0 0x0 5 6 (134972278045933) box36647_8_gram345 box36647_8_gram352
private theorem box36647_8_gram344_checked : box36647_8_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram332_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram344_run box36647_8_gram344_left_eq box36647_8_gram344_right_eq box36647_8_gram345_checked box36647_8_gram352_checked

def box36647_8_gram332 : Tree 11 := .split 3 0x9864a4968694 5 6 (122349429750258) box36647_8_gram333 box36647_8_gram344
private theorem box36647_8_gram332_checked : box36647_8_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram331_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram332_run box36647_8_gram332_left_eq box36647_8_gram332_right_eq box36647_8_gram333_checked box36647_8_gram344_checked

private theorem box36647_8_gram357_run : box36647_8_gram331_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram331_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram331_right

private def box36647_8_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram331_right 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram357_left : Option (Grid 11) := box36647_8_gram357_leftRows.map Grid.ofRows
private theorem box36647_8_gram357_left_eq : splitChild? row36647Orientation.signs box36647_8_gram331_right 0 0 5 6 (122349429750258) false = box36647_8_gram357_left := by decide +kernel

private def box36647_8_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram331_right 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram357_right : Option (Grid 11) := box36647_8_gram357_rightRows.map Grid.ofRows
private theorem box36647_8_gram357_right_eq : splitChild? row36647Orientation.signs box36647_8_gram331_right 0 0 5 6 (122349429750258) true = box36647_8_gram357_right := by decide +kernel

private def box36647_8_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram357_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_8_gram358_run0 : Option (Grid 11) := box36647_8_gram358_run0Rows.map Grid.ofRows
private theorem box36647_8_gram358_run0_eq : (box36647_8_gram357_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564)) = box36647_8_gram358_run0 := by decide +kernel

private def box36647_8_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram358_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_8_gram358_run8 : Option (Grid 11) := box36647_8_gram358_run8Rows.map Grid.ofRows
private theorem box36647_8_gram358_run8_eq : (box36647_8_gram358_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_8_gram358_run8 := by decide +kernel

private theorem box36647_8_gram358_run : box36647_8_gram357_left.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a2659564) = box36647_8_gram358_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a2659564 box36647_8_gram358_run0_eq (box36647_8_gram358_run8_eq)

def box36647_8_gram358 : Tree 11 := .close 9 0x6542425121a642656194915442a6a2659564
private theorem box36647_8_gram358_checked : box36647_8_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram357_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram358_run (by decide +kernel)

private def box36647_8_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram357_right.bind (run row36647Orientation.signs 5 0x9154615221a5a2659564))).map Grid.toRows)
private def box36647_8_gram359_run0 : Option (Grid 11) := box36647_8_gram359_run0Rows.map Grid.ofRows
private theorem box36647_8_gram359_run0_eq : (box36647_8_gram357_right.bind (run row36647Orientation.signs 5 0x9154615221a5a2659564)) = box36647_8_gram359_run0 := by decide +kernel

private theorem box36647_8_gram359_run : box36647_8_gram357_right.bind (run row36647Orientation.signs 5 0x9154615221a5a2659564) = box36647_8_gram359_run0 :=
  box36647_8_gram359_run0_eq

private def box36647_8_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram359_run0 0 0 4 6 (-160217974637285) false).map Grid.toRows)
private def box36647_8_gram359_left : Option (Grid 11) := box36647_8_gram359_leftRows.map Grid.ofRows
private theorem box36647_8_gram359_left_eq : splitChild? row36647Orientation.signs box36647_8_gram359_run0 0 0 4 6 (-160217974637285) false = box36647_8_gram359_left := by decide +kernel

private def box36647_8_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram359_run0 0 0 4 6 (-160217974637285) true).map Grid.toRows)
private def box36647_8_gram359_right : Option (Grid 11) := box36647_8_gram359_rightRows.map Grid.ofRows
private theorem box36647_8_gram359_right_eq : splitChild? row36647Orientation.signs box36647_8_gram359_run0 0 0 4 6 (-160217974637285) true = box36647_8_gram359_right := by decide +kernel

private def box36647_8_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram359_left.bind (run row36647Orientation.signs 8 0x6542425142a6a465a2652154a4625462a4526542425121a6a26542656542425121a642656194915442a6a4969564))).map Grid.toRows)
private def box36647_8_gram360_run0 : Option (Grid 11) := box36647_8_gram360_run0Rows.map Grid.ofRows
private theorem box36647_8_gram360_run0_eq : (box36647_8_gram359_left.bind (run row36647Orientation.signs 8 0x6542425142a6a465a2652154a4625462a4526542425121a6a26542656542425121a642656194915442a6a4969564)) = box36647_8_gram360_run0 := by decide +kernel

private def box36647_8_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram360_run0.bind (run row36647Orientation.signs 8 0x6542425142a6a465a2652154a4625462a4526542425121a6a26542656542))).map Grid.toRows)
private def box36647_8_gram360_run8 : Option (Grid 11) := box36647_8_gram360_run8Rows.map Grid.ofRows
private theorem box36647_8_gram360_run8_eq : (box36647_8_gram360_run0.bind (run row36647Orientation.signs 8 0x6542425142a6a465a2652154a4625462a4526542425121a6a26542656542)) = box36647_8_gram360_run8 := by decide +kernel

private def box36647_8_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram360_run8.bind (run row36647Orientation.signs 7 0x6542425142a6a465a2652154a462))).map Grid.toRows)
private def box36647_8_gram360_run16 : Option (Grid 11) := box36647_8_gram360_run16Rows.map Grid.ofRows
private theorem box36647_8_gram360_run16_eq : (box36647_8_gram360_run8.bind (run row36647Orientation.signs 7 0x6542425142a6a465a2652154a462)) = box36647_8_gram360_run16 := by decide +kernel

private theorem box36647_8_gram360_run : box36647_8_gram359_left.bind (run row36647Orientation.signs 23 0x6542425142a6a465a2652154a4625462a4526542425121a6a26542656542425121a642656194915442a6a4969564) = box36647_8_gram360_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x6542425142a6a465a2652154a4625462a4526542425121a6a26542656542425121a642656194915442a6a4969564 box36647_8_gram360_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x6542425142a6a465a2652154a4625462a4526542425121a6a26542656542 box36647_8_gram360_run8_eq (box36647_8_gram360_run16_eq))

def box36647_8_gram360 : Tree 11 := .close 23 0x6542425142a6a465a2652154a4625462a4526542425121a6a26542656542425121a642656194915442a6a4969564
private theorem box36647_8_gram360_checked : box36647_8_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram359_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram360_run (by decide +kernel)

private def box36647_8_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram359_right.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a4656194))).map Grid.toRows)
private def box36647_8_gram361_run0 : Option (Grid 11) := box36647_8_gram361_run0Rows.map Grid.ofRows
private theorem box36647_8_gram361_run0_eq : (box36647_8_gram359_right.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a4656194)) = box36647_8_gram361_run0 := by decide +kernel

private theorem box36647_8_gram361_run : box36647_8_gram359_right.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a4656194) = box36647_8_gram361_run0 :=
  box36647_8_gram361_run0_eq

def box36647_8_gram361 : Tree 11 := .close 8 0x526464526542425142a621a6a4656194
private theorem box36647_8_gram361_checked : box36647_8_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram359_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram361_run (by decide +kernel)

def box36647_8_gram359 : Tree 11 := .split 5 0x9154615221a5a2659564 4 6 (-160217974637285) box36647_8_gram360 box36647_8_gram361
private theorem box36647_8_gram359_checked : box36647_8_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram357_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram359_run box36647_8_gram359_left_eq box36647_8_gram359_right_eq box36647_8_gram360_checked box36647_8_gram361_checked

def box36647_8_gram357 : Tree 11 := .split 0 0x0 5 6 (122349429750258) box36647_8_gram358 box36647_8_gram359
private theorem box36647_8_gram357_checked : box36647_8_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram331_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram357_run box36647_8_gram357_left_eq box36647_8_gram357_right_eq box36647_8_gram358_checked box36647_8_gram359_checked

def box36647_8_gram331 : Tree 11 := .split 0 0x0 4 6 (-172840822932960) box36647_8_gram332 box36647_8_gram357
theorem box36647_8_gram331_checked : box36647_8_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram330_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram331_run box36647_8_gram331_left_eq box36647_8_gram331_right_eq box36647_8_gram332_checked box36647_8_gram357_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
