module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_9_gram140_run : box36647_9_gram104_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram104_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram104_right

private def box36647_9_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram104_right 0 0 5 6 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram140_left : Option (Grid 11) := box36647_9_gram140_leftRows.map Grid.ofRows
private theorem box36647_9_gram140_left_eq : splitChild? row36647Orientation.signs box36647_9_gram104_right 0 0 5 6 (72774703502950) false = box36647_9_gram140_left := by decide +kernel

private def box36647_9_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram104_right 0 0 5 6 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram140_right : Option (Grid 11) := box36647_9_gram140_rightRows.map Grid.ofRows
private theorem box36647_9_gram140_right_eq : splitChild? row36647Orientation.signs box36647_9_gram104_right 0 0 5 6 (72774703502950) true = box36647_9_gram140_right := by decide +kernel

private def box36647_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram140_left.bind (run row36647Orientation.signs 5 0x21a661949154a2659564))).map Grid.toRows)
private def box36647_9_gram141_run0 : Option (Grid 11) := box36647_9_gram141_run0Rows.map Grid.ofRows
private theorem box36647_9_gram141_run0_eq : (box36647_9_gram140_left.bind (run row36647Orientation.signs 5 0x21a661949154a2659564)) = box36647_9_gram141_run0 := by decide +kernel

private theorem box36647_9_gram141_run : box36647_9_gram140_left.bind (run row36647Orientation.signs 5 0x21a661949154a2659564) = box36647_9_gram141_run0 :=
  box36647_9_gram141_run0_eq

private def box36647_9_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram141_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram141_left : Option (Grid 11) := box36647_9_gram141_leftRows.map Grid.ofRows
private theorem box36647_9_gram141_left_eq : splitChild? row36647Orientation.signs box36647_9_gram141_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram141_left := by decide +kernel

private def box36647_9_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram141_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram141_right : Option (Grid 11) := box36647_9_gram141_rightRows.map Grid.ofRows
private theorem box36647_9_gram141_right_eq : splitChild? row36647Orientation.signs box36647_9_gram141_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram141_right := by decide +kernel

private def box36647_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram141_left.bind (run row36647Orientation.signs 8 0x2154425121a642656194a964915442a6a496a465869495646152))).map Grid.toRows)
private def box36647_9_gram142_run0 : Option (Grid 11) := box36647_9_gram142_run0Rows.map Grid.ofRows
private theorem box36647_9_gram142_run0_eq : (box36647_9_gram141_left.bind (run row36647Orientation.signs 8 0x2154425121a642656194a964915442a6a496a465869495646152)) = box36647_9_gram142_run0 := by decide +kernel

private def box36647_9_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram142_run0.bind (run row36647Orientation.signs 5 0x2154425121a642656194))).map Grid.toRows)
private def box36647_9_gram142_run8 : Option (Grid 11) := box36647_9_gram142_run8Rows.map Grid.ofRows
private theorem box36647_9_gram142_run8_eq : (box36647_9_gram142_run0.bind (run row36647Orientation.signs 5 0x2154425121a642656194)) = box36647_9_gram142_run8 := by decide +kernel

private theorem box36647_9_gram142_run : box36647_9_gram141_left.bind (run row36647Orientation.signs 13 0x2154425121a642656194a964915442a6a496a465869495646152) = box36647_9_gram142_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x2154425121a642656194a964915442a6a496a465869495646152 box36647_9_gram142_run0_eq (box36647_9_gram142_run8_eq)

private def box36647_9_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram142_run8 0 0 4 5 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram142_left : Option (Grid 11) := box36647_9_gram142_leftRows.map Grid.ofRows
private theorem box36647_9_gram142_left_eq : splitChild? row36647Orientation.signs box36647_9_gram142_run8 0 0 4 5 (85348871611685) false = box36647_9_gram142_left := by decide +kernel

private def box36647_9_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram142_run8 0 0 4 5 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram142_right : Option (Grid 11) := box36647_9_gram142_rightRows.map Grid.ofRows
private theorem box36647_9_gram142_right_eq : splitChild? row36647Orientation.signs box36647_9_gram142_run8 0 0 4 5 (85348871611685) true = box36647_9_gram142_right := by decide +kernel

private def box36647_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram142_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_9_gram143_run0 : Option (Grid 11) := box36647_9_gram143_run0Rows.map Grid.ofRows
private theorem box36647_9_gram143_run0_eq : (box36647_9_gram142_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_9_gram143_run0 := by decide +kernel

private theorem box36647_9_gram143_run : box36647_9_gram142_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_9_gram143_run0 :=
  box36647_9_gram143_run0_eq

private def box36647_9_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram143_run0 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram143_left : Option (Grid 11) := box36647_9_gram143_leftRows.map Grid.ofRows
private theorem box36647_9_gram143_left_eq : splitChild? row36647Orientation.signs box36647_9_gram143_run0 0 0 5 6 (60200535394214) false = box36647_9_gram143_left := by decide +kernel

private def box36647_9_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram143_run0 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram143_right : Option (Grid 11) := box36647_9_gram143_rightRows.map Grid.ofRows
private theorem box36647_9_gram143_right_eq : splitChild? row36647Orientation.signs box36647_9_gram143_run0 0 0 5 6 (60200535394214) true = box36647_9_gram143_right := by decide +kernel

private def box36647_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram143_left.bind (run row36647Orientation.signs 8 0x725474927254749292a672547492a9619041925491545042405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_9_gram144_run0 : Option (Grid 11) := box36647_9_gram144_run0Rows.map Grid.ofRows
private theorem box36647_9_gram144_run0_eq : (box36647_9_gram143_left.bind (run row36647Orientation.signs 8 0x725474927254749292a672547492a9619041925491545042405150217495a465a2654265a1652165956461546152)) = box36647_9_gram144_run0 := by decide +kernel

private def box36647_9_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram144_run0.bind (run row36647Orientation.signs 8 0x725474927254749292a672547492a9619041925491545042405150217495))).map Grid.toRows)
private def box36647_9_gram144_run8 : Option (Grid 11) := box36647_9_gram144_run8Rows.map Grid.ofRows
private theorem box36647_9_gram144_run8_eq : (box36647_9_gram144_run0.bind (run row36647Orientation.signs 8 0x725474927254749292a672547492a9619041925491545042405150217495)) = box36647_9_gram144_run8 := by decide +kernel

private def box36647_9_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram144_run8.bind (run row36647Orientation.signs 7 0x725474927254749292a672547492))).map Grid.toRows)
private def box36647_9_gram144_run16 : Option (Grid 11) := box36647_9_gram144_run16Rows.map Grid.ofRows
private theorem box36647_9_gram144_run16_eq : (box36647_9_gram144_run8.bind (run row36647Orientation.signs 7 0x725474927254749292a672547492)) = box36647_9_gram144_run16 := by decide +kernel

private theorem box36647_9_gram144_run : box36647_9_gram143_left.bind (run row36647Orientation.signs 23 0x725474927254749292a672547492a9619041925491545042405150217495a465a2654265a1652165956461546152) = box36647_9_gram144_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x725474927254749292a672547492a9619041925491545042405150217495a465a2654265a1652165956461546152 box36647_9_gram144_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x725474927254749292a672547492a9619041925491545042405150217495 box36647_9_gram144_run8_eq (box36647_9_gram144_run16_eq))

private def box36647_9_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram144_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram144_left : Option (Grid 11) := box36647_9_gram144_leftRows.map Grid.ofRows
private theorem box36647_9_gram144_left_eq : splitChild? row36647Orientation.signs box36647_9_gram144_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram144_left := by decide +kernel

private def box36647_9_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram144_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram144_right : Option (Grid 11) := box36647_9_gram144_rightRows.map Grid.ofRows
private theorem box36647_9_gram144_right_eq : splitChild? row36647Orientation.signs box36647_9_gram144_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram144_right := by decide +kernel

private def box36647_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram144_left.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041502182a943a892a682a681a6a465216586a48694a96498649564725461547492))).map Grid.toRows)
private def box36647_9_gram145_run0 : Option (Grid 11) := box36647_9_gram145_run0Rows.map Grid.ofRows
private theorem box36647_9_gram145_run0_eq : (box36647_9_gram144_left.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041502182a943a892a682a681a6a465216586a48694a96498649564725461547492)) = box36647_9_gram145_run0 := by decide +kernel

private def box36647_9_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram145_run0.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041502182a943a892a682a681a6a4652165))).map Grid.toRows)
private def box36647_9_gram145_run8 : Option (Grid 11) := box36647_9_gram145_run8Rows.map Grid.ofRows
private theorem box36647_9_gram145_run8_eq : (box36647_9_gram145_run0.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041502182a943a892a682a681a6a4652165)) = box36647_9_gram145_run8 := by decide +kernel

private def box36647_9_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram145_run8.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041))).map Grid.toRows)
private def box36647_9_gram145_run16 : Option (Grid 11) := box36647_9_gram145_run16Rows.map Grid.ofRows
private theorem box36647_9_gram145_run16_eq : (box36647_9_gram145_run8.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041)) = box36647_9_gram145_run16 := by decide +kernel

private def box36647_9_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram145_run16.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a96498649254725491547054))).map Grid.toRows)
private def box36647_9_gram145_run24 : Option (Grid 11) := box36647_9_gram145_run24Rows.map Grid.ofRows
private theorem box36647_9_gram145_run24_eq : (box36647_9_gram145_run16.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a96498649254725491547054)) = box36647_9_gram145_run24 := by decide +kernel

private def box36647_9_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram145_run24.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a9))).map Grid.toRows)
private def box36647_9_gram145_run32 : Option (Grid 11) := box36647_9_gram145_run32Rows.map Grid.ofRows
private theorem box36647_9_gram145_run32_eq : (box36647_9_gram145_run24.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a9)) = box36647_9_gram145_run32 := by decide +kernel

private def box36647_9_gram145_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram145_run32.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083))).map Grid.toRows)
private def box36647_9_gram145_run40 : Option (Grid 11) := box36647_9_gram145_run40Rows.map Grid.ofRows
private theorem box36647_9_gram145_run40_eq : (box36647_9_gram145_run32.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083)) = box36647_9_gram145_run40 := by decide +kernel

private def box36647_9_gram145_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram145_run40.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a1745170213270873071208210))).map Grid.toRows)
private def box36647_9_gram145_run48 : Option (Grid 11) := box36647_9_gram145_run48Rows.map Grid.ofRows
private theorem box36647_9_gram145_run48_eq : (box36647_9_gram145_run40.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072874260a1745170213270873071208210)) = box36647_9_gram145_run48 := by decide +kernel

private def box36647_9_gram145_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram145_run48.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072))).map Grid.toRows)
private def box36647_9_gram145_run56 : Option (Grid 11) := box36647_9_gram145_run56Rows.map Grid.ofRows
private theorem box36647_9_gram145_run56_eq : (box36647_9_gram145_run48.bind (run row36647Orientation.signs 8 0x706576945074765470834083807343824072)) = box36647_9_gram145_run56 := by decide +kernel

private def box36647_9_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram145_run56.bind (run row36647Orientation.signs 1 0x7065))).map Grid.toRows)
private def box36647_9_gram145_run64 : Option (Grid 11) := box36647_9_gram145_run64Rows.map Grid.ofRows
private theorem box36647_9_gram145_run64_eq : (box36647_9_gram145_run56.bind (run row36647Orientation.signs 1 0x7065)) = box36647_9_gram145_run64 := by decide +kernel

private theorem box36647_9_gram145_run : box36647_9_gram144_left.bind (run row36647Orientation.signs 65 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041502182a943a892a682a681a6a465216586a48694a96498649564725461547492) = box36647_9_gram145_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041502182a943a892a682a681a6a465216586a48694a96498649564725461547492 box36647_9_gram145_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041502182a943a892a682a681a6a4652165 box36647_9_gram145_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041 box36647_9_gram145_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a96498649254725491547054 box36647_9_gram145_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a9 box36647_9_gram145_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083 box36647_9_gram145_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x706576945074765470834083807343824072874260a1745170213270873071208210 box36647_9_gram145_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x706576945074765470834083807343824072 box36647_9_gram145_run56_eq (box36647_9_gram145_run64_eq))))))))

def box36647_9_gram145 : Tree 11 := .close 65 0x706576945074765470834083807343824072874260a174517021327087307120821082a980a9a09898647254715470547083807374929072874290a14051804182a981a686a4a9649864925472549154705470837492a06260528742504240518041502182a943a892a682a681a6a465216586a48694a96498649564725461547492
private theorem box36647_9_gram145_checked : box36647_9_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram144_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram145_run (by decide +kernel)

private def box36647_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram144_right.bind (run row36647Orientation.signs 8 0x8073879280929842704290a1925140519541502182a982a6749592654265a1652165a96498649564916461545462a062615260526541))).map Grid.toRows)
private def box36647_9_gram146_run0 : Option (Grid 11) := box36647_9_gram146_run0Rows.map Grid.ofRows
private theorem box36647_9_gram146_run0_eq : (box36647_9_gram144_right.bind (run row36647Orientation.signs 8 0x8073879280929842704290a1925140519541502182a982a6749592654265a1652165a96498649564916461545462a062615260526541)) = box36647_9_gram146_run0 := by decide +kernel

private def box36647_9_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram146_run0.bind (run row36647Orientation.signs 8 0x8073879280929842704290a1925140519541502182a982a6749592654265a1652165a9649864))).map Grid.toRows)
private def box36647_9_gram146_run8 : Option (Grid 11) := box36647_9_gram146_run8Rows.map Grid.ofRows
private theorem box36647_9_gram146_run8_eq : (box36647_9_gram146_run0.bind (run row36647Orientation.signs 8 0x8073879280929842704290a1925140519541502182a982a6749592654265a1652165a9649864)) = box36647_9_gram146_run8 := by decide +kernel

private def box36647_9_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram146_run8.bind (run row36647Orientation.signs 8 0x8073879280929842704290a1925140519541502182a9))).map Grid.toRows)
private def box36647_9_gram146_run16 : Option (Grid 11) := box36647_9_gram146_run16Rows.map Grid.ofRows
private theorem box36647_9_gram146_run16_eq : (box36647_9_gram146_run8.bind (run row36647Orientation.signs 8 0x8073879280929842704290a1925140519541502182a9)) = box36647_9_gram146_run16 := by decide +kernel

private def box36647_9_gram146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram146_run16.bind (run row36647Orientation.signs 3 0x807387928092))).map Grid.toRows)
private def box36647_9_gram146_run24 : Option (Grid 11) := box36647_9_gram146_run24Rows.map Grid.ofRows
private theorem box36647_9_gram146_run24_eq : (box36647_9_gram146_run16.bind (run row36647Orientation.signs 3 0x807387928092)) = box36647_9_gram146_run24 := by decide +kernel

private theorem box36647_9_gram146_run : box36647_9_gram144_right.bind (run row36647Orientation.signs 27 0x8073879280929842704290a1925140519541502182a982a6749592654265a1652165a96498649564916461545462a062615260526541) = box36647_9_gram146_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x8073879280929842704290a1925140519541502182a982a6749592654265a1652165a96498649564916461545462a062615260526541 box36647_9_gram146_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x8073879280929842704290a1925140519541502182a982a6749592654265a1652165a9649864 box36647_9_gram146_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x8073879280929842704290a1925140519541502182a9 box36647_9_gram146_run16_eq (box36647_9_gram146_run24_eq)))

def box36647_9_gram146 : Tree 11 := .close 27 0x8073879280929842704290a1925140519541502182a982a6749592654265a1652165a96498649564916461545462a062615260526541
private theorem box36647_9_gram146_checked : box36647_9_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram144_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram146_run (by decide +kernel)

def box36647_9_gram144 : Tree 11 := .split 23 0x725474927254749292a672547492a9619041925491545042405150217495a465a2654265a1652165956461546152 4 6 (-185942216481570) box36647_9_gram145 box36647_9_gram146
private theorem box36647_9_gram144_checked : box36647_9_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram143_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram144_run box36647_9_gram144_left_eq box36647_9_gram144_right_eq box36647_9_gram145_checked box36647_9_gram146_checked

private def box36647_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram143_right.bind (run row36647Orientation.signs 3 0xa26561546152))).map Grid.toRows)
private def box36647_9_gram147_run0 : Option (Grid 11) := box36647_9_gram147_run0Rows.map Grid.ofRows
private theorem box36647_9_gram147_run0_eq : (box36647_9_gram143_right.bind (run row36647Orientation.signs 3 0xa26561546152)) = box36647_9_gram147_run0 := by decide +kernel

private theorem box36647_9_gram147_run : box36647_9_gram143_right.bind (run row36647Orientation.signs 3 0xa26561546152) = box36647_9_gram147_run0 :=
  box36647_9_gram147_run0_eq

private def box36647_9_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram147_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram147_left : Option (Grid 11) := box36647_9_gram147_leftRows.map Grid.ofRows
private theorem box36647_9_gram147_left_eq : splitChild? row36647Orientation.signs box36647_9_gram147_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram147_left := by decide +kernel

private def box36647_9_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram147_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram147_right : Option (Grid 11) := box36647_9_gram147_rightRows.map Grid.ofRows
private theorem box36647_9_gram147_right_eq : splitChild? row36647Orientation.signs box36647_9_gram147_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram147_right := by decide +kernel

private def box36647_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram147_left.bind (run row36647Orientation.signs 8 0x804140a88073874282a998647254705474924051804181a686a4a96492547254a062605250424051502182a642a67495a4652165869495646154))).map Grid.toRows)
private def box36647_9_gram148_run0 : Option (Grid 11) := box36647_9_gram148_run0Rows.map Grid.ofRows
private theorem box36647_9_gram148_run0_eq : (box36647_9_gram147_left.bind (run row36647Orientation.signs 8 0x804140a88073874282a998647254705474924051804181a686a4a96492547254a062605250424051502182a642a67495a4652165869495646154)) = box36647_9_gram148_run0 := by decide +kernel

private def box36647_9_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram148_run0.bind (run row36647Orientation.signs 8 0x804140a88073874282a998647254705474924051804181a686a4a96492547254a0626052504240515021))).map Grid.toRows)
private def box36647_9_gram148_run8 : Option (Grid 11) := box36647_9_gram148_run8Rows.map Grid.ofRows
private theorem box36647_9_gram148_run8_eq : (box36647_9_gram148_run0.bind (run row36647Orientation.signs 8 0x804140a88073874282a998647254705474924051804181a686a4a96492547254a0626052504240515021)) = box36647_9_gram148_run8 := by decide +kernel

private def box36647_9_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram148_run8.bind (run row36647Orientation.signs 8 0x804140a88073874282a998647254705474924051804181a686a4))).map Grid.toRows)
private def box36647_9_gram148_run16 : Option (Grid 11) := box36647_9_gram148_run16Rows.map Grid.ofRows
private theorem box36647_9_gram148_run16_eq : (box36647_9_gram148_run8.bind (run row36647Orientation.signs 8 0x804140a88073874282a998647254705474924051804181a686a4)) = box36647_9_gram148_run16 := by decide +kernel

private def box36647_9_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram148_run16.bind (run row36647Orientation.signs 5 0x804140a88073874282a9))).map Grid.toRows)
private def box36647_9_gram148_run24 : Option (Grid 11) := box36647_9_gram148_run24Rows.map Grid.ofRows
private theorem box36647_9_gram148_run24_eq : (box36647_9_gram148_run16.bind (run row36647Orientation.signs 5 0x804140a88073874282a9)) = box36647_9_gram148_run24 := by decide +kernel

private theorem box36647_9_gram148_run : box36647_9_gram147_left.bind (run row36647Orientation.signs 29 0x804140a88073874282a998647254705474924051804181a686a4a96492547254a062605250424051502182a642a67495a4652165869495646154) = box36647_9_gram148_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x804140a88073874282a998647254705474924051804181a686a4a96492547254a062605250424051502182a642a67495a4652165869495646154 box36647_9_gram148_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x804140a88073874282a998647254705474924051804181a686a4a96492547254a0626052504240515021 box36647_9_gram148_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x804140a88073874282a998647254705474924051804181a686a4 box36647_9_gram148_run16_eq (box36647_9_gram148_run24_eq)))

def box36647_9_gram148 : Tree 11 := .close 29 0x804140a88073874282a998647254705474924051804181a686a4a96492547254a062605250424051502182a642a67495a4652165869495646154
private theorem box36647_9_gram148_checked : box36647_9_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram147_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram148_run (by decide +kernel)

private def box36647_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram147_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_9_gram149_run0 : Option (Grid 11) := box36647_9_gram149_run0Rows.map Grid.ofRows
private theorem box36647_9_gram149_run0_eq : (box36647_9_gram147_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_9_gram149_run0 := by decide +kernel

private theorem box36647_9_gram149_run : box36647_9_gram147_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_9_gram149_run0 :=
  box36647_9_gram149_run0_eq

def box36647_9_gram149 : Tree 11 := .close 1 0x6541
private theorem box36647_9_gram149_checked : box36647_9_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram147_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram149_run (by decide +kernel)

def box36647_9_gram147 : Tree 11 := .split 3 0xa26561546152 4 6 (-185942216481570) box36647_9_gram148 box36647_9_gram149
private theorem box36647_9_gram147_checked : box36647_9_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram143_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram147_run box36647_9_gram147_left_eq box36647_9_gram147_right_eq box36647_9_gram148_checked box36647_9_gram149_checked

def box36647_9_gram143 : Tree 11 := .split 1 0x4251 5 6 (60200535394214) box36647_9_gram144 box36647_9_gram147
private theorem box36647_9_gram143_checked : box36647_9_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram142_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram143_run box36647_9_gram143_left_eq box36647_9_gram143_right_eq box36647_9_gram144_checked box36647_9_gram147_checked

private def box36647_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram142_right.bind (run row36647Orientation.signs 4 0x9041405150424251))).map Grid.toRows)
private def box36647_9_gram150_run0 : Option (Grid 11) := box36647_9_gram150_run0Rows.map Grid.ofRows
private theorem box36647_9_gram150_run0_eq : (box36647_9_gram142_right.bind (run row36647Orientation.signs 4 0x9041405150424251)) = box36647_9_gram150_run0 := by decide +kernel

private theorem box36647_9_gram150_run : box36647_9_gram142_right.bind (run row36647Orientation.signs 4 0x9041405150424251) = box36647_9_gram150_run0 :=
  box36647_9_gram150_run0_eq

private def box36647_9_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram150_run0 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram150_left : Option (Grid 11) := box36647_9_gram150_leftRows.map Grid.ofRows
private theorem box36647_9_gram150_left_eq : splitChild? row36647Orientation.signs box36647_9_gram150_run0 0 0 5 6 (60200535394214) false = box36647_9_gram150_left := by decide +kernel

private def box36647_9_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram150_run0 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram150_right : Option (Grid 11) := box36647_9_gram150_rightRows.map Grid.ofRows
private theorem box36647_9_gram150_right_eq : splitChild? row36647Orientation.signs box36647_9_gram150_run0 0 0 5 6 (60200535394214) true = box36647_9_gram150_right := by decide +kernel

private def box36647_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram150_left.bind (run row36647Orientation.signs 8 0x749292a6a9619154a06260525042405150217495a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_9_gram151_run0 : Option (Grid 11) := box36647_9_gram151_run0Rows.map Grid.ofRows
private theorem box36647_9_gram151_run0_eq : (box36647_9_gram150_left.bind (run row36647Orientation.signs 8 0x749292a6a9619154a06260525042405150217495a2654265a1652165956461546152)) = box36647_9_gram151_run0 := by decide +kernel

private def box36647_9_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram151_run0.bind (run row36647Orientation.signs 8 0x749292a6a9619154a0626052504240515021))).map Grid.toRows)
private def box36647_9_gram151_run8 : Option (Grid 11) := box36647_9_gram151_run8Rows.map Grid.ofRows
private theorem box36647_9_gram151_run8_eq : (box36647_9_gram151_run0.bind (run row36647Orientation.signs 8 0x749292a6a9619154a0626052504240515021)) = box36647_9_gram151_run8 := by decide +kernel

private def box36647_9_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram151_run8.bind (run row36647Orientation.signs 1 0x7492))).map Grid.toRows)
private def box36647_9_gram151_run16 : Option (Grid 11) := box36647_9_gram151_run16Rows.map Grid.ofRows
private theorem box36647_9_gram151_run16_eq : (box36647_9_gram151_run8.bind (run row36647Orientation.signs 1 0x7492)) = box36647_9_gram151_run16 := by decide +kernel

private theorem box36647_9_gram151_run : box36647_9_gram150_left.bind (run row36647Orientation.signs 17 0x749292a6a9619154a06260525042405150217495a2654265a1652165956461546152) = box36647_9_gram151_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x749292a6a9619154a06260525042405150217495a2654265a1652165956461546152 box36647_9_gram151_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x749292a6a9619154a0626052504240515021 box36647_9_gram151_run8_eq (box36647_9_gram151_run16_eq))

private def box36647_9_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram151_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram151_left : Option (Grid 11) := box36647_9_gram151_leftRows.map Grid.ofRows
private theorem box36647_9_gram151_left_eq : splitChild? row36647Orientation.signs box36647_9_gram151_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram151_left := by decide +kernel

private def box36647_9_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram151_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram151_right : Option (Grid 11) := box36647_9_gram151_rightRows.map Grid.ofRows
private theorem box36647_9_gram151_right_eq : splitChild? row36647Orientation.signs box36647_9_gram151_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram151_right := by decide +kernel

private def box36647_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram151_left.bind (run row36647Orientation.signs 8 0x814080a940a8a084986480738742704290a1405182a980a982a681a686a4a9649864a0626052504290a1a96140515021a465a165216586946154))).map Grid.toRows)
private def box36647_9_gram152_run0 : Option (Grid 11) := box36647_9_gram152_run0Rows.map Grid.ofRows
private theorem box36647_9_gram152_run0_eq : (box36647_9_gram151_left.bind (run row36647Orientation.signs 8 0x814080a940a8a084986480738742704290a1405182a980a982a681a686a4a9649864a0626052504290a1a96140515021a465a165216586946154)) = box36647_9_gram152_run0 := by decide +kernel

private def box36647_9_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram152_run0.bind (run row36647Orientation.signs 8 0x814080a940a8a084986480738742704290a1405182a980a982a681a686a4a9649864a0626052504290a1))).map Grid.toRows)
private def box36647_9_gram152_run8 : Option (Grid 11) := box36647_9_gram152_run8Rows.map Grid.ofRows
private theorem box36647_9_gram152_run8_eq : (box36647_9_gram152_run0.bind (run row36647Orientation.signs 8 0x814080a940a8a084986480738742704290a1405182a980a982a681a686a4a9649864a0626052504290a1)) = box36647_9_gram152_run8 := by decide +kernel

private def box36647_9_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram152_run8.bind (run row36647Orientation.signs 8 0x814080a940a8a084986480738742704290a1405182a980a982a6))).map Grid.toRows)
private def box36647_9_gram152_run16 : Option (Grid 11) := box36647_9_gram152_run16Rows.map Grid.ofRows
private theorem box36647_9_gram152_run16_eq : (box36647_9_gram152_run8.bind (run row36647Orientation.signs 8 0x814080a940a8a084986480738742704290a1405182a980a982a6)) = box36647_9_gram152_run16 := by decide +kernel

private def box36647_9_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram152_run16.bind (run row36647Orientation.signs 5 0x814080a940a8a0849864))).map Grid.toRows)
private def box36647_9_gram152_run24 : Option (Grid 11) := box36647_9_gram152_run24Rows.map Grid.ofRows
private theorem box36647_9_gram152_run24_eq : (box36647_9_gram152_run16.bind (run row36647Orientation.signs 5 0x814080a940a8a0849864)) = box36647_9_gram152_run24 := by decide +kernel

private theorem box36647_9_gram152_run : box36647_9_gram151_left.bind (run row36647Orientation.signs 29 0x814080a940a8a084986480738742704290a1405182a980a982a681a686a4a9649864a0626052504290a1a96140515021a465a165216586946154) = box36647_9_gram152_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x814080a940a8a084986480738742704290a1405182a980a982a681a686a4a9649864a0626052504290a1a96140515021a465a165216586946154 box36647_9_gram152_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x814080a940a8a084986480738742704290a1405182a980a982a681a686a4a9649864a0626052504290a1 box36647_9_gram152_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x814080a940a8a084986480738742704290a1405182a980a982a6 box36647_9_gram152_run16_eq (box36647_9_gram152_run24_eq)))

def box36647_9_gram152 : Tree 11 := .close 29 0x814080a940a8a084986480738742704290a1405182a980a982a681a686a4a9649864a0626052504290a1a96140515021a465a165216586946154
private theorem box36647_9_gram152_checked : box36647_9_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram151_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram152_run (by decide +kernel)

private def box36647_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram151_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_9_gram153_run0 : Option (Grid 11) := box36647_9_gram153_run0Rows.map Grid.ofRows
private theorem box36647_9_gram153_run0_eq : (box36647_9_gram151_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_9_gram153_run0 := by decide +kernel

private theorem box36647_9_gram153_run : box36647_9_gram151_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_9_gram153_run0 :=
  box36647_9_gram153_run0_eq

def box36647_9_gram153 : Tree 11 := .close 1 0x6541
private theorem box36647_9_gram153_checked : box36647_9_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram151_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram153_run (by decide +kernel)

def box36647_9_gram151 : Tree 11 := .split 17 0x749292a6a9619154a06260525042405150217495a2654265a1652165956461546152 4 6 (-185942216481570) box36647_9_gram152 box36647_9_gram153
private theorem box36647_9_gram151_checked : box36647_9_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram150_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram151_run box36647_9_gram151_left_eq box36647_9_gram151_right_eq box36647_9_gram152_checked box36647_9_gram153_checked

private def box36647_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram150_right.bind (run row36647Orientation.signs 4 0xa265426561546152))).map Grid.toRows)
private def box36647_9_gram154_run0 : Option (Grid 11) := box36647_9_gram154_run0Rows.map Grid.ofRows
private theorem box36647_9_gram154_run0_eq : (box36647_9_gram150_right.bind (run row36647Orientation.signs 4 0xa265426561546152)) = box36647_9_gram154_run0 := by decide +kernel

private theorem box36647_9_gram154_run : box36647_9_gram150_right.bind (run row36647Orientation.signs 4 0xa265426561546152) = box36647_9_gram154_run0 :=
  box36647_9_gram154_run0_eq

private def box36647_9_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram154_run0 0 0 4 6 (-186510477214615) false).map Grid.toRows)
private def box36647_9_gram154_left : Option (Grid 11) := box36647_9_gram154_leftRows.map Grid.ofRows
private theorem box36647_9_gram154_left_eq : splitChild? row36647Orientation.signs box36647_9_gram154_run0 0 0 4 6 (-186510477214615) false = box36647_9_gram154_left := by decide +kernel

private def box36647_9_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram154_run0 0 0 4 6 (-186510477214615) true).map Grid.toRows)
private def box36647_9_gram154_right : Option (Grid 11) := box36647_9_gram154_rightRows.map Grid.ofRows
private theorem box36647_9_gram154_right_eq : splitChild? row36647Orientation.signs box36647_9_gram154_run0 0 0 4 6 (-186510477214615) true = box36647_9_gram154_right := by decide +kernel

private def box36647_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram154_left.bind (run row36647Orientation.signs 8 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4a964765491547154a06260525042405150217495a465a1652165869495646154))).map Grid.toRows)
private def box36647_9_gram155_run0 : Option (Grid 11) := box36647_9_gram155_run0Rows.map Grid.ofRows
private theorem box36647_9_gram155_run0_eq : (box36647_9_gram154_left.bind (run row36647Orientation.signs 8 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4a964765491547154a06260525042405150217495a465a1652165869495646154)) = box36647_9_gram155_run0 := by decide +kernel

private def box36647_9_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram155_run0.bind (run row36647Orientation.signs 8 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4a964765491547154a062605250424051))).map Grid.toRows)
private def box36647_9_gram155_run8 : Option (Grid 11) := box36647_9_gram155_run8Rows.map Grid.ofRows
private theorem box36647_9_gram155_run8_eq : (box36647_9_gram155_run0.bind (run row36647Orientation.signs 8 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4a964765491547154a062605250424051)) = box36647_9_gram155_run8 := by decide +kernel

private def box36647_9_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram155_run8.bind (run row36647Orientation.signs 8 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4))).map Grid.toRows)
private def box36647_9_gram155_run16 : Option (Grid 11) := box36647_9_gram155_run16Rows.map Grid.ofRows
private theorem box36647_9_gram155_run16_eq : (box36647_9_gram155_run8.bind (run row36647Orientation.signs 8 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4)) = box36647_9_gram155_run16 := by decide +kernel

private def box36647_9_gram155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram155_run16.bind (run row36647Orientation.signs 8 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a765706598647492))).map Grid.toRows)
private def box36647_9_gram155_run24 : Option (Grid 11) := box36647_9_gram155_run24Rows.map Grid.ofRows
private theorem box36647_9_gram155_run24_eq : (box36647_9_gram155_run16.bind (run row36647Orientation.signs 8 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a765706598647492)) = box36647_9_gram155_run24 := by decide +kernel

private def box36647_9_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram155_run24.bind (run row36647Orientation.signs 8 0x8073708280728742873232708730821080a970a5a08470838073749287428041))).map Grid.toRows)
private def box36647_9_gram155_run32 : Option (Grid 11) := box36647_9_gram155_run32Rows.map Grid.ofRows
private theorem box36647_9_gram155_run32_eq : (box36647_9_gram155_run24.bind (run row36647Orientation.signs 8 0x8073708280728742873232708730821080a970a5a08470838073749287428041)) = box36647_9_gram155_run32 := by decide +kernel

private def box36647_9_gram155_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram155_run32.bind (run row36647Orientation.signs 8 0x80737082807287428732327087308210))).map Grid.toRows)
private def box36647_9_gram155_run40 : Option (Grid 11) := box36647_9_gram155_run40Rows.map Grid.ofRows
private theorem box36647_9_gram155_run40_eq : (box36647_9_gram155_run32.bind (run row36647Orientation.signs 8 0x80737082807287428732327087308210)) = box36647_9_gram155_run40 := by decide +kernel

private theorem box36647_9_gram155_run : box36647_9_gram154_left.bind (run row36647Orientation.signs 48 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4a964765491547154a06260525042405150217495a465a1652165869495646154) = box36647_9_gram155_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4a964765491547154a06260525042405150217495a465a1652165869495646154 box36647_9_gram155_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4a964765491547154a062605250424051 box36647_9_gram155_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4 box36647_9_gram155_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a765706598647492 box36647_9_gram155_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x8073708280728742873232708730821080a970a5a08470838073749287428041 box36647_9_gram155_run32_eq (box36647_9_gram155_run40_eq)))))

def box36647_9_gram155 : Tree 11 := .close 48 0x8073708280728742873232708730821080a970a5a0847083807374928742804182a981a992a672a5a76570659864749290a1a7917691a961405192a682a686a4a964765491547154a06260525042405150217495a465a1652165869495646154
private theorem box36647_9_gram155_checked : box36647_9_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram154_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram155_run (by decide +kernel)

private def box36647_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram154_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_9_gram156_run0 : Option (Grid 11) := box36647_9_gram156_run0Rows.map Grid.ofRows
private theorem box36647_9_gram156_run0_eq : (box36647_9_gram154_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_9_gram156_run0 := by decide +kernel

private theorem box36647_9_gram156_run : box36647_9_gram154_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_9_gram156_run0 :=
  box36647_9_gram156_run0_eq

def box36647_9_gram156 : Tree 11 := .close 1 0x6541
private theorem box36647_9_gram156_checked : box36647_9_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram154_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram156_run (by decide +kernel)

def box36647_9_gram154 : Tree 11 := .split 4 0xa265426561546152 4 6 (-186510477214615) box36647_9_gram155 box36647_9_gram156
private theorem box36647_9_gram154_checked : box36647_9_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram150_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram154_run box36647_9_gram154_left_eq box36647_9_gram154_right_eq box36647_9_gram155_checked box36647_9_gram156_checked

def box36647_9_gram150 : Tree 11 := .split 4 0x9041405150424251 5 6 (60200535394214) box36647_9_gram151 box36647_9_gram154
private theorem box36647_9_gram150_checked : box36647_9_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram142_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram150_run box36647_9_gram150_left_eq box36647_9_gram150_right_eq box36647_9_gram151_checked box36647_9_gram154_checked

def box36647_9_gram142 : Tree 11 := .split 13 0x2154425121a642656194a964915442a6a496a465869495646152 4 5 (85348871611685) box36647_9_gram143 box36647_9_gram150
private theorem box36647_9_gram142_checked : box36647_9_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram141_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram142_run box36647_9_gram142_left_eq box36647_9_gram142_right_eq box36647_9_gram143_checked box36647_9_gram150_checked

private def box36647_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram141_right.bind (run row36647Orientation.signs 6 0x65416154615221a661946152))).map Grid.toRows)
private def box36647_9_gram157_run0 : Option (Grid 11) := box36647_9_gram157_run0Rows.map Grid.ofRows
private theorem box36647_9_gram157_run0_eq : (box36647_9_gram141_right.bind (run row36647Orientation.signs 6 0x65416154615221a661946152)) = box36647_9_gram157_run0 := by decide +kernel

private theorem box36647_9_gram157_run : box36647_9_gram141_right.bind (run row36647Orientation.signs 6 0x65416154615221a661946152) = box36647_9_gram157_run0 :=
  box36647_9_gram157_run0_eq

def box36647_9_gram157 : Tree 11 := .close 6 0x65416154615221a661946152
private theorem box36647_9_gram157_checked : box36647_9_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram141_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram157_run (by decide +kernel)

def box36647_9_gram141 : Tree 11 := .split 5 0x21a661949154a2659564 4 6 (-173368048372835) box36647_9_gram142 box36647_9_gram157
private theorem box36647_9_gram141_checked : box36647_9_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram140_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram141_run box36647_9_gram141_left_eq box36647_9_gram141_right_eq box36647_9_gram142_checked box36647_9_gram157_checked

private def box36647_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram140_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_9_gram158_run0 : Option (Grid 11) := box36647_9_gram158_run0Rows.map Grid.ofRows
private theorem box36647_9_gram158_run0_eq : (box36647_9_gram140_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_9_gram158_run0 := by decide +kernel

private theorem box36647_9_gram158_run : box36647_9_gram140_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_9_gram158_run0 :=
  box36647_9_gram158_run0_eq

private def box36647_9_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram158_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram158_left : Option (Grid 11) := box36647_9_gram158_leftRows.map Grid.ofRows
private theorem box36647_9_gram158_left_eq : splitChild? row36647Orientation.signs box36647_9_gram158_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram158_left := by decide +kernel

private def box36647_9_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram158_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram158_right : Option (Grid 11) := box36647_9_gram158_rightRows.map Grid.ofRows
private theorem box36647_9_gram158_right_eq : splitChild? row36647Orientation.signs box36647_9_gram158_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram158_right := by decide +kernel

private def box36647_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram158_left.bind (run row36647Orientation.signs 2 0xa4969564))).map Grid.toRows)
private def box36647_9_gram159_run0 : Option (Grid 11) := box36647_9_gram159_run0Rows.map Grid.ofRows
private theorem box36647_9_gram159_run0_eq : (box36647_9_gram158_left.bind (run row36647Orientation.signs 2 0xa4969564)) = box36647_9_gram159_run0 := by decide +kernel

private theorem box36647_9_gram159_run : box36647_9_gram158_left.bind (run row36647Orientation.signs 2 0xa4969564) = box36647_9_gram159_run0 :=
  box36647_9_gram159_run0_eq

private def box36647_9_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram159_run0 0 0 4 5 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram159_left : Option (Grid 11) := box36647_9_gram159_leftRows.map Grid.ofRows
private theorem box36647_9_gram159_left_eq : splitChild? row36647Orientation.signs box36647_9_gram159_run0 0 0 4 5 (85348871611685) false = box36647_9_gram159_left := by decide +kernel

private def box36647_9_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram159_run0 0 0 4 5 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram159_right : Option (Grid 11) := box36647_9_gram159_rightRows.map Grid.ofRows
private theorem box36647_9_gram159_right_eq : splitChild? row36647Orientation.signs box36647_9_gram159_run0 0 0 4 5 (85348871611685) true = box36647_9_gram159_right := by decide +kernel

private def box36647_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram159_left.bind (run row36647Orientation.signs 8 0x3210425131202154425142a621a6a46561949154))).map Grid.toRows)
private def box36647_9_gram160_run0 : Option (Grid 11) := box36647_9_gram160_run0Rows.map Grid.ofRows
private theorem box36647_9_gram160_run0_eq : (box36647_9_gram159_left.bind (run row36647Orientation.signs 8 0x3210425131202154425142a621a6a46561949154)) = box36647_9_gram160_run0 := by decide +kernel

private def box36647_9_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram160_run0.bind (run row36647Orientation.signs 2 0x32104251))).map Grid.toRows)
private def box36647_9_gram160_run8 : Option (Grid 11) := box36647_9_gram160_run8Rows.map Grid.ofRows
private theorem box36647_9_gram160_run8_eq : (box36647_9_gram160_run0.bind (run row36647Orientation.signs 2 0x32104251)) = box36647_9_gram160_run8 := by decide +kernel

private theorem box36647_9_gram160_run : box36647_9_gram159_left.bind (run row36647Orientation.signs 10 0x3210425131202154425142a621a6a46561949154) = box36647_9_gram160_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x3210425131202154425142a621a6a46561949154 box36647_9_gram160_run0_eq (box36647_9_gram160_run8_eq)

private def box36647_9_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram160_run8 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram160_left : Option (Grid 11) := box36647_9_gram160_leftRows.map Grid.ofRows
private theorem box36647_9_gram160_left_eq : splitChild? row36647Orientation.signs box36647_9_gram160_run8 0 0 5 6 (85348871611685) false = box36647_9_gram160_left := by decide +kernel

private def box36647_9_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram160_run8 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram160_right : Option (Grid 11) := box36647_9_gram160_rightRows.map Grid.ofRows
private theorem box36647_9_gram160_right_eq : splitChild? row36647Orientation.signs box36647_9_gram160_run8 0 0 5 6 (85348871611685) true = box36647_9_gram160_right := by decide +kernel

private def box36647_9_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram160_left.bind (run row36647Orientation.signs 8 0x42a661542154a452645242a6a452645242a6a452645242a6a452a465a26542656152))).map Grid.toRows)
private def box36647_9_gram161_run0 : Option (Grid 11) := box36647_9_gram161_run0Rows.map Grid.ofRows
private theorem box36647_9_gram161_run0_eq : (box36647_9_gram160_left.bind (run row36647Orientation.signs 8 0x42a661542154a452645242a6a452645242a6a452645242a6a452a465a26542656152)) = box36647_9_gram161_run0 := by decide +kernel

private def box36647_9_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram161_run0.bind (run row36647Orientation.signs 8 0x42a661542154a452645242a6a452645242a6))).map Grid.toRows)
private def box36647_9_gram161_run8 : Option (Grid 11) := box36647_9_gram161_run8Rows.map Grid.ofRows
private theorem box36647_9_gram161_run8_eq : (box36647_9_gram161_run0.bind (run row36647Orientation.signs 8 0x42a661542154a452645242a6a452645242a6)) = box36647_9_gram161_run8 := by decide +kernel

private def box36647_9_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram161_run8.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_9_gram161_run16 : Option (Grid 11) := box36647_9_gram161_run16Rows.map Grid.ofRows
private theorem box36647_9_gram161_run16_eq : (box36647_9_gram161_run8.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_9_gram161_run16 := by decide +kernel

private theorem box36647_9_gram161_run : box36647_9_gram160_left.bind (run row36647Orientation.signs 17 0x42a661542154a452645242a6a452645242a6a452645242a6a452a465a26542656152) = box36647_9_gram161_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x42a661542154a452645242a6a452645242a6a452645242a6a452a465a26542656152 box36647_9_gram161_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x42a661542154a452645242a6a452645242a6 box36647_9_gram161_run8_eq (box36647_9_gram161_run16_eq))

private def box36647_9_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram161_run16 0 0 4 6 (-187107641136793) false).map Grid.toRows)
private def box36647_9_gram161_left : Option (Grid 11) := box36647_9_gram161_leftRows.map Grid.ofRows
private theorem box36647_9_gram161_left_eq : splitChild? row36647Orientation.signs box36647_9_gram161_run16 0 0 4 6 (-187107641136793) false = box36647_9_gram161_left := by decide +kernel

private def box36647_9_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram161_run16 0 0 4 6 (-187107641136793) true).map Grid.toRows)
private def box36647_9_gram161_right : Option (Grid 11) := box36647_9_gram161_rightRows.map Grid.ofRows
private theorem box36647_9_gram161_right_eq : splitChild? row36647Orientation.signs box36647_9_gram161_run16 0 0 4 6 (-187107641136793) true = box36647_9_gram161_right := by decide +kernel

private def box36647_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram161_left.bind (run row36647Orientation.signs 8 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041502182a642a681a67495a465a165216586a4869495646154a452504240515021))).map Grid.toRows)
private def box36647_9_gram162_run0 : Option (Grid 11) := box36647_9_gram162_run0Rows.map Grid.ofRows
private theorem box36647_9_gram162_run0_eq : (box36647_9_gram161_left.bind (run row36647Orientation.signs 8 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041502182a642a681a67495a465a165216586a4869495646154a452504240515021)) = box36647_9_gram162_run0 := by decide +kernel

private def box36647_9_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram162_run0.bind (run row36647Orientation.signs 8 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041502182a642a681a67495a465a1652165))).map Grid.toRows)
private def box36647_9_gram162_run8 : Option (Grid 11) := box36647_9_gram162_run8Rows.map Grid.ofRows
private theorem box36647_9_gram162_run8_eq : (box36647_9_gram162_run0.bind (run row36647Orientation.signs 8 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041502182a642a681a67495a465a1652165)) = box36647_9_gram162_run8 := by decide +kernel

private def box36647_9_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram162_run8.bind (run row36647Orientation.signs 8 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041))).map Grid.toRows)
private def box36647_9_gram162_run16 : Option (Grid 11) := box36647_9_gram162_run16Rows.map Grid.ofRows
private theorem box36647_9_gram162_run16_eq : (box36647_9_gram162_run8.bind (run row36647Orientation.signs 8 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041)) = box36647_9_gram162_run16 := by decide +kernel

private def box36647_9_gram162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram162_run16.bind (run row36647Orientation.signs 8 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154))).map Grid.toRows)
private def box36647_9_gram162_run24 : Option (Grid 11) := box36647_9_gram162_run24Rows.map Grid.ofRows
private theorem box36647_9_gram162_run24_eq : (box36647_9_gram162_run16.bind (run row36647Orientation.signs 8 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154)) = box36647_9_gram162_run24 := by decide +kernel

private def box36647_9_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram162_run24.bind (run row36647Orientation.signs 8 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a6))).map Grid.toRows)
private def box36647_9_gram162_run32 : Option (Grid 11) := box36647_9_gram162_run32Rows.map Grid.ofRows
private theorem box36647_9_gram162_run32_eq : (box36647_9_gram162_run24.bind (run row36647Orientation.signs 8 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a6)) = box36647_9_gram162_run32 := by decide +kernel

private def box36647_9_gram162_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram162_run32.bind (run row36647Orientation.signs 8 0x72107165706576947254215470837492607260528742))).map Grid.toRows)
private def box36647_9_gram162_run40 : Option (Grid 11) := box36647_9_gram162_run40Rows.map Grid.ofRows
private theorem box36647_9_gram162_run40_eq : (box36647_9_gram162_run32.bind (run row36647Orientation.signs 8 0x72107165706576947254215470837492607260528742)) = box36647_9_gram162_run40 := by decide +kernel

private def box36647_9_gram162_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram162_run40.bind (run row36647Orientation.signs 3 0x721071657065))).map Grid.toRows)
private def box36647_9_gram162_run48 : Option (Grid 11) := box36647_9_gram162_run48Rows.map Grid.ofRows
private theorem box36647_9_gram162_run48_eq : (box36647_9_gram162_run40.bind (run row36647Orientation.signs 3 0x721071657065)) = box36647_9_gram162_run48 := by decide +kernel

private theorem box36647_9_gram162_run : box36647_9_gram161_left.bind (run row36647Orientation.signs 51 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041502182a642a681a67495a465a165216586a4869495646154a452504240515021) = box36647_9_gram162_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041502182a642a681a67495a465a165216586a4869495646154a452504240515021 box36647_9_gram162_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041502182a642a681a67495a465a1652165 box36647_9_gram162_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041 box36647_9_gram162_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154 box36647_9_gram162_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a6 box36647_9_gram162_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x72107165706576947254215470837492607260528742 box36647_9_gram162_run40_eq (box36647_9_gram162_run48_eq))))))

def box36647_9_gram162 : Tree 11 := .close 51 0x7210716570657694725421547083749260726052874276917651745180415021712081a982a642a672a586a4a9649864925491547154215470547083a452a742874240518041502182a642a681a67495a465a165216586a4869495646154a452504240515021
private theorem box36647_9_gram162_checked : box36647_9_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram161_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram162_run (by decide +kernel)

private def box36647_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram161_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_9_gram163_run0 : Option (Grid 11) := box36647_9_gram163_run0Rows.map Grid.ofRows
private theorem box36647_9_gram163_run0_eq : (box36647_9_gram161_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_9_gram163_run0 := by decide +kernel

private theorem box36647_9_gram163_run : box36647_9_gram161_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_9_gram163_run0 :=
  box36647_9_gram163_run0_eq

def box36647_9_gram163 : Tree 11 := .close 1 0x6541
private theorem box36647_9_gram163_checked : box36647_9_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram161_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram163_run (by decide +kernel)

def box36647_9_gram161 : Tree 11 := .split 17 0x42a661542154a452645242a6a452645242a6a452645242a6a452a465a26542656152 4 6 (-187107641136793) box36647_9_gram162 box36647_9_gram163
private theorem box36647_9_gram161_checked : box36647_9_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram160_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram161_run box36647_9_gram161_left_eq box36647_9_gram161_right_eq box36647_9_gram162_checked box36647_9_gram163_checked

private def box36647_9_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram160_right.bind (run row36647Orientation.signs 8 0x543043a8539795646452a342934240515021324043a892762154a3424051502143a842a62154a45242a6a45242a6a45242a6a465a265))).map Grid.toRows)
private def box36647_9_gram164_run0 : Option (Grid 11) := box36647_9_gram164_run0Rows.map Grid.ofRows
private theorem box36647_9_gram164_run0_eq : (box36647_9_gram160_right.bind (run row36647Orientation.signs 8 0x543043a8539795646452a342934240515021324043a892762154a3424051502143a842a62154a45242a6a45242a6a45242a6a465a265)) = box36647_9_gram164_run0 := by decide +kernel

private def box36647_9_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram164_run0.bind (run row36647Orientation.signs 8 0x543043a8539795646452a342934240515021324043a892762154a3424051502143a842a62154))).map Grid.toRows)
private def box36647_9_gram164_run8 : Option (Grid 11) := box36647_9_gram164_run8Rows.map Grid.ofRows
private theorem box36647_9_gram164_run8_eq : (box36647_9_gram164_run0.bind (run row36647Orientation.signs 8 0x543043a8539795646452a342934240515021324043a892762154a3424051502143a842a62154)) = box36647_9_gram164_run8 := by decide +kernel

private def box36647_9_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram164_run8.bind (run row36647Orientation.signs 8 0x543043a8539795646452a342934240515021324043a8))).map Grid.toRows)
private def box36647_9_gram164_run16 : Option (Grid 11) := box36647_9_gram164_run16Rows.map Grid.ofRows
private theorem box36647_9_gram164_run16_eq : (box36647_9_gram164_run8.bind (run row36647Orientation.signs 8 0x543043a8539795646452a342934240515021324043a8)) = box36647_9_gram164_run16 := by decide +kernel

private def box36647_9_gram164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram164_run16.bind (run row36647Orientation.signs 3 0x543043a85397))).map Grid.toRows)
private def box36647_9_gram164_run24 : Option (Grid 11) := box36647_9_gram164_run24Rows.map Grid.ofRows
private theorem box36647_9_gram164_run24_eq : (box36647_9_gram164_run16.bind (run row36647Orientation.signs 3 0x543043a85397)) = box36647_9_gram164_run24 := by decide +kernel

private theorem box36647_9_gram164_run : box36647_9_gram160_right.bind (run row36647Orientation.signs 27 0x543043a8539795646452a342934240515021324043a892762154a3424051502143a842a62154a45242a6a45242a6a45242a6a465a265) = box36647_9_gram164_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x543043a8539795646452a342934240515021324043a892762154a3424051502143a842a62154a45242a6a45242a6a45242a6a465a265 box36647_9_gram164_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x543043a8539795646452a342934240515021324043a892762154a3424051502143a842a62154 box36647_9_gram164_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x543043a8539795646452a342934240515021324043a8 box36647_9_gram164_run16_eq (box36647_9_gram164_run24_eq)))

def box36647_9_gram164 : Tree 11 := .close 27 0x543043a8539795646452a342934240515021324043a892762154a3424051502143a842a62154a45242a6a45242a6a45242a6a465a265
private theorem box36647_9_gram164_checked : box36647_9_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram160_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram164_run (by decide +kernel)

def box36647_9_gram160 : Tree 11 := .split 10 0x3210425131202154425142a621a6a46561949154 5 6 (85348871611685) box36647_9_gram161 box36647_9_gram164
private theorem box36647_9_gram160_checked : box36647_9_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram159_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram160_run box36647_9_gram160_left_eq box36647_9_gram160_right_eq box36647_9_gram161_checked box36647_9_gram164_checked

private def box36647_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram159_right.bind (run row36647Orientation.signs 8 0x825442512154425142a621a6a46561949154))).map Grid.toRows)
private def box36647_9_gram165_run0 : Option (Grid 11) := box36647_9_gram165_run0Rows.map Grid.ofRows
private theorem box36647_9_gram165_run0_eq : (box36647_9_gram159_right.bind (run row36647Orientation.signs 8 0x825442512154425142a621a6a46561949154)) = box36647_9_gram165_run0 := by decide +kernel

private def box36647_9_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram165_run0.bind (run row36647Orientation.signs 1 0x8254))).map Grid.toRows)
private def box36647_9_gram165_run8 : Option (Grid 11) := box36647_9_gram165_run8Rows.map Grid.ofRows
private theorem box36647_9_gram165_run8_eq : (box36647_9_gram165_run0.bind (run row36647Orientation.signs 1 0x8254)) = box36647_9_gram165_run8 := by decide +kernel

private theorem box36647_9_gram165_run : box36647_9_gram159_right.bind (run row36647Orientation.signs 9 0x825442512154425142a621a6a46561949154) = box36647_9_gram165_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x825442512154425142a621a6a46561949154 box36647_9_gram165_run0_eq (box36647_9_gram165_run8_eq)

private def box36647_9_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram165_run8 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram165_left : Option (Grid 11) := box36647_9_gram165_leftRows.map Grid.ofRows
private theorem box36647_9_gram165_left_eq : splitChild? row36647Orientation.signs box36647_9_gram165_run8 0 0 5 6 (85348871611685) false = box36647_9_gram165_left := by decide +kernel

private def box36647_9_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram165_run8 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram165_right : Option (Grid 11) := box36647_9_gram165_rightRows.map Grid.ofRows
private theorem box36647_9_gram165_right_eq : splitChild? row36647Orientation.signs box36647_9_gram165_run8 0 0 5 6 (85348871611685) true = box36647_9_gram165_right := by decide +kernel

private def box36647_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram165_left.bind (run row36647Orientation.signs 8 0xa45242a69154a45242a6a452a465a2654265956461546152))).map Grid.toRows)
private def box36647_9_gram166_run0 : Option (Grid 11) := box36647_9_gram166_run0Rows.map Grid.ofRows
private theorem box36647_9_gram166_run0_eq : (box36647_9_gram165_left.bind (run row36647Orientation.signs 8 0xa45242a69154a45242a6a452a465a2654265956461546152)) = box36647_9_gram166_run0 := by decide +kernel

private def box36647_9_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram166_run0.bind (run row36647Orientation.signs 4 0xa45242a69154a452))).map Grid.toRows)
private def box36647_9_gram166_run8 : Option (Grid 11) := box36647_9_gram166_run8Rows.map Grid.ofRows
private theorem box36647_9_gram166_run8_eq : (box36647_9_gram166_run0.bind (run row36647Orientation.signs 4 0xa45242a69154a452)) = box36647_9_gram166_run8 := by decide +kernel

private theorem box36647_9_gram166_run : box36647_9_gram165_left.bind (run row36647Orientation.signs 12 0xa45242a69154a45242a6a452a465a2654265956461546152) = box36647_9_gram166_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa45242a69154a45242a6a452a465a2654265956461546152 box36647_9_gram166_run0_eq (box36647_9_gram166_run8_eq)

private def box36647_9_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram166_run8 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram166_left : Option (Grid 11) := box36647_9_gram166_leftRows.map Grid.ofRows
private theorem box36647_9_gram166_left_eq : splitChild? row36647Orientation.signs box36647_9_gram166_run8 0 0 4 6 (-185942216481570) false = box36647_9_gram166_left := by decide +kernel

private def box36647_9_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram166_run8 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram166_right : Option (Grid 11) := box36647_9_gram166_rightRows.map Grid.ofRows
private theorem box36647_9_gram166_right_eq : splitChild? row36647Orientation.signs box36647_9_gram166_run8 0 0 4 6 (-185942216481570) true = box36647_9_gram166_right := by decide +kernel

private def box36647_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram166_left.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062a4526052a742a961502182a642a67495a465a165216586949564915461549561))).map Grid.toRows)
private def box36647_9_gram167_run0 : Option (Grid 11) := box36647_9_gram167_run0Rows.map Grid.ofRows
private theorem box36647_9_gram167_run0_eq : (box36647_9_gram166_left.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062a4526052a742a961502182a642a67495a465a165216586949564915461549561)) = box36647_9_gram167_run0 := by decide +kernel

private def box36647_9_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram167_run0.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062a4526052a742a961502182a642a67495))).map Grid.toRows)
private def box36647_9_gram167_run8 : Option (Grid 11) := box36647_9_gram167_run8Rows.map Grid.ofRows
private theorem box36647_9_gram167_run8_eq : (box36647_9_gram167_run0.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062a4526052a742a961502182a642a67495)) = box36647_9_gram167_run8 := by decide +kernel

private def box36647_9_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram167_run8.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062))).map Grid.toRows)
private def box36647_9_gram167_run16 : Option (Grid 11) := box36647_9_gram167_run16Rows.map Grid.ofRows
private theorem box36647_9_gram167_run16_eq : (box36647_9_gram167_run8.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062)) = box36647_9_gram167_run16 := by decide +kernel

private def box36647_9_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram167_run16.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961))).map Grid.toRows)
private def box36647_9_gram167_run24 : Option (Grid 11) := box36647_9_gram167_run24Rows.map Grid.ofRows
private theorem box36647_9_gram167_run24_eq : (box36647_9_gram167_run16.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961)) = box36647_9_gram167_run24 := by decide +kernel

private def box36647_9_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram167_run24.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4a084807374928742a042704240518041))).map Grid.toRows)
private def box36647_9_gram167_run32 : Option (Grid 11) := box36647_9_gram167_run32Rows.map Grid.ofRows
private theorem box36647_9_gram167_run32_eq : (box36647_9_gram167_run24.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4a084807374928742a042704240518041)) = box36647_9_gram167_run32 := by decide +kernel

private def box36647_9_gram167_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram167_run32.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4))).map Grid.toRows)
private def box36647_9_gram167_run40 : Option (Grid 11) := box36647_9_gram167_run40Rows.map Grid.ofRows
private theorem box36647_9_gram167_run40_eq : (box36647_9_gram167_run32.bind (run row36647Orientation.signs 8 0x8742873282403240821043a840a882a4)) = box36647_9_gram167_run40 := by decide +kernel

private theorem box36647_9_gram167_run : box36647_9_gram166_left.bind (run row36647Orientation.signs 48 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062a4526052a742a961502182a642a67495a465a165216586949564915461549561) = box36647_9_gram167_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062a4526052a742a961502182a642a67495a465a165216586949564915461549561 box36647_9_gram167_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062a4526052a742a961502182a642a67495 box36647_9_gram167_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062 box36647_9_gram167_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961 box36647_9_gram167_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x8742873282403240821043a840a882a4a084807374928742a042704240518041 box36647_9_gram167_run32_eq (box36647_9_gram167_run40_eq)))))

def box36647_9_gram167 : Tree 11 := .close 48 0x8742873282403240821043a840a882a4a084807374928742a04270424051804181a972a598647492a4525042a791a961405192a642a672a586a491547154a062a4526052a742a961502182a642a67495a465a165216586949564915461549561
private theorem box36647_9_gram167_checked : box36647_9_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram166_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram167_run (by decide +kernel)

private def box36647_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram166_right.bind (run row36647Orientation.signs 1 0x5461))).map Grid.toRows)
private def box36647_9_gram168_run0 : Option (Grid 11) := box36647_9_gram168_run0Rows.map Grid.ofRows
private theorem box36647_9_gram168_run0_eq : (box36647_9_gram166_right.bind (run row36647Orientation.signs 1 0x5461)) = box36647_9_gram168_run0 := by decide +kernel

private theorem box36647_9_gram168_run : box36647_9_gram166_right.bind (run row36647Orientation.signs 1 0x5461) = box36647_9_gram168_run0 :=
  box36647_9_gram168_run0_eq

def box36647_9_gram168 : Tree 11 := .close 1 0x5461
private theorem box36647_9_gram168_checked : box36647_9_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram166_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram168_run (by decide +kernel)

def box36647_9_gram166 : Tree 11 := .split 12 0xa45242a69154a45242a6a452a465a2654265956461546152 4 6 (-185942216481570) box36647_9_gram167 box36647_9_gram168
private theorem box36647_9_gram166_checked : box36647_9_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram165_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram166_run box36647_9_gram166_left_eq box36647_9_gram166_right_eq box36647_9_gram167_checked box36647_9_gram168_checked

private def box36647_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram165_right.bind (run row36647Orientation.signs 8 0x91549561915495619154956191549561915495619154a26542657165956461546152))).map Grid.toRows)
private def box36647_9_gram169_run0 : Option (Grid 11) := box36647_9_gram169_run0Rows.map Grid.ofRows
private theorem box36647_9_gram169_run0_eq : (box36647_9_gram165_right.bind (run row36647Orientation.signs 8 0x91549561915495619154956191549561915495619154a26542657165956461546152)) = box36647_9_gram169_run0 := by decide +kernel

private def box36647_9_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram169_run0.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495619154))).map Grid.toRows)
private def box36647_9_gram169_run8 : Option (Grid 11) := box36647_9_gram169_run8Rows.map Grid.ofRows
private theorem box36647_9_gram169_run8_eq : (box36647_9_gram169_run0.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495619154)) = box36647_9_gram169_run8 := by decide +kernel

private def box36647_9_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram169_run8.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_9_gram169_run16 : Option (Grid 11) := box36647_9_gram169_run16Rows.map Grid.ofRows
private theorem box36647_9_gram169_run16_eq : (box36647_9_gram169_run8.bind (run row36647Orientation.signs 1 0x9154)) = box36647_9_gram169_run16 := by decide +kernel

private theorem box36647_9_gram169_run : box36647_9_gram165_right.bind (run row36647Orientation.signs 17 0x91549561915495619154956191549561915495619154a26542657165956461546152) = box36647_9_gram169_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x91549561915495619154956191549561915495619154a26542657165956461546152 box36647_9_gram169_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x915495619154956191549561915495619154 box36647_9_gram169_run8_eq (box36647_9_gram169_run16_eq))

private def box36647_9_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram169_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram169_left : Option (Grid 11) := box36647_9_gram169_leftRows.map Grid.ofRows
private theorem box36647_9_gram169_left_eq : splitChild? row36647Orientation.signs box36647_9_gram169_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram169_left := by decide +kernel

private def box36647_9_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram169_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram169_right : Option (Grid 11) := box36647_9_gram169_rightRows.map Grid.ofRows
private theorem box36647_9_gram169_right_eq : splitChild? row36647Orientation.signs box36647_9_gram169_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram169_right := by decide +kernel

private def box36647_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram169_left.bind (run row36647Orientation.signs 8 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a4915471542154a452a791a961765182a642a674957195a465a16586949564915461549561))).map Grid.toRows)
private def box36647_9_gram170_run0 : Option (Grid 11) := box36647_9_gram170_run0Rows.map Grid.ofRows
private theorem box36647_9_gram170_run0_eq : (box36647_9_gram169_left.bind (run row36647Orientation.signs 8 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a4915471542154a452a791a961765182a642a674957195a465a16586949564915461549561)) = box36647_9_gram170_run0 := by decide +kernel

private def box36647_9_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram170_run0.bind (run row36647Orientation.signs 8 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a4915471542154a452a791a961765182a642a67495))).map Grid.toRows)
private def box36647_9_gram170_run8 : Option (Grid 11) := box36647_9_gram170_run8Rows.map Grid.ofRows
private theorem box36647_9_gram170_run8_eq : (box36647_9_gram170_run0.bind (run row36647Orientation.signs 8 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a4915471542154a452a791a961765182a642a67495)) = box36647_9_gram170_run8 := by decide +kernel

private def box36647_9_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram170_run8.bind (run row36647Orientation.signs 8 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a491547154))).map Grid.toRows)
private def box36647_9_gram170_run16 : Option (Grid 11) := box36647_9_gram170_run16Rows.map Grid.ofRows
private theorem box36647_9_gram170_run16_eq : (box36647_9_gram170_run8.bind (run row36647Orientation.signs 8 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a491547154)) = box36647_9_gram170_run16 := by decide +kernel

private def box36647_9_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram170_run16.bind (run row36647Orientation.signs 8 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691))).map Grid.toRows)
private def box36647_9_gram170_run24 : Option (Grid 11) := box36647_9_gram170_run24Rows.map Grid.ofRows
private theorem box36647_9_gram170_run24_eq : (box36647_9_gram170_run16.bind (run row36647Orientation.signs 8 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691)) = box36647_9_gram170_run24 := by decide +kernel

private def box36647_9_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram170_run24.bind (run row36647Orientation.signs 8 0x8073807287427042745171208210708380737492874270424051804182a981a9))).map Grid.toRows)
private def box36647_9_gram170_run32 : Option (Grid 11) := box36647_9_gram170_run32Rows.map Grid.ofRows
private theorem box36647_9_gram170_run32_eq : (box36647_9_gram170_run24.bind (run row36647Orientation.signs 8 0x8073807287427042745171208210708380737492874270424051804182a981a9)) = box36647_9_gram170_run32 := by decide +kernel

private def box36647_9_gram170_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram170_run32.bind (run row36647Orientation.signs 8 0x80738072874270427451712082107083))).map Grid.toRows)
private def box36647_9_gram170_run40 : Option (Grid 11) := box36647_9_gram170_run40Rows.map Grid.ofRows
private theorem box36647_9_gram170_run40_eq : (box36647_9_gram170_run32.bind (run row36647Orientation.signs 8 0x80738072874270427451712082107083)) = box36647_9_gram170_run40 := by decide +kernel

private theorem box36647_9_gram170_run : box36647_9_gram169_left.bind (run row36647Orientation.signs 48 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a4915471542154a452a791a961765182a642a674957195a465a16586949564915461549561) = box36647_9_gram170_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a4915471542154a452a791a961765182a642a674957195a465a16586949564915461549561 box36647_9_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a4915471542154a452a791a961765182a642a67495 box36647_9_gram170_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a491547154 box36647_9_gram170_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691 box36647_9_gram170_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x8073807287427042745171208210708380737492874270424051804182a981a9 box36647_9_gram170_run32_eq (box36647_9_gram170_run40_eq)))))

def box36647_9_gram170 : Tree 11 := .close 48 0x8073807287427042745171208210708380737492874270424051804182a981a9927672a5a765986474925042a7917691a96140515021927672a586a4915471542154a452a791a961765182a642a674957195a465a16586949564915461549561
private theorem box36647_9_gram170_checked : box36647_9_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram169_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram170_run (by decide +kernel)

private def box36647_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram169_right.bind (run row36647Orientation.signs 3 0x615465425461))).map Grid.toRows)
private def box36647_9_gram171_run0 : Option (Grid 11) := box36647_9_gram171_run0Rows.map Grid.ofRows
private theorem box36647_9_gram171_run0_eq : (box36647_9_gram169_right.bind (run row36647Orientation.signs 3 0x615465425461)) = box36647_9_gram171_run0 := by decide +kernel

private theorem box36647_9_gram171_run : box36647_9_gram169_right.bind (run row36647Orientation.signs 3 0x615465425461) = box36647_9_gram171_run0 :=
  box36647_9_gram171_run0_eq

def box36647_9_gram171 : Tree 11 := .close 3 0x615465425461
private theorem box36647_9_gram171_checked : box36647_9_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram169_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram171_run (by decide +kernel)

def box36647_9_gram169 : Tree 11 := .split 17 0x91549561915495619154956191549561915495619154a26542657165956461546152 4 6 (-185942216481570) box36647_9_gram170 box36647_9_gram171
private theorem box36647_9_gram169_checked : box36647_9_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram165_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram169_run box36647_9_gram169_left_eq box36647_9_gram169_right_eq box36647_9_gram170_checked box36647_9_gram171_checked

def box36647_9_gram165 : Tree 11 := .split 9 0x825442512154425142a621a6a46561949154 5 6 (85348871611685) box36647_9_gram166 box36647_9_gram169
private theorem box36647_9_gram165_checked : box36647_9_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram159_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram165_run box36647_9_gram165_left_eq box36647_9_gram165_right_eq box36647_9_gram166_checked box36647_9_gram169_checked

def box36647_9_gram159 : Tree 11 := .split 2 0xa4969564 4 5 (85348871611685) box36647_9_gram160 box36647_9_gram165
private theorem box36647_9_gram159_checked : box36647_9_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram158_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram159_run box36647_9_gram159_left_eq box36647_9_gram159_right_eq box36647_9_gram160_checked box36647_9_gram165_checked

private def box36647_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram158_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564))).map Grid.toRows)
private def box36647_9_gram172_run0 : Option (Grid 11) := box36647_9_gram172_run0Rows.map Grid.ofRows
private theorem box36647_9_gram172_run0_eq : (box36647_9_gram158_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564)) = box36647_9_gram172_run0 := by decide +kernel

private theorem box36647_9_gram172_run : box36647_9_gram158_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564) = box36647_9_gram172_run0 :=
  box36647_9_gram172_run0_eq

def box36647_9_gram172 : Tree 11 := .close 7 0x6542425121a66194915442a69564
private theorem box36647_9_gram172_checked : box36647_9_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram158_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram172_run (by decide +kernel)

def box36647_9_gram158 : Tree 11 := .split 1 0xa265 4 6 (-173368048372835) box36647_9_gram159 box36647_9_gram172
private theorem box36647_9_gram158_checked : box36647_9_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram140_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram158_run box36647_9_gram158_left_eq box36647_9_gram158_right_eq box36647_9_gram159_checked box36647_9_gram172_checked

def box36647_9_gram140 : Tree 11 := .split 0 0x0 5 6 (72774703502950) box36647_9_gram141 box36647_9_gram158
theorem box36647_9_gram140_checked : box36647_9_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram104_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram140_run box36647_9_gram140_left_eq box36647_9_gram140_right_eq box36647_9_gram141_checked box36647_9_gram158_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
