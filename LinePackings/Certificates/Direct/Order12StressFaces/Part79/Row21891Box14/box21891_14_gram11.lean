module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14.Bounds

/-! # Gram checks for row 21891 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram10_left.bind (run row21891Orientation.signs 3 0xa240a051a142))).map Grid.toRows)
private def box21891_14_gram11_run0 : Option (Grid 12) := box21891_14_gram11_run0Rows.map Grid.ofRows
private theorem box21891_14_gram11_run0_eq : (box21891_14_gram10_left.bind (run row21891Orientation.signs 3 0xa240a051a142)) = box21891_14_gram11_run0 := by decide +kernel

private theorem box21891_14_gram11_run : box21891_14_gram10_left.bind (run row21891Orientation.signs 3 0xa240a051a142) = box21891_14_gram11_run0 :=
  box21891_14_gram11_run0_eq

private def box21891_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram11_run0 0 0 1 2 (72571688768672) false).map Grid.toRows)
private def box21891_14_gram11_left : Option (Grid 12) := box21891_14_gram11_leftRows.map Grid.ofRows
private theorem box21891_14_gram11_left_eq : splitChild? row21891Orientation.signs box21891_14_gram11_run0 0 0 1 2 (72571688768672) false = box21891_14_gram11_left := by decide +kernel

private def box21891_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram11_run0 0 0 1 2 (72571688768672) true).map Grid.toRows)
private def box21891_14_gram11_right : Option (Grid 12) := box21891_14_gram11_rightRows.map Grid.ofRows
private theorem box21891_14_gram11_right_eq : splitChild? row21891Orientation.signs box21891_14_gram11_run0 0 0 1 2 (72571688768672) true = box21891_14_gram11_right := by decide +kernel

private def box21891_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram11_left.bind (run row21891Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21891_14_gram12_run0 : Option (Grid 12) := box21891_14_gram12_run0Rows.map Grid.ofRows
private theorem box21891_14_gram12_run0_eq : (box21891_14_gram11_left.bind (run row21891Orientation.signs 2 0x10323251)) = box21891_14_gram12_run0 := by decide +kernel

private theorem box21891_14_gram12_run : box21891_14_gram11_left.bind (run row21891Orientation.signs 2 0x10323251) = box21891_14_gram12_run0 :=
  box21891_14_gram12_run0_eq

def box21891_14_gram12 : Tree 12 := .close 2 0x10323251
private theorem box21891_14_gram12_checked : box21891_14_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box21891_14_gram12_run (by decide +kernel)

private def box21891_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram11_right.bind (run row21891Orientation.signs 5 0xa1425431432150213210))).map Grid.toRows)
private def box21891_14_gram13_run0 : Option (Grid 12) := box21891_14_gram13_run0Rows.map Grid.ofRows
private theorem box21891_14_gram13_run0_eq : (box21891_14_gram11_right.bind (run row21891Orientation.signs 5 0xa1425431432150213210)) = box21891_14_gram13_run0 := by decide +kernel

private theorem box21891_14_gram13_run : box21891_14_gram11_right.bind (run row21891Orientation.signs 5 0xa1425431432150213210) = box21891_14_gram13_run0 :=
  box21891_14_gram13_run0_eq

private def box21891_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram13_run0 0 0 2 4 (-96442667832407) false).map Grid.toRows)
private def box21891_14_gram13_left : Option (Grid 12) := box21891_14_gram13_leftRows.map Grid.ofRows
private theorem box21891_14_gram13_left_eq : splitChild? row21891Orientation.signs box21891_14_gram13_run0 0 0 2 4 (-96442667832407) false = box21891_14_gram13_left := by decide +kernel

private def box21891_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram13_run0 0 0 2 4 (-96442667832407) true).map Grid.toRows)
private def box21891_14_gram13_right : Option (Grid 12) := box21891_14_gram13_rightRows.map Grid.ofRows
private theorem box21891_14_gram13_right_eq : splitChild? row21891Orientation.signs box21891_14_gram13_run0 0 0 2 4 (-96442667832407) true = box21891_14_gram13_right := by decide +kernel

private def box21891_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram13_left.bind (run row21891Orientation.signs 16 0xb6a9a253a940a051a321a9609460617260727642a1427142a042704240314321))).map Grid.toRows)
private def box21891_14_gram14_run0 : Option (Grid 12) := box21891_14_gram14_run0Rows.map Grid.ofRows
private theorem box21891_14_gram14_run0_eq : (box21891_14_gram13_left.bind (run row21891Orientation.signs 16 0xb6a9a253a940a051a321a9609460617260727642a1427142a042704240314321)) = box21891_14_gram14_run0 := by decide +kernel

private theorem box21891_14_gram14_run : box21891_14_gram13_left.bind (run row21891Orientation.signs 16 0xb6a9a253a940a051a321a9609460617260727642a1427142a042704240314321) = box21891_14_gram14_run0 :=
  box21891_14_gram14_run0_eq

private def box21891_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram14_run0 0 0 1 2 (80171199045677) false).map Grid.toRows)
private def box21891_14_gram14_left : Option (Grid 12) := box21891_14_gram14_leftRows.map Grid.ofRows
private theorem box21891_14_gram14_left_eq : splitChild? row21891Orientation.signs box21891_14_gram14_run0 0 0 1 2 (80171199045677) false = box21891_14_gram14_left := by decide +kernel

private def box21891_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram14_run0 0 0 1 2 (80171199045677) true).map Grid.toRows)
private def box21891_14_gram14_right : Option (Grid 12) := box21891_14_gram14_rightRows.map Grid.ofRows
private theorem box21891_14_gram14_right_eq : splitChild? row21891Orientation.signs box21891_14_gram14_run0 0 0 1 2 (80171199045677) true = box21891_14_gram14_right := by decide +kernel

private def box21891_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram14_left.bind (run row21891Orientation.signs 32 0xa052a281a250a150a8b6a0b6b086b69086bab0a6b086a821b690b0a6b083b3a2b690b2a6b0a6b086a674a2538672a732803286718271a321b6a981328271a960a6747164a754a25390438672607261427042a7327532813282715421a321732153214321502140213210))).map Grid.toRows)
private def box21891_14_gram15_run0 : Option (Grid 12) := box21891_14_gram15_run0Rows.map Grid.ofRows
private theorem box21891_14_gram15_run0_eq : (box21891_14_gram14_left.bind (run row21891Orientation.signs 32 0xa052a281a250a150a8b6a0b6b086b69086bab0a6b086a821b690b0a6b083b3a2b690b2a6b0a6b086a674a2538672a732803286718271a321b6a981328271a960a6747164a754a25390438672607261427042a7327532813282715421a321732153214321502140213210)) = box21891_14_gram15_run0 := by decide +kernel

private def box21891_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram15_run0.bind (run row21891Orientation.signs 21 0xa052a281a250a150a8b6a0b6b086b69086bab0a6b086a821b690b0a6b083b3a2b690b2a6b0a6b086a674))).map Grid.toRows)
private def box21891_14_gram15_run32 : Option (Grid 12) := box21891_14_gram15_run32Rows.map Grid.ofRows
private theorem box21891_14_gram15_run32_eq : (box21891_14_gram15_run0.bind (run row21891Orientation.signs 21 0xa052a281a250a150a8b6a0b6b086b69086bab0a6b086a821b690b0a6b083b3a2b690b2a6b0a6b086a674)) = box21891_14_gram15_run32 := by decide +kernel

private theorem box21891_14_gram15_run : box21891_14_gram14_left.bind (run row21891Orientation.signs 53 0xa052a281a250a150a8b6a0b6b086b69086bab0a6b086a821b690b0a6b083b3a2b690b2a6b0a6b086a674a2538672a732803286718271a321b6a981328271a960a6747164a754a25390438672607261427042a7327532813282715421a321732153214321502140213210) = box21891_14_gram15_run32 :=
  run_from_eq row21891Orientation.signs 32 21 0xa052a281a250a150a8b6a0b6b086b69086bab0a6b086a821b690b0a6b083b3a2b690b2a6b0a6b086a674a2538672a732803286718271a321b6a981328271a960a6747164a754a25390438672607261427042a7327532813282715421a321732153214321502140213210 box21891_14_gram15_run0_eq (box21891_14_gram15_run32_eq)

def box21891_14_gram15 : Tree 12 := .close 53 0xa052a281a250a150a8b6a0b6b086b69086bab0a6b086a821b690b0a6b083b3a2b690b2a6b0a6b086a674a2538672a732803286718271a321b6a981328271a960a6747164a754a25390438672607261427042a7327532813282715421a321732153214321502140213210
private theorem box21891_14_gram15_checked : box21891_14_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box21891_14_gram15_run (by decide +kernel)

private def box21891_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram14_right.bind (run row21891Orientation.signs 32 0x72868276867585a382a3a38286b0b69086ba65a8a8b680b6b0a6b086b69086bab0a6b086867286718271a821b690b0a6a674b083a25365a2b3a28672a7328532813280328271a051a321b2a6a674a754a2536072a342a142714261427042a732753281328271823140315421a32173215321432150213210))).map Grid.toRows)
private def box21891_14_gram16_run0 : Option (Grid 12) := box21891_14_gram16_run0Rows.map Grid.ofRows
private theorem box21891_14_gram16_run0_eq : (box21891_14_gram14_right.bind (run row21891Orientation.signs 32 0x72868276867585a382a3a38286b0b69086ba65a8a8b680b6b0a6b086b69086bab0a6b086867286718271a821b690b0a6a674b083a25365a2b3a28672a7328532813280328271a051a321b2a6a674a754a2536072a342a142714261427042a732753281328271823140315421a32173215321432150213210)) = box21891_14_gram16_run0 := by decide +kernel

private def box21891_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram16_run0.bind (run row21891Orientation.signs 28 0x72868276867585a382a3a38286b0b69086ba65a8a8b680b6b0a6b086b69086bab0a6b086867286718271a821b690b0a6a674b083a25365a2))).map Grid.toRows)
private def box21891_14_gram16_run32 : Option (Grid 12) := box21891_14_gram16_run32Rows.map Grid.ofRows
private theorem box21891_14_gram16_run32_eq : (box21891_14_gram16_run0.bind (run row21891Orientation.signs 28 0x72868276867585a382a3a38286b0b69086ba65a8a8b680b6b0a6b086b69086bab0a6b086867286718271a821b690b0a6a674b083a25365a2)) = box21891_14_gram16_run32 := by decide +kernel

private theorem box21891_14_gram16_run : box21891_14_gram14_right.bind (run row21891Orientation.signs 60 0x72868276867585a382a3a38286b0b69086ba65a8a8b680b6b0a6b086b69086bab0a6b086867286718271a821b690b0a6a674b083a25365a2b3a28672a7328532813280328271a051a321b2a6a674a754a2536072a342a142714261427042a732753281328271823140315421a32173215321432150213210) = box21891_14_gram16_run32 :=
  run_from_eq row21891Orientation.signs 32 28 0x72868276867585a382a3a38286b0b69086ba65a8a8b680b6b0a6b086b69086bab0a6b086867286718271a821b690b0a6a674b083a25365a2b3a28672a7328532813280328271a051a321b2a6a674a754a2536072a342a142714261427042a732753281328271823140315421a32173215321432150213210 box21891_14_gram16_run0_eq (box21891_14_gram16_run32_eq)

def box21891_14_gram16 : Tree 12 := .close 60 0x72868276867585a382a3a38286b0b69086ba65a8a8b680b6b0a6b086b69086bab0a6b086867286718271a821b690b0a6a674b083a25365a2b3a28672a7328532813280328271a051a321b2a6a674a754a2536072a342a142714261427042a732753281328271823140315421a32173215321432150213210
private theorem box21891_14_gram16_checked : box21891_14_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box21891_14_gram16_run (by decide +kernel)

def box21891_14_gram14 : Tree 12 := .split 16 0xb6a9a253a940a051a321a9609460617260727642a1427142a042704240314321 1 2 (80171199045677) box21891_14_gram15 box21891_14_gram16
private theorem box21891_14_gram14_checked : box21891_14_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box21891_14_gram14_run box21891_14_gram14_left_eq box21891_14_gram14_right_eq box21891_14_gram15_checked box21891_14_gram16_checked

private def box21891_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram13_right.bind (run row21891Orientation.signs 6 0x9460617260727642a0427042))).map Grid.toRows)
private def box21891_14_gram17_run0 : Option (Grid 12) := box21891_14_gram17_run0Rows.map Grid.ofRows
private theorem box21891_14_gram17_run0_eq : (box21891_14_gram13_right.bind (run row21891Orientation.signs 6 0x9460617260727642a0427042)) = box21891_14_gram17_run0 := by decide +kernel

private theorem box21891_14_gram17_run : box21891_14_gram13_right.bind (run row21891Orientation.signs 6 0x9460617260727642a0427042) = box21891_14_gram17_run0 :=
  box21891_14_gram17_run0_eq

private def box21891_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram17_run0 0 0 1 2 (80171199045677) false).map Grid.toRows)
private def box21891_14_gram17_left : Option (Grid 12) := box21891_14_gram17_leftRows.map Grid.ofRows
private theorem box21891_14_gram17_left_eq : splitChild? row21891Orientation.signs box21891_14_gram17_run0 0 0 1 2 (80171199045677) false = box21891_14_gram17_left := by decide +kernel

private def box21891_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram17_run0 0 0 1 2 (80171199045677) true).map Grid.toRows)
private def box21891_14_gram17_right : Option (Grid 12) := box21891_14_gram17_rightRows.map Grid.ofRows
private theorem box21891_14_gram17_right_eq : splitChild? row21891Orientation.signs box21891_14_gram17_run0 0 0 1 2 (80171199045677) true = box21891_14_gram17_right := by decide +kernel

private def box21891_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram17_left.bind (run row21891Orientation.signs 32 0x98baa8b9b083b28398baa8b9b3a2a8328132803298718271a32198baa8b9b6a9b283a253b3a29762a832813298718271a321a9409764b283a2539460b29692439143904381328271a321a96094607164a354a154a054904360726142704275325421a32173215321432140213210))).map Grid.toRows)
private def box21891_14_gram18_run0 : Option (Grid 12) := box21891_14_gram18_run0Rows.map Grid.ofRows
private theorem box21891_14_gram18_run0_eq : (box21891_14_gram17_left.bind (run row21891Orientation.signs 32 0x98baa8b9b083b28398baa8b9b3a2a8328132803298718271a32198baa8b9b6a9b283a253b3a29762a832813298718271a321a9409764b283a2539460b29692439143904381328271a321a96094607164a354a154a054904360726142704275325421a32173215321432140213210)) = box21891_14_gram18_run0 := by decide +kernel

private def box21891_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram18_run0.bind (run row21891Orientation.signs 23 0x98baa8b9b083b28398baa8b9b3a2a8328132803298718271a32198baa8b9b6a9b283a253b3a29762a83281329871))).map Grid.toRows)
private def box21891_14_gram18_run32 : Option (Grid 12) := box21891_14_gram18_run32Rows.map Grid.ofRows
private theorem box21891_14_gram18_run32_eq : (box21891_14_gram18_run0.bind (run row21891Orientation.signs 23 0x98baa8b9b083b28398baa8b9b3a2a8328132803298718271a32198baa8b9b6a9b283a253b3a29762a83281329871)) = box21891_14_gram18_run32 := by decide +kernel

private theorem box21891_14_gram18_run : box21891_14_gram17_left.bind (run row21891Orientation.signs 55 0x98baa8b9b083b28398baa8b9b3a2a8328132803298718271a32198baa8b9b6a9b283a253b3a29762a832813298718271a321a9409764b283a2539460b29692439143904381328271a321a96094607164a354a154a054904360726142704275325421a32173215321432140213210) = box21891_14_gram18_run32 :=
  run_from_eq row21891Orientation.signs 32 23 0x98baa8b9b083b28398baa8b9b3a2a8328132803298718271a32198baa8b9b6a9b283a253b3a29762a832813298718271a321a9409764b283a2539460b29692439143904381328271a321a96094607164a354a154a054904360726142704275325421a32173215321432140213210 box21891_14_gram18_run0_eq (box21891_14_gram18_run32_eq)

private def box21891_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram18_run32 0 0 2 4 (-91609503148572) false).map Grid.toRows)
private def box21891_14_gram18_left : Option (Grid 12) := box21891_14_gram18_leftRows.map Grid.ofRows
private theorem box21891_14_gram18_left_eq : splitChild? row21891Orientation.signs box21891_14_gram18_run32 0 0 2 4 (-91609503148572) false = box21891_14_gram18_left := by decide +kernel

private def box21891_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram18_run32 0 0 2 4 (-91609503148572) true).map Grid.toRows)
private def box21891_14_gram18_right : Option (Grid 12) := box21891_14_gram18_rightRows.map Grid.ofRows
private theorem box21891_14_gram18_right_eq : splitChild? row21891Orientation.signs box21891_14_gram18_run32 0 0 2 4 (-91609503148572) true = box21891_14_gram18_right := by decide +kernel

private def box21891_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram18_left.bind (run row21891Orientation.signs 32 0x65baa6b9b6a9a9b8b6a8b5a8a8b685b6b5a6b586a67486936572a832a7328532987186718271a321b6909760a940a24098baa8b9b0a6a6747164a754a354a154a054b08391439043b3a28672637260729762a74276426542a34273426142a0427042a832a7325421a32143214021a2409240))).map Grid.toRows)
private def box21891_14_gram19_run0 : Option (Grid 12) := box21891_14_gram19_run0Rows.map Grid.ofRows
private theorem box21891_14_gram19_run0_eq : (box21891_14_gram18_left.bind (run row21891Orientation.signs 32 0x65baa6b9b6a9a9b8b6a8b5a8a8b685b6b5a6b586a67486936572a832a7328532987186718271a321b6909760a940a24098baa8b9b0a6a6747164a754a354a154a054b08391439043b3a28672637260729762a74276426542a34273426142a0427042a832a7325421a32143214021a2409240)) = box21891_14_gram19_run0 := by decide +kernel

private def box21891_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram19_run0.bind (run row21891Orientation.signs 25 0x65baa6b9b6a9a9b8b6a8b5a8a8b685b6b5a6b586a67486936572a832a7328532987186718271a321b6909760a940a24098ba))).map Grid.toRows)
private def box21891_14_gram19_run32 : Option (Grid 12) := box21891_14_gram19_run32Rows.map Grid.ofRows
private theorem box21891_14_gram19_run32_eq : (box21891_14_gram19_run0.bind (run row21891Orientation.signs 25 0x65baa6b9b6a9a9b8b6a8b5a8a8b685b6b5a6b586a67486936572a832a7328532987186718271a321b6909760a940a24098ba)) = box21891_14_gram19_run32 := by decide +kernel

private theorem box21891_14_gram19_run : box21891_14_gram18_left.bind (run row21891Orientation.signs 57 0x65baa6b9b6a9a9b8b6a8b5a8a8b685b6b5a6b586a67486936572a832a7328532987186718271a321b6909760a940a24098baa8b9b0a6a6747164a754a354a154a054b08391439043b3a28672637260729762a74276426542a34273426142a0427042a832a7325421a32143214021a2409240) = box21891_14_gram19_run32 :=
  run_from_eq row21891Orientation.signs 32 25 0x65baa6b9b6a9a9b8b6a8b5a8a8b685b6b5a6b586a67486936572a832a7328532987186718271a321b6909760a940a24098baa8b9b0a6a6747164a754a354a154a054b08391439043b3a28672637260729762a74276426542a34273426142a0427042a832a7325421a32143214021a2409240 box21891_14_gram19_run0_eq (box21891_14_gram19_run32_eq)

def box21891_14_gram19 : Tree 12 := .close 57 0x65baa6b9b6a9a9b8b6a8b5a8a8b685b6b5a6b586a67486936572a832a7328532987186718271a321b6909760a940a24098baa8b9b0a6a6747164a754a354a154a054b08391439043b3a28672637260729762a74276426542a34273426142a0427042a832a7325421a32143214021a2409240
private theorem box21891_14_gram19_checked : box21891_14_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box21891_14_gram19_run (by decide +kernel)

private def box21891_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram18_right.bind (run row21891Orientation.signs 32 0xb48585b4b5a4b4a0b490a0b9b0a9b0a6b586b0868493b083b3a265728532987186718271a051b69097609460a940a640a240b0867164a354a154a05491439043867260727642654261427042542143214021))).map Grid.toRows)
private def box21891_14_gram20_run0 : Option (Grid 12) := box21891_14_gram20_run0Rows.map Grid.ofRows
private theorem box21891_14_gram20_run0_eq : (box21891_14_gram18_right.bind (run row21891Orientation.signs 32 0xb48585b4b5a4b4a0b490a0b9b0a9b0a6b586b0868493b083b3a265728532987186718271a051b69097609460a940a640a240b0867164a354a154a05491439043867260727642654261427042542143214021)) = box21891_14_gram20_run0 := by decide +kernel

private def box21891_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram20_run0.bind (run row21891Orientation.signs 9 0xb48585b4b5a4b4a0b490a0b9b0a9b0a6b586))).map Grid.toRows)
private def box21891_14_gram20_run32 : Option (Grid 12) := box21891_14_gram20_run32Rows.map Grid.ofRows
private theorem box21891_14_gram20_run32_eq : (box21891_14_gram20_run0.bind (run row21891Orientation.signs 9 0xb48585b4b5a4b4a0b490a0b9b0a9b0a6b586)) = box21891_14_gram20_run32 := by decide +kernel

private theorem box21891_14_gram20_run : box21891_14_gram18_right.bind (run row21891Orientation.signs 41 0xb48585b4b5a4b4a0b490a0b9b0a9b0a6b586b0868493b083b3a265728532987186718271a051b69097609460a940a640a240b0867164a354a154a05491439043867260727642654261427042542143214021) = box21891_14_gram20_run32 :=
  run_from_eq row21891Orientation.signs 32 9 0xb48585b4b5a4b4a0b490a0b9b0a9b0a6b586b0868493b083b3a265728532987186718271a051b69097609460a940a640a240b0867164a354a154a05491439043867260727642654261427042542143214021 box21891_14_gram20_run0_eq (box21891_14_gram20_run32_eq)

def box21891_14_gram20 : Tree 12 := .close 41 0xb48585b4b5a4b4a0b490a0b9b0a9b0a6b586b0868493b083b3a265728532987186718271a051b69097609460a940a640a240b0867164a354a154a05491439043867260727642654261427042542143214021
private theorem box21891_14_gram20_checked : box21891_14_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box21891_14_gram20_run (by decide +kernel)

def box21891_14_gram18 : Tree 12 := .split 55 0x98baa8b9b083b28398baa8b9b3a2a8328132803298718271a32198baa8b9b6a9b283a253b3a29762a832813298718271a321a9409764b283a2539460b29692439143904381328271a321a96094607164a354a154a054904360726142704275325421a32173215321432140213210 2 4 (-91609503148572) box21891_14_gram19 box21891_14_gram20
private theorem box21891_14_gram18_checked : box21891_14_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box21891_14_gram18_run box21891_14_gram18_left_eq box21891_14_gram18_right_eq box21891_14_gram19_checked box21891_14_gram20_checked

private def box21891_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram17_right.bind (run row21891Orientation.signs 32 0xb6a9b2a6a674b283b3a2a7328271a940b5a6b2a6b283a253813280328271a9609460a354a05490436072a34271427042753281328271a34182315421732153214321502140213210))).map Grid.toRows)
private def box21891_14_gram21_run0 : Option (Grid 12) := box21891_14_gram21_run0Rows.map Grid.ofRows
private theorem box21891_14_gram21_run0_eq : (box21891_14_gram17_right.bind (run row21891Orientation.signs 32 0xb6a9b2a6a674b283b3a2a7328271a940b5a6b2a6b283a253813280328271a9609460a354a05490436072a34271427042753281328271a34182315421732153214321502140213210)) = box21891_14_gram21_run0 := by decide +kernel

private def box21891_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram21_run0.bind (run row21891Orientation.signs 4 0xb6a9b2a6a674b283))).map Grid.toRows)
private def box21891_14_gram21_run32 : Option (Grid 12) := box21891_14_gram21_run32Rows.map Grid.ofRows
private theorem box21891_14_gram21_run32_eq : (box21891_14_gram21_run0.bind (run row21891Orientation.signs 4 0xb6a9b2a6a674b283)) = box21891_14_gram21_run32 := by decide +kernel

private theorem box21891_14_gram21_run : box21891_14_gram17_right.bind (run row21891Orientation.signs 36 0xb6a9b2a6a674b283b3a2a7328271a940b5a6b2a6b283a253813280328271a9609460a354a05490436072a34271427042753281328271a34182315421732153214321502140213210) = box21891_14_gram21_run32 :=
  run_from_eq row21891Orientation.signs 32 4 0xb6a9b2a6a674b283b3a2a7328271a940b5a6b2a6b283a253813280328271a9609460a354a05490436072a34271427042753281328271a34182315421732153214321502140213210 box21891_14_gram21_run0_eq (box21891_14_gram21_run32_eq)

private def box21891_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram21_run32 0 0 2 4 (-91609503148572) false).map Grid.toRows)
private def box21891_14_gram21_left : Option (Grid 12) := box21891_14_gram21_leftRows.map Grid.ofRows
private theorem box21891_14_gram21_left_eq : splitChild? row21891Orientation.signs box21891_14_gram21_run32 0 0 2 4 (-91609503148572) false = box21891_14_gram21_left := by decide +kernel

private def box21891_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram21_run32 0 0 2 4 (-91609503148572) true).map Grid.toRows)
private def box21891_14_gram21_right : Option (Grid 12) := box21891_14_gram21_rightRows.map Grid.ofRows
private theorem box21891_14_gram21_right_eq : splitChild? row21891Orientation.signs box21891_14_gram21_run32 0 0 2 4 (-91609503148572) true = box21891_14_gram21_right := by decide +kernel

private def box21891_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram21_left.bind (run row21891Orientation.signs 32 0xb185817585b4b5a4b1a4b584849384328271b4a0b49098baa8b9a0b9a9b6b0a6b186b086b1a5a674a732987186718571a821b690a96097609460b0a6a6749764a754a154a054b0839163a2539043b3a28672637260727642a342714261427042542143214021))).map Grid.toRows)
private def box21891_14_gram22_run0 : Option (Grid 12) := box21891_14_gram22_run0Rows.map Grid.ofRows
private theorem box21891_14_gram22_run0_eq : (box21891_14_gram21_left.bind (run row21891Orientation.signs 32 0xb185817585b4b5a4b1a4b584849384328271b4a0b49098baa8b9a0b9a9b6b0a6b186b086b1a5a674a732987186718571a821b690a96097609460b0a6a6749764a754a154a054b0839163a2539043b3a28672637260727642a342714261427042542143214021)) = box21891_14_gram22_run0 := by decide +kernel

private def box21891_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram22_run0.bind (run row21891Orientation.signs 19 0xb185817585b4b5a4b1a4b584849384328271b4a0b49098baa8b9a0b9a9b6b0a6b186b086b1a5))).map Grid.toRows)
private def box21891_14_gram22_run32 : Option (Grid 12) := box21891_14_gram22_run32Rows.map Grid.ofRows
private theorem box21891_14_gram22_run32_eq : (box21891_14_gram22_run0.bind (run row21891Orientation.signs 19 0xb185817585b4b5a4b1a4b584849384328271b4a0b49098baa8b9a0b9a9b6b0a6b186b086b1a5)) = box21891_14_gram22_run32 := by decide +kernel

private theorem box21891_14_gram22_run : box21891_14_gram21_left.bind (run row21891Orientation.signs 51 0xb185817585b4b5a4b1a4b584849384328271b4a0b49098baa8b9a0b9a9b6b0a6b186b086b1a5a674a732987186718571a821b690a96097609460b0a6a6749764a754a154a054b0839163a2539043b3a28672637260727642a342714261427042542143214021) = box21891_14_gram22_run32 :=
  run_from_eq row21891Orientation.signs 32 19 0xb185817585b4b5a4b1a4b584849384328271b4a0b49098baa8b9a0b9a9b6b0a6b186b086b1a5a674a732987186718571a821b690a96097609460b0a6a6749764a754a154a054b0839163a2539043b3a28672637260727642a342714261427042542143214021 box21891_14_gram22_run0_eq (box21891_14_gram22_run32_eq)

def box21891_14_gram22 : Tree 12 := .close 51 0xb185817585b4b5a4b1a4b584849384328271b4a0b49098baa8b9a0b9a9b6b0a6b186b086b1a5a674a732987186718571a821b690a96097609460b0a6a6749764a754a154a054b0839163a2539043b3a28672637260727642a342714261427042542143214021
private theorem box21891_14_gram22_checked : box21891_14_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box21891_14_gram22_run (by decide +kernel)

private def box21891_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram21_right.bind (run row21891Orientation.signs 32 0x85b4b5a4b58484938432827194b0b4a0b490946098baa8b9a0b9a9b6b0a6b086987186718571a821b690a9609760b0a6b065a6749764a754a154a054b08391439043b3a286726572607276426542714261427042542143214021))).map Grid.toRows)
private def box21891_14_gram23_run0 : Option (Grid 12) := box21891_14_gram23_run0Rows.map Grid.ofRows
private theorem box21891_14_gram23_run0_eq : (box21891_14_gram21_right.bind (run row21891Orientation.signs 32 0x85b4b5a4b58484938432827194b0b4a0b490946098baa8b9a0b9a9b6b0a6b086987186718571a821b690a9609760b0a6b065a6749764a754a154a054b08391439043b3a286726572607276426542714261427042542143214021)) = box21891_14_gram23_run0 := by decide +kernel

private def box21891_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram23_run0.bind (run row21891Orientation.signs 13 0x85b4b5a4b58484938432827194b0b4a0b490946098baa8b9a0b9))).map Grid.toRows)
private def box21891_14_gram23_run32 : Option (Grid 12) := box21891_14_gram23_run32Rows.map Grid.ofRows
private theorem box21891_14_gram23_run32_eq : (box21891_14_gram23_run0.bind (run row21891Orientation.signs 13 0x85b4b5a4b58484938432827194b0b4a0b490946098baa8b9a0b9)) = box21891_14_gram23_run32 := by decide +kernel

private theorem box21891_14_gram23_run : box21891_14_gram21_right.bind (run row21891Orientation.signs 45 0x85b4b5a4b58484938432827194b0b4a0b490946098baa8b9a0b9a9b6b0a6b086987186718571a821b690a9609760b0a6b065a6749764a754a154a054b08391439043b3a286726572607276426542714261427042542143214021) = box21891_14_gram23_run32 :=
  run_from_eq row21891Orientation.signs 32 13 0x85b4b5a4b58484938432827194b0b4a0b490946098baa8b9a0b9a9b6b0a6b086987186718571a821b690a9609760b0a6b065a6749764a754a154a054b08391439043b3a286726572607276426542714261427042542143214021 box21891_14_gram23_run0_eq (box21891_14_gram23_run32_eq)

def box21891_14_gram23 : Tree 12 := .close 45 0x85b4b5a4b58484938432827194b0b4a0b490946098baa8b9a0b9a9b6b0a6b086987186718571a821b690a9609760b0a6b065a6749764a754a154a054b08391439043b3a286726572607276426542714261427042542143214021
private theorem box21891_14_gram23_checked : box21891_14_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box21891_14_gram23_run (by decide +kernel)

def box21891_14_gram21 : Tree 12 := .split 36 0xb6a9b2a6a674b283b3a2a7328271a940b5a6b2a6b283a253813280328271a9609460a354a05490436072a34271427042753281328271a34182315421732153214321502140213210 2 4 (-91609503148572) box21891_14_gram22 box21891_14_gram23
private theorem box21891_14_gram21_checked : box21891_14_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box21891_14_gram21_run box21891_14_gram21_left_eq box21891_14_gram21_right_eq box21891_14_gram22_checked box21891_14_gram23_checked

def box21891_14_gram17 : Tree 12 := .split 6 0x9460617260727642a0427042 1 2 (80171199045677) box21891_14_gram18 box21891_14_gram21
private theorem box21891_14_gram17_checked : box21891_14_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_14_gram17_run box21891_14_gram17_left_eq box21891_14_gram17_right_eq box21891_14_gram18_checked box21891_14_gram21_checked

def box21891_14_gram13 : Tree 12 := .split 5 0xa1425431432150213210 2 4 (-96442667832407) box21891_14_gram14 box21891_14_gram17
private theorem box21891_14_gram13_checked : box21891_14_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box21891_14_gram13_run box21891_14_gram13_left_eq box21891_14_gram13_right_eq box21891_14_gram14_checked box21891_14_gram17_checked

def box21891_14_gram11 : Tree 12 := .split 3 0xa240a051a142 1 2 (72571688768672) box21891_14_gram12 box21891_14_gram13
theorem box21891_14_gram11_checked : box21891_14_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box21891_14_gram11_run box21891_14_gram11_left_eq box21891_14_gram11_right_eq box21891_14_gram12_checked box21891_14_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
