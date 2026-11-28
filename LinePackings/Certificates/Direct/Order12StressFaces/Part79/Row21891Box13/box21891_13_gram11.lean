module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.Bounds

/-! # Gram checks for row 21891 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram10_left.bind (run row21891Orientation.signs 1 0x4372))).map Grid.toRows)
private def box21891_13_gram11_run0 : Option (Grid 12) := box21891_13_gram11_run0Rows.map Grid.ofRows
private theorem box21891_13_gram11_run0_eq : (box21891_13_gram10_left.bind (run row21891Orientation.signs 1 0x4372)) = box21891_13_gram11_run0 := by decide +kernel

private theorem box21891_13_gram11_run : box21891_13_gram10_left.bind (run row21891Orientation.signs 1 0x4372) = box21891_13_gram11_run0 :=
  box21891_13_gram11_run0_eq

private def box21891_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram11_run0 0 0 1 2 (71708405539838) false).map Grid.toRows)
private def box21891_13_gram11_left : Option (Grid 12) := box21891_13_gram11_leftRows.map Grid.ofRows
private theorem box21891_13_gram11_left_eq : splitChild? row21891Orientation.signs box21891_13_gram11_run0 0 0 1 2 (71708405539838) false = box21891_13_gram11_left := by decide +kernel

private def box21891_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram11_run0 0 0 1 2 (71708405539838) true).map Grid.toRows)
private def box21891_13_gram11_right : Option (Grid 12) := box21891_13_gram11_rightRows.map Grid.ofRows
private theorem box21891_13_gram11_right_eq : splitChild? row21891Orientation.signs box21891_13_gram11_run0 0 0 1 2 (71708405539838) true = box21891_13_gram11_right := by decide +kernel

private def box21891_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram11_left.bind (run row21891Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21891_13_gram12_run0 : Option (Grid 12) := box21891_13_gram12_run0Rows.map Grid.ofRows
private theorem box21891_13_gram12_run0_eq : (box21891_13_gram11_left.bind (run row21891Orientation.signs 2 0x10323251)) = box21891_13_gram12_run0 := by decide +kernel

private theorem box21891_13_gram12_run : box21891_13_gram11_left.bind (run row21891Orientation.signs 2 0x10323251) = box21891_13_gram12_run0 :=
  box21891_13_gram12_run0_eq

def box21891_13_gram12 : Tree 12 := .close 2 0x10323251
private theorem box21891_13_gram12_checked : box21891_13_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram12_run (by decide +kernel)

private def box21891_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram11_right.bind (run row21891Orientation.signs 8 0xa051a142543140315321432150213210))).map Grid.toRows)
private def box21891_13_gram13_run0 : Option (Grid 12) := box21891_13_gram13_run0Rows.map Grid.ofRows
private theorem box21891_13_gram13_run0_eq : (box21891_13_gram11_right.bind (run row21891Orientation.signs 8 0xa051a142543140315321432150213210)) = box21891_13_gram13_run0 := by decide +kernel

private theorem box21891_13_gram13_run : box21891_13_gram11_right.bind (run row21891Orientation.signs 8 0xa051a142543140315321432150213210) = box21891_13_gram13_run0 :=
  box21891_13_gram13_run0_eq

private def box21891_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram13_run0 0 0 2 4 (-96509098713246) false).map Grid.toRows)
private def box21891_13_gram13_left : Option (Grid 12) := box21891_13_gram13_leftRows.map Grid.ofRows
private theorem box21891_13_gram13_left_eq : splitChild? row21891Orientation.signs box21891_13_gram13_run0 0 0 2 4 (-96509098713246) false = box21891_13_gram13_left := by decide +kernel

private def box21891_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram13_run0 0 0 2 4 (-96509098713246) true).map Grid.toRows)
private def box21891_13_gram13_right : Option (Grid 12) := box21891_13_gram13_rightRows.map Grid.ofRows
private theorem box21891_13_gram13_right_eq : splitChild? row21891Orientation.signs box21891_13_gram13_run0 0 0 2 4 (-96509098713246) true = box21891_13_gram13_right := by decide +kernel

private def box21891_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram13_left.bind (run row21891Orientation.signs 19 0xb6a9a253a321a9409764a051a9609460617260727642a342a1427142a042704243214021a240))).map Grid.toRows)
private def box21891_13_gram14_run0 : Option (Grid 12) := box21891_13_gram14_run0Rows.map Grid.ofRows
private theorem box21891_13_gram14_run0_eq : (box21891_13_gram13_left.bind (run row21891Orientation.signs 19 0xb6a9a253a321a9409764a051a9609460617260727642a342a1427142a042704243214021a240)) = box21891_13_gram14_run0 := by decide +kernel

private theorem box21891_13_gram14_run : box21891_13_gram13_left.bind (run row21891Orientation.signs 19 0xb6a9a253a321a9409764a051a9609460617260727642a342a1427142a042704243214021a240) = box21891_13_gram14_run0 :=
  box21891_13_gram14_run0_eq

private def box21891_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram14_run0 0 0 1 2 (79316586079542) false).map Grid.toRows)
private def box21891_13_gram14_left : Option (Grid 12) := box21891_13_gram14_leftRows.map Grid.ofRows
private theorem box21891_13_gram14_left_eq : splitChild? row21891Orientation.signs box21891_13_gram14_run0 0 0 1 2 (79316586079542) false = box21891_13_gram14_left := by decide +kernel

private def box21891_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram14_run0 0 0 1 2 (79316586079542) true).map Grid.toRows)
private def box21891_13_gram14_right : Option (Grid 12) := box21891_13_gram14_rightRows.map Grid.ofRows
private theorem box21891_13_gram14_right_eq : splitChild? row21891Orientation.signs box21891_13_gram14_run0 0 0 1 2 (79316586079542) true = box21891_13_gram14_right := by decide +kernel

private def box21891_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram14_left.bind (run row21891Orientation.signs 32 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083b3a2a832a73281328032987186718271a321a94098baa8b9b6a9b2a6a6748693b283a2539143b3a263729762a832a7327532813298718271a051a3217321a9609760946092606540b2a6a6747164a754a1549163a25392439043637260726542a342734261427042a7327532813282715421a321732153214321502140213210))).map Grid.toRows)
private def box21891_13_gram15_run0 : Option (Grid 12) := box21891_13_gram15_run0Rows.map Grid.ofRows
private theorem box21891_13_gram15_run0_eq : (box21891_13_gram14_left.bind (run row21891Orientation.signs 32 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083b3a2a832a73281328032987186718271a321a94098baa8b9b6a9b2a6a6748693b283a2539143b3a263729762a832a7327532813298718271a051a3217321a9609760946092606540b2a6a6747164a754a1549163a25392439043637260726542a342734261427042a7327532813282715421a321732153214321502140213210)) = box21891_13_gram15_run0 := by decide +kernel

private def box21891_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram15_run0.bind (run row21891Orientation.signs 32 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083b3a2a832a73281328032987186718271a321a94098baa8b9b6a9b2a6a6748693b283a2539143b3a263729762a832a7327532813298718271a051a3217321a960))).map Grid.toRows)
private def box21891_13_gram15_run32 : Option (Grid 12) := box21891_13_gram15_run32Rows.map Grid.ofRows
private theorem box21891_13_gram15_run32_eq : (box21891_13_gram15_run0.bind (run row21891Orientation.signs 32 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083b3a2a832a73281328032987186718271a321a94098baa8b9b6a9b2a6a6748693b283a2539143b3a263729762a832a7327532813298718271a051a3217321a960)) = box21891_13_gram15_run32 := by decide +kernel

private def box21891_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram15_run32.bind (run row21891Orientation.signs 32 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083))).map Grid.toRows)
private def box21891_13_gram15_run64 : Option (Grid 12) := box21891_13_gram15_run64Rows.map Grid.ofRows
private theorem box21891_13_gram15_run64_eq : (box21891_13_gram15_run32.bind (run row21891Orientation.signs 32 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083)) = box21891_13_gram15_run64 := by decide +kernel

private def box21891_13_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram15_run64.bind (run row21891Orientation.signs 4 0x857686b5b68585b4))).map Grid.toRows)
private def box21891_13_gram15_run96 : Option (Grid 12) := box21891_13_gram15_run96Rows.map Grid.ofRows
private theorem box21891_13_gram15_run96_eq : (box21891_13_gram15_run64.bind (run row21891Orientation.signs 4 0x857686b5b68585b4)) = box21891_13_gram15_run96 := by decide +kernel

private theorem box21891_13_gram15_run : box21891_13_gram14_left.bind (run row21891Orientation.signs 100 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083b3a2a832a73281328032987186718271a321a94098baa8b9b6a9b2a6a6748693b283a2539143b3a263729762a832a7327532813298718271a051a3217321a9609760946092606540b2a6a6747164a754a1549163a25392439043637260726542a342734261427042a7327532813282715421a321732153214321502140213210) = box21891_13_gram15_run96 :=
  run_from_eq row21891Orientation.signs 32 68 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083b3a2a832a73281328032987186718271a321a94098baa8b9b6a9b2a6a6748693b283a2539143b3a263729762a832a7327532813298718271a051a3217321a9609760946092606540b2a6a6747164a754a1549163a25392439043637260726542a342734261427042a7327532813282715421a321732153214321502140213210 box21891_13_gram15_run0_eq (run_from_eq row21891Orientation.signs 32 36 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083b3a2a832a73281328032987186718271a321a94098baa8b9b6a9b2a6a6748693b283a2539143b3a263729762a832a7327532813298718271a051a3217321a960 box21891_13_gram15_run32_eq (run_from_eq row21891Orientation.signs 32 4 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083 box21891_13_gram15_run64_eq (box21891_13_gram15_run96_eq)))

def box21891_13_gram15 : Tree 12 := .close 100 0x857686b5b68585b4b5a48493b583b3a285328271b4a0b690b49098ba86baa9b6a8b6b2a6b0a6b0868693b283b3a284328132987186718271b69098baa8b9b2a6b0a6b086a674b083b3a2a832a73281328032987186718271a321a94098baa8b9b6a9b2a6a6748693b283a2539143b3a263729762a832a7327532813298718271a051a3217321a9609760946092606540b2a6a6747164a754a1549163a25392439043637260726542a342734261427042a7327532813282715421a321732153214321502140213210
private theorem box21891_13_gram15_checked : box21891_13_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram15_run (by decide +kernel)

private def box21891_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram14_right.bind (run row21891Orientation.signs 32 0xb0a8a8b6a0b680b6b0a6b0868671b690a86086bab0a6b086a6748693a7328132987186718271a821b690b0a6a67497648693b083a253b3a2a732813280328271a051a32197609460b2a6a6747164a7549163a25363726072a342a14261427042a73275328132827140315421a32173215321432150213210))).map Grid.toRows)
private def box21891_13_gram16_run0 : Option (Grid 12) := box21891_13_gram16_run0Rows.map Grid.ofRows
private theorem box21891_13_gram16_run0_eq : (box21891_13_gram14_right.bind (run row21891Orientation.signs 32 0xb0a8a8b6a0b680b6b0a6b0868671b690a86086bab0a6b086a6748693a7328132987186718271a821b690b0a6a67497648693b083a253b3a2a732813280328271a051a32197609460b2a6a6747164a7549163a25363726072a342a14261427042a73275328132827140315421a32173215321432150213210)) = box21891_13_gram16_run0 := by decide +kernel

private def box21891_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram16_run0.bind (run row21891Orientation.signs 28 0xb0a8a8b6a0b680b6b0a6b0868671b690a86086bab0a6b086a6748693a7328132987186718271a821b690b0a6a67497648693b083a253b3a2))).map Grid.toRows)
private def box21891_13_gram16_run32 : Option (Grid 12) := box21891_13_gram16_run32Rows.map Grid.ofRows
private theorem box21891_13_gram16_run32_eq : (box21891_13_gram16_run0.bind (run row21891Orientation.signs 28 0xb0a8a8b6a0b680b6b0a6b0868671b690a86086bab0a6b086a6748693a7328132987186718271a821b690b0a6a67497648693b083a253b3a2)) = box21891_13_gram16_run32 := by decide +kernel

private theorem box21891_13_gram16_run : box21891_13_gram14_right.bind (run row21891Orientation.signs 60 0xb0a8a8b6a0b680b6b0a6b0868671b690a86086bab0a6b086a6748693a7328132987186718271a821b690b0a6a67497648693b083a253b3a2a732813280328271a051a32197609460b2a6a6747164a7549163a25363726072a342a14261427042a73275328132827140315421a32173215321432150213210) = box21891_13_gram16_run32 :=
  run_from_eq row21891Orientation.signs 32 28 0xb0a8a8b6a0b680b6b0a6b0868671b690a86086bab0a6b086a6748693a7328132987186718271a821b690b0a6a67497648693b083a253b3a2a732813280328271a051a32197609460b2a6a6747164a7549163a25363726072a342a14261427042a73275328132827140315421a32173215321432150213210 box21891_13_gram16_run0_eq (box21891_13_gram16_run32_eq)

def box21891_13_gram16 : Tree 12 := .close 60 0xb0a8a8b6a0b680b6b0a6b0868671b690a86086bab0a6b086a6748693a7328132987186718271a821b690b0a6a67497648693b083a253b3a2a732813280328271a051a32197609460b2a6a6747164a7549163a25363726072a342a14261427042a73275328132827140315421a32173215321432150213210
private theorem box21891_13_gram16_checked : box21891_13_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box21891_13_gram16_run (by decide +kernel)

def box21891_13_gram14 : Tree 12 := .split 19 0xb6a9a253a321a9409764a051a9609460617260727642a342a1427142a042704243214021a240 1 2 (79316586079542) box21891_13_gram15 box21891_13_gram16
private theorem box21891_13_gram14_checked : box21891_13_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box21891_13_gram14_run box21891_13_gram14_left_eq box21891_13_gram14_right_eq box21891_13_gram15_checked box21891_13_gram16_checked

private def box21891_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram13_right.bind (run row21891Orientation.signs 10 0x946090439460617260727642a042704243214021))).map Grid.toRows)
private def box21891_13_gram17_run0 : Option (Grid 12) := box21891_13_gram17_run0Rows.map Grid.ofRows
private theorem box21891_13_gram17_run0_eq : (box21891_13_gram13_right.bind (run row21891Orientation.signs 10 0x946090439460617260727642a042704243214021)) = box21891_13_gram17_run0 := by decide +kernel

private theorem box21891_13_gram17_run : box21891_13_gram13_right.bind (run row21891Orientation.signs 10 0x946090439460617260727642a042704243214021) = box21891_13_gram17_run0 :=
  box21891_13_gram17_run0_eq

private def box21891_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram17_run0 0 0 1 2 (79316586079542) false).map Grid.toRows)
private def box21891_13_gram17_left : Option (Grid 12) := box21891_13_gram17_leftRows.map Grid.ofRows
private theorem box21891_13_gram17_left_eq : splitChild? row21891Orientation.signs box21891_13_gram17_run0 0 0 1 2 (79316586079542) false = box21891_13_gram17_left := by decide +kernel

private def box21891_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram17_run0 0 0 1 2 (79316586079542) true).map Grid.toRows)
private def box21891_13_gram17_right : Option (Grid 12) := box21891_13_gram17_rightRows.map Grid.ofRows
private theorem box21891_13_gram17_right_eq : splitChild? row21891Orientation.signs box21891_13_gram17_run0 0 0 1 2 (79316586079542) true = box21891_13_gram17_right := by decide +kernel

private def box21891_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram17_left.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9b586a895a9859875867585a386939583a382a83285328271b69098baa8b9b0a9a9b8b0a6b0658193b583b083a253a3829781987198baa8b9b6a9b5a9a9b8b398b0868693958391839871867198baa8b99183a83285328132803298718271a32198baa8b9a25386729762a832813298718271a321a940924098bab6a99764a253954391439762a832753281328271a321a9609460a640a2407164a354a154a054924390436542734263426142a341542173215321432140213210))).map Grid.toRows)
private def box21891_13_gram18_run0 : Option (Grid 12) := box21891_13_gram18_run0Rows.map Grid.ofRows
private theorem box21891_13_gram18_run0_eq : (box21891_13_gram17_left.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9b586a895a9859875867585a386939583a382a83285328271b69098baa8b9b0a9a9b8b0a6b0658193b583b083a253a3829781987198baa8b9b6a9b5a9a9b8b398b0868693958391839871867198baa8b99183a83285328132803298718271a32198baa8b9a25386729762a832813298718271a321a940924098bab6a99764a253954391439762a832753281328271a321a9609460a640a2407164a354a154a054924390436542734263426142a341542173215321432140213210)) = box21891_13_gram18_run0 := by decide +kernel

private def box21891_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram18_run0.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9b586a895a9859875867585a386939583a382a83285328271b69098baa8b9b0a9a9b8b0a6b0658193b583b083a253a3829781987198baa8b9b6a9b5a9a9b8b398b0868693958391839871867198baa8b99183a83285328132803298718271a32198baa8b9a25386729762a832813298718271a321a940924098ba))).map Grid.toRows)
private def box21891_13_gram18_run32 : Option (Grid 12) := box21891_13_gram18_run32Rows.map Grid.ofRows
private theorem box21891_13_gram18_run32_eq : (box21891_13_gram18_run0.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9b586a895a9859875867585a386939583a382a83285328271b69098baa8b9b0a9a9b8b0a6b0658193b583b083a253a3829781987198baa8b9b6a9b5a9a9b8b398b0868693958391839871867198baa8b99183a83285328132803298718271a32198baa8b9a25386729762a832813298718271a321a940924098ba)) = box21891_13_gram18_run32 := by decide +kernel

private def box21891_13_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram18_run32.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9b586a895a9859875867585a386939583a382a83285328271b69098baa8b9b0a9a9b8b0a6b0658193b583b083a253a3829781987198baa8b9b6a9))).map Grid.toRows)
private def box21891_13_gram18_run64 : Option (Grid 12) := box21891_13_gram18_run64Rows.map Grid.ofRows
private theorem box21891_13_gram18_run64_eq : (box21891_13_gram18_run32.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9b586a895a9859875867585a386939583a382a83285328271b69098baa8b9b0a9a9b8b0a6b0658193b583b083a253a3829781987198baa8b9b6a9)) = box21891_13_gram18_run64 := by decide +kernel

private theorem box21891_13_gram18_run : box21891_13_gram17_left.bind (run row21891Orientation.signs 96 0x85baa8b9b5a9b586a895a9859875867585a386939583a382a83285328271b69098baa8b9b0a9a9b8b0a6b0658193b583b083a253a3829781987198baa8b9b6a9b5a9a9b8b398b0868693958391839871867198baa8b99183a83285328132803298718271a32198baa8b9a25386729762a832813298718271a321a940924098bab6a99764a253954391439762a832753281328271a321a9609460a640a2407164a354a154a054924390436542734263426142a341542173215321432140213210) = box21891_13_gram18_run64 :=
  run_from_eq row21891Orientation.signs 32 64 0x85baa8b9b5a9b586a895a9859875867585a386939583a382a83285328271b69098baa8b9b0a9a9b8b0a6b0658193b583b083a253a3829781987198baa8b9b6a9b5a9a9b8b398b0868693958391839871867198baa8b99183a83285328132803298718271a32198baa8b9a25386729762a832813298718271a321a940924098bab6a99764a253954391439762a832753281328271a321a9609460a640a2407164a354a154a054924390436542734263426142a341542173215321432140213210 box21891_13_gram18_run0_eq (run_from_eq row21891Orientation.signs 32 32 0x85baa8b9b5a9b586a895a9859875867585a386939583a382a83285328271b69098baa8b9b0a9a9b8b0a6b0658193b583b083a253a3829781987198baa8b9b6a9b5a9a9b8b398b0868693958391839871867198baa8b99183a83285328132803298718271a32198baa8b9a25386729762a832813298718271a321a940924098ba box21891_13_gram18_run32_eq (box21891_13_gram18_run64_eq))

def box21891_13_gram18 : Tree 12 := .close 96 0x85baa8b9b5a9b586a895a9859875867585a386939583a382a83285328271b69098baa8b9b0a9a9b8b0a6b0658193b583b083a253a3829781987198baa8b9b6a9b5a9a9b8b398b0868693958391839871867198baa8b99183a83285328132803298718271a32198baa8b9a25386729762a832813298718271a321a940924098bab6a99764a253954391439762a832753281328271a321a9609460a640a2407164a354a154a054924390436542734263426142a341542173215321432140213210
private theorem box21891_13_gram18_checked : box21891_13_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram18_run (by decide +kernel)

private def box21891_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram17_right.bind (run row21891Orientation.signs 32 0xb283b3a2b283b3a281328032827181328271b283b3a281328271b6a9b2a6a73281328271a9409460b5a6a674a754a354a054b283a753a25392439043a34273427142753281328271a3415421732153214321502140213210))).map Grid.toRows)
private def box21891_13_gram19_run0 : Option (Grid 12) := box21891_13_gram19_run0Rows.map Grid.ofRows
private theorem box21891_13_gram19_run0_eq : (box21891_13_gram17_right.bind (run row21891Orientation.signs 32 0xb283b3a2b283b3a281328032827181328271b283b3a281328271b6a9b2a6a73281328271a9409460b5a6a674a754a354a054b283a753a25392439043a34273427142753281328271a3415421732153214321502140213210)) = box21891_13_gram19_run0 := by decide +kernel

private def box21891_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram19_run0.bind (run row21891Orientation.signs 12 0xb283b3a2b283b3a281328032827181328271b283b3a28132))).map Grid.toRows)
private def box21891_13_gram19_run32 : Option (Grid 12) := box21891_13_gram19_run32Rows.map Grid.ofRows
private theorem box21891_13_gram19_run32_eq : (box21891_13_gram19_run0.bind (run row21891Orientation.signs 12 0xb283b3a2b283b3a281328032827181328271b283b3a28132)) = box21891_13_gram19_run32 := by decide +kernel

private theorem box21891_13_gram19_run : box21891_13_gram17_right.bind (run row21891Orientation.signs 44 0xb283b3a2b283b3a281328032827181328271b283b3a281328271b6a9b2a6a73281328271a9409460b5a6a674a754a354a054b283a753a25392439043a34273427142753281328271a3415421732153214321502140213210) = box21891_13_gram19_run32 :=
  run_from_eq row21891Orientation.signs 32 12 0xb283b3a2b283b3a281328032827181328271b283b3a281328271b6a9b2a6a73281328271a9409460b5a6a674a754a354a054b283a753a25392439043a34273427142753281328271a3415421732153214321502140213210 box21891_13_gram19_run0_eq (box21891_13_gram19_run32_eq)

private def box21891_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram19_run32 0 0 2 4 (-91592898241038) false).map Grid.toRows)
private def box21891_13_gram19_left : Option (Grid 12) := box21891_13_gram19_leftRows.map Grid.ofRows
private theorem box21891_13_gram19_left_eq : splitChild? row21891Orientation.signs box21891_13_gram19_run32 0 0 2 4 (-91592898241038) false = box21891_13_gram19_left := by decide +kernel

private def box21891_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram19_run32 0 0 2 4 (-91592898241038) true).map Grid.toRows)
private def box21891_13_gram19_right : Option (Grid 12) := box21891_13_gram19_rightRows.map Grid.ofRows
private theorem box21891_13_gram19_right_eq : splitChild? row21891Orientation.signs box21891_13_gram19_run32 0 0 2 4 (-91592898241038) true = box21891_13_gram19_right := by decide +kernel

private def box21891_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram19_left.bind (run row21891Orientation.signs 32 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a674a73298718671a821b690a9609760b0a6a6747164a754a154a054b0839163a2539043b3a286726372607297627642a3427342a142614270425421432140219240))).map Grid.toRows)
private def box21891_13_gram20_run0 : Option (Grid 12) := box21891_13_gram20_run0Rows.map Grid.ofRows
private theorem box21891_13_gram20_run0_eq : (box21891_13_gram19_left.bind (run row21891Orientation.signs 32 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a674a73298718671a821b690a9609760b0a6a6747164a754a154a054b0839163a2539043b3a286726372607297627642a3427342a142614270425421432140219240)) = box21891_13_gram20_run0 := by decide +kernel

private def box21891_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram20_run0.bind (run row21891Orientation.signs 10 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a674))).map Grid.toRows)
private def box21891_13_gram20_run32 : Option (Grid 12) := box21891_13_gram20_run32Rows.map Grid.ofRows
private theorem box21891_13_gram20_run32_eq : (box21891_13_gram20_run0.bind (run row21891Orientation.signs 10 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a674)) = box21891_13_gram20_run32 := by decide +kernel

private theorem box21891_13_gram20_run : box21891_13_gram19_left.bind (run row21891Orientation.signs 42 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a674a73298718671a821b690a9609760b0a6a6747164a754a154a054b0839163a2539043b3a286726372607297627642a3427342a142614270425421432140219240) = box21891_13_gram20_run32 :=
  run_from_eq row21891Orientation.signs 32 10 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a674a73298718671a821b690a9609760b0a6a6747164a754a154a054b0839163a2539043b3a286726372607297627642a3427342a142614270425421432140219240 box21891_13_gram20_run0_eq (box21891_13_gram20_run32_eq)

def box21891_13_gram20 : Tree 12 := .close 42 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a674a73298718671a821b690a9609760b0a6a6747164a754a154a054b0839163a2539043b3a286726372607297627642a3427342a142614270425421432140219240
private theorem box21891_13_gram20_checked : box21891_13_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram20_run (by decide +kernel)

private def box21891_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram19_right.bind (run row21891Orientation.signs 27 0xb4a0b490946090baa0b9b0a6b0868671b690a960b0a6b065a674a054b083904386726572607276426542714261427042542143214021))).map Grid.toRows)
private def box21891_13_gram21_run0 : Option (Grid 12) := box21891_13_gram21_run0Rows.map Grid.ofRows
private theorem box21891_13_gram21_run0_eq : (box21891_13_gram19_right.bind (run row21891Orientation.signs 27 0xb4a0b490946090baa0b9b0a6b0868671b690a960b0a6b065a674a054b083904386726572607276426542714261427042542143214021)) = box21891_13_gram21_run0 := by decide +kernel

private theorem box21891_13_gram21_run : box21891_13_gram19_right.bind (run row21891Orientation.signs 27 0xb4a0b490946090baa0b9b0a6b0868671b690a960b0a6b065a674a054b083904386726572607276426542714261427042542143214021) = box21891_13_gram21_run0 :=
  box21891_13_gram21_run0_eq

def box21891_13_gram21 : Tree 12 := .close 27 0xb4a0b490946090baa0b9b0a6b0868671b690a960b0a6b065a674a054b083904386726572607276426542714261427042542143214021
private theorem box21891_13_gram21_checked : box21891_13_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box21891_13_gram21_run (by decide +kernel)

def box21891_13_gram19 : Tree 12 := .split 44 0xb283b3a2b283b3a281328032827181328271b283b3a281328271b6a9b2a6a73281328271a9409460b5a6a674a754a354a054b283a753a25392439043a34273427142753281328271a3415421732153214321502140213210 2 4 (-91592898241038) box21891_13_gram20 box21891_13_gram21
private theorem box21891_13_gram19_checked : box21891_13_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram19_run box21891_13_gram19_left_eq box21891_13_gram19_right_eq box21891_13_gram20_checked box21891_13_gram21_checked

def box21891_13_gram17 : Tree 12 := .split 10 0x946090439460617260727642a042704243214021 1 2 (79316586079542) box21891_13_gram18 box21891_13_gram19
private theorem box21891_13_gram17_checked : box21891_13_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram17_run box21891_13_gram17_left_eq box21891_13_gram17_right_eq box21891_13_gram18_checked box21891_13_gram19_checked

def box21891_13_gram13 : Tree 12 := .split 8 0xa051a142543140315321432150213210 2 4 (-96509098713246) box21891_13_gram14 box21891_13_gram17
private theorem box21891_13_gram13_checked : box21891_13_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram13_run box21891_13_gram13_left_eq box21891_13_gram13_right_eq box21891_13_gram14_checked box21891_13_gram17_checked

def box21891_13_gram11 : Tree 12 := .split 1 0x4372 1 2 (71708405539838) box21891_13_gram12 box21891_13_gram13
theorem box21891_13_gram11_checked : box21891_13_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box21891_13_gram11_run box21891_13_gram11_left_eq box21891_13_gram11_right_eq box21891_13_gram12_checked box21891_13_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
