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
private def box21891_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram10_right.bind (run row21891Orientation.signs 3 0x764254314321))).map Grid.toRows)
private def box21891_14_gram24_run0 : Option (Grid 12) := box21891_14_gram24_run0Rows.map Grid.ofRows
private theorem box21891_14_gram24_run0_eq : (box21891_14_gram10_right.bind (run row21891Orientation.signs 3 0x764254314321)) = box21891_14_gram24_run0 := by decide +kernel

private theorem box21891_14_gram24_run : box21891_14_gram10_right.bind (run row21891Orientation.signs 3 0x764254314321) = box21891_14_gram24_run0 :=
  box21891_14_gram24_run0_eq

private def box21891_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram24_run0 0 0 1 2 (72571688768672) false).map Grid.toRows)
private def box21891_14_gram24_left : Option (Grid 12) := box21891_14_gram24_leftRows.map Grid.ofRows
private theorem box21891_14_gram24_left_eq : splitChild? row21891Orientation.signs box21891_14_gram24_run0 0 0 1 2 (72571688768672) false = box21891_14_gram24_left := by decide +kernel

private def box21891_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram24_run0 0 0 1 2 (72571688768672) true).map Grid.toRows)
private def box21891_14_gram24_right : Option (Grid 12) := box21891_14_gram24_rightRows.map Grid.ofRows
private theorem box21891_14_gram24_right_eq : splitChild? row21891Orientation.signs box21891_14_gram24_run0 0 0 1 2 (72571688768672) true = box21891_14_gram24_right := by decide +kernel

private def box21891_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram24_left.bind (run row21891Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21891_14_gram25_run0 : Option (Grid 12) := box21891_14_gram25_run0Rows.map Grid.ofRows
private theorem box21891_14_gram25_run0_eq : (box21891_14_gram24_left.bind (run row21891Orientation.signs 2 0x10323251)) = box21891_14_gram25_run0 := by decide +kernel

private theorem box21891_14_gram25_run : box21891_14_gram24_left.bind (run row21891Orientation.signs 2 0x10323251) = box21891_14_gram25_run0 :=
  box21891_14_gram25_run0_eq

def box21891_14_gram25 : Tree 12 := .close 2 0x10323251
private theorem box21891_14_gram25_checked : box21891_14_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box21891_14_gram25_run (by decide +kernel)

private def box21891_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram24_right.bind (run row21891Orientation.signs 3 0x6172a3415021))).map Grid.toRows)
private def box21891_14_gram26_run0 : Option (Grid 12) := box21891_14_gram26_run0Rows.map Grid.ofRows
private theorem box21891_14_gram26_run0_eq : (box21891_14_gram24_right.bind (run row21891Orientation.signs 3 0x6172a3415021)) = box21891_14_gram26_run0 := by decide +kernel

private theorem box21891_14_gram26_run : box21891_14_gram24_right.bind (run row21891Orientation.signs 3 0x6172a3415021) = box21891_14_gram26_run0 :=
  box21891_14_gram26_run0_eq

private def box21891_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram26_run0 0 0 2 4 (-77110009097065) false).map Grid.toRows)
private def box21891_14_gram26_left : Option (Grid 12) := box21891_14_gram26_leftRows.map Grid.ofRows
private theorem box21891_14_gram26_left_eq : splitChild? row21891Orientation.signs box21891_14_gram26_run0 0 0 2 4 (-77110009097065) false = box21891_14_gram26_left := by decide +kernel

private def box21891_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram26_run0 0 0 2 4 (-77110009097065) true).map Grid.toRows)
private def box21891_14_gram26_right : Option (Grid 12) := box21891_14_gram26_rightRows.map Grid.ofRows
private theorem box21891_14_gram26_right_eq : splitChild? row21891Orientation.signs box21891_14_gram26_run0 0 0 2 4 (-77110009097065) true = box21891_14_gram26_right := by decide +kernel

private def box21891_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram26_left.bind (run row21891Orientation.signs 12 0x946090439460a05160727642a1427142a042704243214021))).map Grid.toRows)
private def box21891_14_gram27_run0 : Option (Grid 12) := box21891_14_gram27_run0Rows.map Grid.ofRows
private theorem box21891_14_gram27_run0_eq : (box21891_14_gram26_left.bind (run row21891Orientation.signs 12 0x946090439460a05160727642a1427142a042704243214021)) = box21891_14_gram27_run0 := by decide +kernel

private theorem box21891_14_gram27_run : box21891_14_gram26_left.bind (run row21891Orientation.signs 12 0x946090439460a05160727642a1427142a042704243214021) = box21891_14_gram27_run0 :=
  box21891_14_gram27_run0_eq

private def box21891_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram27_run0 0 0 1 2 (80171199045677) false).map Grid.toRows)
private def box21891_14_gram27_left : Option (Grid 12) := box21891_14_gram27_leftRows.map Grid.ofRows
private theorem box21891_14_gram27_left_eq : splitChild? row21891Orientation.signs box21891_14_gram27_run0 0 0 1 2 (80171199045677) false = box21891_14_gram27_left := by decide +kernel

private def box21891_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram27_run0 0 0 1 2 (80171199045677) true).map Grid.toRows)
private def box21891_14_gram27_right : Option (Grid 12) := box21891_14_gram27_rightRows.map Grid.ofRows
private theorem box21891_14_gram27_right_eq : splitChild? row21891Orientation.signs box21891_14_gram27_run0 0 0 1 2 (80171199045677) true = box21891_14_gram27_right := by decide +kernel

private def box21891_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram27_left.bind (run row21891Orientation.signs 32 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283b083b3a2987186718271b6909460a94098bab065b583b283b083924391439043b3a297628532813280328271a821a3219460a940a640a2409240b6a9b28392439043b3a2753281328271a05165419460a940a240b296a354a154a054b2839243904386726372a342734271426142813282714051542173215321432150213210))).map Grid.toRows)
private def box21891_14_gram28_run0 : Option (Grid 12) := box21891_14_gram28_run0Rows.map Grid.ofRows
private theorem box21891_14_gram28_run0_eq : (box21891_14_gram27_left.bind (run row21891Orientation.signs 32 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283b083b3a2987186718271b6909460a94098bab065b583b283b083924391439043b3a297628532813280328271a821a3219460a940a640a2409240b6a9b28392439043b3a2753281328271a05165419460a940a240b296a354a154a054b2839243904386726372a342734271426142813282714051542173215321432150213210)) = box21891_14_gram28_run0 := by decide +kernel

private def box21891_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram28_run0.bind (run row21891Orientation.signs 32 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283b083b3a2987186718271b6909460a94098bab065b583b283b083924391439043b3a297628532813280328271a821a3219460a940a640a2409240b6a9b2839243))).map Grid.toRows)
private def box21891_14_gram28_run32 : Option (Grid 12) := box21891_14_gram28_run32Rows.map Grid.ofRows
private theorem box21891_14_gram28_run32_eq : (box21891_14_gram28_run0.bind (run row21891Orientation.signs 32 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283b083b3a2987186718271b6909460a94098bab065b583b283b083924391439043b3a297628532813280328271a821a3219460a940a640a2409240b6a9b2839243)) = box21891_14_gram28_run32 := by decide +kernel

private def box21891_14_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram28_run32.bind (run row21891Orientation.signs 32 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283))).map Grid.toRows)
private def box21891_14_gram28_run64 : Option (Grid 12) := box21891_14_gram28_run64Rows.map Grid.ofRows
private theorem box21891_14_gram28_run64_eq : (box21891_14_gram28_run32.bind (run row21891Orientation.signs 32 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283)) = box21891_14_gram28_run64 := by decide +kernel

private def box21891_14_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram28_run64.bind (run row21891Orientation.signs 13 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6))).map Grid.toRows)
private def box21891_14_gram28_run96 : Option (Grid 12) := box21891_14_gram28_run96Rows.map Grid.ofRows
private theorem box21891_14_gram28_run96_eq : (box21891_14_gram28_run64.bind (run row21891Orientation.signs 13 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6)) = box21891_14_gram28_run96 := by decide +kernel

private theorem box21891_14_gram28_run : box21891_14_gram27_left.bind (run row21891Orientation.signs 109 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283b083b3a2987186718271b6909460a94098bab065b583b283b083924391439043b3a297628532813280328271a821a3219460a940a640a2409240b6a9b28392439043b3a2753281328271a05165419460a940a240b296a354a154a054b2839243904386726372a342734271426142813282714051542173215321432150213210) = box21891_14_gram28_run96 :=
  run_from_eq row21891Orientation.signs 32 77 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283b083b3a2987186718271b6909460a94098bab065b583b283b083924391439043b3a297628532813280328271a821a3219460a940a640a2409240b6a9b28392439043b3a2753281328271a05165419460a940a240b296a354a154a054b2839243904386726372a342734271426142813282714051542173215321432150213210 box21891_14_gram28_run0_eq (run_from_eq row21891Orientation.signs 32 45 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283b083b3a2987186718271b6909460a94098bab065b583b283b083924391439043b3a297628532813280328271a821a3219460a940a640a2409240b6a9b2839243 box21891_14_gram28_run32_eq (run_from_eq row21891Orientation.signs 32 13 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283 box21891_14_gram28_run64_eq (box21891_14_gram28_run96_eq)))

def box21891_14_gram28 : Tree 12 := .close 109 0xb096b6858675b5a4b0a4b583b4a0b490946085baa0b9a9b6a8b6b5a6b0a6b0868693b583a83298718671b69098baa3b9a9b6a8b6b3a6b0a6b08391439043b3a2976285328132a821b690a9409240a8b9b0a6b2968675b065b283b083b3a2987186718271b6909460a94098bab065b583b283b083924391439043b3a297628532813280328271a821a3219460a940a640a2409240b6a9b28392439043b3a2753281328271a05165419460a940a240b296a354a154a054b2839243904386726372a342734271426142813282714051542173215321432150213210
private theorem box21891_14_gram28_checked : box21891_14_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box21891_14_gram28_run (by decide +kernel)

private def box21891_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram27_right.bind (run row21891Orientation.signs 32 0x65a865b7a8b685b686b5b78585b4b7a4b5a48493b583b781a851b321b4a0b690b4909860a640b24085baa8b6a0b6b1a6b0a6b586b186b086b5a4b1a4b690b490b460b0a6b086b690b0a6b690b083b3a2803286718271b283b3a2867281328271a821a640a240b6a9b283b3a28432813285718271a751a251a0519460b296a354a154b283924390436542a342714261427532813282715421732153214321502140213210))).map Grid.toRows)
private def box21891_14_gram29_run0 : Option (Grid 12) := box21891_14_gram29_run0Rows.map Grid.ofRows
private theorem box21891_14_gram29_run0_eq : (box21891_14_gram27_right.bind (run row21891Orientation.signs 32 0x65a865b7a8b685b686b5b78585b4b7a4b5a48493b583b781a851b321b4a0b690b4909860a640b24085baa8b6a0b6b1a6b0a6b586b186b086b5a4b1a4b690b490b460b0a6b086b690b0a6b690b083b3a2803286718271b283b3a2867281328271a821a640a240b6a9b283b3a28432813285718271a751a251a0519460b296a354a154b283924390436542a342714261427532813282715421732153214321502140213210)) = box21891_14_gram29_run0 := by decide +kernel

private def box21891_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram29_run0.bind (run row21891Orientation.signs 32 0x65a865b7a8b685b686b5b78585b4b7a4b5a48493b583b781a851b321b4a0b690b4909860a640b24085baa8b6a0b6b1a6b0a6b586b186b086b5a4b1a4b690b490b460b0a6b086b690b0a6b690b083b3a2803286718271b283b3a2867281328271a821a640))).map Grid.toRows)
private def box21891_14_gram29_run32 : Option (Grid 12) := box21891_14_gram29_run32Rows.map Grid.ofRows
private theorem box21891_14_gram29_run32_eq : (box21891_14_gram29_run0.bind (run row21891Orientation.signs 32 0x65a865b7a8b685b686b5b78585b4b7a4b5a48493b583b781a851b321b4a0b690b4909860a640b24085baa8b6a0b6b1a6b0a6b586b186b086b5a4b1a4b690b490b460b0a6b086b690b0a6b690b083b3a2803286718271b283b3a2867281328271a821a640)) = box21891_14_gram29_run32 := by decide +kernel

private def box21891_14_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram29_run32.bind (run row21891Orientation.signs 18 0x65a865b7a8b685b686b5b78585b4b7a4b5a48493b583b781a851b321b4a0b690b4909860))).map Grid.toRows)
private def box21891_14_gram29_run64 : Option (Grid 12) := box21891_14_gram29_run64Rows.map Grid.ofRows
private theorem box21891_14_gram29_run64_eq : (box21891_14_gram29_run32.bind (run row21891Orientation.signs 18 0x65a865b7a8b685b686b5b78585b4b7a4b5a48493b583b781a851b321b4a0b690b4909860)) = box21891_14_gram29_run64 := by decide +kernel

private theorem box21891_14_gram29_run : box21891_14_gram27_right.bind (run row21891Orientation.signs 82 0x65a865b7a8b685b686b5b78585b4b7a4b5a48493b583b781a851b321b4a0b690b4909860a640b24085baa8b6a0b6b1a6b0a6b586b186b086b5a4b1a4b690b490b460b0a6b086b690b0a6b690b083b3a2803286718271b283b3a2867281328271a821a640a240b6a9b283b3a28432813285718271a751a251a0519460b296a354a154b283924390436542a342714261427532813282715421732153214321502140213210) = box21891_14_gram29_run64 :=
  run_from_eq row21891Orientation.signs 32 50 0x65a865b7a8b685b686b5b78585b4b7a4b5a48493b583b781a851b321b4a0b690b4909860a640b24085baa8b6a0b6b1a6b0a6b586b186b086b5a4b1a4b690b490b460b0a6b086b690b0a6b690b083b3a2803286718271b283b3a2867281328271a821a640a240b6a9b283b3a28432813285718271a751a251a0519460b296a354a154b283924390436542a342714261427532813282715421732153214321502140213210 box21891_14_gram29_run0_eq (run_from_eq row21891Orientation.signs 32 18 0x65a865b7a8b685b686b5b78585b4b7a4b5a48493b583b781a851b321b4a0b690b4909860a640b24085baa8b6a0b6b1a6b0a6b586b186b086b5a4b1a4b690b490b460b0a6b086b690b0a6b690b083b3a2803286718271b283b3a2867281328271a821a640 box21891_14_gram29_run32_eq (box21891_14_gram29_run64_eq))

def box21891_14_gram29 : Tree 12 := .close 82 0x65a865b7a8b685b686b5b78585b4b7a4b5a48493b583b781a851b321b4a0b690b4909860a640b24085baa8b6a0b6b1a6b0a6b586b186b086b5a4b1a4b690b490b460b0a6b086b690b0a6b690b083b3a2803286718271b283b3a2867281328271a821a640a240b6a9b283b3a28432813285718271a751a251a0519460b296a354a154b283924390436542a342714261427532813282715421732153214321502140213210
private theorem box21891_14_gram29_checked : box21891_14_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box21891_14_gram29_run (by decide +kernel)

def box21891_14_gram27 : Tree 12 := .split 12 0x946090439460a05160727642a1427142a042704243214021 1 2 (80171199045677) box21891_14_gram28 box21891_14_gram29
private theorem box21891_14_gram27_checked : box21891_14_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box21891_14_gram27_run box21891_14_gram27_left_eq box21891_14_gram27_right_eq box21891_14_gram28_checked box21891_14_gram29_checked

private def box21891_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram26_right.bind (run row21891Orientation.signs 16 0x9460b6a9a9409043a05194607164a154607276426142a0427042405154214321))).map Grid.toRows)
private def box21891_14_gram30_run0 : Option (Grid 12) := box21891_14_gram30_run0Rows.map Grid.ofRows
private theorem box21891_14_gram30_run0_eq : (box21891_14_gram26_right.bind (run row21891Orientation.signs 16 0x9460b6a9a9409043a05194607164a154607276426142a0427042405154214321)) = box21891_14_gram30_run0 := by decide +kernel

private theorem box21891_14_gram30_run : box21891_14_gram26_right.bind (run row21891Orientation.signs 16 0x9460b6a9a9409043a05194607164a154607276426142a0427042405154214321) = box21891_14_gram30_run0 :=
  box21891_14_gram30_run0_eq

private def box21891_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram30_run0 0 0 1 2 (80171199045677) false).map Grid.toRows)
private def box21891_14_gram30_left : Option (Grid 12) := box21891_14_gram30_leftRows.map Grid.ofRows
private theorem box21891_14_gram30_left_eq : splitChild? row21891Orientation.signs box21891_14_gram30_run0 0 0 1 2 (80171199045677) false = box21891_14_gram30_left := by decide +kernel

private def box21891_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram30_run0 0 0 1 2 (80171199045677) true).map Grid.toRows)
private def box21891_14_gram30_right : Option (Grid 12) := box21891_14_gram30_rightRows.map Grid.ofRows
private theorem box21891_14_gram30_right_eq : splitChild? row21891Orientation.signs box21891_14_gram30_run0 0 0 1 2 (80171199045677) true = box21891_14_gram30_right := by decide +kernel

private def box21891_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram30_left.bind (run row21891Orientation.signs 32 0xa283a253a382a352a250a240a0b9a9b6a8b6b0868671b690a940b0a9b0a68675b065b0839043b3a2b6909460a940a640a240b065b583b283b0839043b3a285327532813280328271a0516541a3219460a240b2967164a354a154a054b28392439043607261427042813282714051542173215321432150213210))).map Grid.toRows)
private def box21891_14_gram31_run0 : Option (Grid 12) := box21891_14_gram31_run0Rows.map Grid.ofRows
private theorem box21891_14_gram31_run0_eq : (box21891_14_gram30_left.bind (run row21891Orientation.signs 32 0xa283a253a382a352a250a240a0b9a9b6a8b6b0868671b690a940b0a9b0a68675b065b0839043b3a2b6909460a940a640a240b065b583b283b0839043b3a285327532813280328271a0516541a3219460a240b2967164a354a154a054b28392439043607261427042813282714051542173215321432150213210)) = box21891_14_gram31_run0 := by decide +kernel

private def box21891_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram31_run0.bind (run row21891Orientation.signs 29 0xa283a253a382a352a250a240a0b9a9b6a8b6b0868671b690a940b0a9b0a68675b065b0839043b3a2b6909460a940a640a240b065b583b283b083))).map Grid.toRows)
private def box21891_14_gram31_run32 : Option (Grid 12) := box21891_14_gram31_run32Rows.map Grid.ofRows
private theorem box21891_14_gram31_run32_eq : (box21891_14_gram31_run0.bind (run row21891Orientation.signs 29 0xa283a253a382a352a250a240a0b9a9b6a8b6b0868671b690a940b0a9b0a68675b065b0839043b3a2b6909460a940a640a240b065b583b283b083)) = box21891_14_gram31_run32 := by decide +kernel

private theorem box21891_14_gram31_run : box21891_14_gram30_left.bind (run row21891Orientation.signs 61 0xa283a253a382a352a250a240a0b9a9b6a8b6b0868671b690a940b0a9b0a68675b065b0839043b3a2b6909460a940a640a240b065b583b283b0839043b3a285327532813280328271a0516541a3219460a240b2967164a354a154a054b28392439043607261427042813282714051542173215321432150213210) = box21891_14_gram31_run32 :=
  run_from_eq row21891Orientation.signs 32 29 0xa283a253a382a352a250a240a0b9a9b6a8b6b0868671b690a940b0a9b0a68675b065b0839043b3a2b6909460a940a640a240b065b583b283b0839043b3a285327532813280328271a0516541a3219460a240b2967164a354a154a054b28392439043607261427042813282714051542173215321432150213210 box21891_14_gram31_run0_eq (box21891_14_gram31_run32_eq)

def box21891_14_gram31 : Tree 12 := .close 61 0xa283a253a382a352a250a240a0b9a9b6a8b6b0868671b690a940b0a9b0a68675b065b0839043b3a2b6909460a940a640a240b065b583b283b0839043b3a285327532813280328271a0516541a3219460a240b2967164a354a154a054b28392439043607261427042813282714051542173215321432150213210
private theorem box21891_14_gram31_checked : box21891_14_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box21891_14_gram31_run (by decide +kernel)

private def box21891_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram30_right.bind (run row21891Orientation.signs 32 0xa064a693a382a3526342a2514051a9b054a0a150a240a0b9a9b6a8b6b0a6b0868675853286718271b690a940a640a0b9b0a9b0a6b0868675b0839043b3a28532813286718271b6909460a940a640b283b0839043b3a28132803285718271a251a0519460b29686757164a354a154b28392439043637260726542a3426142704285327532813282714051542173215321432150213210))).map Grid.toRows)
private def box21891_14_gram32_run0 : Option (Grid 12) := box21891_14_gram32_run0Rows.map Grid.ofRows
private theorem box21891_14_gram32_run0_eq : (box21891_14_gram30_right.bind (run row21891Orientation.signs 32 0xa064a693a382a3526342a2514051a9b054a0a150a240a0b9a9b6a8b6b0a6b0868675853286718271b690a940a640a0b9b0a9b0a6b0868675b0839043b3a28532813286718271b6909460a940a640b283b0839043b3a28132803285718271a251a0519460b29686757164a354a154b28392439043637260726542a3426142704285327532813282714051542173215321432150213210)) = box21891_14_gram32_run0 := by decide +kernel

private def box21891_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram32_run0.bind (run row21891Orientation.signs 32 0xa064a693a382a3526342a2514051a9b054a0a150a240a0b9a9b6a8b6b0a6b0868675853286718271b690a940a640a0b9b0a9b0a6b0868675b0839043b3a28532813286718271b6909460a940a640b283b0839043b3a2))).map Grid.toRows)
private def box21891_14_gram32_run32 : Option (Grid 12) := box21891_14_gram32_run32Rows.map Grid.ofRows
private theorem box21891_14_gram32_run32_eq : (box21891_14_gram32_run0.bind (run row21891Orientation.signs 32 0xa064a693a382a3526342a2514051a9b054a0a150a240a0b9a9b6a8b6b0a6b0868675853286718271b690a940a640a0b9b0a9b0a6b0868675b0839043b3a28532813286718271b6909460a940a640b283b0839043b3a2)) = box21891_14_gram32_run32 := by decide +kernel

private def box21891_14_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram32_run32.bind (run row21891Orientation.signs 11 0xa064a693a382a3526342a2514051a9b054a0a150a240))).map Grid.toRows)
private def box21891_14_gram32_run64 : Option (Grid 12) := box21891_14_gram32_run64Rows.map Grid.ofRows
private theorem box21891_14_gram32_run64_eq : (box21891_14_gram32_run32.bind (run row21891Orientation.signs 11 0xa064a693a382a3526342a2514051a9b054a0a150a240)) = box21891_14_gram32_run64 := by decide +kernel

private theorem box21891_14_gram32_run : box21891_14_gram30_right.bind (run row21891Orientation.signs 75 0xa064a693a382a3526342a2514051a9b054a0a150a240a0b9a9b6a8b6b0a6b0868675853286718271b690a940a640a0b9b0a9b0a6b0868675b0839043b3a28532813286718271b6909460a940a640b283b0839043b3a28132803285718271a251a0519460b29686757164a354a154b28392439043637260726542a3426142704285327532813282714051542173215321432150213210) = box21891_14_gram32_run64 :=
  run_from_eq row21891Orientation.signs 32 43 0xa064a693a382a3526342a2514051a9b054a0a150a240a0b9a9b6a8b6b0a6b0868675853286718271b690a940a640a0b9b0a9b0a6b0868675b0839043b3a28532813286718271b6909460a940a640b283b0839043b3a28132803285718271a251a0519460b29686757164a354a154b28392439043637260726542a3426142704285327532813282714051542173215321432150213210 box21891_14_gram32_run0_eq (run_from_eq row21891Orientation.signs 32 11 0xa064a693a382a3526342a2514051a9b054a0a150a240a0b9a9b6a8b6b0a6b0868675853286718271b690a940a640a0b9b0a9b0a6b0868675b0839043b3a28532813286718271b6909460a940a640b283b0839043b3a2 box21891_14_gram32_run32_eq (box21891_14_gram32_run64_eq))

def box21891_14_gram32 : Tree 12 := .close 75 0xa064a693a382a3526342a2514051a9b054a0a150a240a0b9a9b6a8b6b0a6b0868675853286718271b690a940a640a0b9b0a9b0a6b0868675b0839043b3a28532813286718271b6909460a940a640b283b0839043b3a28132803285718271a251a0519460b29686757164a354a154b28392439043637260726542a3426142704285327532813282714051542173215321432150213210
private theorem box21891_14_gram32_checked : box21891_14_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box21891_14_gram32_run (by decide +kernel)

def box21891_14_gram30 : Tree 12 := .split 16 0x9460b6a9a9409043a05194607164a154607276426142a0427042405154214321 1 2 (80171199045677) box21891_14_gram31 box21891_14_gram32
private theorem box21891_14_gram30_checked : box21891_14_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box21891_14_gram30_run box21891_14_gram30_left_eq box21891_14_gram30_right_eq box21891_14_gram31_checked box21891_14_gram32_checked

def box21891_14_gram26 : Tree 12 := .split 3 0x6172a3415021 2 4 (-77110009097065) box21891_14_gram27 box21891_14_gram30
private theorem box21891_14_gram26_checked : box21891_14_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box21891_14_gram26_run box21891_14_gram26_left_eq box21891_14_gram26_right_eq box21891_14_gram27_checked box21891_14_gram30_checked

def box21891_14_gram24 : Tree 12 := .split 3 0x764254314321 1 2 (72571688768672) box21891_14_gram25 box21891_14_gram26
theorem box21891_14_gram24_checked : box21891_14_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box21891_14_gram24_run box21891_14_gram24_left_eq box21891_14_gram24_right_eq box21891_14_gram25_checked box21891_14_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
