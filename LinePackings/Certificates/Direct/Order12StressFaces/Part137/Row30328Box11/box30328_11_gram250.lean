module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram238_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_11_gram250_run0 : Option (Grid 12) := box30328_11_gram250_run0Rows.map Grid.ofRows
private theorem box30328_11_gram250_run0_eq : (box30328_11_gram238_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_11_gram250_run0 := by decide +kernel

private theorem box30328_11_gram250_run : box30328_11_gram238_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_11_gram250_run0 :=
  box30328_11_gram250_run0_eq

private def box30328_11_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram250_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram250_left : Option (Grid 12) := box30328_11_gram250_leftRows.map Grid.ofRows
private theorem box30328_11_gram250_left_eq : splitChild? row30328Orientation.signs box30328_11_gram250_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram250_left := by decide +kernel

private def box30328_11_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram250_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram250_right : Option (Grid 12) := box30328_11_gram250_rightRows.map Grid.ofRows
private theorem box30328_11_gram250_right_eq : splitChild? row30328Orientation.signs box30328_11_gram250_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram250_right := by decide +kernel

private def box30328_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram250_left.bind (run row30328Orientation.signs 23 0x82b686706372607232708230a8b772b5a0b571a58073a853b0a287b0a1b0b2a0a0b5b0a5ba75b075537032707250))).map Grid.toRows)
private def box30328_11_gram251_run0 : Option (Grid 12) := box30328_11_gram251_run0Rows.map Grid.ofRows
private theorem box30328_11_gram251_run0_eq : (box30328_11_gram250_left.bind (run row30328Orientation.signs 23 0x82b686706372607232708230a8b772b5a0b571a58073a853b0a287b0a1b0b2a0a0b5b0a5ba75b075537032707250)) = box30328_11_gram251_run0 := by decide +kernel

private theorem box30328_11_gram251_run : box30328_11_gram250_left.bind (run row30328Orientation.signs 23 0x82b686706372607232708230a8b772b5a0b571a58073a853b0a287b0a1b0b2a0a0b5b0a5ba75b075537032707250) = box30328_11_gram251_run0 :=
  box30328_11_gram251_run0_eq

private def box30328_11_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram251_run0 0 0 0 5 (194349441713822) false).map Grid.toRows)
private def box30328_11_gram251_left : Option (Grid 12) := box30328_11_gram251_leftRows.map Grid.ofRows
private theorem box30328_11_gram251_left_eq : splitChild? row30328Orientation.signs box30328_11_gram251_run0 0 0 0 5 (194349441713822) false = box30328_11_gram251_left := by decide +kernel

private def box30328_11_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram251_run0 0 0 0 5 (194349441713822) true).map Grid.toRows)
private def box30328_11_gram251_right : Option (Grid 12) := box30328_11_gram251_rightRows.map Grid.ofRows
private theorem box30328_11_gram251_right_eq : splitChild? row30328Orientation.signs box30328_11_gram251_run0 0 0 0 5 (194349441713822) true = box30328_11_gram251_right := by decide +kernel

private def box30328_11_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram251_left.bind (run row30328Orientation.signs 32 0x65206587608776858765807387b08730652080736073805287b082a063b882b686738073a853805287b08730b31063b882b6a2b5b1a586738073b052805287b0a1b0b2a082a06370b310531063b8a2b5a0b5a853b3a2a37231726072b0528052b2a082a053703270725071502150))).map Grid.toRows)
private def box30328_11_gram252_run0 : Option (Grid 12) := box30328_11_gram252_run0Rows.map Grid.ofRows
private theorem box30328_11_gram252_run0_eq : (box30328_11_gram251_left.bind (run row30328Orientation.signs 32 0x65206587608776858765807387b08730652080736073805287b082a063b882b686738073a853805287b08730b31063b882b6a2b5b1a586738073b052805287b0a1b0b2a082a06370b310531063b8a2b5a0b5a853b3a2a37231726072b0528052b2a082a053703270725071502150)) = box30328_11_gram252_run0 := by decide +kernel

private def box30328_11_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram252_run0.bind (run row30328Orientation.signs 23 0x65206587608776858765807387b08730652080736073805287b082a063b882b686738073a853805287b08730b310))).map Grid.toRows)
private def box30328_11_gram252_run32 : Option (Grid 12) := box30328_11_gram252_run32Rows.map Grid.ofRows
private theorem box30328_11_gram252_run32_eq : (box30328_11_gram252_run0.bind (run row30328Orientation.signs 23 0x65206587608776858765807387b08730652080736073805287b082a063b882b686738073a853805287b08730b310)) = box30328_11_gram252_run32 := by decide +kernel

private theorem box30328_11_gram252_run : box30328_11_gram251_left.bind (run row30328Orientation.signs 55 0x65206587608776858765807387b08730652080736073805287b082a063b882b686738073a853805287b08730b31063b882b6a2b5b1a586738073b052805287b0a1b0b2a082a06370b310531063b8a2b5a0b5a853b3a2a37231726072b0528052b2a082a053703270725071502150) = box30328_11_gram252_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x65206587608776858765807387b08730652080736073805287b082a063b882b686738073a853805287b08730b31063b882b6a2b5b1a586738073b052805287b0a1b0b2a082a06370b310531063b8a2b5a0b5a853b3a2a37231726072b0528052b2a082a053703270725071502150 box30328_11_gram252_run0_eq (box30328_11_gram252_run32_eq)

def box30328_11_gram252 : Tree 12 := .close 55 0x65206587608776858765807387b08730652080736073805287b082a063b882b686738073a853805287b08730b31063b882b6a2b5b1a586738073b052805287b0a1b0b2a082a06370b310531063b8a2b5a0b5a853b3a2a37231726072b0528052b2a082a053703270725071502150
private theorem box30328_11_gram252_checked : box30328_11_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram251_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram252_run (by decide +kernel)

private def box30328_11_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram251_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram253_run0 : Option (Grid 12) := box30328_11_gram253_run0Rows.map Grid.ofRows
private theorem box30328_11_gram253_run0_eq : (box30328_11_gram251_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram253_run0 := by decide +kernel

private theorem box30328_11_gram253_run : box30328_11_gram251_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram253_run0 :=
  box30328_11_gram253_run0_eq

def box30328_11_gram253 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram253_checked : box30328_11_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram253_run (by decide +kernel)

def box30328_11_gram251 : Tree 12 := .split 23 0x82b686706372607232708230a8b772b5a0b571a58073a853b0a287b0a1b0b2a0a0b5b0a5ba75b075537032707250 0 5 (194349441713822) box30328_11_gram252 box30328_11_gram253
private theorem box30328_11_gram251_checked : box30328_11_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram250_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram251_run box30328_11_gram251_left_eq box30328_11_gram251_right_eq box30328_11_gram252_checked box30328_11_gram253_checked

private def box30328_11_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram250_right.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520312063b8b376a2b572b5a0b5b0a586756072b052b2a072a0637032706520a2b572b5a0b56072b052b2a072a072b5a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a065b7b3a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_11_gram254_run0 : Option (Grid 12) := box30328_11_gram254_run0Rows.map Grid.ofRows
private theorem box30328_11_gram254_run0_eq : (box30328_11_gram250_right.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520312063b8b376a2b572b5a0b5b0a586756072b052b2a072a0637032706520a2b572b5a0b56072b052b2a072a072b5a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a065b7b3a7b0a7a0b5b0a5ba75b075)) = box30328_11_gram254_run0 := by decide +kernel

private def box30328_11_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram254_run0.bind (run row30328Orientation.signs 25 0x63b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520312063b8b376a2b572b5a0b5b0a586756072b052))).map Grid.toRows)
private def box30328_11_gram254_run32 : Option (Grid 12) := box30328_11_gram254_run32Rows.map Grid.ofRows
private theorem box30328_11_gram254_run32_eq : (box30328_11_gram254_run0.bind (run row30328Orientation.signs 25 0x63b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520312063b8b376a2b572b5a0b5b0a586756072b052)) = box30328_11_gram254_run32 := by decide +kernel

private theorem box30328_11_gram254_run : box30328_11_gram250_right.bind (run row30328Orientation.signs 57 0x63b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520312063b8b376a2b572b5a0b5b0a586756072b052b2a072a0637032706520a2b572b5a0b56072b052b2a072a072b5a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a065b7b3a7b0a7a0b5b0a5ba75b075) = box30328_11_gram254_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x63b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520312063b8b376a2b572b5a0b5b0a586756072b052b2a072a0637032706520a2b572b5a0b56072b052b2a072a072b5a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a065b7b3a7b0a7a0b5b0a5ba75b075 box30328_11_gram254_run0_eq (box30328_11_gram254_run32_eq)

private def box30328_11_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram254_run32 0 0 0 5 (194349441713822) false).map Grid.toRows)
private def box30328_11_gram254_left : Option (Grid 12) := box30328_11_gram254_leftRows.map Grid.ofRows
private theorem box30328_11_gram254_left_eq : splitChild? row30328Orientation.signs box30328_11_gram254_run32 0 0 0 5 (194349441713822) false = box30328_11_gram254_left := by decide +kernel

private def box30328_11_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram254_run32 0 0 0 5 (194349441713822) true).map Grid.toRows)
private def box30328_11_gram254_right : Option (Grid 12) := box30328_11_gram254_rightRows.map Grid.ofRows
private theorem box30328_11_gram254_right_eq : splitChild? row30328Orientation.signs box30328_11_gram254_run32 0 0 0 5 (194349441713822) true = box30328_11_gram254_right := by decide +kernel

private def box30328_11_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram254_left.bind (run row30328Orientation.signs 32 0x63b886738073b31063b8b1a5a1758765637071306520b3105310b1a5a17531726072b052b2a072a032707130a2b5a0b571a5b0a586753172b052a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a072a0a2b572b5a0b5b1a571a5b0a5b052a1b0b2a0823071308073b052b2a032702150))).map Grid.toRows)
private def box30328_11_gram255_run0 : Option (Grid 12) := box30328_11_gram255_run0Rows.map Grid.ofRows
private theorem box30328_11_gram255_run0_eq : (box30328_11_gram254_left.bind (run row30328Orientation.signs 32 0x63b886738073b31063b8b1a5a1758765637071306520b3105310b1a5a17531726072b052b2a072a032707130a2b5a0b571a5b0a586753172b052a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a072a0a2b572b5a0b5b1a571a5b0a5b052a1b0b2a0823071308073b052b2a032702150)) = box30328_11_gram255_run0 := by decide +kernel

private def box30328_11_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram255_run0.bind (run row30328Orientation.signs 30 0x63b886738073b31063b8b1a5a1758765637071306520b3105310b1a5a17531726072b052b2a072a032707130a2b5a0b571a5b0a586753172b052a1b0))).map Grid.toRows)
private def box30328_11_gram255_run32 : Option (Grid 12) := box30328_11_gram255_run32Rows.map Grid.ofRows
private theorem box30328_11_gram255_run32_eq : (box30328_11_gram255_run0.bind (run row30328Orientation.signs 30 0x63b886738073b31063b8b1a5a1758765637071306520b3105310b1a5a17531726072b052b2a072a032707130a2b5a0b571a5b0a586753172b052a1b0)) = box30328_11_gram255_run32 := by decide +kernel

private theorem box30328_11_gram255_run : box30328_11_gram254_left.bind (run row30328Orientation.signs 62 0x63b886738073b31063b8b1a5a1758765637071306520b3105310b1a5a17531726072b052b2a072a032707130a2b5a0b571a5b0a586753172b052a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a072a0a2b572b5a0b5b1a571a5b0a5b052a1b0b2a0823071308073b052b2a032702150) = box30328_11_gram255_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x63b886738073b31063b8b1a5a1758765637071306520b3105310b1a5a17531726072b052b2a072a032707130a2b5a0b571a5b0a586753172b052a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a072a0a2b572b5a0b5b1a571a5b0a5b052a1b0b2a0823071308073b052b2a032702150 box30328_11_gram255_run0_eq (box30328_11_gram255_run32_eq)

private def box30328_11_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram255_run32 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram255_left : Option (Grid 12) := box30328_11_gram255_leftRows.map Grid.ofRows
private theorem box30328_11_gram255_left_eq : splitChild? row30328Orientation.signs box30328_11_gram255_run32 0 0 0 7 (101108986783525) false = box30328_11_gram255_left := by decide +kernel

private def box30328_11_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram255_run32 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram255_right : Option (Grid 12) := box30328_11_gram255_rightRows.map Grid.ofRows
private theorem box30328_11_gram255_right_eq : splitChild? row30328Orientation.signs box30328_11_gram255_run32 0 0 0 7 (101108986783525) true = box30328_11_gram255_right := by decide +kernel

private def box30328_11_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram255_left.bind (run row30328Orientation.signs 20 0x8562853282b6658386738753825382a0637053103210a8b78765a8536572a072607272a031707130))).map Grid.toRows)
private def box30328_11_gram256_run0 : Option (Grid 12) := box30328_11_gram256_run0Rows.map Grid.ofRows
private theorem box30328_11_gram256_run0_eq : (box30328_11_gram255_left.bind (run row30328Orientation.signs 20 0x8562853282b6658386738753825382a0637053103210a8b78765a8536572a072607272a031707130)) = box30328_11_gram256_run0 := by decide +kernel

private theorem box30328_11_gram256_run : box30328_11_gram255_left.bind (run row30328Orientation.signs 20 0x8562853282b6658386738753825382a0637053103210a8b78765a8536572a072607272a031707130) = box30328_11_gram256_run0 :=
  box30328_11_gram256_run0_eq

def box30328_11_gram256 : Tree 12 := .close 20 0x8562853282b6658386738753825382a0637053103210a8b78765a8536572a072607272a031707130
private theorem box30328_11_gram256_checked : box30328_11_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram255_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram256_run (by decide +kernel)

private def box30328_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram255_right.bind (run row30328Orientation.signs 26 0x768086708730763080b6b0a5638580736073875386536072b0526532b27172a071305310321063b8b3768673a07387b063703170))).map Grid.toRows)
private def box30328_11_gram257_run0 : Option (Grid 12) := box30328_11_gram257_run0Rows.map Grid.ofRows
private theorem box30328_11_gram257_run0_eq : (box30328_11_gram255_right.bind (run row30328Orientation.signs 26 0x768086708730763080b6b0a5638580736073875386536072b0526532b27172a071305310321063b8b3768673a07387b063703170)) = box30328_11_gram257_run0 := by decide +kernel

private theorem box30328_11_gram257_run : box30328_11_gram255_right.bind (run row30328Orientation.signs 26 0x768086708730763080b6b0a5638580736073875386536072b0526532b27172a071305310321063b8b3768673a07387b063703170) = box30328_11_gram257_run0 :=
  box30328_11_gram257_run0_eq

def box30328_11_gram257 : Tree 12 := .close 26 0x768086708730763080b6b0a5638580736073875386536072b0526532b27172a071305310321063b8b3768673a07387b063703170
private theorem box30328_11_gram257_checked : box30328_11_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram255_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram257_run (by decide +kernel)

def box30328_11_gram255 : Tree 12 := .split 62 0x63b886738073b31063b8b1a5a1758765637071306520b3105310b1a5a17531726072b052b2a072a032707130a2b5a0b571a5b0a586753172b052a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a072a0a2b572b5a0b5b1a571a5b0a5b052a1b0b2a0823071308073b052b2a032702150 0 7 (101108986783525) box30328_11_gram256 box30328_11_gram257
private theorem box30328_11_gram255_checked : box30328_11_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram255_run box30328_11_gram255_left_eq box30328_11_gram255_right_eq box30328_11_gram256_checked box30328_11_gram257_checked

private def box30328_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram254_right.bind (run row30328Orientation.signs 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853a37231726072b05287b0a1b0b2a072a06370327071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520))).map Grid.toRows)
private def box30328_11_gram258_run0 : Option (Grid 12) := box30328_11_gram258_run0Rows.map Grid.ofRows
private theorem box30328_11_gram258_run0_eq : (box30328_11_gram254_right.bind (run row30328Orientation.signs 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853a37231726072b05287b0a1b0b2a072a06370327071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520)) = box30328_11_gram258_run0 := by decide +kernel

private def box30328_11_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram258_run0.bind (run row30328Orientation.signs 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853))).map Grid.toRows)
private def box30328_11_gram258_run32 : Option (Grid 12) := box30328_11_gram258_run32Rows.map Grid.ofRows
private theorem box30328_11_gram258_run32_eq : (box30328_11_gram258_run0.bind (run row30328Orientation.signs 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853)) = box30328_11_gram258_run32 := by decide +kernel

private def box30328_11_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram258_run32.bind (run row30328Orientation.signs 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6))).map Grid.toRows)
private def box30328_11_gram258_run64 : Option (Grid 12) := box30328_11_gram258_run64Rows.map Grid.ofRows
private theorem box30328_11_gram258_run64_eq : (box30328_11_gram258_run32.bind (run row30328Orientation.signs 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6)) = box30328_11_gram258_run64 := by decide +kernel

private theorem box30328_11_gram258_run : box30328_11_gram254_right.bind (run row30328Orientation.signs 96 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853a37231726072b05287b0a1b0b2a072a06370327071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520) = box30328_11_gram258_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853a37231726072b05287b0a1b0b2a072a06370327071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520 box30328_11_gram258_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853 box30328_11_gram258_run32_eq (box30328_11_gram258_run64_eq))

def box30328_11_gram258 : Tree 12 := .close 96 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853a37231726072b05287b0a1b0b2a072a06370327071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520
private theorem box30328_11_gram258_checked : box30328_11_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram254_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram258_run (by decide +kernel)

def box30328_11_gram254 : Tree 12 := .split 57 0x63b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520312063b8b376a2b572b5a0b5b0a586756072b052b2a072a0637032706520a2b572b5a0b56072b052b2a072a072b5a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a065b7b3a7b0a7a0b5b0a5ba75b075 0 5 (194349441713822) box30328_11_gram255 box30328_11_gram258
private theorem box30328_11_gram254_checked : box30328_11_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram250_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram254_run box30328_11_gram254_left_eq box30328_11_gram254_right_eq box30328_11_gram255_checked box30328_11_gram258_checked

def box30328_11_gram250 : Tree 12 := .split 1 0xa073 5 7 (-139553239845029) box30328_11_gram251 box30328_11_gram254
theorem box30328_11_gram250_checked : box30328_11_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram238_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram250_run box30328_11_gram250_left_eq box30328_11_gram250_right_eq box30328_11_gram251_checked box30328_11_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
