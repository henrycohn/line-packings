module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_5_gram3_run0 : Option (Grid 11) := box17503_5_gram3_run0Rows.map Grid.ofRows
private theorem box17503_5_gram3_run0_eq : (box17503_5_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_5_gram3_run0 := by decide +kernel

private theorem box17503_5_gram3_run : box17503_5_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_5_gram3_run0 :=
  box17503_5_gram3_run0_eq

private def box17503_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram3_run0 0 0 1 10 (43582074770383) false).map Grid.toRows)
private def box17503_5_gram3_left : Option (Grid 11) := box17503_5_gram3_leftRows.map Grid.ofRows
private theorem box17503_5_gram3_left_eq : splitChild? row17503Orientation.signs box17503_5_gram3_run0 0 0 1 10 (43582074770383) false = box17503_5_gram3_left := by decide +kernel

private def box17503_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram3_run0 0 0 1 10 (43582074770383) true).map Grid.toRows)
private def box17503_5_gram3_right : Option (Grid 11) := box17503_5_gram3_rightRows.map Grid.ofRows
private theorem box17503_5_gram3_right_eq : splitChild? row17503Orientation.signs box17503_5_gram3_run0 0 0 1 10 (43582074770383) true = box17503_5_gram3_right := by decide +kernel

private def box17503_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram3_left.bind (run row17503Orientation.signs 4 0xa041408184a1a871))).map Grid.toRows)
private def box17503_5_gram4_run0 : Option (Grid 11) := box17503_5_gram4_run0Rows.map Grid.ofRows
private theorem box17503_5_gram4_run0_eq : (box17503_5_gram3_left.bind (run row17503Orientation.signs 4 0xa041408184a1a871)) = box17503_5_gram4_run0 := by decide +kernel

private theorem box17503_5_gram4_run : box17503_5_gram3_left.bind (run row17503Orientation.signs 4 0xa041408184a1a871) = box17503_5_gram4_run0 :=
  box17503_5_gram4_run0_eq

private def box17503_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram4_run0 0 0 8 10 (-155414710909506) false).map Grid.toRows)
private def box17503_5_gram4_left : Option (Grid 11) := box17503_5_gram4_leftRows.map Grid.ofRows
private theorem box17503_5_gram4_left_eq : splitChild? row17503Orientation.signs box17503_5_gram4_run0 0 0 8 10 (-155414710909506) false = box17503_5_gram4_left := by decide +kernel

private def box17503_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram4_run0 0 0 8 10 (-155414710909506) true).map Grid.toRows)
private def box17503_5_gram4_right : Option (Grid 11) := box17503_5_gram4_rightRows.map Grid.ofRows
private theorem box17503_5_gram4_right_eq : splitChild? row17503Orientation.signs box17503_5_gram4_run0 0 0 8 10 (-155414710909506) true = box17503_5_gram4_right := by decide +kernel

private def box17503_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram4_left.bind (run row17503Orientation.signs 8 0x80a5a085a875a073507350a2a081a871a37187318031703175a853a8a387a18770847183817387a1))).map Grid.toRows)
private def box17503_5_gram5_run0 : Option (Grid 11) := box17503_5_gram5_run0Rows.map Grid.ofRows
private theorem box17503_5_gram5_run0_eq : (box17503_5_gram4_left.bind (run row17503Orientation.signs 8 0x80a5a085a875a073507350a2a081a871a37187318031703175a853a8a387a18770847183817387a1)) = box17503_5_gram5_run0 := by decide +kernel

private def box17503_5_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram5_run0.bind (run row17503Orientation.signs 8 0x80a5a085a875a073507350a2a081a871a371873180317031))).map Grid.toRows)
private def box17503_5_gram5_run8 : Option (Grid 11) := box17503_5_gram5_run8Rows.map Grid.ofRows
private theorem box17503_5_gram5_run8_eq : (box17503_5_gram5_run0.bind (run row17503Orientation.signs 8 0x80a5a085a875a073507350a2a081a871a371873180317031)) = box17503_5_gram5_run8 := by decide +kernel

private def box17503_5_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram5_run8.bind (run row17503Orientation.signs 4 0x80a5a085a875a073))).map Grid.toRows)
private def box17503_5_gram5_run16 : Option (Grid 11) := box17503_5_gram5_run16Rows.map Grid.ofRows
private theorem box17503_5_gram5_run16_eq : (box17503_5_gram5_run8.bind (run row17503Orientation.signs 4 0x80a5a085a875a073)) = box17503_5_gram5_run16 := by decide +kernel

private theorem box17503_5_gram5_run : box17503_5_gram4_left.bind (run row17503Orientation.signs 20 0x80a5a085a875a073507350a2a081a871a37187318031703175a853a8a387a18770847183817387a1) = box17503_5_gram5_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80a5a085a875a073507350a2a081a871a37187318031703175a853a8a387a18770847183817387a1 box17503_5_gram5_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80a5a085a875a073507350a2a081a871a371873180317031 box17503_5_gram5_run8_eq (box17503_5_gram5_run16_eq))

def box17503_5_gram5 : Tree 11 := .close 20 0x80a5a085a875a073507350a2a081a871a37187318031703175a853a8a387a18770847183817387a1
private theorem box17503_5_gram5_checked : box17503_5_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram5_run (by decide +kernel)

private def box17503_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram4_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_5_gram6_run0 : Option (Grid 11) := box17503_5_gram6_run0Rows.map Grid.ofRows
private theorem box17503_5_gram6_run0_eq : (box17503_5_gram4_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_5_gram6_run0 := by decide +kernel

private theorem box17503_5_gram6_run : box17503_5_gram4_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_5_gram6_run0 :=
  box17503_5_gram6_run0_eq

def box17503_5_gram6 : Tree 11 := .close 1 0x87a1
private theorem box17503_5_gram6_checked : box17503_5_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram6_run (by decide +kernel)

def box17503_5_gram4 : Tree 11 := .split 4 0xa041408184a1a871 8 10 (-155414710909506) box17503_5_gram5 box17503_5_gram6
private theorem box17503_5_gram4_checked : box17503_5_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram4_run box17503_5_gram4_left_eq box17503_5_gram4_right_eq box17503_5_gram5_checked box17503_5_gram6_checked

private theorem box17503_5_gram7_run : box17503_5_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram3_right

private def box17503_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram3_right 0 0 8 10 (-145725307807677) false).map Grid.toRows)
private def box17503_5_gram7_left : Option (Grid 11) := box17503_5_gram7_leftRows.map Grid.ofRows
private theorem box17503_5_gram7_left_eq : splitChild? row17503Orientation.signs box17503_5_gram3_right 0 0 8 10 (-145725307807677) false = box17503_5_gram7_left := by decide +kernel

private def box17503_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram3_right 0 0 8 10 (-145725307807677) true).map Grid.toRows)
private def box17503_5_gram7_right : Option (Grid 11) := box17503_5_gram7_rightRows.map Grid.ofRows
private theorem box17503_5_gram7_right_eq : splitChild? row17503Orientation.signs box17503_5_gram3_right 0 0 8 10 (-145725307807677) true = box17503_5_gram7_right := by decide +kernel

private def box17503_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram7_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_5_gram8_run0 : Option (Grid 11) := box17503_5_gram8_run0Rows.map Grid.ofRows
private theorem box17503_5_gram8_run0_eq : (box17503_5_gram7_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a28582a5a28582a5)) = box17503_5_gram8_run0 := by decide +kernel

private def box17503_5_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram8_run0.bind (run row17503Orientation.signs 3 0x82a5a28582a5))).map Grid.toRows)
private def box17503_5_gram8_run8 : Option (Grid 11) := box17503_5_gram8_run8Rows.map Grid.ofRows
private theorem box17503_5_gram8_run8_eq : (box17503_5_gram8_run0.bind (run row17503Orientation.signs 3 0x82a5a28582a5)) = box17503_5_gram8_run8 := by decide +kernel

private theorem box17503_5_gram8_run : box17503_5_gram7_left.bind (run row17503Orientation.signs 11 0x82a5a28582a5a28582a5a28582a5a28582a5a28582a5) = box17503_5_gram8_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a5a28582a5a28582a5a28582a5a28582a5a28582a5 box17503_5_gram8_run0_eq (box17503_5_gram8_run8_eq)

private def box17503_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram8_run8 0 0 1 8 (48432248166740) false).map Grid.toRows)
private def box17503_5_gram8_left : Option (Grid 11) := box17503_5_gram8_leftRows.map Grid.ofRows
private theorem box17503_5_gram8_left_eq : splitChild? row17503Orientation.signs box17503_5_gram8_run8 0 0 1 8 (48432248166740) false = box17503_5_gram8_left := by decide +kernel

private def box17503_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram8_run8 0 0 1 8 (48432248166740) true).map Grid.toRows)
private def box17503_5_gram8_right : Option (Grid 11) := box17503_5_gram8_rightRows.map Grid.ofRows
private theorem box17503_5_gram8_right_eq : splitChild? row17503Orientation.signs box17503_5_gram8_run8 0 0 1 8 (48432248166740) true = box17503_5_gram8_right := by decide +kernel

private def box17503_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram8_left.bind (run row17503Orientation.signs 3 0xa18787a18731))).map Grid.toRows)
private def box17503_5_gram9_run0 : Option (Grid 11) := box17503_5_gram9_run0Rows.map Grid.ofRows
private theorem box17503_5_gram9_run0_eq : (box17503_5_gram8_left.bind (run row17503Orientation.signs 3 0xa18787a18731)) = box17503_5_gram9_run0 := by decide +kernel

private theorem box17503_5_gram9_run : box17503_5_gram8_left.bind (run row17503Orientation.signs 3 0xa18787a18731) = box17503_5_gram9_run0 :=
  box17503_5_gram9_run0_eq

def box17503_5_gram9 : Tree 11 := .close 3 0xa18787a18731
private theorem box17503_5_gram9_checked : box17503_5_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram9_run (by decide +kernel)

private def box17503_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram8_right.bind (run row17503Orientation.signs 6 0x421032104081218084a18031))).map Grid.toRows)
private def box17503_5_gram10_run0 : Option (Grid 11) := box17503_5_gram10_run0Rows.map Grid.ofRows
private theorem box17503_5_gram10_run0_eq : (box17503_5_gram8_right.bind (run row17503Orientation.signs 6 0x421032104081218084a18031)) = box17503_5_gram10_run0 := by decide +kernel

private theorem box17503_5_gram10_run : box17503_5_gram8_right.bind (run row17503Orientation.signs 6 0x421032104081218084a18031) = box17503_5_gram10_run0 :=
  box17503_5_gram10_run0_eq

private def box17503_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram10_run0 0 0 1 10 (69117883029706) false).map Grid.toRows)
private def box17503_5_gram10_left : Option (Grid 11) := box17503_5_gram10_leftRows.map Grid.ofRows
private theorem box17503_5_gram10_left_eq : splitChild? row17503Orientation.signs box17503_5_gram10_run0 0 0 1 10 (69117883029706) false = box17503_5_gram10_left := by decide +kernel

private def box17503_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram10_run0 0 0 1 10 (69117883029706) true).map Grid.toRows)
private def box17503_5_gram10_right : Option (Grid 11) := box17503_5_gram10_rightRows.map Grid.ofRows
private theorem box17503_5_gram10_right_eq : splitChild? row17503Orientation.signs box17503_5_gram10_run0 0 0 1 10 (69117883029706) true = box17503_5_gram10_right := by decide +kernel

private def box17503_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram10_left.bind (run row17503Orientation.signs 8 0x81202198927682a581a29182976292a182a172a1a981a821218082a5a28582a1a24042804281408184a1a081a041))).map Grid.toRows)
private def box17503_5_gram11_run0 : Option (Grid 11) := box17503_5_gram11_run0Rows.map Grid.ofRows
private theorem box17503_5_gram11_run0_eq : (box17503_5_gram10_left.bind (run row17503Orientation.signs 8 0x81202198927682a581a29182976292a182a172a1a981a821218082a5a28582a1a24042804281408184a1a081a041)) = box17503_5_gram11_run0 := by decide +kernel

private def box17503_5_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram11_run0.bind (run row17503Orientation.signs 8 0x81202198927682a581a29182976292a182a172a1a981a821218082a5a285))).map Grid.toRows)
private def box17503_5_gram11_run8 : Option (Grid 11) := box17503_5_gram11_run8Rows.map Grid.ofRows
private theorem box17503_5_gram11_run8_eq : (box17503_5_gram11_run0.bind (run row17503Orientation.signs 8 0x81202198927682a581a29182976292a182a172a1a981a821218082a5a285)) = box17503_5_gram11_run8 := by decide +kernel

private def box17503_5_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram11_run8.bind (run row17503Orientation.signs 7 0x81202198927682a581a291829762))).map Grid.toRows)
private def box17503_5_gram11_run16 : Option (Grid 11) := box17503_5_gram11_run16Rows.map Grid.ofRows
private theorem box17503_5_gram11_run16_eq : (box17503_5_gram11_run8.bind (run row17503Orientation.signs 7 0x81202198927682a581a291829762)) = box17503_5_gram11_run16 := by decide +kernel

private theorem box17503_5_gram11_run : box17503_5_gram10_left.bind (run row17503Orientation.signs 23 0x81202198927682a581a29182976292a182a172a1a981a821218082a5a28582a1a24042804281408184a1a081a041) = box17503_5_gram11_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x81202198927682a581a29182976292a182a172a1a981a821218082a5a28582a1a24042804281408184a1a081a041 box17503_5_gram11_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x81202198927682a581a29182976292a182a172a1a981a821218082a5a285 box17503_5_gram11_run8_eq (box17503_5_gram11_run16_eq))

def box17503_5_gram11 : Tree 11 := .close 23 0x81202198927682a581a29182976292a182a172a1a981a821218082a5a28582a1a24042804281408184a1a081a041
private theorem box17503_5_gram11_checked : box17503_5_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram11_run (by decide +kernel)

private def box17503_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram10_right.bind (run row17503Orientation.signs 6 0x4081428084a142a1a081a041))).map Grid.toRows)
private def box17503_5_gram12_run0 : Option (Grid 11) := box17503_5_gram12_run0Rows.map Grid.ofRows
private theorem box17503_5_gram12_run0_eq : (box17503_5_gram10_right.bind (run row17503Orientation.signs 6 0x4081428084a142a1a081a041)) = box17503_5_gram12_run0 := by decide +kernel

private theorem box17503_5_gram12_run : box17503_5_gram10_right.bind (run row17503Orientation.signs 6 0x4081428084a142a1a081a041) = box17503_5_gram12_run0 :=
  box17503_5_gram12_run0_eq

private def box17503_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram12_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram12_left : Option (Grid 11) := box17503_5_gram12_leftRows.map Grid.ofRows
private theorem box17503_5_gram12_left_eq : splitChild? row17503Orientation.signs box17503_5_gram12_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram12_left := by decide +kernel

private def box17503_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram12_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram12_right : Option (Grid 11) := box17503_5_gram12_rightRows.map Grid.ofRows
private theorem box17503_5_gram12_right_eq : splitChild? row17503Orientation.signs box17503_5_gram12_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram12_right := by decide +kernel

private def box17503_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram12_left.bind (run row17503Orientation.signs 7 0x729692a497a14280a984918484a0))).map Grid.toRows)
private def box17503_5_gram13_run0 : Option (Grid 11) := box17503_5_gram13_run0Rows.map Grid.ofRows
private theorem box17503_5_gram13_run0_eq : (box17503_5_gram12_left.bind (run row17503Orientation.signs 7 0x729692a497a14280a984918484a0)) = box17503_5_gram13_run0 := by decide +kernel

private theorem box17503_5_gram13_run : box17503_5_gram12_left.bind (run row17503Orientation.signs 7 0x729692a497a14280a984918484a0) = box17503_5_gram13_run0 :=
  box17503_5_gram13_run0_eq

private def box17503_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram13_run0 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram13_left : Option (Grid 11) := box17503_5_gram13_leftRows.map Grid.ofRows
private theorem box17503_5_gram13_left_eq : splitChild? row17503Orientation.signs box17503_5_gram13_run0 0 0 1 8 (73159694193337) false = box17503_5_gram13_left := by decide +kernel

private def box17503_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram13_run0 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram13_right : Option (Grid 11) := box17503_5_gram13_rightRows.map Grid.ofRows
private theorem box17503_5_gram13_right_eq : splitChild? row17503Orientation.signs box17503_5_gram13_run0 0 0 1 8 (73159694193337) true = box17503_5_gram13_right := by decide +kernel

private def box17503_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram13_left.bind (run row17503Orientation.signs 8 0x8120218782a5a285718387a172818271803187212180))).map Grid.toRows)
private def box17503_5_gram14_run0 : Option (Grid 11) := box17503_5_gram14_run0Rows.map Grid.ofRows
private theorem box17503_5_gram14_run0_eq : (box17503_5_gram13_left.bind (run row17503Orientation.signs 8 0x8120218782a5a285718387a172818271803187212180)) = box17503_5_gram14_run0 := by decide +kernel

private def box17503_5_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram14_run0.bind (run row17503Orientation.signs 3 0x8120218782a5))).map Grid.toRows)
private def box17503_5_gram14_run8 : Option (Grid 11) := box17503_5_gram14_run8Rows.map Grid.ofRows
private theorem box17503_5_gram14_run8_eq : (box17503_5_gram14_run0.bind (run row17503Orientation.signs 3 0x8120218782a5)) = box17503_5_gram14_run8 := by decide +kernel

private theorem box17503_5_gram14_run : box17503_5_gram13_left.bind (run row17503Orientation.signs 11 0x8120218782a5a285718387a172818271803187212180) = box17503_5_gram14_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8120218782a5a285718387a172818271803187212180 box17503_5_gram14_run0_eq (box17503_5_gram14_run8_eq)

def box17503_5_gram14 : Tree 11 := .close 11 0x8120218782a5a285718387a172818271803187212180
private theorem box17503_5_gram14_checked : box17503_5_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram14_run (by decide +kernel)

private def box17503_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram13_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a28182a0a980218082a5a28571a49184908474a17481a081408182318031))).map Grid.toRows)
private def box17503_5_gram15_run0 : Option (Grid 11) := box17503_5_gram15_run0Rows.map Grid.ofRows
private theorem box17503_5_gram15_run0_eq : (box17503_5_gram13_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a28182a0a980218082a5a28571a49184908474a17481a081408182318031)) = box17503_5_gram15_run0 := by decide +kernel

private def box17503_5_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram15_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a28182a0a980218082a5a28571a4))).map Grid.toRows)
private def box17503_5_gram15_run8 : Option (Grid 11) := box17503_5_gram15_run8Rows.map Grid.ofRows
private theorem box17503_5_gram15_run8_eq : (box17503_5_gram15_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a28182a0a980218082a5a28571a4)) = box17503_5_gram15_run8 := by decide +kernel

private def box17503_5_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram15_run8.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_5_gram15_run16 : Option (Grid 11) := box17503_5_gram15_run16Rows.map Grid.ofRows
private theorem box17503_5_gram15_run16_eq : (box17503_5_gram15_run8.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_5_gram15_run16 := by decide +kernel

private theorem box17503_5_gram15_run : box17503_5_gram13_right.bind (run row17503Orientation.signs 19 0x927697a192a172a1a28182a0a980218082a5a28571a49184908474a17481a081408182318031) = box17503_5_gram15_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927697a192a172a1a28182a0a980218082a5a28571a49184908474a17481a081408182318031 box17503_5_gram15_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a28182a0a980218082a5a28571a4 box17503_5_gram15_run8_eq (box17503_5_gram15_run16_eq))

def box17503_5_gram15 : Tree 11 := .close 19 0x927697a192a172a1a28182a0a980218082a5a28571a49184908474a17481a081408182318031
private theorem box17503_5_gram15_checked : box17503_5_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram15_run (by decide +kernel)

def box17503_5_gram13 : Tree 11 := .split 7 0x729692a497a14280a984918484a0 1 8 (73159694193337) box17503_5_gram14 box17503_5_gram15
private theorem box17503_5_gram13_checked : box17503_5_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram13_run box17503_5_gram13_left_eq box17503_5_gram13_right_eq box17503_5_gram14_checked box17503_5_gram15_checked

private def box17503_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram12_right.bind (run row17503Orientation.signs 8 0xa382a321321021a882a5a28582a1a240a081))).map Grid.toRows)
private def box17503_5_gram16_run0 : Option (Grid 11) := box17503_5_gram16_run0Rows.map Grid.ofRows
private theorem box17503_5_gram16_run0_eq : (box17503_5_gram12_right.bind (run row17503Orientation.signs 8 0xa382a321321021a882a5a28582a1a240a081)) = box17503_5_gram16_run0 := by decide +kernel

private def box17503_5_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram16_run0.bind (run row17503Orientation.signs 1 0xa382))).map Grid.toRows)
private def box17503_5_gram16_run8 : Option (Grid 11) := box17503_5_gram16_run8Rows.map Grid.ofRows
private theorem box17503_5_gram16_run8_eq : (box17503_5_gram16_run0.bind (run row17503Orientation.signs 1 0xa382)) = box17503_5_gram16_run8 := by decide +kernel

private theorem box17503_5_gram16_run : box17503_5_gram12_right.bind (run row17503Orientation.signs 9 0xa382a321321021a882a5a28582a1a240a081) = box17503_5_gram16_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa382a321321021a882a5a28582a1a240a081 box17503_5_gram16_run0_eq (box17503_5_gram16_run8_eq)

def box17503_5_gram16 : Tree 11 := .close 9 0xa382a321321021a882a5a28582a1a240a081
private theorem box17503_5_gram16_checked : box17503_5_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram16_run (by decide +kernel)

def box17503_5_gram12 : Tree 11 := .split 6 0x4081428084a142a1a081a041 8 10 (-171261116067001) box17503_5_gram13 box17503_5_gram16
private theorem box17503_5_gram12_checked : box17503_5_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram12_run box17503_5_gram12_left_eq box17503_5_gram12_right_eq box17503_5_gram13_checked box17503_5_gram16_checked

def box17503_5_gram10 : Tree 11 := .split 6 0x421032104081218084a18031 1 10 (69117883029706) box17503_5_gram11 box17503_5_gram12
private theorem box17503_5_gram10_checked : box17503_5_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram10_run box17503_5_gram10_left_eq box17503_5_gram10_right_eq box17503_5_gram11_checked box17503_5_gram12_checked

def box17503_5_gram8 : Tree 11 := .split 11 0x82a5a28582a5a28582a5a28582a5a28582a5a28582a5 1 8 (48432248166740) box17503_5_gram9 box17503_5_gram10
private theorem box17503_5_gram8_checked : box17503_5_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram8_run box17503_5_gram8_left_eq box17503_5_gram8_right_eq box17503_5_gram9_checked box17503_5_gram10_checked

private def box17503_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram7_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_5_gram17_run0 : Option (Grid 11) := box17503_5_gram17_run0Rows.map Grid.ofRows
private theorem box17503_5_gram17_run0_eq : (box17503_5_gram7_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_5_gram17_run0 := by decide +kernel

private theorem box17503_5_gram17_run : box17503_5_gram7_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_5_gram17_run0 :=
  box17503_5_gram17_run0_eq

private def box17503_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram17_run0 0 0 1 8 (55786343865970) false).map Grid.toRows)
private def box17503_5_gram17_left : Option (Grid 11) := box17503_5_gram17_leftRows.map Grid.ofRows
private theorem box17503_5_gram17_left_eq : splitChild? row17503Orientation.signs box17503_5_gram17_run0 0 0 1 8 (55786343865970) false = box17503_5_gram17_left := by decide +kernel

private def box17503_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram17_run0 0 0 1 8 (55786343865970) true).map Grid.toRows)
private def box17503_5_gram17_right : Option (Grid 11) := box17503_5_gram17_rightRows.map Grid.ofRows
private theorem box17503_5_gram17_right_eq : splitChild? row17503Orientation.signs box17503_5_gram17_run0 0 0 1 8 (55786343865970) true = box17503_5_gram17_right := by decide +kernel

private def box17503_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram17_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_5_gram18_run0 : Option (Grid 11) := box17503_5_gram18_run0Rows.map Grid.ofRows
private theorem box17503_5_gram18_run0_eq : (box17503_5_gram17_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_5_gram18_run0 := by decide +kernel

private theorem box17503_5_gram18_run : box17503_5_gram17_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_5_gram18_run0 :=
  box17503_5_gram18_run0_eq

def box17503_5_gram18 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_5_gram18_checked : box17503_5_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram18_run (by decide +kernel)

private def box17503_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram17_right.bind (run row17503Orientation.signs 4 0x50a2a081a0414081))).map Grid.toRows)
private def box17503_5_gram19_run0 : Option (Grid 11) := box17503_5_gram19_run0Rows.map Grid.ofRows
private theorem box17503_5_gram19_run0_eq : (box17503_5_gram17_right.bind (run row17503Orientation.signs 4 0x50a2a081a0414081)) = box17503_5_gram19_run0 := by decide +kernel

private theorem box17503_5_gram19_run : box17503_5_gram17_right.bind (run row17503Orientation.signs 4 0x50a2a081a0414081) = box17503_5_gram19_run0 :=
  box17503_5_gram19_run0_eq

private def box17503_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram19_run0 0 0 1 10 (69117883029706) false).map Grid.toRows)
private def box17503_5_gram19_left : Option (Grid 11) := box17503_5_gram19_leftRows.map Grid.ofRows
private theorem box17503_5_gram19_left_eq : splitChild? row17503Orientation.signs box17503_5_gram19_run0 0 0 1 10 (69117883029706) false = box17503_5_gram19_left := by decide +kernel

private def box17503_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram19_run0 0 0 1 10 (69117883029706) true).map Grid.toRows)
private def box17503_5_gram19_right : Option (Grid 11) := box17503_5_gram19_rightRows.map Grid.ofRows
private theorem box17503_5_gram19_right_eq : splitChild? row17503Orientation.signs box17503_5_gram19_run0 0 0 1 10 (69117883029706) true = box17503_5_gram19_right := by decide +kernel

private def box17503_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram19_left.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_5_gram20_run0 : Option (Grid 11) := box17503_5_gram20_run0Rows.map Grid.ofRows
private theorem box17503_5_gram20_run0_eq : (box17503_5_gram19_left.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_5_gram20_run0 := by decide +kernel

private theorem box17503_5_gram20_run : box17503_5_gram19_left.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_5_gram20_run0 :=
  box17503_5_gram20_run0_eq

def box17503_5_gram20 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_5_gram20_checked : box17503_5_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram20_run (by decide +kernel)

private theorem box17503_5_gram21_run : box17503_5_gram19_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram19_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram19_right

private def box17503_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram19_right 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram21_left : Option (Grid 11) := box17503_5_gram21_leftRows.map Grid.ofRows
private theorem box17503_5_gram21_left_eq : splitChild? row17503Orientation.signs box17503_5_gram19_right 0 0 8 10 (-120189499548354) false = box17503_5_gram21_left := by decide +kernel

private def box17503_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram19_right 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram21_right : Option (Grid 11) := box17503_5_gram21_rightRows.map Grid.ofRows
private theorem box17503_5_gram21_right_eq : splitChild? row17503Orientation.signs box17503_5_gram19_right 0 0 8 10 (-120189499548354) true = box17503_5_gram21_right := by decide +kernel

private def box17503_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram21_left.bind (run row17503Orientation.signs 8 0x8052807182a0a25050a8a08782a571837083817387a1))).map Grid.toRows)
private def box17503_5_gram22_run0 : Option (Grid 11) := box17503_5_gram22_run0Rows.map Grid.ofRows
private theorem box17503_5_gram22_run0_eq : (box17503_5_gram21_left.bind (run row17503Orientation.signs 8 0x8052807182a0a25050a8a08782a571837083817387a1)) = box17503_5_gram22_run0 := by decide +kernel

private def box17503_5_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram22_run0.bind (run row17503Orientation.signs 3 0x8052807182a0))).map Grid.toRows)
private def box17503_5_gram22_run8 : Option (Grid 11) := box17503_5_gram22_run8Rows.map Grid.ofRows
private theorem box17503_5_gram22_run8_eq : (box17503_5_gram22_run0.bind (run row17503Orientation.signs 3 0x8052807182a0)) = box17503_5_gram22_run8 := by decide +kernel

private theorem box17503_5_gram22_run : box17503_5_gram21_left.bind (run row17503Orientation.signs 11 0x8052807182a0a25050a8a08782a571837083817387a1) = box17503_5_gram22_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8052807182a0a25050a8a08782a571837083817387a1 box17503_5_gram22_run0_eq (box17503_5_gram22_run8_eq)

def box17503_5_gram22 : Tree 11 := .close 11 0x8052807182a0a25050a8a08782a571837083817387a1
private theorem box17503_5_gram22_checked : box17503_5_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram22_run (by decide +kernel)

private def box17503_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram21_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram23_run0 : Option (Grid 11) := box17503_5_gram23_run0Rows.map Grid.ofRows
private theorem box17503_5_gram23_run0_eq : (box17503_5_gram21_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram23_run0 := by decide +kernel

private theorem box17503_5_gram23_run : box17503_5_gram21_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram23_run0 :=
  box17503_5_gram23_run0_eq

def box17503_5_gram23 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram23_checked : box17503_5_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram23_run (by decide +kernel)

def box17503_5_gram21 : Tree 11 := .split 0 0x0 8 10 (-120189499548354) box17503_5_gram22 box17503_5_gram23
private theorem box17503_5_gram21_checked : box17503_5_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram21_run box17503_5_gram21_left_eq box17503_5_gram21_right_eq box17503_5_gram22_checked box17503_5_gram23_checked

def box17503_5_gram19 : Tree 11 := .split 4 0x50a2a081a0414081 1 10 (69117883029706) box17503_5_gram20 box17503_5_gram21
private theorem box17503_5_gram19_checked : box17503_5_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram19_run box17503_5_gram19_left_eq box17503_5_gram19_right_eq box17503_5_gram20_checked box17503_5_gram21_checked

def box17503_5_gram17 : Tree 11 := .split 1 0x84a1 1 8 (55786343865970) box17503_5_gram18 box17503_5_gram19
private theorem box17503_5_gram17_checked : box17503_5_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram17_run box17503_5_gram17_left_eq box17503_5_gram17_right_eq box17503_5_gram18_checked box17503_5_gram19_checked

def box17503_5_gram7 : Tree 11 := .split 0 0x0 8 10 (-145725307807677) box17503_5_gram8 box17503_5_gram17
private theorem box17503_5_gram7_checked : box17503_5_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram7_run box17503_5_gram7_left_eq box17503_5_gram7_right_eq box17503_5_gram8_checked box17503_5_gram17_checked

def box17503_5_gram3 : Tree 11 := .split 1 0x8731 1 10 (43582074770383) box17503_5_gram4 box17503_5_gram7
theorem box17503_5_gram3_checked : box17503_5_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram3_run box17503_5_gram3_left_eq box17503_5_gram3_right_eq box17503_5_gram4_checked box17503_5_gram7_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
