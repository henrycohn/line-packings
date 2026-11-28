module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram479_run : box17503_12_gram478_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram478_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram478_left

private def box17503_12_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram478_left 0 0 1 8 (151543329000110) false).map Grid.toRows)
private def box17503_12_gram479_left : Option (Grid 11) := box17503_12_gram479_leftRows.map Grid.ofRows
private theorem box17503_12_gram479_left_eq : splitChild? row17503Orientation.signs box17503_12_gram478_left 0 0 1 8 (151543329000110) false = box17503_12_gram479_left := by decide +kernel

private def box17503_12_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram478_left 0 0 1 8 (151543329000110) true).map Grid.toRows)
private def box17503_12_gram479_right : Option (Grid 11) := box17503_12_gram479_rightRows.map Grid.ofRows
private theorem box17503_12_gram479_right_eq : splitChild? row17503Orientation.signs box17503_12_gram478_left 0 0 1 8 (151543329000110) true = box17503_12_gram479_right := by decide +kernel

private def box17503_12_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram479_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram480_run0 : Option (Grid 11) := box17503_12_gram480_run0Rows.map Grid.ofRows
private theorem box17503_12_gram480_run0_eq : (box17503_12_gram479_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram480_run0 := by decide +kernel

private theorem box17503_12_gram480_run : box17503_12_gram479_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram480_run0 :=
  box17503_12_gram480_run0_eq

def box17503_12_gram480 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram480_checked : box17503_12_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram479_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram480_run (by decide +kernel)

private theorem box17503_12_gram481_run : box17503_12_gram479_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram479_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram479_right

private def box17503_12_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram479_right 0 0 1 10 (25825980293135) false).map Grid.toRows)
private def box17503_12_gram481_left : Option (Grid 11) := box17503_12_gram481_leftRows.map Grid.ofRows
private theorem box17503_12_gram481_left_eq : splitChild? row17503Orientation.signs box17503_12_gram479_right 0 0 1 10 (25825980293135) false = box17503_12_gram481_left := by decide +kernel

private def box17503_12_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram479_right 0 0 1 10 (25825980293135) true).map Grid.toRows)
private def box17503_12_gram481_right : Option (Grid 11) := box17503_12_gram481_rightRows.map Grid.ofRows
private theorem box17503_12_gram481_right_eq : splitChild? row17503Orientation.signs box17503_12_gram479_right 0 0 1 10 (25825980293135) true = box17503_12_gram481_right := by decide +kernel

private theorem box17503_12_gram482_run : box17503_12_gram481_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram481_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram481_left

private def box17503_12_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram481_left 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram482_left : Option (Grid 11) := box17503_12_gram482_leftRows.map Grid.ofRows
private theorem box17503_12_gram482_left_eq : splitChild? row17503Orientation.signs box17503_12_gram481_left 0 0 8 10 (-75534551577466) false = box17503_12_gram482_left := by decide +kernel

private def box17503_12_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram481_left 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram482_right : Option (Grid 11) := box17503_12_gram482_rightRows.map Grid.ofRows
private theorem box17503_12_gram482_right_eq : splitChild? row17503Orientation.signs box17503_12_gram481_left 0 0 8 10 (-75534551577466) true = box17503_12_gram482_right := by decide +kernel

private def box17503_12_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram482_left.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a75187508787a57083a073875375a1a0419041403151a8518353a884a143a1a381))).map Grid.toRows)
private def box17503_12_gram483_run0 : Option (Grid 11) := box17503_12_gram483_run0Rows.map Grid.ofRows
private theorem box17503_12_gram483_run0_eq : (box17503_12_gram482_left.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a75187508787a57083a073875375a1a0419041403151a8518353a884a143a1a381)) = box17503_12_gram483_run0 := by decide +kernel

private def box17503_12_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram483_run0.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a75187508787a57083a073875375a1a041))).map Grid.toRows)
private def box17503_12_gram483_run8 : Option (Grid 11) := box17503_12_gram483_run8Rows.map Grid.ofRows
private theorem box17503_12_gram483_run8_eq : (box17503_12_gram483_run0.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a75187508787a57083a073875375a1a041)) = box17503_12_gram483_run8 := by decide +kernel

private def box17503_12_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram483_run8.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a7))).map Grid.toRows)
private def box17503_12_gram483_run16 : Option (Grid 11) := box17503_12_gram483_run16Rows.map Grid.ofRows
private theorem box17503_12_gram483_run16_eq : (box17503_12_gram483_run8.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a7)) = box17503_12_gram483_run16 := by decide +kernel

private def box17503_12_gram483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram483_run16.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731))).map Grid.toRows)
private def box17503_12_gram483_run24 : Option (Grid 11) := box17503_12_gram483_run24Rows.map Grid.ofRows
private theorem box17503_12_gram483_run24_eq : (box17503_12_gram483_run16.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731)) = box17503_12_gram483_run24 := by decide +kernel

private def box17503_12_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram483_run24.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a1))).map Grid.toRows)
private def box17503_12_gram483_run32 : Option (Grid 11) := box17503_12_gram483_run32Rows.map Grid.ofRows
private theorem box17503_12_gram483_run32_eq : (box17503_12_gram483_run24.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a1)) = box17503_12_gram483_run32 := by decide +kernel

private def box17503_12_gram483_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram483_run32.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0))).map Grid.toRows)
private def box17503_12_gram483_run40 : Option (Grid 11) := box17503_12_gram483_run40Rows.map Grid.ofRows
private theorem box17503_12_gram483_run40_eq : (box17503_12_gram483_run32.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a197817481a25121a0)) = box17503_12_gram483_run40 := by decide +kernel

private def box17503_12_gram483_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram483_run40.bind (run row17503Orientation.signs 2 0x87949762))).map Grid.toRows)
private def box17503_12_gram483_run48 : Option (Grid 11) := box17503_12_gram483_run48Rows.map Grid.ofRows
private theorem box17503_12_gram483_run48_eq : (box17503_12_gram483_run40.bind (run row17503Orientation.signs 2 0x87949762)) = box17503_12_gram483_run48 := by decide +kernel

private theorem box17503_12_gram483_run : box17503_12_gram482_left.bind (run row17503Orientation.signs 50 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a75187508787a57083a073875375a1a0419041403151a8518353a884a143a1a381) = box17503_12_gram483_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a75187508787a57083a073875375a1a0419041403151a8518353a884a143a1a381 box17503_12_gram483_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a75187508787a57083a073875375a1a041 box17503_12_gram483_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a7 box17503_12_gram483_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731 box17503_12_gram483_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a1 box17503_12_gram483_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x8794976284a174a192a172a197817481a25121a0 box17503_12_gram483_run40_eq (box17503_12_gram483_run48_eq))))))

def box17503_12_gram483 : Tree 11 := .close 50 0x8794976284a174a192a172a197817481a25121a0a980a1875187a0879184904387a175a184a140a14381a871a071a251a0518731843180317031215071a851a870a881a75187508787a57083a073875375a1a0419041403151a8518353a884a143a1a381
private theorem box17503_12_gram483_checked : box17503_12_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram482_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram483_run (by decide +kernel)

private def box17503_12_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram482_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram484_run0 : Option (Grid 11) := box17503_12_gram484_run0Rows.map Grid.ofRows
private theorem box17503_12_gram484_run0_eq : (box17503_12_gram482_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram484_run0 := by decide +kernel

private theorem box17503_12_gram484_run : box17503_12_gram482_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram484_run0 :=
  box17503_12_gram484_run0_eq

def box17503_12_gram484 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram484_checked : box17503_12_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram482_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram484_run (by decide +kernel)

def box17503_12_gram482 : Tree 11 := .split 0 0x0 8 10 (-75534551577466) box17503_12_gram483 box17503_12_gram484
private theorem box17503_12_gram482_checked : box17503_12_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram481_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram482_run box17503_12_gram482_left_eq box17503_12_gram482_right_eq box17503_12_gram483_checked box17503_12_gram484_checked

private theorem box17503_12_gram485_run : box17503_12_gram481_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram481_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram481_right

private def box17503_12_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram481_right 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram485_left : Option (Grid 11) := box17503_12_gram485_leftRows.map Grid.ofRows
private theorem box17503_12_gram485_left_eq : splitChild? row17503Orientation.signs box17503_12_gram481_right 0 0 8 10 (-75534551577466) false = box17503_12_gram485_left := by decide +kernel

private def box17503_12_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram481_right 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram485_right : Option (Grid 11) := box17503_12_gram485_rightRows.map Grid.ofRows
private theorem box17503_12_gram485_right_eq : splitChild? row17503Orientation.signs box17503_12_gram481_right 0 0 8 10 (-75534551577466) true = box17503_12_gram485_right := by decide +kernel

private def box17503_12_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram485_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_12_gram486_run0 : Option (Grid 11) := box17503_12_gram486_run0Rows.map Grid.ofRows
private theorem box17503_12_gram486_run0_eq : (box17503_12_gram485_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_12_gram486_run0 := by decide +kernel

private theorem box17503_12_gram486_run : box17503_12_gram485_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_12_gram486_run0 :=
  box17503_12_gram486_run0_eq

private def box17503_12_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram486_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram486_left : Option (Grid 11) := box17503_12_gram486_leftRows.map Grid.ofRows
private theorem box17503_12_gram486_left_eq : splitChild? row17503Orientation.signs box17503_12_gram486_run0 0 0 1 8 (175674654394200) false = box17503_12_gram486_left := by decide +kernel

private def box17503_12_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram486_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram486_right : Option (Grid 11) := box17503_12_gram486_rightRows.map Grid.ofRows
private theorem box17503_12_gram486_right_eq : splitChild? row17503Orientation.signs box17503_12_gram486_run0 0 0 1 8 (175674654394200) true = box17503_12_gram486_right := by decide +kernel

private def box17503_12_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram486_left.bind (run row17503Orientation.signs 8 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a154a1a871a2519041873184318031403171a851a881a787a391835183a3814381))).map Grid.toRows)
private def box17503_12_gram487_run0 : Option (Grid 11) := box17503_12_gram487_run0Rows.map Grid.ofRows
private theorem box17503_12_gram487_run0_eq : (box17503_12_gram486_left.bind (run row17503Orientation.signs 8 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a154a1a871a2519041873184318031403171a851a881a787a391835183a3814381)) = box17503_12_gram487_run0 := by decide +kernel

private def box17503_12_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram487_run0.bind (run row17503Orientation.signs 8 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a154a1a871a25190418731843180314031))).map Grid.toRows)
private def box17503_12_gram487_run8 : Option (Grid 11) := box17503_12_gram487_run8Rows.map Grid.ofRows
private theorem box17503_12_gram487_run8_eq : (box17503_12_gram487_run0.bind (run row17503Orientation.signs 8 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a154a1a871a25190418731843180314031)) = box17503_12_gram487_run8 := by decide +kernel

private def box17503_12_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram487_run8.bind (run row17503Orientation.signs 8 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a1))).map Grid.toRows)
private def box17503_12_gram487_run16 : Option (Grid 11) := box17503_12_gram487_run16Rows.map Grid.ofRows
private theorem box17503_12_gram487_run16_eq : (box17503_12_gram487_run8.bind (run row17503Orientation.signs 8 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a1)) = box17503_12_gram487_run16 := by decide +kernel

private def box17503_12_gram487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram487_run16.bind (run row17503Orientation.signs 8 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980))).map Grid.toRows)
private def box17503_12_gram487_run24 : Option (Grid 11) := box17503_12_gram487_run24Rows.map Grid.ofRows
private theorem box17503_12_gram487_run24_eq : (box17503_12_gram487_run16.bind (run row17503Orientation.signs 8 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980)) = box17503_12_gram487_run24 := by decide +kernel

private def box17503_12_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram487_run24.bind (run row17503Orientation.signs 8 0x429882a742a7729692767285978475a184a174a192a182a1))).map Grid.toRows)
private def box17503_12_gram487_run32 : Option (Grid 11) := box17503_12_gram487_run32Rows.map Grid.ofRows
private theorem box17503_12_gram487_run32_eq : (box17503_12_gram487_run24.bind (run row17503Orientation.signs 8 0x429882a742a7729692767285978475a184a174a192a182a1)) = box17503_12_gram487_run32 := by decide +kernel

private def box17503_12_gram487_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram487_run32.bind (run row17503Orientation.signs 4 0x429882a742a77296))).map Grid.toRows)
private def box17503_12_gram487_run40 : Option (Grid 11) := box17503_12_gram487_run40Rows.map Grid.ofRows
private theorem box17503_12_gram487_run40_eq : (box17503_12_gram487_run32.bind (run row17503Orientation.signs 4 0x429882a742a77296)) = box17503_12_gram487_run40 := by decide +kernel

private theorem box17503_12_gram487_run : box17503_12_gram486_left.bind (run row17503Orientation.signs 44 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a154a1a871a2519041873184318031403171a851a881a787a391835183a3814381) = box17503_12_gram487_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a154a1a871a2519041873184318031403171a851a881a787a391835183a3814381 box17503_12_gram487_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a154a1a871a25190418731843180314031 box17503_12_gram487_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a1 box17503_12_gram487_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980 box17503_12_gram487_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x429882a742a7729692767285978475a184a174a192a182a1 box17503_12_gram487_run32_eq (box17503_12_gram487_run40_eq)))))

def box17503_12_gram487 : Tree 11 := .close 44 0x429882a742a7729692767285978475a184a174a192a182a142a197817481a871a251425121a0a980a1875187a08771837083817387a175a154a1a871a2519041873184318031403171a851a881a787a391835183a3814381
private theorem box17503_12_gram487_checked : box17503_12_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram486_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram487_run (by decide +kernel)

private def box17503_12_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram486_right.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a1403171a851a85187a0875183708387a14381a08175a887a3a08384a1a38184318031))).map Grid.toRows)
private def box17503_12_gram488_run0 : Option (Grid 11) := box17503_12_gram488_run0Rows.map Grid.ofRows
private theorem box17503_12_gram488_run0_eq : (box17503_12_gram486_right.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a1403171a851a85187a0875183708387a14381a08175a887a3a08384a1a38184318031)) = box17503_12_gram488_run0 := by decide +kernel

private def box17503_12_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram488_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a1403171a851a85187a0875183708387a14381))).map Grid.toRows)
private def box17503_12_gram488_run8 : Option (Grid 11) := box17503_12_gram488_run8Rows.map Grid.ofRows
private theorem box17503_12_gram488_run8_eq : (box17503_12_gram488_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a1403171a851a85187a0875183708387a14381)) = box17503_12_gram488_run8 := by decide +kernel

private def box17503_12_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram488_run8.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a14031))).map Grid.toRows)
private def box17503_12_gram488_run16 : Option (Grid 11) := box17503_12_gram488_run16Rows.map Grid.ofRows
private theorem box17503_12_gram488_run16_eq : (box17503_12_gram488_run8.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a14031)) = box17503_12_gram488_run16 := by decide +kernel

private def box17503_12_gram488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram488_run16.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a1))).map Grid.toRows)
private def box17503_12_gram488_run24 : Option (Grid 11) := box17503_12_gram488_run24Rows.map Grid.ofRows
private theorem box17503_12_gram488_run24_eq : (box17503_12_gram488_run16.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a1)) = box17503_12_gram488_run24 := by decide +kernel

private def box17503_12_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram488_run24.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a2517251))).map Grid.toRows)
private def box17503_12_gram488_run32 : Option (Grid 11) := box17503_12_gram488_run32Rows.map Grid.ofRows
private theorem box17503_12_gram488_run32_eq : (box17503_12_gram488_run24.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a2517251)) = box17503_12_gram488_run32 := by decide +kernel

private def box17503_12_gram488_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram488_run32.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1))).map Grid.toRows)
private def box17503_12_gram488_run40 : Option (Grid 11) := box17503_12_gram488_run40Rows.map Grid.ofRows
private theorem box17503_12_gram488_run40_eq : (box17503_12_gram488_run32.bind (run row17503Orientation.signs 8 0x21a721977296927697629781a2517251924121a091a242a1)) = box17503_12_gram488_run40 := by decide +kernel

private def box17503_12_gram488_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram488_run40.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_12_gram488_run48 : Option (Grid 11) := box17503_12_gram488_run48Rows.map Grid.ofRows
private theorem box17503_12_gram488_run48_eq : (box17503_12_gram488_run40.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_12_gram488_run48 := by decide +kernel

private theorem box17503_12_gram488_run : box17503_12_gram486_right.bind (run row17503Orientation.signs 52 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a1403171a851a85187a0875183708387a14381a08175a887a3a08384a1a38184318031) = box17503_12_gram488_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a1403171a851a85187a0875183708387a14381a08175a887a3a08384a1a38184318031 box17503_12_gram488_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a1403171a851a85187a0875183708387a14381 box17503_12_gram488_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a14031 box17503_12_gram488_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a1 box17503_12_gram488_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a2517251 box17503_12_gram488_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x21a721977296927697629781a2517251924121a091a242a1 box17503_12_gram488_run40_eq (box17503_12_gram488_run48_eq))))))

def box17503_12_gram488 : Tree 11 := .close 52 0x21a721977296927697629781a2517251924121a091a242a1a25121a0a9805187927675a1a25172514251904121a0a25121a05187918375a154a19381a2515187918375a140a1403171a851a85187a0875183708387a14381a08175a887a3a08384a1a38184318031
private theorem box17503_12_gram488_checked : box17503_12_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram486_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram488_run (by decide +kernel)

def box17503_12_gram486 : Tree 11 := .split 2 0x53a8a381 1 8 (175674654394200) box17503_12_gram487 box17503_12_gram488
private theorem box17503_12_gram486_checked : box17503_12_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram485_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram486_run box17503_12_gram486_left_eq box17503_12_gram486_right_eq box17503_12_gram487_checked box17503_12_gram488_checked

private def box17503_12_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram485_right.bind (run row17503Orientation.signs 8 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a18791837083817387a1a871873171a881a787a575a1518375a853a851a887a3a381))).map Grid.toRows)
private def box17503_12_gram489_run0 : Option (Grid 11) := box17503_12_gram489_run0Rows.map Grid.ofRows
private theorem box17503_12_gram489_run0_eq : (box17503_12_gram485_right.bind (run row17503Orientation.signs 8 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a18791837083817387a1a871873171a881a787a575a1518375a853a851a887a3a381)) = box17503_12_gram489_run0 := by decide +kernel

private def box17503_12_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram489_run0.bind (run row17503Orientation.signs 8 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a18791837083817387a1a871873171a881a7))).map Grid.toRows)
private def box17503_12_gram489_run8 : Option (Grid 11) := box17503_12_gram489_run8Rows.map Grid.ofRows
private theorem box17503_12_gram489_run8_eq : (box17503_12_gram489_run0.bind (run row17503Orientation.signs 8 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a18791837083817387a1a871873171a881a7)) = box17503_12_gram489_run8 := by decide +kernel

private def box17503_12_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram489_run8.bind (run row17503Orientation.signs 8 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a187))).map Grid.toRows)
private def box17503_12_gram489_run16 : Option (Grid 11) := box17503_12_gram489_run16Rows.map Grid.ofRows
private theorem box17503_12_gram489_run16_eq : (box17503_12_gram489_run8.bind (run row17503Orientation.signs 8 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a187)) = box17503_12_gram489_run16 := by decide +kernel

private def box17503_12_gram489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram489_run16.bind (run row17503Orientation.signs 8 0x721021a992769785a28572859184a974957475a184a174a154a197817481a871))).map Grid.toRows)
private def box17503_12_gram489_run24 : Option (Grid 11) := box17503_12_gram489_run24Rows.map Grid.ofRows
private theorem box17503_12_gram489_run24_eq : (box17503_12_gram489_run16.bind (run row17503Orientation.signs 8 0x721021a992769785a28572859184a974957475a184a174a154a197817481a871)) = box17503_12_gram489_run24 := by decide +kernel

private def box17503_12_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram489_run24.bind (run row17503Orientation.signs 8 0x721021a992769785a28572859184a974))).map Grid.toRows)
private def box17503_12_gram489_run32 : Option (Grid 11) := box17503_12_gram489_run32Rows.map Grid.ofRows
private theorem box17503_12_gram489_run32_eq : (box17503_12_gram489_run24.bind (run row17503Orientation.signs 8 0x721021a992769785a28572859184a974)) = box17503_12_gram489_run32 := by decide +kernel

private theorem box17503_12_gram489_run : box17503_12_gram485_right.bind (run row17503Orientation.signs 40 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a18791837083817387a1a871873171a881a787a575a1518375a853a851a887a3a381) = box17503_12_gram489_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a18791837083817387a1a871873171a881a787a575a1518375a853a851a887a3a381 box17503_12_gram489_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a18791837083817387a1a871873171a881a7 box17503_12_gram489_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a187 box17503_12_gram489_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x721021a992769785a28572859184a974957475a184a174a154a197817481a871 box17503_12_gram489_run24_eq (box17503_12_gram489_run32_eq))))

def box17503_12_gram489 : Tree 11 := .close 40 0x721021a992769785a28572859184a974957475a184a174a154a197817481a87184318270723075a871a851a881a7a18791837083817387a1a871873171a881a787a575a1518375a853a851a887a3a381
private theorem box17503_12_gram489_checked : box17503_12_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram485_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram489_run (by decide +kernel)

def box17503_12_gram485 : Tree 11 := .split 0 0x0 8 10 (-75534551577466) box17503_12_gram486 box17503_12_gram489
private theorem box17503_12_gram485_checked : box17503_12_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram481_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram485_run box17503_12_gram485_left_eq box17503_12_gram485_right_eq box17503_12_gram486_checked box17503_12_gram489_checked

def box17503_12_gram481 : Tree 11 := .split 0 0x0 1 10 (25825980293135) box17503_12_gram482 box17503_12_gram485
private theorem box17503_12_gram481_checked : box17503_12_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram479_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram481_run box17503_12_gram481_left_eq box17503_12_gram481_right_eq box17503_12_gram482_checked box17503_12_gram485_checked

def box17503_12_gram479 : Tree 11 := .split 0 0x0 1 8 (151543329000110) box17503_12_gram480 box17503_12_gram481
theorem box17503_12_gram479_checked : box17503_12_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram478_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram479_run box17503_12_gram479_left_eq box17503_12_gram479_right_eq box17503_12_gram480_checked box17503_12_gram481_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
