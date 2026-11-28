module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram224_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_13_gram225_run0 : Option (Grid 11) := box36653_13_gram225_run0Rows.map Grid.ofRows
private theorem box36653_13_gram225_run0_eq : (box36653_13_gram224_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_13_gram225_run0 := by decide +kernel

private theorem box36653_13_gram225_run : box36653_13_gram224_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_13_gram225_run0 :=
  box36653_13_gram225_run0_eq

private def box36653_13_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram225_run0 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram225_left : Option (Grid 11) := box36653_13_gram225_leftRows.map Grid.ofRows
private theorem box36653_13_gram225_left_eq : splitChild? row36653Orientation.signs box36653_13_gram225_run0 0 0 5 8 (-150724620255938) false = box36653_13_gram225_left := by decide +kernel

private def box36653_13_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram225_run0 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram225_right : Option (Grid 11) := box36653_13_gram225_rightRows.map Grid.ofRows
private theorem box36653_13_gram225_right_eq : splitChild? row36653Orientation.signs box36653_13_gram225_run0 0 0 5 8 (-150724620255938) true = box36653_13_gram225_right := by decide +kernel

private def box36653_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram225_left.bind (run row36653Orientation.signs 5 0x6184405165a854a881a5))).map Grid.toRows)
private def box36653_13_gram226_run0 : Option (Grid 11) := box36653_13_gram226_run0Rows.map Grid.ofRows
private theorem box36653_13_gram226_run0_eq : (box36653_13_gram225_left.bind (run row36653Orientation.signs 5 0x6184405165a854a881a5)) = box36653_13_gram226_run0 := by decide +kernel

private theorem box36653_13_gram226_run : box36653_13_gram225_left.bind (run row36653Orientation.signs 5 0x6184405165a854a881a5) = box36653_13_gram226_run0 :=
  box36653_13_gram226_run0_eq

private def box36653_13_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram226_run0 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram226_left : Option (Grid 11) := box36653_13_gram226_leftRows.map Grid.ofRows
private theorem box36653_13_gram226_left_eq : splitChild? row36653Orientation.signs box36653_13_gram226_run0 0 0 0 5 (175480232555112) false = box36653_13_gram226_left := by decide +kernel

private def box36653_13_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram226_run0 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram226_right : Option (Grid 11) := box36653_13_gram226_rightRows.map Grid.ofRows
private theorem box36653_13_gram226_right_eq : splitChild? row36653Orientation.signs box36653_13_gram226_run0 0 0 0 5 (175480232555112) true = box36653_13_gram226_right := by decide +kernel

private def box36653_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram226_left.bind (run row36653Orientation.signs 8 0x608480644051648064505410408664a0a685a052a28560526520821060522150))).map Grid.toRows)
private def box36653_13_gram227_run0 : Option (Grid 11) := box36653_13_gram227_run0Rows.map Grid.ofRows
private theorem box36653_13_gram227_run0_eq : (box36653_13_gram226_left.bind (run row36653Orientation.signs 8 0x608480644051648064505410408664a0a685a052a28560526520821060522150)) = box36653_13_gram227_run0 := by decide +kernel

private def box36653_13_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram227_run0.bind (run row36653Orientation.signs 8 0x608480644051648064505410408664a0))).map Grid.toRows)
private def box36653_13_gram227_run8 : Option (Grid 11) := box36653_13_gram227_run8Rows.map Grid.ofRows
private theorem box36653_13_gram227_run8_eq : (box36653_13_gram227_run0.bind (run row36653Orientation.signs 8 0x608480644051648064505410408664a0)) = box36653_13_gram227_run8 := by decide +kernel

private theorem box36653_13_gram227_run : box36653_13_gram226_left.bind (run row36653Orientation.signs 16 0x608480644051648064505410408664a0a685a052a28560526520821060522150) = box36653_13_gram227_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x608480644051648064505410408664a0a685a052a28560526520821060522150 box36653_13_gram227_run0_eq (box36653_13_gram227_run8_eq)

def box36653_13_gram227 : Tree 11 := .close 16 0x608480644051648064505410408664a0a685a052a28560526520821060522150
private theorem box36653_13_gram227_checked : box36653_13_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram226_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram227_run (by decide +kernel)

private def box36653_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram226_right.bind (run row36653Orientation.signs 8 0x64a860526520a685605265206052652060526520605265206120605240512150))).map Grid.toRows)
private def box36653_13_gram228_run0 : Option (Grid 11) := box36653_13_gram228_run0Rows.map Grid.ofRows
private theorem box36653_13_gram228_run0_eq : (box36653_13_gram226_right.bind (run row36653Orientation.signs 8 0x64a860526520a685605265206052652060526520605265206120605240512150)) = box36653_13_gram228_run0 := by decide +kernel

private def box36653_13_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram228_run0.bind (run row36653Orientation.signs 8 0x64a860526520a6856052652060526520))).map Grid.toRows)
private def box36653_13_gram228_run8 : Option (Grid 11) := box36653_13_gram228_run8Rows.map Grid.ofRows
private theorem box36653_13_gram228_run8_eq : (box36653_13_gram228_run0.bind (run row36653Orientation.signs 8 0x64a860526520a6856052652060526520)) = box36653_13_gram228_run8 := by decide +kernel

private theorem box36653_13_gram228_run : box36653_13_gram226_right.bind (run row36653Orientation.signs 16 0x64a860526520a685605265206052652060526520605265206120605240512150) = box36653_13_gram228_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x64a860526520a685605265206052652060526520605265206120605240512150 box36653_13_gram228_run0_eq (box36653_13_gram228_run8_eq)

private def box36653_13_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram228_run8 0 0 0 8 (26946558760064) false).map Grid.toRows)
private def box36653_13_gram228_left : Option (Grid 11) := box36653_13_gram228_leftRows.map Grid.ofRows
private theorem box36653_13_gram228_left_eq : splitChild? row36653Orientation.signs box36653_13_gram228_run8 0 0 0 8 (26946558760064) false = box36653_13_gram228_left := by decide +kernel

private def box36653_13_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram228_run8 0 0 0 8 (26946558760064) true).map Grid.toRows)
private def box36653_13_gram228_right : Option (Grid 11) := box36653_13_gram228_rightRows.map Grid.ofRows
private theorem box36653_13_gram228_right_eq : splitChild? row36653Orientation.signs box36653_13_gram228_run8 0 0 0 8 (26946558760064) true = box36653_13_gram228_right := by decide +kernel

private def box36653_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram228_left.bind (run row36653Orientation.signs 8 0x4083806340634361648063804380618031808150))).map Grid.toRows)
private def box36653_13_gram229_run0 : Option (Grid 11) := box36653_13_gram229_run0Rows.map Grid.ofRows
private theorem box36653_13_gram229_run0_eq : (box36653_13_gram228_left.bind (run row36653Orientation.signs 8 0x4083806340634361648063804380618031808150)) = box36653_13_gram229_run0 := by decide +kernel

private def box36653_13_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram229_run0.bind (run row36653Orientation.signs 2 0x40838063))).map Grid.toRows)
private def box36653_13_gram229_run8 : Option (Grid 11) := box36653_13_gram229_run8Rows.map Grid.ofRows
private theorem box36653_13_gram229_run8_eq : (box36653_13_gram229_run0.bind (run row36653Orientation.signs 2 0x40838063)) = box36653_13_gram229_run8 := by decide +kernel

private theorem box36653_13_gram229_run : box36653_13_gram228_left.bind (run row36653Orientation.signs 10 0x4083806340634361648063804380618031808150) = box36653_13_gram229_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4083806340634361648063804380618031808150 box36653_13_gram229_run0_eq (box36653_13_gram229_run8_eq)

def box36653_13_gram229 : Tree 11 := .close 10 0x4083806340634361648063804380618031808150
private theorem box36653_13_gram229_checked : box36653_13_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram228_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram229_run (by decide +kernel)

private def box36653_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram228_right.bind (run row36653Orientation.signs 7 0x4083406343616480438031808150))).map Grid.toRows)
private def box36653_13_gram230_run0 : Option (Grid 11) := box36653_13_gram230_run0Rows.map Grid.ofRows
private theorem box36653_13_gram230_run0_eq : (box36653_13_gram228_right.bind (run row36653Orientation.signs 7 0x4083406343616480438031808150)) = box36653_13_gram230_run0 := by decide +kernel

private theorem box36653_13_gram230_run : box36653_13_gram228_right.bind (run row36653Orientation.signs 7 0x4083406343616480438031808150) = box36653_13_gram230_run0 :=
  box36653_13_gram230_run0_eq

def box36653_13_gram230 : Tree 11 := .close 7 0x4083406343616480438031808150
private theorem box36653_13_gram230_checked : box36653_13_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram228_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram230_run (by decide +kernel)

def box36653_13_gram228 : Tree 11 := .split 16 0x64a860526520a685605265206052652060526520605265206120605240512150 0 8 (26946558760064) box36653_13_gram229 box36653_13_gram230
private theorem box36653_13_gram228_checked : box36653_13_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram226_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram228_run box36653_13_gram228_left_eq box36653_13_gram228_right_eq box36653_13_gram229_checked box36653_13_gram230_checked

def box36653_13_gram226 : Tree 11 := .split 5 0x6184405165a854a881a5 0 5 (175480232555112) box36653_13_gram227 box36653_13_gram228
private theorem box36653_13_gram226_checked : box36653_13_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram225_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram226_run box36653_13_gram226_left_eq box36653_13_gram226_right_eq box36653_13_gram227_checked box36653_13_gram228_checked

private theorem box36653_13_gram231_run : box36653_13_gram225_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram225_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram225_right

private def box36653_13_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram225_right 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram231_left : Option (Grid 11) := box36653_13_gram231_leftRows.map Grid.ofRows
private theorem box36653_13_gram231_left_eq : splitChild? row36653Orientation.signs box36653_13_gram225_right 0 0 0 5 (175480232555112) false = box36653_13_gram231_left := by decide +kernel

private def box36653_13_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram225_right 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram231_right : Option (Grid 11) := box36653_13_gram231_rightRows.map Grid.ofRows
private theorem box36653_13_gram231_right_eq : splitChild? row36653Orientation.signs box36653_13_gram225_right 0 0 0 5 (175480232555112) true = box36653_13_gram231_right := by decide +kernel

private def box36653_13_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram231_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram232_run0 : Option (Grid 11) := box36653_13_gram232_run0Rows.map Grid.ofRows
private theorem box36653_13_gram232_run0_eq : (box36653_13_gram231_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram232_run0 := by decide +kernel

private theorem box36653_13_gram232_run : box36653_13_gram231_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram232_run0 :=
  box36653_13_gram232_run0_eq

private def box36653_13_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram232_run0 0 0 0 8 (26946558760064) false).map Grid.toRows)
private def box36653_13_gram232_left : Option (Grid 11) := box36653_13_gram232_leftRows.map Grid.ofRows
private theorem box36653_13_gram232_left_eq : splitChild? row36653Orientation.signs box36653_13_gram232_run0 0 0 0 8 (26946558760064) false = box36653_13_gram232_left := by decide +kernel

private def box36653_13_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram232_run0 0 0 0 8 (26946558760064) true).map Grid.toRows)
private def box36653_13_gram232_right : Option (Grid 11) := box36653_13_gram232_rightRows.map Grid.ofRows
private theorem box36653_13_gram232_right_eq : splitChild? row36653Orientation.signs box36653_13_gram232_run0 0 0 0 8 (26946558760064) true = box36653_13_gram232_right := by decide +kernel

private def box36653_13_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram232_left.bind (run row36653Orientation.signs 7 0xa365a68565206120531060833180))).map Grid.toRows)
private def box36653_13_gram233_run0 : Option (Grid 11) := box36653_13_gram233_run0Rows.map Grid.ofRows
private theorem box36653_13_gram233_run0_eq : (box36653_13_gram232_left.bind (run row36653Orientation.signs 7 0xa365a68565206120531060833180)) = box36653_13_gram233_run0 := by decide +kernel

private theorem box36653_13_gram233_run : box36653_13_gram232_left.bind (run row36653Orientation.signs 7 0xa365a68565206120531060833180) = box36653_13_gram233_run0 :=
  box36653_13_gram233_run0_eq

private def box36653_13_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram233_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram233_left : Option (Grid 11) := box36653_13_gram233_leftRows.map Grid.ofRows
private theorem box36653_13_gram233_left_eq : splitChild? row36653Orientation.signs box36653_13_gram233_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram233_left := by decide +kernel

private def box36653_13_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram233_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram233_right : Option (Grid 11) := box36653_13_gram233_rightRows.map Grid.ofRows
private theorem box36653_13_gram233_right_eq : splitChild? row36653Orientation.signs box36653_13_gram233_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram233_right := by decide +kernel

private def box36653_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram233_left.bind (run row36653Orientation.signs 8 0x2186826565a461848164a65464806520612054104086a68561846052405165a864a8a68582508150))).map Grid.toRows)
private def box36653_13_gram234_run0 : Option (Grid 11) := box36653_13_gram234_run0Rows.map Grid.ofRows
private theorem box36653_13_gram234_run0_eq : (box36653_13_gram233_left.bind (run row36653Orientation.signs 8 0x2186826565a461848164a65464806520612054104086a68561846052405165a864a8a68582508150)) = box36653_13_gram234_run0 := by decide +kernel

private def box36653_13_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram234_run0.bind (run row36653Orientation.signs 8 0x2186826565a461848164a65464806520612054104086a685))).map Grid.toRows)
private def box36653_13_gram234_run8 : Option (Grid 11) := box36653_13_gram234_run8Rows.map Grid.ofRows
private theorem box36653_13_gram234_run8_eq : (box36653_13_gram234_run0.bind (run row36653Orientation.signs 8 0x2186826565a461848164a65464806520612054104086a685)) = box36653_13_gram234_run8 := by decide +kernel

private def box36653_13_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram234_run8.bind (run row36653Orientation.signs 4 0x2186826565a46184))).map Grid.toRows)
private def box36653_13_gram234_run16 : Option (Grid 11) := box36653_13_gram234_run16Rows.map Grid.ofRows
private theorem box36653_13_gram234_run16_eq : (box36653_13_gram234_run8.bind (run row36653Orientation.signs 4 0x2186826565a46184)) = box36653_13_gram234_run16 := by decide +kernel

private theorem box36653_13_gram234_run : box36653_13_gram233_left.bind (run row36653Orientation.signs 20 0x2186826565a461848164a65464806520612054104086a68561846052405165a864a8a68582508150) = box36653_13_gram234_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x2186826565a461848164a65464806520612054104086a68561846052405165a864a8a68582508150 box36653_13_gram234_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x2186826565a461848164a65464806520612054104086a685 box36653_13_gram234_run8_eq (box36653_13_gram234_run16_eq))

def box36653_13_gram234 : Tree 11 := .close 20 0x2186826565a461848164a65464806520612054104086a68561846052405165a864a8a68582508150
private theorem box36653_13_gram234_checked : box36653_13_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram233_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram234_run (by decide +kernel)

private def box36653_13_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram233_right.bind (run row36653Orientation.signs 8 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a18064a853a8a685a085a365a052605265325310321053a8a685a285318082508150))).map Grid.toRows)
private def box36653_13_gram235_run0 : Option (Grid 11) := box36653_13_gram235_run0Rows.map Grid.ofRows
private theorem box36653_13_gram235_run0_eq : (box36653_13_gram233_right.bind (run row36653Orientation.signs 8 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a18064a853a8a685a085a365a052605265325310321053a8a685a285318082508150)) = box36653_13_gram235_run0 := by decide +kernel

private def box36653_13_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram235_run0.bind (run row36653Orientation.signs 8 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a18064a853a8a685a085a365a05260526532))).map Grid.toRows)
private def box36653_13_gram235_run8 : Option (Grid 11) := box36653_13_gram235_run8Rows.map Grid.ofRows
private theorem box36653_13_gram235_run8_eq : (box36653_13_gram235_run0.bind (run row36653Orientation.signs 8 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a18064a853a8a685a085a365a05260526532)) = box36653_13_gram235_run8 := by decide +kernel

private def box36653_13_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram235_run8.bind (run row36653Orientation.signs 8 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a180))).map Grid.toRows)
private def box36653_13_gram235_run16 : Option (Grid 11) := box36653_13_gram235_run16Rows.map Grid.ofRows
private theorem box36653_13_gram235_run16_eq : (box36653_13_gram235_run8.bind (run row36653Orientation.signs 8 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a180)) = box36653_13_gram235_run16 := by decide +kernel

private def box36653_13_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram235_run16.bind (run row36653Orientation.signs 8 0x5042405154205410428640866051648061a464a1))).map Grid.toRows)
private def box36653_13_gram235_run24 : Option (Grid 11) := box36653_13_gram235_run24Rows.map Grid.ofRows
private theorem box36653_13_gram235_run24_eq : (box36653_13_gram235_run16.bind (run row36653Orientation.signs 8 0x5042405154205410428640866051648061a464a1)) = box36653_13_gram235_run24 := by decide +kernel

private def box36653_13_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram235_run24.bind (run row36653Orientation.signs 2 0x50424051))).map Grid.toRows)
private def box36653_13_gram235_run32 : Option (Grid 11) := box36653_13_gram235_run32Rows.map Grid.ofRows
private theorem box36653_13_gram235_run32_eq : (box36653_13_gram235_run24.bind (run row36653Orientation.signs 2 0x50424051)) = box36653_13_gram235_run32 := by decide +kernel

private theorem box36653_13_gram235_run : box36653_13_gram233_right.bind (run row36653Orientation.signs 34 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a18064a853a8a685a085a365a052605265325310321053a8a685a285318082508150) = box36653_13_gram235_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a18064a853a8a685a085a365a052605265325310321053a8a685a285318082508150 box36653_13_gram235_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a18064a853a8a685a085a365a05260526532 box36653_13_gram235_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a180 box36653_13_gram235_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x5042405154205410428640866051648061a464a1 box36653_13_gram235_run24_eq (box36653_13_gram235_run32_eq))))

def box36653_13_gram235 : Tree 11 := .close 34 0x5042405154205410428640866051648061a464a1405154a6a165618460526532a680a18064a853a8a685a085a365a052605265325310321053a8a685a285318082508150
private theorem box36653_13_gram235_checked : box36653_13_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram233_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram235_run (by decide +kernel)

def box36653_13_gram233 : Tree 11 := .split 7 0xa365a68565206120531060833180 5 8 (-125969007956764) box36653_13_gram234 box36653_13_gram235
private theorem box36653_13_gram233_checked : box36653_13_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram232_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram233_run box36653_13_gram233_left_eq box36653_13_gram233_right_eq box36653_13_gram234_checked box36653_13_gram235_checked

private theorem box36653_13_gram236_run : box36653_13_gram232_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram232_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram232_right

private def box36653_13_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram232_right 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram236_left : Option (Grid 11) := box36653_13_gram236_leftRows.map Grid.ofRows
private theorem box36653_13_gram236_left_eq : splitChild? row36653Orientation.signs box36653_13_gram232_right 0 0 5 8 (-125969007956764) false = box36653_13_gram236_left := by decide +kernel

private def box36653_13_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram232_right 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram236_right : Option (Grid 11) := box36653_13_gram236_rightRows.map Grid.ofRows
private theorem box36653_13_gram236_right_eq : splitChild? row36653Orientation.signs box36653_13_gram232_right 0 0 5 8 (-125969007956764) true = box36653_13_gram236_right := by decide +kernel

private def box36653_13_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram236_left.bind (run row36653Orientation.signs 2 0x605265a8))).map Grid.toRows)
private def box36653_13_gram237_run0 : Option (Grid 11) := box36653_13_gram237_run0Rows.map Grid.ofRows
private theorem box36653_13_gram237_run0_eq : (box36653_13_gram236_left.bind (run row36653Orientation.signs 2 0x605265a8)) = box36653_13_gram237_run0 := by decide +kernel

private theorem box36653_13_gram237_run : box36653_13_gram236_left.bind (run row36653Orientation.signs 2 0x605265a8) = box36653_13_gram237_run0 :=
  box36653_13_gram237_run0_eq

private def box36653_13_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram237_run0 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram237_left : Option (Grid 11) := box36653_13_gram237_leftRows.map Grid.ofRows
private theorem box36653_13_gram237_left_eq : splitChild? row36653Orientation.signs box36653_13_gram237_run0 0 0 0 5 (163102426405524) false = box36653_13_gram237_left := by decide +kernel

private def box36653_13_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram237_run0 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram237_right : Option (Grid 11) := box36653_13_gram237_rightRows.map Grid.ofRows
private theorem box36653_13_gram237_right_eq : splitChild? row36653Orientation.signs box36653_13_gram237_run0 0 0 0 5 (163102426405524) true = box36653_13_gram237_right := by decide +kernel

private def box36653_13_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram237_left.bind (run row36653Orientation.signs 8 0x503232613160325053a8a365618460526132658061205310321064a853a8a386a6856582605231808250815021506520))).map Grid.toRows)
private def box36653_13_gram238_run0 : Option (Grid 11) := box36653_13_gram238_run0Rows.map Grid.ofRows
private theorem box36653_13_gram238_run0_eq : (box36653_13_gram237_left.bind (run row36653Orientation.signs 8 0x503232613160325053a8a365618460526132658061205310321064a853a8a386a6856582605231808250815021506520)) = box36653_13_gram238_run0 := by decide +kernel

private def box36653_13_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram238_run0.bind (run row36653Orientation.signs 8 0x503232613160325053a8a365618460526132658061205310321064a853a8a386))).map Grid.toRows)
private def box36653_13_gram238_run8 : Option (Grid 11) := box36653_13_gram238_run8Rows.map Grid.ofRows
private theorem box36653_13_gram238_run8_eq : (box36653_13_gram238_run0.bind (run row36653Orientation.signs 8 0x503232613160325053a8a365618460526132658061205310321064a853a8a386)) = box36653_13_gram238_run8 := by decide +kernel

private def box36653_13_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram238_run8.bind (run row36653Orientation.signs 8 0x503232613160325053a8a36561846052))).map Grid.toRows)
private def box36653_13_gram238_run16 : Option (Grid 11) := box36653_13_gram238_run16Rows.map Grid.ofRows
private theorem box36653_13_gram238_run16_eq : (box36653_13_gram238_run8.bind (run row36653Orientation.signs 8 0x503232613160325053a8a36561846052)) = box36653_13_gram238_run16 := by decide +kernel

private theorem box36653_13_gram238_run : box36653_13_gram237_left.bind (run row36653Orientation.signs 24 0x503232613160325053a8a365618460526132658061205310321064a853a8a386a6856582605231808250815021506520) = box36653_13_gram238_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x503232613160325053a8a365618460526132658061205310321064a853a8a386a6856582605231808250815021506520 box36653_13_gram238_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x503232613160325053a8a365618460526132658061205310321064a853a8a386 box36653_13_gram238_run8_eq (box36653_13_gram238_run16_eq))

def box36653_13_gram238 : Tree 11 := .close 24 0x503232613160325053a8a365618460526132658061205310321064a853a8a386a6856582605231808250815021506520
private theorem box36653_13_gram238_checked : box36653_13_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram237_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram238_run (by decide +kernel)

private def box36653_13_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram237_right.bind (run row36653Orientation.signs 8 0x6132618464a04051a083a052605261203210a685a28565823180825081502150))).map Grid.toRows)
private def box36653_13_gram239_run0 : Option (Grid 11) := box36653_13_gram239_run0Rows.map Grid.ofRows
private theorem box36653_13_gram239_run0_eq : (box36653_13_gram237_right.bind (run row36653Orientation.signs 8 0x6132618464a04051a083a052605261203210a685a28565823180825081502150)) = box36653_13_gram239_run0 := by decide +kernel

private def box36653_13_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram239_run0.bind (run row36653Orientation.signs 8 0x6132618464a04051a083a05260526120))).map Grid.toRows)
private def box36653_13_gram239_run8 : Option (Grid 11) := box36653_13_gram239_run8Rows.map Grid.ofRows
private theorem box36653_13_gram239_run8_eq : (box36653_13_gram239_run0.bind (run row36653Orientation.signs 8 0x6132618464a04051a083a05260526120)) = box36653_13_gram239_run8 := by decide +kernel

private theorem box36653_13_gram239_run : box36653_13_gram237_right.bind (run row36653Orientation.signs 16 0x6132618464a04051a083a052605261203210a685a28565823180825081502150) = box36653_13_gram239_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6132618464a04051a083a052605261203210a685a28565823180825081502150 box36653_13_gram239_run0_eq (box36653_13_gram239_run8_eq)

private def box36653_13_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram239_run8 0 0 0 8 (39324364909651) false).map Grid.toRows)
private def box36653_13_gram239_left : Option (Grid 11) := box36653_13_gram239_leftRows.map Grid.ofRows
private theorem box36653_13_gram239_left_eq : splitChild? row36653Orientation.signs box36653_13_gram239_run8 0 0 0 8 (39324364909651) false = box36653_13_gram239_left := by decide +kernel

private def box36653_13_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram239_run8 0 0 0 8 (39324364909651) true).map Grid.toRows)
private def box36653_13_gram239_right : Option (Grid 11) := box36653_13_gram239_rightRows.map Grid.ofRows
private theorem box36653_13_gram239_right_eq : splitChild? row36653Orientation.signs box36653_13_gram239_run8 0 0 0 8 (39324364909651) true = box36653_13_gram239_right := by decide +kernel

private def box36653_13_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram239_left.bind (run row36653Orientation.signs 8 0x5210218661848162643143806180318082508150))).map Grid.toRows)
private def box36653_13_gram240_run0 : Option (Grid 11) := box36653_13_gram240_run0Rows.map Grid.ofRows
private theorem box36653_13_gram240_run0_eq : (box36653_13_gram239_left.bind (run row36653Orientation.signs 8 0x5210218661848162643143806180318082508150)) = box36653_13_gram240_run0 := by decide +kernel

private def box36653_13_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram240_run0.bind (run row36653Orientation.signs 2 0x52102186))).map Grid.toRows)
private def box36653_13_gram240_run8 : Option (Grid 11) := box36653_13_gram240_run8Rows.map Grid.ofRows
private theorem box36653_13_gram240_run8_eq : (box36653_13_gram240_run0.bind (run row36653Orientation.signs 2 0x52102186)) = box36653_13_gram240_run8 := by decide +kernel

private theorem box36653_13_gram240_run : box36653_13_gram239_left.bind (run row36653Orientation.signs 10 0x5210218661848162643143806180318082508150) = box36653_13_gram240_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5210218661848162643143806180318082508150 box36653_13_gram240_run0_eq (box36653_13_gram240_run8_eq)

def box36653_13_gram240 : Tree 11 := .close 10 0x5210218661848162643143806180318082508150
private theorem box36653_13_gram240_checked : box36653_13_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram239_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram240_run (by decide +kernel)

private def box36653_13_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram239_right.bind (run row36653Orientation.signs 8 0x32818261326131608140218640866184608164314380618031808150))).map Grid.toRows)
private def box36653_13_gram241_run0 : Option (Grid 11) := box36653_13_gram241_run0Rows.map Grid.ofRows
private theorem box36653_13_gram241_run0_eq : (box36653_13_gram239_right.bind (run row36653Orientation.signs 8 0x32818261326131608140218640866184608164314380618031808150)) = box36653_13_gram241_run0 := by decide +kernel

private def box36653_13_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram241_run0.bind (run row36653Orientation.signs 6 0x328182613261316081402186))).map Grid.toRows)
private def box36653_13_gram241_run8 : Option (Grid 11) := box36653_13_gram241_run8Rows.map Grid.ofRows
private theorem box36653_13_gram241_run8_eq : (box36653_13_gram241_run0.bind (run row36653Orientation.signs 6 0x328182613261316081402186)) = box36653_13_gram241_run8 := by decide +kernel

private theorem box36653_13_gram241_run : box36653_13_gram239_right.bind (run row36653Orientation.signs 14 0x32818261326131608140218640866184608164314380618031808150) = box36653_13_gram241_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32818261326131608140218640866184608164314380618031808150 box36653_13_gram241_run0_eq (box36653_13_gram241_run8_eq)

def box36653_13_gram241 : Tree 11 := .close 14 0x32818261326131608140218640866184608164314380618031808150
private theorem box36653_13_gram241_checked : box36653_13_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram239_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram241_run (by decide +kernel)

def box36653_13_gram239 : Tree 11 := .split 16 0x6132618464a04051a083a052605261203210a685a28565823180825081502150 0 8 (39324364909651) box36653_13_gram240 box36653_13_gram241
private theorem box36653_13_gram239_checked : box36653_13_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram237_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram239_run box36653_13_gram239_left_eq box36653_13_gram239_right_eq box36653_13_gram240_checked box36653_13_gram241_checked

def box36653_13_gram237 : Tree 11 := .split 2 0x605265a8 0 5 (163102426405524) box36653_13_gram238 box36653_13_gram239
private theorem box36653_13_gram237_checked : box36653_13_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram236_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram237_run box36653_13_gram237_left_eq box36653_13_gram237_right_eq box36653_13_gram238_checked box36653_13_gram239_checked

private def box36653_13_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram236_right.bind (run row36653Orientation.signs 8 0x64a0a083a680a386a0834051a680a380a085a083a05260323210a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_13_gram242_run0 : Option (Grid 11) := box36653_13_gram242_run0Rows.map Grid.ofRows
private theorem box36653_13_gram242_run0_eq : (box36653_13_gram236_right.bind (run row36653Orientation.signs 8 0x64a0a083a680a386a0834051a680a380a085a083a05260323210a386a685a2856582318082508150)) = box36653_13_gram242_run0 := by decide +kernel

private def box36653_13_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram242_run0.bind (run row36653Orientation.signs 8 0x64a0a083a680a386a0834051a680a380a085a083a0526032))).map Grid.toRows)
private def box36653_13_gram242_run8 : Option (Grid 11) := box36653_13_gram242_run8Rows.map Grid.ofRows
private theorem box36653_13_gram242_run8_eq : (box36653_13_gram242_run0.bind (run row36653Orientation.signs 8 0x64a0a083a680a386a0834051a680a380a085a083a0526032)) = box36653_13_gram242_run8 := by decide +kernel

private def box36653_13_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram242_run8.bind (run row36653Orientation.signs 4 0x64a0a083a680a386))).map Grid.toRows)
private def box36653_13_gram242_run16 : Option (Grid 11) := box36653_13_gram242_run16Rows.map Grid.ofRows
private theorem box36653_13_gram242_run16_eq : (box36653_13_gram242_run8.bind (run row36653Orientation.signs 4 0x64a0a083a680a386)) = box36653_13_gram242_run16 := by decide +kernel

private theorem box36653_13_gram242_run : box36653_13_gram236_right.bind (run row36653Orientation.signs 20 0x64a0a083a680a386a0834051a680a380a085a083a05260323210a386a685a2856582318082508150) = box36653_13_gram242_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x64a0a083a680a386a0834051a680a380a085a083a05260323210a386a685a2856582318082508150 box36653_13_gram242_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x64a0a083a680a386a0834051a680a380a085a083a0526032 box36653_13_gram242_run8_eq (box36653_13_gram242_run16_eq))

private def box36653_13_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram242_run16 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram242_left : Option (Grid 11) := box36653_13_gram242_leftRows.map Grid.ofRows
private theorem box36653_13_gram242_left_eq : splitChild? row36653Orientation.signs box36653_13_gram242_run16 0 0 0 5 (163102426405524) false = box36653_13_gram242_left := by decide +kernel

private def box36653_13_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram242_run16 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram242_right : Option (Grid 11) := box36653_13_gram242_rightRows.map Grid.ofRows
private theorem box36653_13_gram242_right_eq : splitChild? row36653Orientation.signs box36653_13_gram242_run16 0 0 0 5 (163102426405524) true = box36653_13_gram242_right := by decide +kernel

private def box36653_13_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram242_left.bind (run row36653Orientation.signs 8 0x61323261632132503150612053a8a36560a4618465824081538031808250815021505310))).map Grid.toRows)
private def box36653_13_gram243_run0 : Option (Grid 11) := box36653_13_gram243_run0Rows.map Grid.ofRows
private theorem box36653_13_gram243_run0_eq : (box36653_13_gram242_left.bind (run row36653Orientation.signs 8 0x61323261632132503150612053a8a36560a4618465824081538031808250815021505310)) = box36653_13_gram243_run0 := by decide +kernel

private def box36653_13_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram243_run0.bind (run row36653Orientation.signs 8 0x61323261632132503150612053a8a36560a46184))).map Grid.toRows)
private def box36653_13_gram243_run8 : Option (Grid 11) := box36653_13_gram243_run8Rows.map Grid.ofRows
private theorem box36653_13_gram243_run8_eq : (box36653_13_gram243_run0.bind (run row36653Orientation.signs 8 0x61323261632132503150612053a8a36560a46184)) = box36653_13_gram243_run8 := by decide +kernel

private def box36653_13_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram243_run8.bind (run row36653Orientation.signs 2 0x61323261))).map Grid.toRows)
private def box36653_13_gram243_run16 : Option (Grid 11) := box36653_13_gram243_run16Rows.map Grid.ofRows
private theorem box36653_13_gram243_run16_eq : (box36653_13_gram243_run8.bind (run row36653Orientation.signs 2 0x61323261)) = box36653_13_gram243_run16 := by decide +kernel

private theorem box36653_13_gram243_run : box36653_13_gram242_left.bind (run row36653Orientation.signs 18 0x61323261632132503150612053a8a36560a4618465824081538031808250815021505310) = box36653_13_gram243_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x61323261632132503150612053a8a36560a4618465824081538031808250815021505310 box36653_13_gram243_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x61323261632132503150612053a8a36560a46184 box36653_13_gram243_run8_eq (box36653_13_gram243_run16_eq))

def box36653_13_gram243 : Tree 11 := .close 18 0x61323261632132503150612053a8a36560a4618465824081538031808250815021505310
private theorem box36653_13_gram243_checked : box36653_13_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram242_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram243_run (by decide +kernel)

private def box36653_13_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram242_right.bind (run row36653Orientation.signs 8 0x63213210618461a23162615264a03210a285618465824081a1803180825081502150))).map Grid.toRows)
private def box36653_13_gram244_run0 : Option (Grid 11) := box36653_13_gram244_run0Rows.map Grid.ofRows
private theorem box36653_13_gram244_run0_eq : (box36653_13_gram242_right.bind (run row36653Orientation.signs 8 0x63213210618461a23162615264a03210a285618465824081a1803180825081502150)) = box36653_13_gram244_run0 := by decide +kernel

private def box36653_13_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram244_run0.bind (run row36653Orientation.signs 8 0x63213210618461a23162615264a03210a285))).map Grid.toRows)
private def box36653_13_gram244_run8 : Option (Grid 11) := box36653_13_gram244_run8Rows.map Grid.ofRows
private theorem box36653_13_gram244_run8_eq : (box36653_13_gram244_run0.bind (run row36653Orientation.signs 8 0x63213210618461a23162615264a03210a285)) = box36653_13_gram244_run8 := by decide +kernel

private def box36653_13_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram244_run8.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_13_gram244_run16 : Option (Grid 11) := box36653_13_gram244_run16Rows.map Grid.ofRows
private theorem box36653_13_gram244_run16_eq : (box36653_13_gram244_run8.bind (run row36653Orientation.signs 1 0x6321)) = box36653_13_gram244_run16 := by decide +kernel

private theorem box36653_13_gram244_run : box36653_13_gram242_right.bind (run row36653Orientation.signs 17 0x63213210618461a23162615264a03210a285618465824081a1803180825081502150) = box36653_13_gram244_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x63213210618461a23162615264a03210a285618465824081a1803180825081502150 box36653_13_gram244_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x63213210618461a23162615264a03210a285 box36653_13_gram244_run8_eq (box36653_13_gram244_run16_eq))

def box36653_13_gram244 : Tree 11 := .close 17 0x63213210618461a23162615264a03210a285618465824081a1803180825081502150
private theorem box36653_13_gram244_checked : box36653_13_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram242_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram244_run (by decide +kernel)

def box36653_13_gram242 : Tree 11 := .split 20 0x64a0a083a680a386a0834051a680a380a085a083a05260323210a386a685a2856582318082508150 0 5 (163102426405524) box36653_13_gram243 box36653_13_gram244
private theorem box36653_13_gram242_checked : box36653_13_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram236_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram242_run box36653_13_gram242_left_eq box36653_13_gram242_right_eq box36653_13_gram243_checked box36653_13_gram244_checked

def box36653_13_gram236 : Tree 11 := .split 0 0x0 5 8 (-125969007956764) box36653_13_gram237 box36653_13_gram242
private theorem box36653_13_gram236_checked : box36653_13_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram232_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram236_run box36653_13_gram236_left_eq box36653_13_gram236_right_eq box36653_13_gram237_checked box36653_13_gram242_checked

def box36653_13_gram232 : Tree 11 := .split 1 0x2150 0 8 (26946558760064) box36653_13_gram233 box36653_13_gram236
private theorem box36653_13_gram232_checked : box36653_13_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram231_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram232_run box36653_13_gram232_left_eq box36653_13_gram232_right_eq box36653_13_gram233_checked box36653_13_gram236_checked

private def box36653_13_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram231_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram245_run0 : Option (Grid 11) := box36653_13_gram245_run0Rows.map Grid.ofRows
private theorem box36653_13_gram245_run0_eq : (box36653_13_gram231_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram245_run0 := by decide +kernel

private theorem box36653_13_gram245_run : box36653_13_gram231_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram245_run0 :=
  box36653_13_gram245_run0_eq

private def box36653_13_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram245_run0 0 0 0 8 (26946558760064) false).map Grid.toRows)
private def box36653_13_gram245_left : Option (Grid 11) := box36653_13_gram245_leftRows.map Grid.ofRows
private theorem box36653_13_gram245_left_eq : splitChild? row36653Orientation.signs box36653_13_gram245_run0 0 0 0 8 (26946558760064) false = box36653_13_gram245_left := by decide +kernel

private def box36653_13_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram245_run0 0 0 0 8 (26946558760064) true).map Grid.toRows)
private def box36653_13_gram245_right : Option (Grid 11) := box36653_13_gram245_rightRows.map Grid.ofRows
private theorem box36653_13_gram245_right_eq : splitChild? row36653Orientation.signs box36653_13_gram245_run0 0 0 0 8 (26946558760064) true = box36653_13_gram245_right := by decide +kernel

private def box36653_13_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram245_left.bind (run row36653Orientation.signs 6 0x605265206120605265206083))).map Grid.toRows)
private def box36653_13_gram246_run0 : Option (Grid 11) := box36653_13_gram246_run0Rows.map Grid.ofRows
private theorem box36653_13_gram246_run0_eq : (box36653_13_gram245_left.bind (run row36653Orientation.signs 6 0x605265206120605265206083)) = box36653_13_gram246_run0 := by decide +kernel

private theorem box36653_13_gram246_run : box36653_13_gram245_left.bind (run row36653Orientation.signs 6 0x605265206120605265206083) = box36653_13_gram246_run0 :=
  box36653_13_gram246_run0_eq

private def box36653_13_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram246_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram246_left : Option (Grid 11) := box36653_13_gram246_leftRows.map Grid.ofRows
private theorem box36653_13_gram246_left_eq : splitChild? row36653Orientation.signs box36653_13_gram246_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram246_left := by decide +kernel

private def box36653_13_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram246_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram246_right : Option (Grid 11) := box36653_13_gram246_rightRows.map Grid.ofRows
private theorem box36653_13_gram246_right_eq : splitChild? row36653Orientation.signs box36653_13_gram246_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram246_right := by decide +kernel

private def box36653_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram246_left.bind (run row36653Orientation.signs 8 0x80646052405164806520541040866052405165a864a8a685))).map Grid.toRows)
private def box36653_13_gram247_run0 : Option (Grid 11) := box36653_13_gram247_run0Rows.map Grid.ofRows
private theorem box36653_13_gram247_run0_eq : (box36653_13_gram246_left.bind (run row36653Orientation.signs 8 0x80646052405164806520541040866052405165a864a8a685)) = box36653_13_gram247_run0 := by decide +kernel

private def box36653_13_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram247_run0.bind (run row36653Orientation.signs 4 0x8064605240516480))).map Grid.toRows)
private def box36653_13_gram247_run8 : Option (Grid 11) := box36653_13_gram247_run8Rows.map Grid.ofRows
private theorem box36653_13_gram247_run8_eq : (box36653_13_gram247_run0.bind (run row36653Orientation.signs 4 0x8064605240516480)) = box36653_13_gram247_run8 := by decide +kernel

private theorem box36653_13_gram247_run : box36653_13_gram246_left.bind (run row36653Orientation.signs 12 0x80646052405164806520541040866052405165a864a8a685) = box36653_13_gram247_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80646052405164806520541040866052405165a864a8a685 box36653_13_gram247_run0_eq (box36653_13_gram247_run8_eq)

def box36653_13_gram247 : Tree 11 := .close 12 0x80646052405164806520541040866052405165a864a8a685
private theorem box36653_13_gram247_checked : box36653_13_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram246_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram247_run (by decide +kernel)

private def box36653_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram246_right.bind (run row36653Orientation.signs 8 0x428664a04051a680a085a062a685a2858250))).map Grid.toRows)
private def box36653_13_gram248_run0 : Option (Grid 11) := box36653_13_gram248_run0Rows.map Grid.ofRows
private theorem box36653_13_gram248_run0_eq : (box36653_13_gram246_right.bind (run row36653Orientation.signs 8 0x428664a04051a680a085a062a685a2858250)) = box36653_13_gram248_run0 := by decide +kernel

private def box36653_13_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram248_run0.bind (run row36653Orientation.signs 1 0x4286))).map Grid.toRows)
private def box36653_13_gram248_run8 : Option (Grid 11) := box36653_13_gram248_run8Rows.map Grid.ofRows
private theorem box36653_13_gram248_run8_eq : (box36653_13_gram248_run0.bind (run row36653Orientation.signs 1 0x4286)) = box36653_13_gram248_run8 := by decide +kernel

private theorem box36653_13_gram248_run : box36653_13_gram246_right.bind (run row36653Orientation.signs 9 0x428664a04051a680a085a062a685a2858250) = box36653_13_gram248_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x428664a04051a680a085a062a685a2858250 box36653_13_gram248_run0_eq (box36653_13_gram248_run8_eq)

private def box36653_13_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram248_run8 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram248_left : Option (Grid 11) := box36653_13_gram248_leftRows.map Grid.ofRows
private theorem box36653_13_gram248_left_eq : splitChild? row36653Orientation.signs box36653_13_gram248_run8 0 0 0 5 (187858038704699) false = box36653_13_gram248_left := by decide +kernel

private def box36653_13_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram248_run8 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram248_right : Option (Grid 11) := box36653_13_gram248_rightRows.map Grid.ofRows
private theorem box36653_13_gram248_right_eq : splitChild? row36653Orientation.signs box36653_13_gram248_run8 0 0 0 5 (187858038704699) true = box36653_13_gram248_right := by decide +kernel

private def box36653_13_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram248_left.bind (run row36653Orientation.signs 8 0xa621a285a1656184a142613242513280a18082508150615021506520))).map Grid.toRows)
private def box36653_13_gram249_run0 : Option (Grid 11) := box36653_13_gram249_run0Rows.map Grid.ofRows
private theorem box36653_13_gram249_run0_eq : (box36653_13_gram248_left.bind (run row36653Orientation.signs 8 0xa621a285a1656184a142613242513280a18082508150615021506520)) = box36653_13_gram249_run0 := by decide +kernel

private def box36653_13_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram249_run0.bind (run row36653Orientation.signs 6 0xa621a285a1656184a1426132))).map Grid.toRows)
private def box36653_13_gram249_run8 : Option (Grid 11) := box36653_13_gram249_run8Rows.map Grid.ofRows
private theorem box36653_13_gram249_run8_eq : (box36653_13_gram249_run0.bind (run row36653Orientation.signs 6 0xa621a285a1656184a1426132)) = box36653_13_gram249_run8 := by decide +kernel

private theorem box36653_13_gram249_run : box36653_13_gram248_left.bind (run row36653Orientation.signs 14 0xa621a285a1656184a142613242513280a18082508150615021506520) = box36653_13_gram249_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa621a285a1656184a142613242513280a18082508150615021506520 box36653_13_gram249_run0_eq (box36653_13_gram249_run8_eq)

def box36653_13_gram249 : Tree 11 := .close 14 0xa621a285a1656184a142613242513280a18082508150615021506520
private theorem box36653_13_gram249_checked : box36653_13_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram248_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram249_run (by decide +kernel)

private def box36653_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram248_right.bind (run row36653Orientation.signs 8 0x60323261605165206120321061846052318081502150))).map Grid.toRows)
private def box36653_13_gram250_run0 : Option (Grid 11) := box36653_13_gram250_run0Rows.map Grid.ofRows
private theorem box36653_13_gram250_run0_eq : (box36653_13_gram248_right.bind (run row36653Orientation.signs 8 0x60323261605165206120321061846052318081502150)) = box36653_13_gram250_run0 := by decide +kernel

private def box36653_13_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram250_run0.bind (run row36653Orientation.signs 3 0x603232616051))).map Grid.toRows)
private def box36653_13_gram250_run8 : Option (Grid 11) := box36653_13_gram250_run8Rows.map Grid.ofRows
private theorem box36653_13_gram250_run8_eq : (box36653_13_gram250_run0.bind (run row36653Orientation.signs 3 0x603232616051)) = box36653_13_gram250_run8 := by decide +kernel

private theorem box36653_13_gram250_run : box36653_13_gram248_right.bind (run row36653Orientation.signs 11 0x60323261605165206120321061846052318081502150) = box36653_13_gram250_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x60323261605165206120321061846052318081502150 box36653_13_gram250_run0_eq (box36653_13_gram250_run8_eq)

def box36653_13_gram250 : Tree 11 := .close 11 0x60323261605165206120321061846052318081502150
private theorem box36653_13_gram250_checked : box36653_13_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram248_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram250_run (by decide +kernel)

def box36653_13_gram248 : Tree 11 := .split 9 0x428664a04051a680a085a062a685a2858250 0 5 (187858038704699) box36653_13_gram249 box36653_13_gram250
private theorem box36653_13_gram248_checked : box36653_13_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram246_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram248_run box36653_13_gram248_left_eq box36653_13_gram248_right_eq box36653_13_gram249_checked box36653_13_gram250_checked

def box36653_13_gram246 : Tree 11 := .split 6 0x605265206120605265206083 5 8 (-125969007956764) box36653_13_gram247 box36653_13_gram248
private theorem box36653_13_gram246_checked : box36653_13_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram245_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram246_run box36653_13_gram246_left_eq box36653_13_gram246_right_eq box36653_13_gram247_checked box36653_13_gram248_checked

private theorem box36653_13_gram251_run : box36653_13_gram245_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram245_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram245_right

private def box36653_13_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram245_right 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram251_left : Option (Grid 11) := box36653_13_gram251_leftRows.map Grid.ofRows
private theorem box36653_13_gram251_left_eq : splitChild? row36653Orientation.signs box36653_13_gram245_right 0 0 5 8 (-125969007956764) false = box36653_13_gram251_left := by decide +kernel

private def box36653_13_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram245_right 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram251_right : Option (Grid 11) := box36653_13_gram251_rightRows.map Grid.ofRows
private theorem box36653_13_gram251_right_eq : splitChild? row36653Orientation.signs box36653_13_gram245_right 0 0 5 8 (-125969007956764) true = box36653_13_gram251_right := by decide +kernel

private def box36653_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram251_left.bind (run row36653Orientation.signs 1 0x65a8))).map Grid.toRows)
private def box36653_13_gram252_run0 : Option (Grid 11) := box36653_13_gram252_run0Rows.map Grid.ofRows
private theorem box36653_13_gram252_run0_eq : (box36653_13_gram251_left.bind (run row36653Orientation.signs 1 0x65a8)) = box36653_13_gram252_run0 := by decide +kernel

private theorem box36653_13_gram252_run : box36653_13_gram251_left.bind (run row36653Orientation.signs 1 0x65a8) = box36653_13_gram252_run0 :=
  box36653_13_gram252_run0_eq

private def box36653_13_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram252_run0 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram252_left : Option (Grid 11) := box36653_13_gram252_leftRows.map Grid.ofRows
private theorem box36653_13_gram252_left_eq : splitChild? row36653Orientation.signs box36653_13_gram252_run0 0 0 0 5 (187858038704699) false = box36653_13_gram252_left := by decide +kernel

private def box36653_13_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram252_run0 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram252_right : Option (Grid 11) := box36653_13_gram252_rightRows.map Grid.ofRows
private theorem box36653_13_gram252_right_eq : splitChild? row36653Orientation.signs box36653_13_gram252_run0 0 0 0 5 (187858038704699) true = box36653_13_gram252_right := by decide +kernel

private def box36653_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram252_left.bind (run row36653Orientation.signs 8 0x64a8a68560526520612060524051652060522150))).map Grid.toRows)
private def box36653_13_gram253_run0 : Option (Grid 11) := box36653_13_gram253_run0Rows.map Grid.ofRows
private theorem box36653_13_gram253_run0_eq : (box36653_13_gram252_left.bind (run row36653Orientation.signs 8 0x64a8a68560526520612060524051652060522150)) = box36653_13_gram253_run0 := by decide +kernel

private def box36653_13_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram253_run0.bind (run row36653Orientation.signs 2 0x64a8a685))).map Grid.toRows)
private def box36653_13_gram253_run8 : Option (Grid 11) := box36653_13_gram253_run8Rows.map Grid.ofRows
private theorem box36653_13_gram253_run8_eq : (box36653_13_gram253_run0.bind (run row36653Orientation.signs 2 0x64a8a685)) = box36653_13_gram253_run8 := by decide +kernel

private theorem box36653_13_gram253_run : box36653_13_gram252_left.bind (run row36653Orientation.signs 10 0x64a8a68560526520612060524051652060522150) = box36653_13_gram253_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x64a8a68560526520612060524051652060522150 box36653_13_gram253_run0_eq (box36653_13_gram253_run8_eq)

private def box36653_13_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram253_run8 0 0 0 8 (39324364909651) false).map Grid.toRows)
private def box36653_13_gram253_left : Option (Grid 11) := box36653_13_gram253_leftRows.map Grid.ofRows
private theorem box36653_13_gram253_left_eq : splitChild? row36653Orientation.signs box36653_13_gram253_run8 0 0 0 8 (39324364909651) false = box36653_13_gram253_left := by decide +kernel

private def box36653_13_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram253_run8 0 0 0 8 (39324364909651) true).map Grid.toRows)
private def box36653_13_gram253_right : Option (Grid 11) := box36653_13_gram253_rightRows.map Grid.ofRows
private theorem box36653_13_gram253_right_eq : splitChild? row36653Orientation.signs box36653_13_gram253_run8 0 0 0 8 (39324364909651) true = box36653_13_gram253_right := by decide +kernel

private def box36653_13_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram253_left.bind (run row36653Orientation.signs 8 0x803282613261618461323280318082508150))).map Grid.toRows)
private def box36653_13_gram254_run0 : Option (Grid 11) := box36653_13_gram254_run0Rows.map Grid.ofRows
private theorem box36653_13_gram254_run0_eq : (box36653_13_gram253_left.bind (run row36653Orientation.signs 8 0x803282613261618461323280318082508150)) = box36653_13_gram254_run0 := by decide +kernel

private def box36653_13_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram254_run0.bind (run row36653Orientation.signs 1 0x8032))).map Grid.toRows)
private def box36653_13_gram254_run8 : Option (Grid 11) := box36653_13_gram254_run8Rows.map Grid.ofRows
private theorem box36653_13_gram254_run8_eq : (box36653_13_gram254_run0.bind (run row36653Orientation.signs 1 0x8032)) = box36653_13_gram254_run8 := by decide +kernel

private theorem box36653_13_gram254_run : box36653_13_gram253_left.bind (run row36653Orientation.signs 9 0x803282613261618461323280318082508150) = box36653_13_gram254_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x803282613261618461323280318082508150 box36653_13_gram254_run0_eq (box36653_13_gram254_run8_eq)

def box36653_13_gram254 : Tree 11 := .close 9 0x803282613261618461323280318082508150
private theorem box36653_13_gram254_checked : box36653_13_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram253_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram254_run (by decide +kernel)

private def box36653_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram253_right.bind (run row36653Orientation.signs 8 0x50424051541042104286408664314380823031206132326140516184613232616431548043803210618461324051548032806180318082508150))).map Grid.toRows)
private def box36653_13_gram255_run0 : Option (Grid 11) := box36653_13_gram255_run0Rows.map Grid.ofRows
private theorem box36653_13_gram255_run0_eq : (box36653_13_gram253_right.bind (run row36653Orientation.signs 8 0x50424051541042104286408664314380823031206132326140516184613232616431548043803210618461324051548032806180318082508150)) = box36653_13_gram255_run0 := by decide +kernel

private def box36653_13_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram255_run0.bind (run row36653Orientation.signs 8 0x504240515410421042864086643143808230312061323261405161846132326164315480438032106184))).map Grid.toRows)
private def box36653_13_gram255_run8 : Option (Grid 11) := box36653_13_gram255_run8Rows.map Grid.ofRows
private theorem box36653_13_gram255_run8_eq : (box36653_13_gram255_run0.bind (run row36653Orientation.signs 8 0x504240515410421042864086643143808230312061323261405161846132326164315480438032106184)) = box36653_13_gram255_run8 := by decide +kernel

private def box36653_13_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram255_run8.bind (run row36653Orientation.signs 8 0x5042405154104210428640866431438082303120613232614051))).map Grid.toRows)
private def box36653_13_gram255_run16 : Option (Grid 11) := box36653_13_gram255_run16Rows.map Grid.ofRows
private theorem box36653_13_gram255_run16_eq : (box36653_13_gram255_run8.bind (run row36653Orientation.signs 8 0x5042405154104210428640866431438082303120613232614051)) = box36653_13_gram255_run16 := by decide +kernel

private def box36653_13_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram255_run16.bind (run row36653Orientation.signs 5 0x50424051541042104286))).map Grid.toRows)
private def box36653_13_gram255_run24 : Option (Grid 11) := box36653_13_gram255_run24Rows.map Grid.ofRows
private theorem box36653_13_gram255_run24_eq : (box36653_13_gram255_run16.bind (run row36653Orientation.signs 5 0x50424051541042104286)) = box36653_13_gram255_run24 := by decide +kernel

private theorem box36653_13_gram255_run : box36653_13_gram253_right.bind (run row36653Orientation.signs 29 0x50424051541042104286408664314380823031206132326140516184613232616431548043803210618461324051548032806180318082508150) = box36653_13_gram255_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x50424051541042104286408664314380823031206132326140516184613232616431548043803210618461324051548032806180318082508150 box36653_13_gram255_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x504240515410421042864086643143808230312061323261405161846132326164315480438032106184 box36653_13_gram255_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x5042405154104210428640866431438082303120613232614051 box36653_13_gram255_run16_eq (box36653_13_gram255_run24_eq)))

def box36653_13_gram255 : Tree 11 := .close 29 0x50424051541042104286408664314380823031206132326140516184613232616431548043803210618461324051548032806180318082508150
private theorem box36653_13_gram255_checked : box36653_13_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram253_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram255_run (by decide +kernel)

def box36653_13_gram253 : Tree 11 := .split 10 0x64a8a68560526520612060524051652060522150 0 8 (39324364909651) box36653_13_gram254 box36653_13_gram255
private theorem box36653_13_gram253_checked : box36653_13_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram252_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram253_run box36653_13_gram253_left_eq box36653_13_gram253_right_eq box36653_13_gram254_checked box36653_13_gram255_checked

private def box36653_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram252_right.bind (run row36653Orientation.signs 8 0x6052405154806520605240515480652060524051548065206052405154806520605240516520))).map Grid.toRows)
private def box36653_13_gram256_run0 : Option (Grid 11) := box36653_13_gram256_run0Rows.map Grid.ofRows
private theorem box36653_13_gram256_run0_eq : (box36653_13_gram252_right.bind (run row36653Orientation.signs 8 0x6052405154806520605240515480652060524051548065206052405154806520605240516520)) = box36653_13_gram256_run0 := by decide +kernel

private def box36653_13_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram256_run0.bind (run row36653Orientation.signs 8 0x60524051548065206052405154806520605240515480))).map Grid.toRows)
private def box36653_13_gram256_run8 : Option (Grid 11) := box36653_13_gram256_run8Rows.map Grid.ofRows
private theorem box36653_13_gram256_run8_eq : (box36653_13_gram256_run0.bind (run row36653Orientation.signs 8 0x60524051548065206052405154806520605240515480)) = box36653_13_gram256_run8 := by decide +kernel

private def box36653_13_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram256_run8.bind (run row36653Orientation.signs 3 0x605240515480))).map Grid.toRows)
private def box36653_13_gram256_run16 : Option (Grid 11) := box36653_13_gram256_run16Rows.map Grid.ofRows
private theorem box36653_13_gram256_run16_eq : (box36653_13_gram256_run8.bind (run row36653Orientation.signs 3 0x605240515480)) = box36653_13_gram256_run16 := by decide +kernel

private theorem box36653_13_gram256_run : box36653_13_gram252_right.bind (run row36653Orientation.signs 19 0x6052405154806520605240515480652060524051548065206052405154806520605240516520) = box36653_13_gram256_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6052405154806520605240515480652060524051548065206052405154806520605240516520 box36653_13_gram256_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x60524051548065206052405154806520605240515480 box36653_13_gram256_run8_eq (box36653_13_gram256_run16_eq))

private def box36653_13_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram256_run16 0 0 0 8 (39324364909651) false).map Grid.toRows)
private def box36653_13_gram256_left : Option (Grid 11) := box36653_13_gram256_leftRows.map Grid.ofRows
private theorem box36653_13_gram256_left_eq : splitChild? row36653Orientation.signs box36653_13_gram256_run16 0 0 0 8 (39324364909651) false = box36653_13_gram256_left := by decide +kernel

private def box36653_13_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram256_run16 0 0 0 8 (39324364909651) true).map Grid.toRows)
private def box36653_13_gram256_right : Option (Grid 11) := box36653_13_gram256_rightRows.map Grid.ofRows
private theorem box36653_13_gram256_right_eq : splitChild? row36653Orientation.signs box36653_13_gram256_run16 0 0 0 8 (39324364909651) true = box36653_13_gram256_right := by decide +kernel

private def box36653_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram256_left.bind (run row36653Orientation.signs 8 0x504140866453605254804380652053106083538031808150))).map Grid.toRows)
private def box36653_13_gram257_run0 : Option (Grid 11) := box36653_13_gram257_run0Rows.map Grid.ofRows
private theorem box36653_13_gram257_run0_eq : (box36653_13_gram256_left.bind (run row36653Orientation.signs 8 0x504140866453605254804380652053106083538031808150)) = box36653_13_gram257_run0 := by decide +kernel

private def box36653_13_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram257_run0.bind (run row36653Orientation.signs 4 0x5041408664536052))).map Grid.toRows)
private def box36653_13_gram257_run8 : Option (Grid 11) := box36653_13_gram257_run8Rows.map Grid.ofRows
private theorem box36653_13_gram257_run8_eq : (box36653_13_gram257_run0.bind (run row36653Orientation.signs 4 0x5041408664536052)) = box36653_13_gram257_run8 := by decide +kernel

private theorem box36653_13_gram257_run : box36653_13_gram256_left.bind (run row36653Orientation.signs 12 0x504140866453605254804380652053106083538031808150) = box36653_13_gram257_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x504140866453605254804380652053106083538031808150 box36653_13_gram257_run0_eq (box36653_13_gram257_run8_eq)

def box36653_13_gram257 : Tree 11 := .close 12 0x504140866453605254804380652053106083538031808150
private theorem box36653_13_gram257_checked : box36653_13_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram256_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram257_run (by decide +kernel)

private def box36653_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram256_right.bind (run row36653Orientation.signs 8 0x40866084605240516580648065205410408660846453405154804380531040856052405154805380318081506520))).map Grid.toRows)
private def box36653_13_gram258_run0 : Option (Grid 11) := box36653_13_gram258_run0Rows.map Grid.ofRows
private theorem box36653_13_gram258_run0_eq : (box36653_13_gram256_right.bind (run row36653Orientation.signs 8 0x40866084605240516580648065205410408660846453405154804380531040856052405154805380318081506520)) = box36653_13_gram258_run0 := by decide +kernel

private def box36653_13_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram258_run0.bind (run row36653Orientation.signs 8 0x408660846052405165806480652054104086608464534051548043805310))).map Grid.toRows)
private def box36653_13_gram258_run8 : Option (Grid 11) := box36653_13_gram258_run8Rows.map Grid.ofRows
private theorem box36653_13_gram258_run8_eq : (box36653_13_gram258_run0.bind (run row36653Orientation.signs 8 0x408660846052405165806480652054104086608464534051548043805310)) = box36653_13_gram258_run8 := by decide +kernel

private def box36653_13_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram258_run8.bind (run row36653Orientation.signs 7 0x4086608460524051658064806520))).map Grid.toRows)
private def box36653_13_gram258_run16 : Option (Grid 11) := box36653_13_gram258_run16Rows.map Grid.ofRows
private theorem box36653_13_gram258_run16_eq : (box36653_13_gram258_run8.bind (run row36653Orientation.signs 7 0x4086608460524051658064806520)) = box36653_13_gram258_run16 := by decide +kernel

private theorem box36653_13_gram258_run : box36653_13_gram256_right.bind (run row36653Orientation.signs 23 0x40866084605240516580648065205410408660846453405154804380531040856052405154805380318081506520) = box36653_13_gram258_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x40866084605240516580648065205410408660846453405154804380531040856052405154805380318081506520 box36653_13_gram258_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x408660846052405165806480652054104086608464534051548043805310 box36653_13_gram258_run8_eq (box36653_13_gram258_run16_eq))

def box36653_13_gram258 : Tree 11 := .close 23 0x40866084605240516580648065205410408660846453405154804380531040856052405154805380318081506520
private theorem box36653_13_gram258_checked : box36653_13_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram256_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram258_run (by decide +kernel)

def box36653_13_gram256 : Tree 11 := .split 19 0x6052405154806520605240515480652060524051548065206052405154806520605240516520 0 8 (39324364909651) box36653_13_gram257 box36653_13_gram258
private theorem box36653_13_gram256_checked : box36653_13_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram252_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram256_run box36653_13_gram256_left_eq box36653_13_gram256_right_eq box36653_13_gram257_checked box36653_13_gram258_checked

def box36653_13_gram252 : Tree 11 := .split 1 0x65a8 0 5 (187858038704699) box36653_13_gram253 box36653_13_gram256
private theorem box36653_13_gram252_checked : box36653_13_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram251_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram252_run box36653_13_gram252_left_eq box36653_13_gram252_right_eq box36653_13_gram253_checked box36653_13_gram256_checked

private theorem box36653_13_gram259_run : box36653_13_gram251_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram251_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram251_right

private def box36653_13_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram251_right 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram259_left : Option (Grid 11) := box36653_13_gram259_leftRows.map Grid.ofRows
private theorem box36653_13_gram259_left_eq : splitChild? row36653Orientation.signs box36653_13_gram251_right 0 0 0 5 (187858038704699) false = box36653_13_gram259_left := by decide +kernel

private def box36653_13_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram251_right 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram259_right : Option (Grid 11) := box36653_13_gram259_rightRows.map Grid.ofRows
private theorem box36653_13_gram259_right_eq : splitChild? row36653Orientation.signs box36653_13_gram251_right 0 0 0 5 (187858038704699) true = box36653_13_gram259_right := by decide +kernel

private def box36653_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram259_left.bind (run row36653Orientation.signs 8 0x632161848162613232103162618461a264a0a180a0834051a085a3656152a05253103210a685a28565823180825081502150))).map Grid.toRows)
private def box36653_13_gram260_run0 : Option (Grid 11) := box36653_13_gram260_run0Rows.map Grid.ofRows
private theorem box36653_13_gram260_run0_eq : (box36653_13_gram259_left.bind (run row36653Orientation.signs 8 0x632161848162613232103162618461a264a0a180a0834051a085a3656152a05253103210a685a28565823180825081502150)) = box36653_13_gram260_run0 := by decide +kernel

private def box36653_13_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram260_run0.bind (run row36653Orientation.signs 8 0x632161848162613232103162618461a264a0a180a0834051a085a3656152a0525310))).map Grid.toRows)
private def box36653_13_gram260_run8 : Option (Grid 11) := box36653_13_gram260_run8Rows.map Grid.ofRows
private theorem box36653_13_gram260_run8_eq : (box36653_13_gram260_run0.bind (run row36653Orientation.signs 8 0x632161848162613232103162618461a264a0a180a0834051a085a3656152a0525310)) = box36653_13_gram260_run8 := by decide +kernel

private def box36653_13_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram260_run8.bind (run row36653Orientation.signs 8 0x632161848162613232103162618461a264a0))).map Grid.toRows)
private def box36653_13_gram260_run16 : Option (Grid 11) := box36653_13_gram260_run16Rows.map Grid.ofRows
private theorem box36653_13_gram260_run16_eq : (box36653_13_gram260_run8.bind (run row36653Orientation.signs 8 0x632161848162613232103162618461a264a0)) = box36653_13_gram260_run16 := by decide +kernel

private def box36653_13_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram260_run16.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_13_gram260_run24 : Option (Grid 11) := box36653_13_gram260_run24Rows.map Grid.ofRows
private theorem box36653_13_gram260_run24_eq : (box36653_13_gram260_run16.bind (run row36653Orientation.signs 1 0x6321)) = box36653_13_gram260_run24 := by decide +kernel

private theorem box36653_13_gram260_run : box36653_13_gram259_left.bind (run row36653Orientation.signs 25 0x632161848162613232103162618461a264a0a180a0834051a085a3656152a05253103210a685a28565823180825081502150) = box36653_13_gram260_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x632161848162613232103162618461a264a0a180a0834051a085a3656152a05253103210a685a28565823180825081502150 box36653_13_gram260_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x632161848162613232103162618461a264a0a180a0834051a085a3656152a0525310 box36653_13_gram260_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x632161848162613232103162618461a264a0 box36653_13_gram260_run16_eq (box36653_13_gram260_run24_eq)))

def box36653_13_gram260 : Tree 11 := .close 25 0x632161848162613232103162618461a264a0a180a0834051a085a3656152a05253103210a685a28565823180825081502150
private theorem box36653_13_gram260_checked : box36653_13_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram259_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram260_run (by decide +kernel)

private def box36653_13_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram259_right.bind (run row36653Orientation.signs 4 0xa052a28582502150))).map Grid.toRows)
private def box36653_13_gram261_run0 : Option (Grid 11) := box36653_13_gram261_run0Rows.map Grid.ofRows
private theorem box36653_13_gram261_run0_eq : (box36653_13_gram259_right.bind (run row36653Orientation.signs 4 0xa052a28582502150)) = box36653_13_gram261_run0 := by decide +kernel

private theorem box36653_13_gram261_run : box36653_13_gram259_right.bind (run row36653Orientation.signs 4 0xa052a28582502150) = box36653_13_gram261_run0 :=
  box36653_13_gram261_run0_eq

private def box36653_13_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram261_run0 0 0 0 8 (39324364909651) false).map Grid.toRows)
private def box36653_13_gram261_left : Option (Grid 11) := box36653_13_gram261_leftRows.map Grid.ofRows
private theorem box36653_13_gram261_left_eq : splitChild? row36653Orientation.signs box36653_13_gram261_run0 0 0 0 8 (39324364909651) false = box36653_13_gram261_left := by decide +kernel

private def box36653_13_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram261_run0 0 0 0 8 (39324364909651) true).map Grid.toRows)
private def box36653_13_gram261_right : Option (Grid 11) := box36653_13_gram261_rightRows.map Grid.ofRows
private theorem box36653_13_gram261_right_eq : splitChild? row36653Orientation.signs box36653_13_gram261_run0 0 0 0 8 (39324364909651) true = box36653_13_gram261_right := by decide +kernel

private def box36653_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram261_left.bind (run row36653Orientation.signs 8 0x80328261326161206184608464a0a680a685a0856582603240813280318082508150))).map Grid.toRows)
private def box36653_13_gram262_run0 : Option (Grid 11) := box36653_13_gram262_run0Rows.map Grid.ofRows
private theorem box36653_13_gram262_run0_eq : (box36653_13_gram261_left.bind (run row36653Orientation.signs 8 0x80328261326161206184608464a0a680a685a0856582603240813280318082508150)) = box36653_13_gram262_run0 := by decide +kernel

private def box36653_13_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram262_run0.bind (run row36653Orientation.signs 8 0x80328261326161206184608464a0a680a685))).map Grid.toRows)
private def box36653_13_gram262_run8 : Option (Grid 11) := box36653_13_gram262_run8Rows.map Grid.ofRows
private theorem box36653_13_gram262_run8_eq : (box36653_13_gram262_run0.bind (run row36653Orientation.signs 8 0x80328261326161206184608464a0a680a685)) = box36653_13_gram262_run8 := by decide +kernel

private def box36653_13_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram262_run8.bind (run row36653Orientation.signs 1 0x8032))).map Grid.toRows)
private def box36653_13_gram262_run16 : Option (Grid 11) := box36653_13_gram262_run16Rows.map Grid.ofRows
private theorem box36653_13_gram262_run16_eq : (box36653_13_gram262_run8.bind (run row36653Orientation.signs 1 0x8032)) = box36653_13_gram262_run16 := by decide +kernel

private theorem box36653_13_gram262_run : box36653_13_gram261_left.bind (run row36653Orientation.signs 17 0x80328261326161206184608464a0a680a685a0856582603240813280318082508150) = box36653_13_gram262_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80328261326161206184608464a0a680a685a0856582603240813280318082508150 box36653_13_gram262_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x80328261326161206184608464a0a680a685 box36653_13_gram262_run8_eq (box36653_13_gram262_run16_eq))

def box36653_13_gram262 : Tree 11 := .close 17 0x80328261326161206184608464a0a680a685a0856582603240813280318082508150
private theorem box36653_13_gram262_checked : box36653_13_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram261_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram262_run (by decide +kernel)

private def box36653_13_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram261_right.bind (run row36653Orientation.signs 8 0x43806184405154806120531064a8a68565824051318082508150))).map Grid.toRows)
private def box36653_13_gram263_run0 : Option (Grid 11) := box36653_13_gram263_run0Rows.map Grid.ofRows
private theorem box36653_13_gram263_run0_eq : (box36653_13_gram261_right.bind (run row36653Orientation.signs 8 0x43806184405154806120531064a8a68565824051318082508150)) = box36653_13_gram263_run0 := by decide +kernel

private def box36653_13_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram263_run0.bind (run row36653Orientation.signs 5 0x43806184405154806120))).map Grid.toRows)
private def box36653_13_gram263_run8 : Option (Grid 11) := box36653_13_gram263_run8Rows.map Grid.ofRows
private theorem box36653_13_gram263_run8_eq : (box36653_13_gram263_run0.bind (run row36653Orientation.signs 5 0x43806184405154806120)) = box36653_13_gram263_run8 := by decide +kernel

private theorem box36653_13_gram263_run : box36653_13_gram261_right.bind (run row36653Orientation.signs 13 0x43806184405154806120531064a8a68565824051318082508150) = box36653_13_gram263_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x43806184405154806120531064a8a68565824051318082508150 box36653_13_gram263_run0_eq (box36653_13_gram263_run8_eq)

private def box36653_13_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram263_run8 0 0 5 8 (-113591201807177) false).map Grid.toRows)
private def box36653_13_gram263_left : Option (Grid 11) := box36653_13_gram263_leftRows.map Grid.ofRows
private theorem box36653_13_gram263_left_eq : splitChild? row36653Orientation.signs box36653_13_gram263_run8 0 0 5 8 (-113591201807177) false = box36653_13_gram263_left := by decide +kernel

private def box36653_13_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram263_run8 0 0 5 8 (-113591201807177) true).map Grid.toRows)
private def box36653_13_gram263_right : Option (Grid 11) := box36653_13_gram263_rightRows.map Grid.ofRows
private theorem box36653_13_gram263_right_eq : splitChild? row36653Orientation.signs box36653_13_gram263_run8 0 0 5 8 (-113591201807177) true = box36653_13_gram263_right := by decide +kernel

private def box36653_13_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram263_left.bind (run row36653Orientation.signs 8 0x3210216361a231626152326165316120a685a285a18561846453658260323261548053803280318082508150))).map Grid.toRows)
private def box36653_13_gram264_run0 : Option (Grid 11) := box36653_13_gram264_run0Rows.map Grid.ofRows
private theorem box36653_13_gram264_run0_eq : (box36653_13_gram263_left.bind (run row36653Orientation.signs 8 0x3210216361a231626152326165316120a685a285a18561846453658260323261548053803280318082508150)) = box36653_13_gram264_run0 := by decide +kernel

private def box36653_13_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram264_run0.bind (run row36653Orientation.signs 8 0x3210216361a231626152326165316120a685a285a185618464536582))).map Grid.toRows)
private def box36653_13_gram264_run8 : Option (Grid 11) := box36653_13_gram264_run8Rows.map Grid.ofRows
private theorem box36653_13_gram264_run8_eq : (box36653_13_gram264_run0.bind (run row36653Orientation.signs 8 0x3210216361a231626152326165316120a685a285a185618464536582)) = box36653_13_gram264_run8 := by decide +kernel

private def box36653_13_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram264_run8.bind (run row36653Orientation.signs 6 0x3210216361a2316261523261))).map Grid.toRows)
private def box36653_13_gram264_run16 : Option (Grid 11) := box36653_13_gram264_run16Rows.map Grid.ofRows
private theorem box36653_13_gram264_run16_eq : (box36653_13_gram264_run8.bind (run row36653Orientation.signs 6 0x3210216361a2316261523261)) = box36653_13_gram264_run16 := by decide +kernel

private theorem box36653_13_gram264_run : box36653_13_gram263_left.bind (run row36653Orientation.signs 22 0x3210216361a231626152326165316120a685a285a18561846453658260323261548053803280318082508150) = box36653_13_gram264_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x3210216361a231626152326165316120a685a285a18561846453658260323261548053803280318082508150 box36653_13_gram264_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x3210216361a231626152326165316120a685a285a185618464536582 box36653_13_gram264_run8_eq (box36653_13_gram264_run16_eq))

def box36653_13_gram264 : Tree 11 := .close 22 0x3210216361a231626152326165316120a685a285a18561846453658260323261548053803280318082508150
private theorem box36653_13_gram264_checked : box36653_13_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram263_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram264_run (by decide +kernel)

private def box36653_13_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram263_right.bind (run row36653Orientation.signs 8 0xa162a152a261a1806120a685a285a08561846084645365824081538082508150))).map Grid.toRows)
private def box36653_13_gram265_run0 : Option (Grid 11) := box36653_13_gram265_run0Rows.map Grid.ofRows
private theorem box36653_13_gram265_run0_eq : (box36653_13_gram263_right.bind (run row36653Orientation.signs 8 0xa162a152a261a1806120a685a285a08561846084645365824081538082508150)) = box36653_13_gram265_run0 := by decide +kernel

private def box36653_13_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram265_run0.bind (run row36653Orientation.signs 8 0xa162a152a261a1806120a685a285a085))).map Grid.toRows)
private def box36653_13_gram265_run8 : Option (Grid 11) := box36653_13_gram265_run8Rows.map Grid.ofRows
private theorem box36653_13_gram265_run8_eq : (box36653_13_gram265_run0.bind (run row36653Orientation.signs 8 0xa162a152a261a1806120a685a285a085)) = box36653_13_gram265_run8 := by decide +kernel

private theorem box36653_13_gram265_run : box36653_13_gram263_right.bind (run row36653Orientation.signs 16 0xa162a152a261a1806120a685a285a08561846084645365824081538082508150) = box36653_13_gram265_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa162a152a261a1806120a685a285a08561846084645365824081538082508150 box36653_13_gram265_run0_eq (box36653_13_gram265_run8_eq)

def box36653_13_gram265 : Tree 11 := .close 16 0xa162a152a261a1806120a685a285a08561846084645365824081538082508150
private theorem box36653_13_gram265_checked : box36653_13_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram263_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram265_run (by decide +kernel)

def box36653_13_gram263 : Tree 11 := .split 13 0x43806184405154806120531064a8a68565824051318082508150 5 8 (-113591201807177) box36653_13_gram264 box36653_13_gram265
private theorem box36653_13_gram263_checked : box36653_13_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram261_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram263_run box36653_13_gram263_left_eq box36653_13_gram263_right_eq box36653_13_gram264_checked box36653_13_gram265_checked

def box36653_13_gram261 : Tree 11 := .split 4 0xa052a28582502150 0 8 (39324364909651) box36653_13_gram262 box36653_13_gram263
private theorem box36653_13_gram261_checked : box36653_13_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram259_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram261_run box36653_13_gram261_left_eq box36653_13_gram261_right_eq box36653_13_gram262_checked box36653_13_gram263_checked

def box36653_13_gram259 : Tree 11 := .split 0 0x0 0 5 (187858038704699) box36653_13_gram260 box36653_13_gram261
private theorem box36653_13_gram259_checked : box36653_13_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram251_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram259_run box36653_13_gram259_left_eq box36653_13_gram259_right_eq box36653_13_gram260_checked box36653_13_gram261_checked

def box36653_13_gram251 : Tree 11 := .split 0 0x0 5 8 (-125969007956764) box36653_13_gram252 box36653_13_gram259
private theorem box36653_13_gram251_checked : box36653_13_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram245_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram251_run box36653_13_gram251_left_eq box36653_13_gram251_right_eq box36653_13_gram252_checked box36653_13_gram259_checked

def box36653_13_gram245 : Tree 11 := .split 1 0x2150 0 8 (26946558760064) box36653_13_gram246 box36653_13_gram251
private theorem box36653_13_gram245_checked : box36653_13_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram231_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram245_run box36653_13_gram245_left_eq box36653_13_gram245_right_eq box36653_13_gram246_checked box36653_13_gram251_checked

def box36653_13_gram231 : Tree 11 := .split 0 0x0 0 5 (175480232555112) box36653_13_gram232 box36653_13_gram245
private theorem box36653_13_gram231_checked : box36653_13_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram225_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram231_run box36653_13_gram231_left_eq box36653_13_gram231_right_eq box36653_13_gram232_checked box36653_13_gram245_checked

def box36653_13_gram225 : Tree 11 := .split 1 0xa083 5 8 (-150724620255938) box36653_13_gram226 box36653_13_gram231
theorem box36653_13_gram225_checked : box36653_13_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram224_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram225_run box36653_13_gram225_left_eq box36653_13_gram225_right_eq box36653_13_gram226_checked box36653_13_gram231_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
