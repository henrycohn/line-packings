module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram901_right.bind (run row17503Orientation.signs 4 0xa31091a4a981a081))).map Grid.toRows)
private def box17503_9_gram955_run0 : Option (Grid 11) := box17503_9_gram955_run0Rows.map Grid.ofRows
private theorem box17503_9_gram955_run0_eq : (box17503_9_gram901_right.bind (run row17503Orientation.signs 4 0xa31091a4a981a081)) = box17503_9_gram955_run0 := by decide +kernel

private theorem box17503_9_gram955_run : box17503_9_gram901_right.bind (run row17503Orientation.signs 4 0xa31091a4a981a081) = box17503_9_gram955_run0 :=
  box17503_9_gram955_run0_eq

private def box17503_9_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram955_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram955_left : Option (Grid 11) := box17503_9_gram955_leftRows.map Grid.ofRows
private theorem box17503_9_gram955_left_eq : splitChild? row17503Orientation.signs box17503_9_gram955_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram955_left := by decide +kernel

private def box17503_9_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram955_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram955_right : Option (Grid 11) := box17503_9_gram955_rightRows.map Grid.ofRows
private theorem box17503_9_gram955_right_eq : splitChild? row17503Orientation.signs box17503_9_gram955_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram955_right := by decide +kernel

private def box17503_9_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram955_left.bind (run row17503Orientation.signs 3 0xa19891a4a981))).map Grid.toRows)
private def box17503_9_gram956_run0 : Option (Grid 11) := box17503_9_gram956_run0Rows.map Grid.ofRows
private theorem box17503_9_gram956_run0_eq : (box17503_9_gram955_left.bind (run row17503Orientation.signs 3 0xa19891a4a981)) = box17503_9_gram956_run0 := by decide +kernel

private theorem box17503_9_gram956_run : box17503_9_gram955_left.bind (run row17503Orientation.signs 3 0xa19891a4a981) = box17503_9_gram956_run0 :=
  box17503_9_gram956_run0_eq

def box17503_9_gram956 : Tree 11 := .close 3 0xa19891a4a981
private theorem box17503_9_gram956_checked : box17503_9_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram955_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram956_run (by decide +kernel)

private def box17503_9_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram955_right.bind (run row17503Orientation.signs 7 0x5031519895a39381a94153a891a8))).map Grid.toRows)
private def box17503_9_gram957_run0 : Option (Grid 11) := box17503_9_gram957_run0Rows.map Grid.ofRows
private theorem box17503_9_gram957_run0_eq : (box17503_9_gram955_right.bind (run row17503Orientation.signs 7 0x5031519895a39381a94153a891a8)) = box17503_9_gram957_run0 := by decide +kernel

private theorem box17503_9_gram957_run : box17503_9_gram955_right.bind (run row17503Orientation.signs 7 0x5031519895a39381a94153a891a8) = box17503_9_gram957_run0 :=
  box17503_9_gram957_run0_eq

private def box17503_9_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram957_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram957_left : Option (Grid 11) := box17503_9_gram957_leftRows.map Grid.ofRows
private theorem box17503_9_gram957_left_eq : splitChild? row17503Orientation.signs box17503_9_gram957_run0 0 0 1 8 (174126806918569) false = box17503_9_gram957_left := by decide +kernel

private def box17503_9_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram957_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram957_right : Option (Grid 11) := box17503_9_gram957_rightRows.map Grid.ofRows
private theorem box17503_9_gram957_right_eq : splitChild? row17503Orientation.signs box17503_9_gram957_run0 0 0 1 8 (174126806918569) true = box17503_9_gram957_right := by decide +kernel

private def box17503_9_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram957_left.bind (run row17503Orientation.signs 4 0x718387a1a0818031))).map Grid.toRows)
private def box17503_9_gram958_run0 : Option (Grid 11) := box17503_9_gram958_run0Rows.map Grid.ofRows
private theorem box17503_9_gram958_run0_eq : (box17503_9_gram957_left.bind (run row17503Orientation.signs 4 0x718387a1a0818031)) = box17503_9_gram958_run0 := by decide +kernel

private theorem box17503_9_gram958_run : box17503_9_gram957_left.bind (run row17503Orientation.signs 4 0x718387a1a0818031) = box17503_9_gram958_run0 :=
  box17503_9_gram958_run0_eq

private def box17503_9_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram958_run0 0 0 1 10 (167853357104816) false).map Grid.toRows)
private def box17503_9_gram958_left : Option (Grid 11) := box17503_9_gram958_leftRows.map Grid.ofRows
private theorem box17503_9_gram958_left_eq : splitChild? row17503Orientation.signs box17503_9_gram958_run0 0 0 1 10 (167853357104816) false = box17503_9_gram958_left := by decide +kernel

private def box17503_9_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram958_run0 0 0 1 10 (167853357104816) true).map Grid.toRows)
private def box17503_9_gram958_right : Option (Grid 11) := box17503_9_gram958_rightRows.map Grid.ofRows
private theorem box17503_9_gram958_right_eq : splitChild? row17503Orientation.signs box17503_9_gram958_run0 0 0 1 10 (167853357104816) true = box17503_9_gram958_right := by decide +kernel

private def box17503_9_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram958_left.bind (run row17503Orientation.signs 8 0x8671619464a984919381a94191a484a154a140a1a941))).map Grid.toRows)
private def box17503_9_gram959_run0 : Option (Grid 11) := box17503_9_gram959_run0Rows.map Grid.ofRows
private theorem box17503_9_gram959_run0_eq : (box17503_9_gram958_left.bind (run row17503Orientation.signs 8 0x8671619464a984919381a94191a484a154a140a1a941)) = box17503_9_gram959_run0 := by decide +kernel

private def box17503_9_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram959_run0.bind (run row17503Orientation.signs 3 0x8671619464a9))).map Grid.toRows)
private def box17503_9_gram959_run8 : Option (Grid 11) := box17503_9_gram959_run8Rows.map Grid.ofRows
private theorem box17503_9_gram959_run8_eq : (box17503_9_gram959_run0.bind (run row17503Orientation.signs 3 0x8671619464a9)) = box17503_9_gram959_run8 := by decide +kernel

private theorem box17503_9_gram959_run : box17503_9_gram958_left.bind (run row17503Orientation.signs 11 0x8671619464a984919381a94191a484a154a140a1a941) = box17503_9_gram959_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8671619464a984919381a94191a484a154a140a1a941 box17503_9_gram959_run0_eq (box17503_9_gram959_run8_eq)

private def box17503_9_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram959_run8 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram959_left : Option (Grid 11) := box17503_9_gram959_leftRows.map Grid.ofRows
private theorem box17503_9_gram959_left_eq : splitChild? row17503Orientation.signs box17503_9_gram959_run8 0 0 8 10 (-110497207829158) false = box17503_9_gram959_left := by decide +kernel

private def box17503_9_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram959_run8 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram959_right : Option (Grid 11) := box17503_9_gram959_rightRows.map Grid.ofRows
private theorem box17503_9_gram959_right_eq : splitChild? row17503Orientation.signs box17503_9_gram959_run8 0 0 8 10 (-110497207829158) true = box17503_9_gram959_right := by decide +kernel

private def box17503_9_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram959_left.bind (run row17503Orientation.signs 8 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a997a875a893a853a891a851a850a8a19891a451a4608487a184a1a981a381a081))).map Grid.toRows)
private def box17503_9_gram960_run0 : Option (Grid 11) := box17503_9_gram960_run0Rows.map Grid.ofRows
private theorem box17503_9_gram960_run0_eq : (box17503_9_gram959_left.bind (run row17503Orientation.signs 8 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a997a875a893a853a891a851a850a8a19891a451a4608487a184a1a981a381a081)) = box17503_9_gram960_run0 := by decide +kernel

private def box17503_9_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram960_run0.bind (run row17503Orientation.signs 8 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a997a875a893a853a891a851a850a8a198))).map Grid.toRows)
private def box17503_9_gram960_run8 : Option (Grid 11) := box17503_9_gram960_run8Rows.map Grid.ofRows
private theorem box17503_9_gram960_run8_eq : (box17503_9_gram960_run0.bind (run row17503Orientation.signs 8 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a997a875a893a853a891a851a850a8a198)) = box17503_9_gram960_run8 := by decide +kernel

private def box17503_9_gram960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram960_run8.bind (run row17503Orientation.signs 8 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a9))).map Grid.toRows)
private def box17503_9_gram960_run16 : Option (Grid 11) := box17503_9_gram960_run16Rows.map Grid.ofRows
private theorem box17503_9_gram960_run16_eq : (box17503_9_gram960_run8.bind (run row17503Orientation.signs 8 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a9)) = box17503_9_gram960_run16 := by decide +kernel

private def box17503_9_gram960_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram960_run16.bind (run row17503Orientation.signs 8 0x20966094608492a340939062605240a1a39143919381867165719271))).map Grid.toRows)
private def box17503_9_gram960_run24 : Option (Grid 11) := box17503_9_gram960_run24Rows.map Grid.ofRows
private theorem box17503_9_gram960_run24_eq : (box17503_9_gram960_run16.bind (run row17503Orientation.signs 8 0x20966094608492a340939062605240a1a39143919381867165719271)) = box17503_9_gram960_run24 := by decide +kernel

private def box17503_9_gram960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram960_run24.bind (run row17503Orientation.signs 6 0x20966094608492a340939062))).map Grid.toRows)
private def box17503_9_gram960_run32 : Option (Grid 11) := box17503_9_gram960_run32Rows.map Grid.ofRows
private theorem box17503_9_gram960_run32_eq : (box17503_9_gram960_run24.bind (run row17503Orientation.signs 6 0x20966094608492a340939062)) = box17503_9_gram960_run32 := by decide +kernel

private theorem box17503_9_gram960_run : box17503_9_gram959_left.bind (run row17503Orientation.signs 38 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a997a875a893a853a891a851a850a8a19891a451a4608487a184a1a981a381a081) = box17503_9_gram960_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a997a875a893a853a891a851a850a8a19891a451a4608487a184a1a981a381a081 box17503_9_gram960_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a997a875a893a853a891a851a850a8a198 box17503_9_gram960_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a9 box17503_9_gram960_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x20966094608492a340939062605240a1a39143919381867165719271 box17503_9_gram960_run24_eq (box17503_9_gram960_run32_eq))))

def box17503_9_gram960 : Tree 11 := .close 38 0x20966094608492a340939062605240a1a39143919381867165719271a2517251a94190315031215064a961a997a875a893a853a891a851a850a8a19891a451a4608487a184a1a981a381a081
private theorem box17503_9_gram960_checked : box17503_9_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram959_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram960_run (by decide +kernel)

private def box17503_9_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram959_right.bind (run row17503Orientation.signs 8 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a895a891a451a461946371a941903164806120605254a16598519895a891a850a8))).map Grid.toRows)
private def box17503_9_gram961_run0 : Option (Grid 11) := box17503_9_gram961_run0Rows.map Grid.ofRows
private theorem box17503_9_gram961_run0_eq : (box17503_9_gram959_right.bind (run row17503Orientation.signs 8 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a895a891a451a461946371a941903164806120605254a16598519895a891a850a8)) = box17503_9_gram961_run0 := by decide +kernel

private def box17503_9_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram961_run0.bind (run row17503Orientation.signs 8 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a895a891a451a461946371a94190316480))).map Grid.toRows)
private def box17503_9_gram961_run8 : Option (Grid 11) := box17503_9_gram961_run8Rows.map Grid.ofRows
private theorem box17503_9_gram961_run8_eq : (box17503_9_gram961_run0.bind (run row17503Orientation.signs 8 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a895a891a451a461946371a94190316480)) = box17503_9_gram961_run8 := by decide +kernel

private def box17503_9_gram961_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram961_run8.bind (run row17503Orientation.signs 8 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a8))).map Grid.toRows)
private def box17503_9_gram961_run16 : Option (Grid 11) := box17503_9_gram961_run16Rows.map Grid.ofRows
private theorem box17503_9_gram961_run16_eq : (box17503_9_gram961_run8.bind (run row17503Orientation.signs 8 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a8)) = box17503_9_gram961_run16 := by decide +kernel

private def box17503_9_gram961_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram961_run16.bind (run row17503Orientation.signs 8 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a865989285))).map Grid.toRows)
private def box17503_9_gram961_run24 : Option (Grid 11) := box17503_9_gram961_run24Rows.map Grid.ofRows
private theorem box17503_9_gram961_run24_eq : (box17503_9_gram961_run16.bind (run row17503Orientation.signs 8 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a865989285)) = box17503_9_gram961_run24 := by decide +kernel

private def box17503_9_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram961_run24.bind (run row17503Orientation.signs 8 0x90626081927172618690215061306310509860849062605286906598))).map Grid.toRows)
private def box17503_9_gram961_run32 : Option (Grid 11) := box17503_9_gram961_run32Rows.map Grid.ofRows
private theorem box17503_9_gram961_run32_eq : (box17503_9_gram961_run24.bind (run row17503Orientation.signs 8 0x90626081927172618690215061306310509860849062605286906598)) = box17503_9_gram961_run32 := by decide +kernel

private def box17503_9_gram961_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram961_run32.bind (run row17503Orientation.signs 6 0x906260819271726186902150))).map Grid.toRows)
private def box17503_9_gram961_run40 : Option (Grid 11) := box17503_9_gram961_run40Rows.map Grid.ofRows
private theorem box17503_9_gram961_run40_eq : (box17503_9_gram961_run32.bind (run row17503Orientation.signs 6 0x906260819271726186902150)) = box17503_9_gram961_run40 := by decide +kernel

private theorem box17503_9_gram961_run : box17503_9_gram959_right.bind (run row17503Orientation.signs 46 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a895a891a451a461946371a941903164806120605254a16598519895a891a850a8) = box17503_9_gram961_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a895a891a451a461946371a941903164806120605254a16598519895a891a850a8 box17503_9_gram961_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a895a891a451a461946371a94190316480 box17503_9_gram961_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a8 box17503_9_gram961_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a865989285 box17503_9_gram961_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x90626081927172618690215061306310509860849062605286906598 box17503_9_gram961_run32_eq (box17503_9_gram961_run40_eq)))))

def box17503_9_gram961 : Tree 11 := .close 46 0x906260819271726186902150613063105098608490626052869065985198509892859062605295a86598928551a46194608454a184918671a94197a895a891a451a461946371a941903164806120605254a16598519895a891a850a8
private theorem box17503_9_gram961_checked : box17503_9_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram959_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram961_run (by decide +kernel)

def box17503_9_gram959 : Tree 11 := .split 11 0x8671619464a984919381a94191a484a154a140a1a941 8 10 (-110497207829158) box17503_9_gram960 box17503_9_gram961
private theorem box17503_9_gram959_checked : box17503_9_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram958_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram959_run box17503_9_gram959_left_eq box17503_9_gram959_right_eq box17503_9_gram960_checked box17503_9_gram961_checked

private def box17503_9_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram958_right.bind (run row17503Orientation.signs 1 0x83a1))).map Grid.toRows)
private def box17503_9_gram962_run0 : Option (Grid 11) := box17503_9_gram962_run0Rows.map Grid.ofRows
private theorem box17503_9_gram962_run0_eq : (box17503_9_gram958_right.bind (run row17503Orientation.signs 1 0x83a1)) = box17503_9_gram962_run0 := by decide +kernel

private theorem box17503_9_gram962_run : box17503_9_gram958_right.bind (run row17503Orientation.signs 1 0x83a1) = box17503_9_gram962_run0 :=
  box17503_9_gram962_run0_eq

def box17503_9_gram962 : Tree 11 := .close 1 0x83a1
private theorem box17503_9_gram962_checked : box17503_9_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram958_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram962_run (by decide +kernel)

def box17503_9_gram958 : Tree 11 := .split 4 0x718387a1a0818031 1 10 (167853357104816) box17503_9_gram959 box17503_9_gram962
private theorem box17503_9_gram958_checked : box17503_9_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram957_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram958_run box17503_9_gram958_left_eq box17503_9_gram958_right_eq box17503_9_gram959_checked box17503_9_gram962_checked

private def box17503_9_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram957_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_9_gram963_run0 : Option (Grid 11) := box17503_9_gram963_run0Rows.map Grid.ofRows
private theorem box17503_9_gram963_run0_eq : (box17503_9_gram957_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_9_gram963_run0 := by decide +kernel

private theorem box17503_9_gram963_run : box17503_9_gram957_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_9_gram963_run0 :=
  box17503_9_gram963_run0_eq

def box17503_9_gram963 : Tree 11 := .close 1 0xa081
private theorem box17503_9_gram963_checked : box17503_9_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram957_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram963_run (by decide +kernel)

def box17503_9_gram957 : Tree 11 := .split 7 0x5031519895a39381a94153a891a8 1 8 (174126806918569) box17503_9_gram958 box17503_9_gram963
private theorem box17503_9_gram957_checked : box17503_9_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram955_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram957_run box17503_9_gram957_left_eq box17503_9_gram957_right_eq box17503_9_gram958_checked box17503_9_gram963_checked

def box17503_9_gram955 : Tree 11 := .split 4 0xa31091a4a981a081 8 10 (-123071375937893) box17503_9_gram956 box17503_9_gram957
theorem box17503_9_gram955_checked : box17503_9_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram901_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram955_run box17503_9_gram955_left_eq box17503_9_gram955_right_eq box17503_9_gram956_checked box17503_9_gram957_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
