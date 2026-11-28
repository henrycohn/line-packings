module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds

/-! # Gram checks for row 26365 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_10_gram21_run : box26365_10_gram5_right.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram5_right :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram5_right

private def box26365_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram5_right 0 0 2 4 (-124631458293210) false).map Grid.toRows)
private def box26365_10_gram21_left : Option (Grid 12) := box26365_10_gram21_leftRows.map Grid.ofRows
private theorem box26365_10_gram21_left_eq : splitChild? row26365Orientation.signs box26365_10_gram5_right 0 0 2 4 (-124631458293210) false = box26365_10_gram21_left := by decide +kernel

private def box26365_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram5_right 0 0 2 4 (-124631458293210) true).map Grid.toRows)
private def box26365_10_gram21_right : Option (Grid 12) := box26365_10_gram21_rightRows.map Grid.ofRows
private theorem box26365_10_gram21_right_eq : splitChild? row26365Orientation.signs box26365_10_gram5_right 0 0 2 4 (-124631458293210) true = box26365_10_gram21_right := by decide +kernel

private def box26365_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram21_left.bind (run row26365Orientation.signs 7 0x5321529353215293843232402140))).map Grid.toRows)
private def box26365_10_gram22_run0 : Option (Grid 12) := box26365_10_gram22_run0Rows.map Grid.ofRows
private theorem box26365_10_gram22_run0_eq : (box26365_10_gram21_left.bind (run row26365Orientation.signs 7 0x5321529353215293843232402140)) = box26365_10_gram22_run0 := by decide +kernel

private theorem box26365_10_gram22_run : box26365_10_gram21_left.bind (run row26365Orientation.signs 7 0x5321529353215293843232402140) = box26365_10_gram22_run0 :=
  box26365_10_gram22_run0_eq

private def box26365_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram22_run0 0 0 2 9 (-173455560755301) false).map Grid.toRows)
private def box26365_10_gram22_left : Option (Grid 12) := box26365_10_gram22_leftRows.map Grid.ofRows
private theorem box26365_10_gram22_left_eq : splitChild? row26365Orientation.signs box26365_10_gram22_run0 0 0 2 9 (-173455560755301) false = box26365_10_gram22_left := by decide +kernel

private def box26365_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram22_run0 0 0 2 9 (-173455560755301) true).map Grid.toRows)
private def box26365_10_gram22_right : Option (Grid 12) := box26365_10_gram22_rightRows.map Grid.ofRows
private theorem box26365_10_gram22_right_eq : splitChild? row26365Orientation.signs box26365_10_gram22_run0 0 0 2 9 (-173455560755301) true = box26365_10_gram22_right := by decide +kernel

private def box26365_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram22_left.bind (run row26365Orientation.signs 5 0x91309072704252937492))).map Grid.toRows)
private def box26365_10_gram23_run0 : Option (Grid 12) := box26365_10_gram23_run0Rows.map Grid.ofRows
private theorem box26365_10_gram23_run0_eq : (box26365_10_gram22_left.bind (run row26365Orientation.signs 5 0x91309072704252937492)) = box26365_10_gram23_run0 := by decide +kernel

private theorem box26365_10_gram23_run : box26365_10_gram22_left.bind (run row26365Orientation.signs 5 0x91309072704252937492) = box26365_10_gram23_run0 :=
  box26365_10_gram23_run0_eq

private def box26365_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram23_run0 0 0 2 4 (-132857114069281) false).map Grid.toRows)
private def box26365_10_gram23_left : Option (Grid 12) := box26365_10_gram23_leftRows.map Grid.ofRows
private theorem box26365_10_gram23_left_eq : splitChild? row26365Orientation.signs box26365_10_gram23_run0 0 0 2 4 (-132857114069281) false = box26365_10_gram23_left := by decide +kernel

private def box26365_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram23_run0 0 0 2 4 (-132857114069281) true).map Grid.toRows)
private def box26365_10_gram23_right : Option (Grid 12) := box26365_10_gram23_rightRows.map Grid.ofRows
private theorem box26365_10_gram23_right_eq : splitChild? row26365Orientation.signs box26365_10_gram23_run0 0 0 2 4 (-132857114069281) true = box26365_10_gram23_right := by decide +kernel

private def box26365_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram23_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_10_gram24_run0 : Option (Grid 12) := box26365_10_gram24_run0Rows.map Grid.ofRows
private theorem box26365_10_gram24_run0_eq : (box26365_10_gram23_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_10_gram24_run0 := by decide +kernel

private theorem box26365_10_gram24_run : box26365_10_gram23_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_10_gram24_run0 :=
  box26365_10_gram24_run0_eq

def box26365_10_gram24 : Tree 12 := .close 1 0x4120
private theorem box26365_10_gram24_checked : box26365_10_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram24_run (by decide +kernel)

private def box26365_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram23_right.bind (run row26365Orientation.signs 32 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a187618261b287b1a6a186a165619487b2916265a18761a821b2877196a186a276a165619487b2916276427142a261a82165219140b287a27487647692749296429042))).map Grid.toRows)
private def box26365_10_gram25_run0 : Option (Grid 12) := box26365_10_gram25_run0Rows.map Grid.ofRows
private theorem box26365_10_gram25_run0_eq : (box26365_10_gram23_right.bind (run row26365Orientation.signs 32 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a187618261b287b1a6a186a165619487b2916265a18761a821b2877196a186a276a165619487b2916276427142a261a82165219140b287a27487647692749296429042)) = box26365_10_gram25_run0 := by decide +kernel

private def box26365_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram25_run0.bind (run row26365Orientation.signs 21 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a18761))).map Grid.toRows)
private def box26365_10_gram25_run32 : Option (Grid 12) := box26365_10_gram25_run32Rows.map Grid.ofRows
private theorem box26365_10_gram25_run32_eq : (box26365_10_gram25_run0.bind (run row26365Orientation.signs 21 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a18761)) = box26365_10_gram25_run32 := by decide +kernel

private theorem box26365_10_gram25_run : box26365_10_gram23_right.bind (run row26365Orientation.signs 53 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a187618261b287b1a6a186a165619487b2916265a18761a821b2877196a186a276a165619487b2916276427142a261a82165219140b287a27487647692749296429042) = box26365_10_gram25_run32 :=
  run_from_eq row26365Orientation.signs 32 21 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a187618261b287b1a6a186a165619487b2916265a18761a821b2877196a186a276a165619487b2916276427142a261a82165219140b287a27487647692749296429042 box26365_10_gram25_run0_eq (box26365_10_gram25_run32_eq)

private def box26365_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram25_run32 0 0 2 9 (-179188246981880) false).map Grid.toRows)
private def box26365_10_gram25_left : Option (Grid 12) := box26365_10_gram25_leftRows.map Grid.ofRows
private theorem box26365_10_gram25_left_eq : splitChild? row26365Orientation.signs box26365_10_gram25_run32 0 0 2 9 (-179188246981880) false = box26365_10_gram25_left := by decide +kernel

private def box26365_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram25_run32 0 0 2 9 (-179188246981880) true).map Grid.toRows)
private def box26365_10_gram25_right : Option (Grid 12) := box26365_10_gram25_rightRows.map Grid.ofRows
private theorem box26365_10_gram25_right_eq : splitChild? row26365Orientation.signs box26365_10_gram25_run32 0 0 2 9 (-179188246981880) true = box26365_10_gram25_right := by decide +kernel

private def box26365_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram25_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b28182b7b287b1a5a16587b2b53265a1b28187618261b321b287b1a67196a186b1a561948764529387b27692749291629642b532a821b321))).map Grid.toRows)
private def box26365_10_gram26_run0 : Option (Grid 12) := box26365_10_gram26_run0Rows.map Grid.ofRows
private theorem box26365_10_gram26_run0_eq : (box26365_10_gram25_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b28182b7b287b1a5a16587b2b53265a1b28187618261b321b287b1a67196a186b1a561948764529387b27692749291629642b532a821b321)) = box26365_10_gram26_run0 := by decide +kernel

private theorem box26365_10_gram26_run : box26365_10_gram25_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b28182b7b287b1a5a16587b2b53265a1b28187618261b321b287b1a67196a186b1a561948764529387b27692749291629642b532a821b321) = box26365_10_gram26_run0 :=
  box26365_10_gram26_run0_eq

def box26365_10_gram26 : Tree 12 := .close 32 0xb392b382b972b932b28182b7b287b1a5a16587b2b53265a1b28187618261b321b287b1a67196a186b1a561948764529387b27692749291629642b532a821b321
private theorem box26365_10_gram26_checked : box26365_10_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram26_run (by decide +kernel)

private def box26365_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram25_right.bind (run row26365Orientation.signs 17 0x82b7b281876182617140b1a6a186b1a5719461947042b53253219140529374929072))).map Grid.toRows)
private def box26365_10_gram27_run0 : Option (Grid 12) := box26365_10_gram27_run0Rows.map Grid.ofRows
private theorem box26365_10_gram27_run0_eq : (box26365_10_gram25_right.bind (run row26365Orientation.signs 17 0x82b7b281876182617140b1a6a186b1a5719461947042b53253219140529374929072)) = box26365_10_gram27_run0 := by decide +kernel

private theorem box26365_10_gram27_run : box26365_10_gram25_right.bind (run row26365Orientation.signs 17 0x82b7b281876182617140b1a6a186b1a5719461947042b53253219140529374929072) = box26365_10_gram27_run0 :=
  box26365_10_gram27_run0_eq

def box26365_10_gram27 : Tree 12 := .close 17 0x82b7b281876182617140b1a6a186b1a5719461947042b53253219140529374929072
private theorem box26365_10_gram27_checked : box26365_10_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram27_run (by decide +kernel)

def box26365_10_gram25 : Tree 12 := .split 53 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a187618261b287b1a6a186a165619487b2916265a18761a821b2877196a186a276a165619487b2916276427142a261a82165219140b287a27487647692749296429042 2 9 (-179188246981880) box26365_10_gram26 box26365_10_gram27
private theorem box26365_10_gram25_checked : box26365_10_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram25_run box26365_10_gram25_left_eq box26365_10_gram25_right_eq box26365_10_gram26_checked box26365_10_gram27_checked

def box26365_10_gram23 : Tree 12 := .split 5 0x91309072704252937492 2 4 (-132857114069281) box26365_10_gram24 box26365_10_gram25
private theorem box26365_10_gram23_checked : box26365_10_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram23_run box26365_10_gram23_left_eq box26365_10_gram23_right_eq box26365_10_gram24_checked box26365_10_gram25_checked

private def box26365_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram22_right.bind (run row26365Orientation.signs 6 0x907270425321529374929132))).map Grid.toRows)
private def box26365_10_gram28_run0 : Option (Grid 12) := box26365_10_gram28_run0Rows.map Grid.ofRows
private theorem box26365_10_gram28_run0_eq : (box26365_10_gram22_right.bind (run row26365Orientation.signs 6 0x907270425321529374929132)) = box26365_10_gram28_run0 := by decide +kernel

private theorem box26365_10_gram28_run : box26365_10_gram22_right.bind (run row26365Orientation.signs 6 0x907270425321529374929132) = box26365_10_gram28_run0 :=
  box26365_10_gram28_run0_eq

private def box26365_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram28_run0 0 0 2 4 (-132857114069281) false).map Grid.toRows)
private def box26365_10_gram28_left : Option (Grid 12) := box26365_10_gram28_leftRows.map Grid.ofRows
private theorem box26365_10_gram28_left_eq : splitChild? row26365Orientation.signs box26365_10_gram28_run0 0 0 2 4 (-132857114069281) false = box26365_10_gram28_left := by decide +kernel

private def box26365_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram28_run0 0 0 2 4 (-132857114069281) true).map Grid.toRows)
private def box26365_10_gram28_right : Option (Grid 12) := box26365_10_gram28_rightRows.map Grid.ofRows
private theorem box26365_10_gram28_right_eq : splitChild? row26365Orientation.signs box26365_10_gram28_run0 0 0 2 4 (-132857114069281) true = box26365_10_gram28_right := by decide +kernel

private def box26365_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram28_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_10_gram29_run0 : Option (Grid 12) := box26365_10_gram29_run0Rows.map Grid.ofRows
private theorem box26365_10_gram29_run0_eq : (box26365_10_gram28_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_10_gram29_run0 := by decide +kernel

private theorem box26365_10_gram29_run : box26365_10_gram28_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_10_gram29_run0 :=
  box26365_10_gram29_run0_eq

def box26365_10_gram29 : Tree 12 := .close 1 0x4120
private theorem box26365_10_gram29_checked : box26365_10_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram29_run (by decide +kernel)

private def box26365_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram28_right.bind (run row26365Orientation.signs 20 0xb28787b2a821b287a16587b28761a2517196a186a82165219140a297b287a7429642764271429042))).map Grid.toRows)
private def box26365_10_gram30_run0 : Option (Grid 12) := box26365_10_gram30_run0Rows.map Grid.ofRows
private theorem box26365_10_gram30_run0_eq : (box26365_10_gram28_right.bind (run row26365Orientation.signs 20 0xb28787b2a821b287a16587b28761a2517196a186a82165219140a297b287a7429642764271429042)) = box26365_10_gram30_run0 := by decide +kernel

private theorem box26365_10_gram30_run : box26365_10_gram28_right.bind (run row26365Orientation.signs 20 0xb28787b2a821b287a16587b28761a2517196a186a82165219140a297b287a7429642764271429042) = box26365_10_gram30_run0 :=
  box26365_10_gram30_run0_eq

private def box26365_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram30_run0 0 0 2 9 (-167722874528722) false).map Grid.toRows)
private def box26365_10_gram30_left : Option (Grid 12) := box26365_10_gram30_leftRows.map Grid.ofRows
private theorem box26365_10_gram30_left_eq : splitChild? row26365Orientation.signs box26365_10_gram30_run0 0 0 2 9 (-167722874528722) false = box26365_10_gram30_left := by decide +kernel

private def box26365_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram30_run0 0 0 2 9 (-167722874528722) true).map Grid.toRows)
private def box26365_10_gram30_right : Option (Grid 12) := box26365_10_gram30_rightRows.map Grid.ofRows
private theorem box26365_10_gram30_right_eq : splitChild? row26365Orientation.signs box26365_10_gram30_run0 0 0 2 9 (-167722874528722) true = box26365_10_gram30_right := by decide +kernel

private def box26365_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram30_left.bind (run row26365Orientation.signs 32 0x82b7b281876182617140b1a6a186b1a5a1657194619471427042b53265a1b3219140b287b1a6a186b1a561948764529387b2769274929072916296429042b532))).map Grid.toRows)
private def box26365_10_gram31_run0 : Option (Grid 12) := box26365_10_gram31_run0Rows.map Grid.ofRows
private theorem box26365_10_gram31_run0_eq : (box26365_10_gram30_left.bind (run row26365Orientation.signs 32 0x82b7b281876182617140b1a6a186b1a5a1657194619471427042b53265a1b3219140b287b1a6a186b1a561948764529387b2769274929072916296429042b532)) = box26365_10_gram31_run0 := by decide +kernel

private theorem box26365_10_gram31_run : box26365_10_gram30_left.bind (run row26365Orientation.signs 32 0x82b7b281876182617140b1a6a186b1a5a1657194619471427042b53265a1b3219140b287b1a6a186b1a561948764529387b2769274929072916296429042b532) = box26365_10_gram31_run0 :=
  box26365_10_gram31_run0_eq

def box26365_10_gram31 : Tree 12 := .close 32 0x82b7b281876182617140b1a6a186b1a5a1657194619471427042b53265a1b3219140b287b1a6a186b1a561948764529387b2769274929072916296429042b532
private theorem box26365_10_gram31_checked : box26365_10_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram31_run (by decide +kernel)

private def box26365_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram30_right.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b483b692b392b582b382b972b472b932b532813265a1b281852185ba82b7b287b1a6a186b1a5a1656174529387b2b53265a1876153217140b287a18671946194529371427042914087b27692749290729642))).map Grid.toRows)
private def box26365_10_gram32_run0 : Option (Grid 12) := box26365_10_gram32_run0Rows.map Grid.ofRows
private theorem box26365_10_gram32_run0_eq : (box26365_10_gram30_right.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b483b692b392b582b382b972b472b932b532813265a1b281852185ba82b7b287b1a6a186b1a5a1656174529387b2b53265a1876153217140b287a18671946194529371427042914087b27692749290729642)) = box26365_10_gram32_run0 := by decide +kernel

private def box26365_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram32_run0.bind (run row26365Orientation.signs 13 0xb186b1a5a165b674b483b692b392b582b382b972b472b932b532))).map Grid.toRows)
private def box26365_10_gram32_run32 : Option (Grid 12) := box26365_10_gram32_run32Rows.map Grid.ofRows
private theorem box26365_10_gram32_run32_eq : (box26365_10_gram32_run0.bind (run row26365Orientation.signs 13 0xb186b1a5a165b674b483b692b392b582b382b972b472b932b532)) = box26365_10_gram32_run32 := by decide +kernel

private theorem box26365_10_gram32_run : box26365_10_gram30_right.bind (run row26365Orientation.signs 45 0xb186b1a5a165b674b483b692b392b582b382b972b472b932b532813265a1b281852185ba82b7b287b1a6a186b1a5a1656174529387b2b53265a1876153217140b287a18671946194529371427042914087b27692749290729642) = box26365_10_gram32_run32 :=
  run_from_eq row26365Orientation.signs 32 13 0xb186b1a5a165b674b483b692b392b582b382b972b472b932b532813265a1b281852185ba82b7b287b1a6a186b1a5a1656174529387b2b53265a1876153217140b287a18671946194529371427042914087b27692749290729642 box26365_10_gram32_run0_eq (box26365_10_gram32_run32_eq)

def box26365_10_gram32 : Tree 12 := .close 45 0xb186b1a5a165b674b483b692b392b582b382b972b472b932b532813265a1b281852185ba82b7b287b1a6a186b1a5a1656174529387b2b53265a1876153217140b287a18671946194529371427042914087b27692749290729642
private theorem box26365_10_gram32_checked : box26365_10_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram32_run (by decide +kernel)

def box26365_10_gram30 : Tree 12 := .split 20 0xb28787b2a821b287a16587b28761a2517196a186a82165219140a297b287a7429642764271429042 2 9 (-167722874528722) box26365_10_gram31 box26365_10_gram32
private theorem box26365_10_gram30_checked : box26365_10_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram30_run box26365_10_gram30_left_eq box26365_10_gram30_right_eq box26365_10_gram31_checked box26365_10_gram32_checked

def box26365_10_gram28 : Tree 12 := .split 6 0x907270425321529374929132 2 4 (-132857114069281) box26365_10_gram29 box26365_10_gram30
private theorem box26365_10_gram28_checked : box26365_10_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram28_run box26365_10_gram28_left_eq box26365_10_gram28_right_eq box26365_10_gram29_checked box26365_10_gram30_checked

def box26365_10_gram22 : Tree 12 := .split 7 0x5321529353215293843232402140 2 9 (-173455560755301) box26365_10_gram23 box26365_10_gram28
private theorem box26365_10_gram22_checked : box26365_10_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram22_run box26365_10_gram22_left_eq box26365_10_gram22_right_eq box26365_10_gram23_checked box26365_10_gram28_checked

private theorem box26365_10_gram33_run : box26365_10_gram21_right.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram21_right :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram21_right

private def box26365_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram21_right 0 0 2 9 (-173455560755301) false).map Grid.toRows)
private def box26365_10_gram33_left : Option (Grid 12) := box26365_10_gram33_leftRows.map Grid.ofRows
private theorem box26365_10_gram33_left_eq : splitChild? row26365Orientation.signs box26365_10_gram21_right 0 0 2 9 (-173455560755301) false = box26365_10_gram33_left := by decide +kernel

private def box26365_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram21_right 0 0 2 9 (-173455560755301) true).map Grid.toRows)
private def box26365_10_gram33_right : Option (Grid 12) := box26365_10_gram33_rightRows.map Grid.ofRows
private theorem box26365_10_gram33_right_eq : splitChild? row26365Orientation.signs box26365_10_gram21_right 0 0 2 9 (-173455560755301) true = box26365_10_gram33_right := by decide +kernel

private def box26365_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram33_left.bind (run row26365Orientation.signs 7 0x9072635270426394529374929642))).map Grid.toRows)
private def box26365_10_gram34_run0 : Option (Grid 12) := box26365_10_gram34_run0Rows.map Grid.ofRows
private theorem box26365_10_gram34_run0_eq : (box26365_10_gram33_left.bind (run row26365Orientation.signs 7 0x9072635270426394529374929642)) = box26365_10_gram34_run0 := by decide +kernel

private theorem box26365_10_gram34_run : box26365_10_gram33_left.bind (run row26365Orientation.signs 7 0x9072635270426394529374929642) = box26365_10_gram34_run0 :=
  box26365_10_gram34_run0_eq

private def box26365_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram34_run0 0 0 2 4 (-116405802517139) false).map Grid.toRows)
private def box26365_10_gram34_left : Option (Grid 12) := box26365_10_gram34_leftRows.map Grid.ofRows
private theorem box26365_10_gram34_left_eq : splitChild? row26365Orientation.signs box26365_10_gram34_run0 0 0 2 4 (-116405802517139) false = box26365_10_gram34_left := by decide +kernel

private def box26365_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram34_run0 0 0 2 4 (-116405802517139) true).map Grid.toRows)
private def box26365_10_gram34_right : Option (Grid 12) := box26365_10_gram34_rightRows.map Grid.ofRows
private theorem box26365_10_gram34_right_eq : splitChild? row26365Orientation.signs box26365_10_gram34_run0 0 0 2 4 (-116405802517139) true = box26365_10_gram34_right := by decide +kernel

private def box26365_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram34_left.bind (run row26365Orientation.signs 6 0xa186a2748432a82132402140))).map Grid.toRows)
private def box26365_10_gram35_run0 : Option (Grid 12) := box26365_10_gram35_run0Rows.map Grid.ofRows
private theorem box26365_10_gram35_run0_eq : (box26365_10_gram34_left.bind (run row26365Orientation.signs 6 0xa186a2748432a82132402140)) = box26365_10_gram35_run0 := by decide +kernel

private theorem box26365_10_gram35_run : box26365_10_gram34_left.bind (run row26365Orientation.signs 6 0xa186a2748432a82132402140) = box26365_10_gram35_run0 :=
  box26365_10_gram35_run0_eq

private def box26365_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram35_run0 0 0 2 9 (-179188246981880) false).map Grid.toRows)
private def box26365_10_gram35_left : Option (Grid 12) := box26365_10_gram35_leftRows.map Grid.ofRows
private theorem box26365_10_gram35_left_eq : splitChild? row26365Orientation.signs box26365_10_gram35_run0 0 0 2 9 (-179188246981880) false = box26365_10_gram35_left := by decide +kernel

private def box26365_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram35_run0 0 0 2 9 (-179188246981880) true).map Grid.toRows)
private def box26365_10_gram35_right : Option (Grid 12) := box26365_10_gram35_rightRows.map Grid.ofRows
private theorem box26365_10_gram35_right_eq : splitChild? row26365Orientation.signs box26365_10_gram35_run0 0 0 2 9 (-179188246981880) true = box26365_10_gram35_right := by decide +kernel

private def box26365_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram35_left.bind (run row26365Orientation.signs 32 0x81b7b1a5b182b532813252a1b2718761a2618261532171402140b1a681a67196a186b1a5a1656194219465935293916271427042b532a8219340634091409130b287a186a276a165639460948764659352937692749296429042a261a821))).map Grid.toRows)
private def box26365_10_gram36_run0 : Option (Grid 12) := box26365_10_gram36_run0Rows.map Grid.ofRows
private theorem box26365_10_gram36_run0_eq : (box26365_10_gram35_left.bind (run row26365Orientation.signs 32 0x81b7b1a5b182b532813252a1b2718761a2618261532171402140b1a681a67196a186b1a5a1656194219465935293916271427042b532a8219340634091409130b287a186a276a165639460948764659352937692749296429042a261a821)) = box26365_10_gram36_run0 := by decide +kernel

private def box26365_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram36_run0.bind (run row26365Orientation.signs 15 0x81b7b1a5b182b532813252a1b2718761a2618261532171402140b1a681a6))).map Grid.toRows)
private def box26365_10_gram36_run32 : Option (Grid 12) := box26365_10_gram36_run32Rows.map Grid.ofRows
private theorem box26365_10_gram36_run32_eq : (box26365_10_gram36_run0.bind (run row26365Orientation.signs 15 0x81b7b1a5b182b532813252a1b2718761a2618261532171402140b1a681a6)) = box26365_10_gram36_run32 := by decide +kernel

private theorem box26365_10_gram36_run : box26365_10_gram35_left.bind (run row26365Orientation.signs 47 0x81b7b1a5b182b532813252a1b2718761a2618261532171402140b1a681a67196a186b1a5a1656194219465935293916271427042b532a8219340634091409130b287a186a276a165639460948764659352937692749296429042a261a821) = box26365_10_gram36_run32 :=
  run_from_eq row26365Orientation.signs 32 15 0x81b7b1a5b182b532813252a1b2718761a2618261532171402140b1a681a67196a186b1a5a1656194219465935293916271427042b532a8219340634091409130b287a186a276a165639460948764659352937692749296429042a261a821 box26365_10_gram36_run0_eq (box26365_10_gram36_run32_eq)

def box26365_10_gram36 : Tree 12 := .close 47 0x81b7b1a5b182b532813252a1b2718761a2618261532171402140b1a681a67196a186b1a5a1656194219465935293916271427042b532a8219340634091409130b287a186a276a165639460948764659352937692749296429042a261a821
private theorem box26365_10_gram36_checked : box26365_10_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram36_run (by decide +kernel)

private def box26365_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram35_right.bind (run row26365Orientation.signs 22 0xa195a962a261a951a2512140a186619421945293914091309042a821a276a16565937692907291629642a261))).map Grid.toRows)
private def box26365_10_gram37_run0 : Option (Grid 12) := box26365_10_gram37_run0Rows.map Grid.ofRows
private theorem box26365_10_gram37_run0_eq : (box26365_10_gram35_right.bind (run row26365Orientation.signs 22 0xa195a962a261a951a2512140a186619421945293914091309042a821a276a16565937692907291629642a261)) = box26365_10_gram37_run0 := by decide +kernel

private theorem box26365_10_gram37_run : box26365_10_gram35_right.bind (run row26365Orientation.signs 22 0xa195a962a261a951a2512140a186619421945293914091309042a821a276a16565937692907291629642a261) = box26365_10_gram37_run0 :=
  box26365_10_gram37_run0_eq

def box26365_10_gram37 : Tree 12 := .close 22 0xa195a962a261a951a2512140a186619421945293914091309042a821a276a16565937692907291629642a261
private theorem box26365_10_gram37_checked : box26365_10_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram37_run (by decide +kernel)

def box26365_10_gram35 : Tree 12 := .split 6 0xa186a2748432a82132402140 2 9 (-179188246981880) box26365_10_gram36 box26365_10_gram37
private theorem box26365_10_gram35_checked : box26365_10_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram35_run box26365_10_gram35_left_eq box26365_10_gram35_right_eq box26365_10_gram36_checked box26365_10_gram37_checked

private def box26365_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram34_right.bind (run row26365Orientation.signs 32 0xb742b281b471b2718261b421b480b12071b8b087b1a6a186b1a5a165b074b4838043b682b382b082b472b3526142b532813265a152a18761a261826180613241a82187215321846071402140b287a186a16561942194659352938143b382b07276427142704260428761a821872132908460934063409140714091307130a1656094a2747364a2646593769274929642714290427042))).map Grid.toRows)
private def box26365_10_gram38_run0 : Option (Grid 12) := box26365_10_gram38_run0Rows.map Grid.ofRows
private theorem box26365_10_gram38_run0_eq : (box26365_10_gram34_right.bind (run row26365Orientation.signs 32 0xb742b281b471b2718261b421b480b12071b8b087b1a6a186b1a5a165b074b4838043b682b382b082b472b3526142b532813265a152a18761a261826180613241a82187215321846071402140b287a186a16561942194659352938143b382b07276427142704260428761a821872132908460934063409140714091307130a1656094a2747364a2646593769274929642714290427042)) = box26365_10_gram38_run0 := by decide +kernel

private def box26365_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram38_run0.bind (run row26365Orientation.signs 32 0xb742b281b471b2718261b421b480b12071b8b087b1a6a186b1a5a165b074b4838043b682b382b082b472b3526142b532813265a152a18761a261826180613241a82187215321846071402140b287a186a16561942194))).map Grid.toRows)
private def box26365_10_gram38_run32 : Option (Grid 12) := box26365_10_gram38_run32Rows.map Grid.ofRows
private theorem box26365_10_gram38_run32_eq : (box26365_10_gram38_run0.bind (run row26365Orientation.signs 32 0xb742b281b471b2718261b421b480b12071b8b087b1a6a186b1a5a165b074b4838043b682b382b082b472b3526142b532813265a152a18761a261826180613241a82187215321846071402140b287a186a16561942194)) = box26365_10_gram38_run32 := by decide +kernel

private def box26365_10_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram38_run32.bind (run row26365Orientation.signs 11 0xb742b281b471b2718261b421b480b12071b8b087b1a6))).map Grid.toRows)
private def box26365_10_gram38_run64 : Option (Grid 12) := box26365_10_gram38_run64Rows.map Grid.ofRows
private theorem box26365_10_gram38_run64_eq : (box26365_10_gram38_run32.bind (run row26365Orientation.signs 11 0xb742b281b471b2718261b421b480b12071b8b087b1a6)) = box26365_10_gram38_run64 := by decide +kernel

private theorem box26365_10_gram38_run : box26365_10_gram34_right.bind (run row26365Orientation.signs 75 0xb742b281b471b2718261b421b480b12071b8b087b1a6a186b1a5a165b074b4838043b682b382b082b472b3526142b532813265a152a18761a261826180613241a82187215321846071402140b287a186a16561942194659352938143b382b07276427142704260428761a821872132908460934063409140714091307130a1656094a2747364a2646593769274929642714290427042) = box26365_10_gram38_run64 :=
  run_from_eq row26365Orientation.signs 32 43 0xb742b281b471b2718261b421b480b12071b8b087b1a6a186b1a5a165b074b4838043b682b382b082b472b3526142b532813265a152a18761a261826180613241a82187215321846071402140b287a186a16561942194659352938143b382b07276427142704260428761a821872132908460934063409140714091307130a1656094a2747364a2646593769274929642714290427042 box26365_10_gram38_run0_eq (run_from_eq row26365Orientation.signs 32 11 0xb742b281b471b2718261b421b480b12071b8b087b1a6a186b1a5a165b074b4838043b682b382b082b472b3526142b532813265a152a18761a261826180613241a82187215321846071402140b287a186a16561942194 box26365_10_gram38_run32_eq (box26365_10_gram38_run64_eq))

def box26365_10_gram38 : Tree 12 := .close 75 0xb742b281b471b2718261b421b480b12071b8b087b1a6a186b1a5a165b074b4838043b682b382b082b472b3526142b532813265a152a18761a261826180613241a82187215321846071402140b287a186a16561942194659352938143b382b07276427142704260428761a821872132908460934063409140714091307130a1656094a2747364a2646593769274929642714290427042
private theorem box26365_10_gram38_checked : box26365_10_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram38_run (by decide +kernel)

def box26365_10_gram34 : Tree 12 := .split 7 0x9072635270426394529374929642 2 4 (-116405802517139) box26365_10_gram35 box26365_10_gram38
private theorem box26365_10_gram34_checked : box26365_10_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram34_run box26365_10_gram34_left_eq box26365_10_gram34_right_eq box26365_10_gram35_checked box26365_10_gram38_checked

private def box26365_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram33_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_10_gram39_run0 : Option (Grid 12) := box26365_10_gram39_run0Rows.map Grid.ofRows
private theorem box26365_10_gram39_run0_eq : (box26365_10_gram33_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_10_gram39_run0 := by decide +kernel

private theorem box26365_10_gram39_run : box26365_10_gram33_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_10_gram39_run0 :=
  box26365_10_gram39_run0_eq

private def box26365_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram39_run0 0 0 2 4 (-116405802517139) false).map Grid.toRows)
private def box26365_10_gram39_left : Option (Grid 12) := box26365_10_gram39_leftRows.map Grid.ofRows
private theorem box26365_10_gram39_left_eq : splitChild? row26365Orientation.signs box26365_10_gram39_run0 0 0 2 4 (-116405802517139) false = box26365_10_gram39_left := by decide +kernel

private def box26365_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram39_run0 0 0 2 4 (-116405802517139) true).map Grid.toRows)
private def box26365_10_gram39_right : Option (Grid 12) := box26365_10_gram39_rightRows.map Grid.ofRows
private theorem box26365_10_gram39_right_eq : splitChild? row26365Orientation.signs box26365_10_gram39_run0 0 0 2 4 (-116405802517139) true = box26365_10_gram39_right := by decide +kernel

private def box26365_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram39_left.bind (run row26365Orientation.signs 14 0xa297a186a165639465939072a742964270426042a261a82132402140))).map Grid.toRows)
private def box26365_10_gram40_run0 : Option (Grid 12) := box26365_10_gram40_run0Rows.map Grid.ofRows
private theorem box26365_10_gram40_run0_eq : (box26365_10_gram39_left.bind (run row26365Orientation.signs 14 0xa297a186a165639465939072a742964270426042a261a82132402140)) = box26365_10_gram40_run0 := by decide +kernel

private theorem box26365_10_gram40_run : box26365_10_gram39_left.bind (run row26365Orientation.signs 14 0xa297a186a165639465939072a742964270426042a261a82132402140) = box26365_10_gram40_run0 :=
  box26365_10_gram40_run0_eq

private def box26365_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram40_run0 0 0 2 9 (-167722874528722) false).map Grid.toRows)
private def box26365_10_gram40_left : Option (Grid 12) := box26365_10_gram40_leftRows.map Grid.ofRows
private theorem box26365_10_gram40_left_eq : splitChild? row26365Orientation.signs box26365_10_gram40_run0 0 0 2 9 (-167722874528722) false = box26365_10_gram40_left := by decide +kernel

private def box26365_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram40_run0 0 0 2 9 (-167722874528722) true).map Grid.toRows)
private def box26365_10_gram40_right : Option (Grid 12) := box26365_10_gram40_rightRows.map Grid.ofRows
private theorem box26365_10_gram40_right_eq : splitChild? row26365Orientation.signs box26365_10_gram40_run0 0 0 2 9 (-167722874528722) true = box26365_10_gram40_right := by decide +kernel

private def box26365_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram40_left.bind (run row26365Orientation.signs 21 0xa195a962a261a951a2512140a1862194617471429140714091307130736452937692749270929042a821))).map Grid.toRows)
private def box26365_10_gram41_run0 : Option (Grid 12) := box26365_10_gram41_run0Rows.map Grid.ofRows
private theorem box26365_10_gram41_run0_eq : (box26365_10_gram40_left.bind (run row26365Orientation.signs 21 0xa195a962a261a951a2512140a1862194617471429140714091307130736452937692749270929042a821)) = box26365_10_gram41_run0 := by decide +kernel

private theorem box26365_10_gram41_run : box26365_10_gram40_left.bind (run row26365Orientation.signs 21 0xa195a962a261a951a2512140a1862194617471429140714091307130736452937692749270929042a821) = box26365_10_gram41_run0 :=
  box26365_10_gram41_run0_eq

def box26365_10_gram41 : Tree 12 := .close 21 0xa195a962a261a951a2512140a1862194617471429140714091307130736452937692749270929042a821
private theorem box26365_10_gram41_checked : box26365_10_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram41_run (by decide +kernel)

private def box26365_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram40_right.bind (run row26365Orientation.signs 32 0xa261a2512140a18661a5a16521946593529365a1a82153213290934063409140a186619421946094529390429041a821532191409130a297a186a16563946593529363929072a7429642a261a821))).map Grid.toRows)
private def box26365_10_gram42_run0 : Option (Grid 12) := box26365_10_gram42_run0Rows.map Grid.ofRows
private theorem box26365_10_gram42_run0_eq : (box26365_10_gram40_right.bind (run row26365Orientation.signs 32 0xa261a2512140a18661a5a16521946593529365a1a82153213290934063409140a186619421946094529390429041a821532191409130a297a186a16563946593529363929072a7429642a261a821)) = box26365_10_gram42_run0 := by decide +kernel

private def box26365_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram42_run0.bind (run row26365Orientation.signs 7 0xa261a2512140a18661a5a1652194))).map Grid.toRows)
private def box26365_10_gram42_run32 : Option (Grid 12) := box26365_10_gram42_run32Rows.map Grid.ofRows
private theorem box26365_10_gram42_run32_eq : (box26365_10_gram42_run0.bind (run row26365Orientation.signs 7 0xa261a2512140a18661a5a1652194)) = box26365_10_gram42_run32 := by decide +kernel

private theorem box26365_10_gram42_run : box26365_10_gram40_right.bind (run row26365Orientation.signs 39 0xa261a2512140a18661a5a16521946593529365a1a82153213290934063409140a186619421946094529390429041a821532191409130a297a186a16563946593529363929072a7429642a261a821) = box26365_10_gram42_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0xa261a2512140a18661a5a16521946593529365a1a82153213290934063409140a186619421946094529390429041a821532191409130a297a186a16563946593529363929072a7429642a261a821 box26365_10_gram42_run0_eq (box26365_10_gram42_run32_eq)

def box26365_10_gram42 : Tree 12 := .close 39 0xa261a2512140a18661a5a16521946593529365a1a82153213290934063409140a186619421946094529390429041a821532191409130a297a186a16563946593529363929072a7429642a261a821
private theorem box26365_10_gram42_checked : box26365_10_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram42_run (by decide +kernel)

def box26365_10_gram40 : Tree 12 := .split 14 0xa297a186a165639465939072a742964270426042a261a82132402140 2 9 (-167722874528722) box26365_10_gram41 box26365_10_gram42
private theorem box26365_10_gram40_checked : box26365_10_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram40_run box26365_10_gram40_left_eq box26365_10_gram40_right_eq box26365_10_gram41_checked box26365_10_gram42_checked

private def box26365_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram39_right.bind (run row26365Orientation.signs 28 0xa195a962a1626142a261a951a2512140a186a1656194219465935293a8219340634091409130a297a16563946094a2646593a74296429042))).map Grid.toRows)
private def box26365_10_gram43_run0 : Option (Grid 12) := box26365_10_gram43_run0Rows.map Grid.ofRows
private theorem box26365_10_gram43_run0_eq : (box26365_10_gram39_right.bind (run row26365Orientation.signs 28 0xa195a962a1626142a261a951a2512140a186a1656194219465935293a8219340634091409130a297a16563946094a2646593a74296429042)) = box26365_10_gram43_run0 := by decide +kernel

private theorem box26365_10_gram43_run : box26365_10_gram39_right.bind (run row26365Orientation.signs 28 0xa195a962a1626142a261a951a2512140a186a1656194219465935293a8219340634091409130a297a16563946094a2646593a74296429042) = box26365_10_gram43_run0 :=
  box26365_10_gram43_run0_eq

def box26365_10_gram43 : Tree 12 := .close 28 0xa195a962a1626142a261a951a2512140a186a1656194219465935293a8219340634091409130a297a16563946094a2646593a74296429042
private theorem box26365_10_gram43_checked : box26365_10_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram43_run (by decide +kernel)

def box26365_10_gram39 : Tree 12 := .split 3 0x907270427492 2 4 (-116405802517139) box26365_10_gram40 box26365_10_gram43
private theorem box26365_10_gram39_checked : box26365_10_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram39_run box26365_10_gram39_left_eq box26365_10_gram39_right_eq box26365_10_gram40_checked box26365_10_gram43_checked

def box26365_10_gram33 : Tree 12 := .split 0 0x0 2 9 (-173455560755301) box26365_10_gram34 box26365_10_gram39
private theorem box26365_10_gram33_checked : box26365_10_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram33_run box26365_10_gram33_left_eq box26365_10_gram33_right_eq box26365_10_gram34_checked box26365_10_gram39_checked

def box26365_10_gram21 : Tree 12 := .split 0 0x0 2 4 (-124631458293210) box26365_10_gram22 box26365_10_gram33
theorem box26365_10_gram21_checked : box26365_10_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram21_run box26365_10_gram21_left_eq box26365_10_gram21_right_eq box26365_10_gram22_checked box26365_10_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
