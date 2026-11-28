module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

/-! # Gram checks for row 26365 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram25_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26365_14_gram26_run0 : Option (Grid 12) := box26365_14_gram26_run0Rows.map Grid.ofRows
private theorem box26365_14_gram26_run0_eq : (box26365_14_gram25_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_14_gram26_run0 := by decide +kernel

private theorem box26365_14_gram26_run : box26365_14_gram25_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_14_gram26_run0 :=
  box26365_14_gram26_run0_eq

private def box26365_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram26_run0 0 0 2 9 (-175476098089295) false).map Grid.toRows)
private def box26365_14_gram26_left : Option (Grid 12) := box26365_14_gram26_leftRows.map Grid.ofRows
private theorem box26365_14_gram26_left_eq : splitChild? row26365Orientation.signs box26365_14_gram26_run0 0 0 2 9 (-175476098089295) false = box26365_14_gram26_left := by decide +kernel

private def box26365_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram26_run0 0 0 2 9 (-175476098089295) true).map Grid.toRows)
private def box26365_14_gram26_right : Option (Grid 12) := box26365_14_gram26_rightRows.map Grid.ofRows
private theorem box26365_14_gram26_right_eq : splitChild? row26365Orientation.signs box26365_14_gram26_run0 0 0 2 9 (-175476098089295) true = box26365_14_gram26_right := by decide +kernel

private def box26365_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram26_left.bind (run row26365Orientation.signs 5 0x91409072704274929132))).map Grid.toRows)
private def box26365_14_gram27_run0 : Option (Grid 12) := box26365_14_gram27_run0Rows.map Grid.ofRows
private theorem box26365_14_gram27_run0_eq : (box26365_14_gram26_left.bind (run row26365Orientation.signs 5 0x91409072704274929132)) = box26365_14_gram27_run0 := by decide +kernel

private theorem box26365_14_gram27_run : box26365_14_gram26_left.bind (run row26365Orientation.signs 5 0x91409072704274929132) = box26365_14_gram27_run0 :=
  box26365_14_gram27_run0_eq

private def box26365_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram27_run0 0 0 2 4 (-129134351804322) false).map Grid.toRows)
private def box26365_14_gram27_left : Option (Grid 12) := box26365_14_gram27_leftRows.map Grid.ofRows
private theorem box26365_14_gram27_left_eq : splitChild? row26365Orientation.signs box26365_14_gram27_run0 0 0 2 4 (-129134351804322) false = box26365_14_gram27_left := by decide +kernel

private def box26365_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram27_run0 0 0 2 4 (-129134351804322) true).map Grid.toRows)
private def box26365_14_gram27_right : Option (Grid 12) := box26365_14_gram27_rightRows.map Grid.ofRows
private theorem box26365_14_gram27_right_eq : splitChild? row26365Orientation.signs box26365_14_gram27_run0 0 0 2 4 (-129134351804322) true = box26365_14_gram27_right := by decide +kernel

private def box26365_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram27_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_14_gram28_run0 : Option (Grid 12) := box26365_14_gram28_run0Rows.map Grid.ofRows
private theorem box26365_14_gram28_run0_eq : (box26365_14_gram27_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_14_gram28_run0 := by decide +kernel

private theorem box26365_14_gram28_run : box26365_14_gram27_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_14_gram28_run0 :=
  box26365_14_gram28_run0_eq

def box26365_14_gram28 : Tree 12 := .close 1 0x4120
private theorem box26365_14_gram28_checked : box26365_14_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram28_run (by decide +kernel)

private def box26365_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram27_right.bind (run row26365Orientation.signs 19 0x53216340a297a165529371427042652163215321619452937492a74296426042843232402140))).map Grid.toRows)
private def box26365_14_gram29_run0 : Option (Grid 12) := box26365_14_gram29_run0Rows.map Grid.ofRows
private theorem box26365_14_gram29_run0_eq : (box26365_14_gram27_right.bind (run row26365Orientation.signs 19 0x53216340a297a165529371427042652163215321619452937492a74296426042843232402140)) = box26365_14_gram29_run0 := by decide +kernel

private theorem box26365_14_gram29_run : box26365_14_gram27_right.bind (run row26365Orientation.signs 19 0x53216340a297a165529371427042652163215321619452937492a74296426042843232402140) = box26365_14_gram29_run0 :=
  box26365_14_gram29_run0_eq

private def box26365_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram29_run0 0 0 2 9 (-181118318698164) false).map Grid.toRows)
private def box26365_14_gram29_left : Option (Grid 12) := box26365_14_gram29_leftRows.map Grid.ofRows
private theorem box26365_14_gram29_left_eq : splitChild? row26365Orientation.signs box26365_14_gram29_run0 0 0 2 9 (-181118318698164) false = box26365_14_gram29_left := by decide +kernel

private def box26365_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram29_run0 0 0 2 9 (-181118318698164) true).map Grid.toRows)
private def box26365_14_gram29_right : Option (Grid 12) := box26365_14_gram29_rightRows.map Grid.ofRows
private theorem box26365_14_gram29_right_eq : splitChild? row26365Orientation.signs box26365_14_gram29_run0 0 0 2 9 (-181118318698164) true = box26365_14_gram29_right := by decide +kernel

private def box26365_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram29_left.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a5a165b53265a187617140b287b1a6a186619487b2b37291627142704287618261a8219140b2877196619487647364529376927492907291629642))).map Grid.toRows)
private def box26365_14_gram30_run0 : Option (Grid 12) := box26365_14_gram30_run0Rows.map Grid.ofRows
private theorem box26365_14_gram30_run0_eq : (box26365_14_gram29_left.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a5a165b53265a187617140b287b1a6a186619487b2b37291627142704287618261a8219140b2877196619487647364529376927492907291629642)) = box26365_14_gram30_run0 := by decide +kernel

private def box26365_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram30_run0.bind (run row26365Orientation.signs 1 0x82b7))).map Grid.toRows)
private def box26365_14_gram30_run32 : Option (Grid 12) := box26365_14_gram30_run32Rows.map Grid.ofRows
private theorem box26365_14_gram30_run32_eq : (box26365_14_gram30_run0.bind (run row26365Orientation.signs 1 0x82b7)) = box26365_14_gram30_run32 := by decide +kernel

private theorem box26365_14_gram30_run : box26365_14_gram29_left.bind (run row26365Orientation.signs 33 0x82b7b28182b7b1a5a165b53265a187617140b287b1a6a186619487b2b37291627142704287618261a8219140b2877196619487647364529376927492907291629642) = box26365_14_gram30_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0x82b7b28182b7b1a5a165b53265a187617140b287b1a6a186619487b2b37291627142704287618261a8219140b2877196619487647364529376927492907291629642 box26365_14_gram30_run0_eq (box26365_14_gram30_run32_eq)

def box26365_14_gram30 : Tree 12 := .close 33 0x82b7b28182b7b1a5a165b53265a187617140b287b1a6a186619487b2b37291627142704287618261a8219140b2877196619487647364529376927492907291629642
private theorem box26365_14_gram30_checked : box26365_14_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram30_run (by decide +kernel)

private def box26365_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram29_right.bind (run row26365Orientation.signs 32 0x82b7b281876182b7b1a5a1656194b53265a18761b321532191407140b287b1a6a186b1a5a1656194529387b2b692b9729072916271427042b53265a187618261532191407130b287a186619487647364529376927492907291629642a821))).map Grid.toRows)
private def box26365_14_gram31_run0 : Option (Grid 12) := box26365_14_gram31_run0Rows.map Grid.ofRows
private theorem box26365_14_gram31_run0_eq : (box26365_14_gram29_right.bind (run row26365Orientation.signs 32 0x82b7b281876182b7b1a5a1656194b53265a18761b321532191407140b287b1a6a186b1a5a1656194529387b2b692b9729072916271427042b53265a187618261532191407130b287a186619487647364529376927492907291629642a821)) = box26365_14_gram31_run0 := by decide +kernel

private def box26365_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram31_run0.bind (run row26365Orientation.signs 15 0x82b7b281876182b7b1a5a1656194b53265a18761b321532191407140b287))).map Grid.toRows)
private def box26365_14_gram31_run32 : Option (Grid 12) := box26365_14_gram31_run32Rows.map Grid.ofRows
private theorem box26365_14_gram31_run32_eq : (box26365_14_gram31_run0.bind (run row26365Orientation.signs 15 0x82b7b281876182b7b1a5a1656194b53265a18761b321532191407140b287)) = box26365_14_gram31_run32 := by decide +kernel

private theorem box26365_14_gram31_run : box26365_14_gram29_right.bind (run row26365Orientation.signs 47 0x82b7b281876182b7b1a5a1656194b53265a18761b321532191407140b287b1a6a186b1a5a1656194529387b2b692b9729072916271427042b53265a187618261532191407130b287a186619487647364529376927492907291629642a821) = box26365_14_gram31_run32 :=
  run_from_eq row26365Orientation.signs 32 15 0x82b7b281876182b7b1a5a1656194b53265a18761b321532191407140b287b1a6a186b1a5a1656194529387b2b692b9729072916271427042b53265a187618261532191407130b287a186619487647364529376927492907291629642a821 box26365_14_gram31_run0_eq (box26365_14_gram31_run32_eq)

def box26365_14_gram31 : Tree 12 := .close 47 0x82b7b281876182b7b1a5a1656194b53265a18761b321532191407140b287b1a6a186b1a5a1656194529387b2b692b9729072916271427042b53265a187618261532191407130b287a186619487647364529376927492907291629642a821
private theorem box26365_14_gram31_checked : box26365_14_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram31_run (by decide +kernel)

def box26365_14_gram29 : Tree 12 := .split 19 0x53216340a297a165529371427042652163215321619452937492a74296426042843232402140 2 9 (-181118318698164) box26365_14_gram30 box26365_14_gram31
private theorem box26365_14_gram29_checked : box26365_14_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram29_run box26365_14_gram29_left_eq box26365_14_gram29_right_eq box26365_14_gram30_checked box26365_14_gram31_checked

def box26365_14_gram27 : Tree 12 := .split 5 0x91409072704274929132 2 4 (-129134351804322) box26365_14_gram28 box26365_14_gram29
private theorem box26365_14_gram27_checked : box26365_14_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram27_run box26365_14_gram27_left_eq box26365_14_gram27_right_eq box26365_14_gram28_checked box26365_14_gram29_checked

private def box26365_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram26_right.bind (run row26365Orientation.signs 4 0x9072704274929132))).map Grid.toRows)
private def box26365_14_gram32_run0 : Option (Grid 12) := box26365_14_gram32_run0Rows.map Grid.ofRows
private theorem box26365_14_gram32_run0_eq : (box26365_14_gram26_right.bind (run row26365Orientation.signs 4 0x9072704274929132)) = box26365_14_gram32_run0 := by decide +kernel

private theorem box26365_14_gram32_run : box26365_14_gram26_right.bind (run row26365Orientation.signs 4 0x9072704274929132) = box26365_14_gram32_run0 :=
  box26365_14_gram32_run0_eq

private def box26365_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram32_run0 0 0 2 4 (-129134351804322) false).map Grid.toRows)
private def box26365_14_gram32_left : Option (Grid 12) := box26365_14_gram32_leftRows.map Grid.ofRows
private theorem box26365_14_gram32_left_eq : splitChild? row26365Orientation.signs box26365_14_gram32_run0 0 0 2 4 (-129134351804322) false = box26365_14_gram32_left := by decide +kernel

private def box26365_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram32_run0 0 0 2 4 (-129134351804322) true).map Grid.toRows)
private def box26365_14_gram32_right : Option (Grid 12) := box26365_14_gram32_rightRows.map Grid.ofRows
private theorem box26365_14_gram32_right_eq : splitChild? row26365Orientation.signs box26365_14_gram32_run0 0 0 2 4 (-129134351804322) true = box26365_14_gram32_right := by decide +kernel

private def box26365_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram32_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_14_gram33_run0 : Option (Grid 12) := box26365_14_gram33_run0Rows.map Grid.ofRows
private theorem box26365_14_gram33_run0_eq : (box26365_14_gram32_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_14_gram33_run0 := by decide +kernel

private theorem box26365_14_gram33_run : box26365_14_gram32_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_14_gram33_run0 :=
  box26365_14_gram33_run0_eq

def box26365_14_gram33 : Tree 12 := .close 1 0x4120
private theorem box26365_14_gram33_checked : box26365_14_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram33_run (by decide +kernel)

private def box26365_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram32_right.bind (run row26365Orientation.signs 25 0xa1656521532161945293a8215321a297a165529371426521532163409140639452937492b382964290426042843232402140))).map Grid.toRows)
private def box26365_14_gram34_run0 : Option (Grid 12) := box26365_14_gram34_run0Rows.map Grid.ofRows
private theorem box26365_14_gram34_run0_eq : (box26365_14_gram32_right.bind (run row26365Orientation.signs 25 0xa1656521532161945293a8215321a297a165529371426521532163409140639452937492b382964290426042843232402140)) = box26365_14_gram34_run0 := by decide +kernel

private theorem box26365_14_gram34_run : box26365_14_gram32_right.bind (run row26365Orientation.signs 25 0xa1656521532161945293a8215321a297a165529371426521532163409140639452937492b382964290426042843232402140) = box26365_14_gram34_run0 :=
  box26365_14_gram34_run0_eq

private def box26365_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram34_run0 0 0 2 9 (-169833877480426) false).map Grid.toRows)
private def box26365_14_gram34_left : Option (Grid 12) := box26365_14_gram34_leftRows.map Grid.ofRows
private theorem box26365_14_gram34_left_eq : splitChild? row26365Orientation.signs box26365_14_gram34_run0 0 0 2 9 (-169833877480426) false = box26365_14_gram34_left := by decide +kernel

private def box26365_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram34_run0 0 0 2 9 (-169833877480426) true).map Grid.toRows)
private def box26365_14_gram34_right : Option (Grid 12) := box26365_14_gram34_rightRows.map Grid.ofRows
private theorem box26365_14_gram34_right_eq : splitChild? row26365Orientation.signs box26365_14_gram34_run0 0 0 2 9 (-169833877480426) true = box26365_14_gram34_right := by decide +kernel

private def box26365_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram34_left.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b683b483b582b382b472b372813265a1b28182b7b287a186b1a5a16587b2b5328532813265a1b2818761b32185ba82b7b287a186b1a5a165619487b2b53265a187618261a821b32191407140b287b1a6a186b1a5a1657194619487b2b692b9729072916271427042b53265a1876182619140b287a18671946194876473645293769274929072916296429042))).map Grid.toRows)
private def box26365_14_gram35_run0 : Option (Grid 12) := box26365_14_gram35_run0Rows.map Grid.ofRows
private theorem box26365_14_gram35_run0_eq : (box26365_14_gram34_left.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b683b483b582b382b472b372813265a1b28182b7b287a186b1a5a16587b2b5328532813265a1b2818761b32185ba82b7b287a186b1a5a165619487b2b53265a187618261a821b32191407140b287b1a6a186b1a5a1657194619487b2b692b9729072916271427042b53265a1876182619140b287a18671946194876473645293769274929072916296429042)) = box26365_14_gram35_run0 := by decide +kernel

private def box26365_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram35_run0.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b683b483b582b382b472b372813265a1b28182b7b287a186b1a5a16587b2b5328532813265a1b2818761b32185ba82b7b287a186b1a5a165619487b2b53265a187618261a821b32191407140))).map Grid.toRows)
private def box26365_14_gram35_run32 : Option (Grid 12) := box26365_14_gram35_run32Rows.map Grid.ofRows
private theorem box26365_14_gram35_run32_eq : (box26365_14_gram35_run0.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b683b483b582b382b472b372813265a1b28182b7b287a186b1a5a16587b2b5328532813265a1b2818761b32185ba82b7b287a186b1a5a165619487b2b53265a187618261a821b32191407140)) = box26365_14_gram35_run32 := by decide +kernel

private def box26365_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram35_run32.bind (run row26365Orientation.signs 10 0xb186b1a5a165b674b683b483b582b382b472b372))).map Grid.toRows)
private def box26365_14_gram35_run64 : Option (Grid 12) := box26365_14_gram35_run64Rows.map Grid.ofRows
private theorem box26365_14_gram35_run64_eq : (box26365_14_gram35_run32.bind (run row26365Orientation.signs 10 0xb186b1a5a165b674b683b483b582b382b472b372)) = box26365_14_gram35_run64 := by decide +kernel

private theorem box26365_14_gram35_run : box26365_14_gram34_left.bind (run row26365Orientation.signs 74 0xb186b1a5a165b674b683b483b582b382b472b372813265a1b28182b7b287a186b1a5a16587b2b5328532813265a1b2818761b32185ba82b7b287a186b1a5a165619487b2b53265a187618261a821b32191407140b287b1a6a186b1a5a1657194619487b2b692b9729072916271427042b53265a1876182619140b287a18671946194876473645293769274929072916296429042) = box26365_14_gram35_run64 :=
  run_from_eq row26365Orientation.signs 32 42 0xb186b1a5a165b674b683b483b582b382b472b372813265a1b28182b7b287a186b1a5a16587b2b5328532813265a1b2818761b32185ba82b7b287a186b1a5a165619487b2b53265a187618261a821b32191407140b287b1a6a186b1a5a1657194619487b2b692b9729072916271427042b53265a1876182619140b287a18671946194876473645293769274929072916296429042 box26365_14_gram35_run0_eq (run_from_eq row26365Orientation.signs 32 10 0xb186b1a5a165b674b683b483b582b382b472b372813265a1b28182b7b287a186b1a5a16587b2b5328532813265a1b2818761b32185ba82b7b287a186b1a5a165619487b2b53265a187618261a821b32191407140 box26365_14_gram35_run32_eq (box26365_14_gram35_run64_eq))

def box26365_14_gram35 : Tree 12 := .close 74 0xb186b1a5a165b674b683b483b582b382b472b372813265a1b28182b7b287a186b1a5a16587b2b5328532813265a1b2818761b32185ba82b7b287a186b1a5a165619487b2b53265a187618261a821b32191407140b287b1a6a186b1a5a1657194619487b2b692b9729072916271427042b53265a1876182619140b287a18671946194876473645293769274929072916296429042
private theorem box26365_14_gram35_checked : box26365_14_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram35_run (by decide +kernel)

private def box26365_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram34_right.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b683b5836583b483b392b382b972b4728152b932b2815281b32185bab287b1a5a16587b2b582b382b532853265a185ba82b7b287529387b2b382b5328761a821532182b7a297b287a1656194529365a18761a261532191407140a18671946194529387b290729162a742714270429140b28787647692749290729642))).map Grid.toRows)
private def box26365_14_gram36_run0 : Option (Grid 12) := box26365_14_gram36_run0Rows.map Grid.ofRows
private theorem box26365_14_gram36_run0_eq : (box26365_14_gram34_right.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b683b5836583b483b392b382b972b4728152b932b2815281b32185bab287b1a5a16587b2b582b382b532853265a185ba82b7b287529387b2b382b5328761a821532182b7a297b287a1656194529365a18761a261532191407140a18671946194529387b290729162a742714270429140b28787647692749290729642)) = box26365_14_gram36_run0 := by decide +kernel

private def box26365_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram36_run0.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b683b5836583b483b392b382b972b4728152b932b2815281b32185bab287b1a5a16587b2b582b382b532853265a185ba82b7b287529387b2b382b532))).map Grid.toRows)
private def box26365_14_gram36_run32 : Option (Grid 12) := box26365_14_gram36_run32Rows.map Grid.ofRows
private theorem box26365_14_gram36_run32_eq : (box26365_14_gram36_run0.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b683b5836583b483b392b382b972b4728152b932b2815281b32185bab287b1a5a16587b2b582b382b532853265a185ba82b7b287529387b2b382b532)) = box26365_14_gram36_run32 := by decide +kernel

private def box26365_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram36_run32.bind (run row26365Orientation.signs 2 0xb186b1a5))).map Grid.toRows)
private def box26365_14_gram36_run64 : Option (Grid 12) := box26365_14_gram36_run64Rows.map Grid.ofRows
private theorem box26365_14_gram36_run64_eq : (box26365_14_gram36_run32.bind (run row26365Orientation.signs 2 0xb186b1a5)) = box26365_14_gram36_run64 := by decide +kernel

private theorem box26365_14_gram36_run : box26365_14_gram34_right.bind (run row26365Orientation.signs 66 0xb186b1a5a165b674b683b5836583b483b392b382b972b4728152b932b2815281b32185bab287b1a5a16587b2b582b382b532853265a185ba82b7b287529387b2b382b5328761a821532182b7a297b287a1656194529365a18761a261532191407140a18671946194529387b290729162a742714270429140b28787647692749290729642) = box26365_14_gram36_run64 :=
  run_from_eq row26365Orientation.signs 32 34 0xb186b1a5a165b674b683b5836583b483b392b382b972b4728152b932b2815281b32185bab287b1a5a16587b2b582b382b532853265a185ba82b7b287529387b2b382b5328761a821532182b7a297b287a1656194529365a18761a261532191407140a18671946194529387b290729162a742714270429140b28787647692749290729642 box26365_14_gram36_run0_eq (run_from_eq row26365Orientation.signs 32 2 0xb186b1a5a165b674b683b5836583b483b392b382b972b4728152b932b2815281b32185bab287b1a5a16587b2b582b382b532853265a185ba82b7b287529387b2b382b532 box26365_14_gram36_run32_eq (box26365_14_gram36_run64_eq))

def box26365_14_gram36 : Tree 12 := .close 66 0xb186b1a5a165b674b683b5836583b483b392b382b972b4728152b932b2815281b32185bab287b1a5a16587b2b582b382b532853265a185ba82b7b287529387b2b382b5328761a821532182b7a297b287a1656194529365a18761a261532191407140a18671946194529387b290729162a742714270429140b28787647692749290729642
private theorem box26365_14_gram36_checked : box26365_14_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram36_run (by decide +kernel)

def box26365_14_gram34 : Tree 12 := .split 25 0xa1656521532161945293a8215321a297a165529371426521532163409140639452937492b382964290426042843232402140 2 9 (-169833877480426) box26365_14_gram35 box26365_14_gram36
private theorem box26365_14_gram34_checked : box26365_14_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram34_run box26365_14_gram34_left_eq box26365_14_gram34_right_eq box26365_14_gram35_checked box26365_14_gram36_checked

def box26365_14_gram32 : Tree 12 := .split 4 0x9072704274929132 2 4 (-129134351804322) box26365_14_gram33 box26365_14_gram34
private theorem box26365_14_gram32_checked : box26365_14_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram32_run box26365_14_gram32_left_eq box26365_14_gram32_right_eq box26365_14_gram33_checked box26365_14_gram34_checked

def box26365_14_gram26 : Tree 12 := .split 2 0x32402140 2 9 (-175476098089295) box26365_14_gram27 box26365_14_gram32
theorem box26365_14_gram26_checked : box26365_14_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram26_run box26365_14_gram26_left_eq box26365_14_gram26_right_eq box26365_14_gram27_checked box26365_14_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
