module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram23_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26365_13_gram24_run0 : Option (Grid 12) := box26365_13_gram24_run0Rows.map Grid.ofRows
private theorem box26365_13_gram24_run0_eq : (box26365_13_gram23_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_13_gram24_run0 := by decide +kernel

private theorem box26365_13_gram24_run : box26365_13_gram23_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_13_gram24_run0 :=
  box26365_13_gram24_run0_eq

private def box26365_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram24_run0 0 0 2 9 (-174970418260590) false).map Grid.toRows)
private def box26365_13_gram24_left : Option (Grid 12) := box26365_13_gram24_leftRows.map Grid.ofRows
private theorem box26365_13_gram24_left_eq : splitChild? row26365Orientation.signs box26365_13_gram24_run0 0 0 2 9 (-174970418260590) false = box26365_13_gram24_left := by decide +kernel

private def box26365_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram24_run0 0 0 2 9 (-174970418260590) true).map Grid.toRows)
private def box26365_13_gram24_right : Option (Grid 12) := box26365_13_gram24_rightRows.map Grid.ofRows
private theorem box26365_13_gram24_right_eq : splitChild? row26365Orientation.signs box26365_13_gram24_run0 0 0 2 9 (-174970418260590) true = box26365_13_gram24_right := by decide +kernel

private def box26365_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram24_left.bind (run row26365Orientation.signs 4 0x9072704274929132))).map Grid.toRows)
private def box26365_13_gram25_run0 : Option (Grid 12) := box26365_13_gram25_run0Rows.map Grid.ofRows
private theorem box26365_13_gram25_run0_eq : (box26365_13_gram24_left.bind (run row26365Orientation.signs 4 0x9072704274929132)) = box26365_13_gram25_run0 := by decide +kernel

private theorem box26365_13_gram25_run : box26365_13_gram24_left.bind (run row26365Orientation.signs 4 0x9072704274929132) = box26365_13_gram25_run0 :=
  box26365_13_gram25_run0_eq

private def box26365_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram25_run0 0 0 2 4 (-130079960958831) false).map Grid.toRows)
private def box26365_13_gram25_left : Option (Grid 12) := box26365_13_gram25_leftRows.map Grid.ofRows
private theorem box26365_13_gram25_left_eq : splitChild? row26365Orientation.signs box26365_13_gram25_run0 0 0 2 4 (-130079960958831) false = box26365_13_gram25_left := by decide +kernel

private def box26365_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram25_run0 0 0 2 4 (-130079960958831) true).map Grid.toRows)
private def box26365_13_gram25_right : Option (Grid 12) := box26365_13_gram25_rightRows.map Grid.ofRows
private theorem box26365_13_gram25_right_eq : splitChild? row26365Orientation.signs box26365_13_gram25_run0 0 0 2 4 (-130079960958831) true = box26365_13_gram25_right := by decide +kernel

private def box26365_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram25_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_13_gram26_run0 : Option (Grid 12) := box26365_13_gram26_run0Rows.map Grid.ofRows
private theorem box26365_13_gram26_run0_eq : (box26365_13_gram25_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_13_gram26_run0 := by decide +kernel

private theorem box26365_13_gram26_run : box26365_13_gram25_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_13_gram26_run0 :=
  box26365_13_gram26_run0_eq

def box26365_13_gram26 : Tree 12 := .close 1 0x4120
private theorem box26365_13_gram26_checked : box26365_13_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram26_run (by decide +kernel)

private def box26365_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram25_right.bind (run row26365Orientation.signs 19 0x63215321a297a1656194529365215321914052939162a7429642714260428432a26132402140))).map Grid.toRows)
private def box26365_13_gram27_run0 : Option (Grid 12) := box26365_13_gram27_run0Rows.map Grid.ofRows
private theorem box26365_13_gram27_run0_eq : (box26365_13_gram25_right.bind (run row26365Orientation.signs 19 0x63215321a297a1656194529365215321914052939162a7429642714260428432a26132402140)) = box26365_13_gram27_run0 := by decide +kernel

private theorem box26365_13_gram27_run : box26365_13_gram25_right.bind (run row26365Orientation.signs 19 0x63215321a297a1656194529365215321914052939162a7429642714260428432a26132402140) = box26365_13_gram27_run0 :=
  box26365_13_gram27_run0_eq

private def box26365_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram27_run0 0 0 2 9 (-180635346189754) false).map Grid.toRows)
private def box26365_13_gram27_left : Option (Grid 12) := box26365_13_gram27_leftRows.map Grid.ofRows
private theorem box26365_13_gram27_left_eq : splitChild? row26365Orientation.signs box26365_13_gram27_run0 0 0 2 9 (-180635346189754) false = box26365_13_gram27_left := by decide +kernel

private def box26365_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram27_run0 0 0 2 9 (-180635346189754) true).map Grid.toRows)
private def box26365_13_gram27_right : Option (Grid 12) := box26365_13_gram27_rightRows.map Grid.ofRows
private theorem box26365_13_gram27_right_eq : splitChild? row26365Orientation.signs box26365_13_gram27_run0 0 0 2 9 (-180635346189754) true = box26365_13_gram27_right := by decide +kernel

private def box26365_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram27_left.bind (run row26365Orientation.signs 32 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6b1a5a165736487b2b53265a1b671a8618761a821b32163407140a297b287b1a6a186b1a5a165619487b2a74271427042b53265a18761a2618261a8219140b2877196a1866194876452937692749260929072916296429042a821))).map Grid.toRows)
private def box26365_13_gram28_run0 : Option (Grid 12) := box26365_13_gram28_run0Rows.map Grid.ofRows
private theorem box26365_13_gram28_run0_eq : (box26365_13_gram27_left.bind (run row26365Orientation.signs 32 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6b1a5a165736487b2b53265a1b671a8618761a821b32163407140a297b287b1a6a186b1a5a165619487b2a74271427042b53265a18761a2618261a8219140b2877196a1866194876452937692749260929072916296429042a821)) = box26365_13_gram28_run0 := by decide +kernel

private def box26365_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram28_run0.bind (run row26365Orientation.signs 25 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6b1a5a165736487b2b53265a1b671a8618761a821b32163407140))).map Grid.toRows)
private def box26365_13_gram28_run32 : Option (Grid 12) := box26365_13_gram28_run32Rows.map Grid.ofRows
private theorem box26365_13_gram28_run32_eq : (box26365_13_gram28_run0.bind (run row26365Orientation.signs 25 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6b1a5a165736487b2b53265a1b671a8618761a821b32163407140)) = box26365_13_gram28_run32 := by decide +kernel

private theorem box26365_13_gram28_run : box26365_13_gram27_left.bind (run row26365Orientation.signs 57 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6b1a5a165736487b2b53265a1b671a8618761a821b32163407140a297b287b1a6a186b1a5a165619487b2a74271427042b53265a18761a2618261a8219140b2877196a1866194876452937692749260929072916296429042a821) = box26365_13_gram28_run32 :=
  run_from_eq row26365Orientation.signs 32 25 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6b1a5a165736487b2b53265a1b671a8618761a821b32163407140a297b287b1a6a186b1a5a165619487b2a74271427042b53265a18761a2618261a8219140b2877196a1866194876452937692749260929072916296429042a821 box26365_13_gram28_run0_eq (box26365_13_gram28_run32_eq)

def box26365_13_gram28 : Tree 12 := .close 57 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6b1a5a165736487b2b53265a1b671a8618761a821b32163407140a297b287b1a6a186b1a5a165619487b2a74271427042b53265a18761a2618261a8219140b2877196a1866194876452937692749260929072916296429042a821
private theorem box26365_13_gram28_checked : box26365_13_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram28_run (by decide +kernel)

private def box26365_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram27_right.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b683b483b582b382b472b372b5328532813265a1b28185ba82b7b287a186b1a587b2b53287618261a821b32153217140a297b287b1a67196a186b1a5a16561947364529387b2a74271427042b53265a1a2618261532163409140b287a186619487645293769274926092907291629642a821))).map Grid.toRows)
private def box26365_13_gram29_run0 : Option (Grid 12) := box26365_13_gram29_run0Rows.map Grid.ofRows
private theorem box26365_13_gram29_run0_eq : (box26365_13_gram27_right.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b683b483b582b382b472b372b5328532813265a1b28185ba82b7b287a186b1a587b2b53287618261a821b32153217140a297b287b1a67196a186b1a5a16561947364529387b2a74271427042b53265a1a2618261532163409140b287a186619487645293769274926092907291629642a821)) = box26365_13_gram29_run0 := by decide +kernel

private def box26365_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram29_run0.bind (run row26365Orientation.signs 29 0xb186b1a5a165b674b683b483b582b382b472b372b5328532813265a1b28185ba82b7b287a186b1a587b2b53287618261a821b32153217140a297))).map Grid.toRows)
private def box26365_13_gram29_run32 : Option (Grid 12) := box26365_13_gram29_run32Rows.map Grid.ofRows
private theorem box26365_13_gram29_run32_eq : (box26365_13_gram29_run0.bind (run row26365Orientation.signs 29 0xb186b1a5a165b674b683b483b582b382b472b372b5328532813265a1b28185ba82b7b287a186b1a587b2b53287618261a821b32153217140a297)) = box26365_13_gram29_run32 := by decide +kernel

private theorem box26365_13_gram29_run : box26365_13_gram27_right.bind (run row26365Orientation.signs 61 0xb186b1a5a165b674b683b483b582b382b472b372b5328532813265a1b28185ba82b7b287a186b1a587b2b53287618261a821b32153217140a297b287b1a67196a186b1a5a16561947364529387b2a74271427042b53265a1a2618261532163409140b287a186619487645293769274926092907291629642a821) = box26365_13_gram29_run32 :=
  run_from_eq row26365Orientation.signs 32 29 0xb186b1a5a165b674b683b483b582b382b472b372b5328532813265a1b28185ba82b7b287a186b1a587b2b53287618261a821b32153217140a297b287b1a67196a186b1a5a16561947364529387b2a74271427042b53265a1a2618261532163409140b287a186619487645293769274926092907291629642a821 box26365_13_gram29_run0_eq (box26365_13_gram29_run32_eq)

def box26365_13_gram29 : Tree 12 := .close 61 0xb186b1a5a165b674b683b483b582b382b472b372b5328532813265a1b28185ba82b7b287a186b1a587b2b53287618261a821b32153217140a297b287b1a67196a186b1a5a16561947364529387b2a74271427042b53265a1a2618261532163409140b287a186619487645293769274926092907291629642a821
private theorem box26365_13_gram29_checked : box26365_13_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram29_run (by decide +kernel)

def box26365_13_gram27 : Tree 12 := .split 19 0x63215321a297a1656194529365215321914052939162a7429642714260428432a26132402140 2 9 (-180635346189754) box26365_13_gram28 box26365_13_gram29
private theorem box26365_13_gram27_checked : box26365_13_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram27_run box26365_13_gram27_left_eq box26365_13_gram27_right_eq box26365_13_gram28_checked box26365_13_gram29_checked

def box26365_13_gram25 : Tree 12 := .split 4 0x9072704274929132 2 4 (-130079960958831) box26365_13_gram26 box26365_13_gram27
private theorem box26365_13_gram25_checked : box26365_13_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram25_run box26365_13_gram25_left_eq box26365_13_gram25_right_eq box26365_13_gram26_checked box26365_13_gram27_checked

private def box26365_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram24_right.bind (run row26365Orientation.signs 1 0x9132))).map Grid.toRows)
private def box26365_13_gram30_run0 : Option (Grid 12) := box26365_13_gram30_run0Rows.map Grid.ofRows
private theorem box26365_13_gram30_run0_eq : (box26365_13_gram24_right.bind (run row26365Orientation.signs 1 0x9132)) = box26365_13_gram30_run0 := by decide +kernel

private theorem box26365_13_gram30_run : box26365_13_gram24_right.bind (run row26365Orientation.signs 1 0x9132) = box26365_13_gram30_run0 :=
  box26365_13_gram30_run0_eq

private def box26365_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram30_run0 0 0 2 4 (-130079960958831) false).map Grid.toRows)
private def box26365_13_gram30_left : Option (Grid 12) := box26365_13_gram30_leftRows.map Grid.ofRows
private theorem box26365_13_gram30_left_eq : splitChild? row26365Orientation.signs box26365_13_gram30_run0 0 0 2 4 (-130079960958831) false = box26365_13_gram30_left := by decide +kernel

private def box26365_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram30_run0 0 0 2 4 (-130079960958831) true).map Grid.toRows)
private def box26365_13_gram30_right : Option (Grid 12) := box26365_13_gram30_rightRows.map Grid.ofRows
private theorem box26365_13_gram30_right_eq : splitChild? row26365Orientation.signs box26365_13_gram30_run0 0 0 2 4 (-130079960958831) true = box26365_13_gram30_right := by decide +kernel

private def box26365_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram30_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_13_gram31_run0 : Option (Grid 12) := box26365_13_gram31_run0Rows.map Grid.ofRows
private theorem box26365_13_gram31_run0_eq : (box26365_13_gram30_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_13_gram31_run0 := by decide +kernel

private theorem box26365_13_gram31_run : box26365_13_gram30_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_13_gram31_run0 :=
  box26365_13_gram31_run0_eq

def box26365_13_gram31 : Tree 12 := .close 1 0x4120
private theorem box26365_13_gram31_checked : box26365_13_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram31_run (by decide +kernel)

private def box26365_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram30_right.bind (run row26365Orientation.signs 18 0xa8215321a297a16552937042652153219140529380437492904260428432a26132402140))).map Grid.toRows)
private def box26365_13_gram32_run0 : Option (Grid 12) := box26365_13_gram32_run0Rows.map Grid.ofRows
private theorem box26365_13_gram32_run0_eq : (box26365_13_gram30_right.bind (run row26365Orientation.signs 18 0xa8215321a297a16552937042652153219140529380437492904260428432a26132402140)) = box26365_13_gram32_run0 := by decide +kernel

private theorem box26365_13_gram32_run : box26365_13_gram30_right.bind (run row26365Orientation.signs 18 0xa8215321a297a16552937042652153219140529380437492904260428432a26132402140) = box26365_13_gram32_run0 :=
  box26365_13_gram32_run0_eq

private def box26365_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram32_run0 0 0 2 9 (-169305490331426) false).map Grid.toRows)
private def box26365_13_gram32_left : Option (Grid 12) := box26365_13_gram32_leftRows.map Grid.ofRows
private theorem box26365_13_gram32_left_eq : splitChild? row26365Orientation.signs box26365_13_gram32_run0 0 0 2 9 (-169305490331426) false = box26365_13_gram32_left := by decide +kernel

private def box26365_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram32_run0 0 0 2 9 (-169305490331426) true).map Grid.toRows)
private def box26365_13_gram32_right : Option (Grid 12) := box26365_13_gram32_rightRows.map Grid.ofRows
private theorem box26365_13_gram32_right_eq : splitChild? row26365Orientation.signs box26365_13_gram32_run0 0 0 2 9 (-169305490331426) true = box26365_13_gram32_right := by decide +kernel

private def box26365_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram32_left.bind (run row26365Orientation.signs 24 0x82b7b28182b7b1a5a165b53265a187617140b287b1a6a186719461947142704291408764529376927492907291629642))).map Grid.toRows)
private def box26365_13_gram33_run0 : Option (Grid 12) := box26365_13_gram33_run0Rows.map Grid.ofRows
private theorem box26365_13_gram33_run0_eq : (box26365_13_gram32_left.bind (run row26365Orientation.signs 24 0x82b7b28182b7b1a5a165b53265a187617140b287b1a6a186719461947142704291408764529376927492907291629642)) = box26365_13_gram33_run0 := by decide +kernel

private theorem box26365_13_gram33_run : box26365_13_gram32_left.bind (run row26365Orientation.signs 24 0x82b7b28182b7b1a5a165b53265a187617140b287b1a6a186719461947142704291408764529376927492907291629642) = box26365_13_gram33_run0 :=
  box26365_13_gram33_run0_eq

def box26365_13_gram33 : Tree 12 := .close 24 0x82b7b28182b7b1a5a165b53265a187617140b287b1a6a186719461947142704291408764529376927492907291629642
private theorem box26365_13_gram33_checked : box26365_13_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram33_run (by decide +kernel)

private def box26365_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram32_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b932b28182b7b287b1a5a165b1a4b48387b2b382b372b53265a1b2818761b32182b7b287a186b1a5a165619487b2b53265a18761b321532191407140b287b1a6a186b1a5a165719461947364529387b2907271427042b532a8216521532163409140b287a186619487645293b692769274926392907291629642))).map Grid.toRows)
private def box26365_13_gram34_run0 : Option (Grid 12) := box26365_13_gram34_run0Rows.map Grid.ofRows
private theorem box26365_13_gram34_run0_eq : (box26365_13_gram32_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b932b28182b7b287b1a5a165b1a4b48387b2b382b372b53265a1b2818761b32182b7b287a186b1a5a165619487b2b53265a18761b321532191407140b287b1a6a186b1a5a165719461947364529387b2907271427042b532a8216521532163409140b287a186619487645293b692769274926392907291629642)) = box26365_13_gram34_run0 := by decide +kernel

private def box26365_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram34_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b932b28182b7b287b1a5a165b1a4b48387b2b382b372b53265a1b2818761b32182b7b287a186b1a5a165619487b2b53265a18761b32153219140))).map Grid.toRows)
private def box26365_13_gram34_run32 : Option (Grid 12) := box26365_13_gram34_run32Rows.map Grid.ofRows
private theorem box26365_13_gram34_run32_eq : (box26365_13_gram34_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b932b28182b7b287b1a5a165b1a4b48387b2b382b372b53265a1b2818761b32182b7b287a186b1a5a165619487b2b53265a18761b32153219140)) = box26365_13_gram34_run32 := by decide +kernel

private def box26365_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram34_run32.bind (run row26365Orientation.signs 4 0xb043b392b382b082))).map Grid.toRows)
private def box26365_13_gram34_run64 : Option (Grid 12) := box26365_13_gram34_run64Rows.map Grid.ofRows
private theorem box26365_13_gram34_run64_eq : (box26365_13_gram34_run32.bind (run row26365Orientation.signs 4 0xb043b392b382b082)) = box26365_13_gram34_run64 := by decide +kernel

private theorem box26365_13_gram34_run : box26365_13_gram32_right.bind (run row26365Orientation.signs 68 0xb043b392b382b082b972b472b072b932b28182b7b287b1a5a165b1a4b48387b2b382b372b53265a1b2818761b32182b7b287a186b1a5a165619487b2b53265a18761b321532191407140b287b1a6a186b1a5a165719461947364529387b2907271427042b532a8216521532163409140b287a186619487645293b692769274926392907291629642) = box26365_13_gram34_run64 :=
  run_from_eq row26365Orientation.signs 32 36 0xb043b392b382b082b972b472b072b932b28182b7b287b1a5a165b1a4b48387b2b382b372b53265a1b2818761b32182b7b287a186b1a5a165619487b2b53265a18761b321532191407140b287b1a6a186b1a5a165719461947364529387b2907271427042b532a8216521532163409140b287a186619487645293b692769274926392907291629642 box26365_13_gram34_run0_eq (run_from_eq row26365Orientation.signs 32 4 0xb043b392b382b082b972b472b072b932b28182b7b287b1a5a165b1a4b48387b2b382b372b53265a1b2818761b32182b7b287a186b1a5a165619487b2b53265a18761b32153219140 box26365_13_gram34_run32_eq (box26365_13_gram34_run64_eq))

def box26365_13_gram34 : Tree 12 := .close 68 0xb043b392b382b082b972b472b072b932b28182b7b287b1a5a165b1a4b48387b2b382b372b53265a1b2818761b32182b7b287a186b1a5a165619487b2b53265a18761b321532191407140b287b1a6a186b1a5a165719461947364529387b2907271427042b532a8216521532163409140b287a186619487645293b692769274926392907291629642
private theorem box26365_13_gram34_checked : box26365_13_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram34_run (by decide +kernel)

def box26365_13_gram32 : Tree 12 := .split 18 0xa8215321a297a16552937042652153219140529380437492904260428432a26132402140 2 9 (-169305490331426) box26365_13_gram33 box26365_13_gram34
private theorem box26365_13_gram32_checked : box26365_13_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram32_run box26365_13_gram32_left_eq box26365_13_gram32_right_eq box26365_13_gram33_checked box26365_13_gram34_checked

def box26365_13_gram30 : Tree 12 := .split 1 0x9132 2 4 (-130079960958831) box26365_13_gram31 box26365_13_gram32
private theorem box26365_13_gram30_checked : box26365_13_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram30_run box26365_13_gram30_left_eq box26365_13_gram30_right_eq box26365_13_gram31_checked box26365_13_gram32_checked

def box26365_13_gram24 : Tree 12 := .split 2 0x32402140 2 9 (-174970418260590) box26365_13_gram25 box26365_13_gram30
theorem box26365_13_gram24_checked : box26365_13_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram24_run box26365_13_gram24_left_eq box26365_13_gram24_right_eq box26365_13_gram25_checked box26365_13_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
