module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

/-! # Gram checks for row 26365 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_11_gram23_run : box26365_11_gram5_right.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram5_right :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram5_right

private def box26365_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram5_right 0 0 2 4 (-123896344051505) false).map Grid.toRows)
private def box26365_11_gram23_left : Option (Grid 12) := box26365_11_gram23_leftRows.map Grid.ofRows
private theorem box26365_11_gram23_left_eq : splitChild? row26365Orientation.signs box26365_11_gram5_right 0 0 2 4 (-123896344051505) false = box26365_11_gram23_left := by decide +kernel

private def box26365_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram5_right 0 0 2 4 (-123896344051505) true).map Grid.toRows)
private def box26365_11_gram23_right : Option (Grid 12) := box26365_11_gram23_rightRows.map Grid.ofRows
private theorem box26365_11_gram23_right_eq : splitChild? row26365Orientation.signs box26365_11_gram5_right 0 0 2 4 (-123896344051505) true = box26365_11_gram23_right := by decide +kernel

private def box26365_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram23_left.bind (run row26365Orientation.signs 5 0x53215293843232402140))).map Grid.toRows)
private def box26365_11_gram24_run0 : Option (Grid 12) := box26365_11_gram24_run0Rows.map Grid.ofRows
private theorem box26365_11_gram24_run0_eq : (box26365_11_gram23_left.bind (run row26365Orientation.signs 5 0x53215293843232402140)) = box26365_11_gram24_run0 := by decide +kernel

private theorem box26365_11_gram24_run : box26365_11_gram23_left.bind (run row26365Orientation.signs 5 0x53215293843232402140) = box26365_11_gram24_run0 :=
  box26365_11_gram24_run0_eq

private def box26365_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram24_run0 0 0 2 9 (-173960149593593) false).map Grid.toRows)
private def box26365_11_gram24_left : Option (Grid 12) := box26365_11_gram24_leftRows.map Grid.ofRows
private theorem box26365_11_gram24_left_eq : splitChild? row26365Orientation.signs box26365_11_gram24_run0 0 0 2 9 (-173960149593593) false = box26365_11_gram24_left := by decide +kernel

private def box26365_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram24_run0 0 0 2 9 (-173960149593593) true).map Grid.toRows)
private def box26365_11_gram24_right : Option (Grid 12) := box26365_11_gram24_rightRows.map Grid.ofRows
private theorem box26365_11_gram24_right_eq : splitChild? row26365Orientation.signs box26365_11_gram24_run0 0 0 2 9 (-173960149593593) true = box26365_11_gram24_right := by decide +kernel

private def box26365_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram24_left.bind (run row26365Orientation.signs 4 0x9072704274929132))).map Grid.toRows)
private def box26365_11_gram25_run0 : Option (Grid 12) := box26365_11_gram25_run0Rows.map Grid.ofRows
private theorem box26365_11_gram25_run0_eq : (box26365_11_gram24_left.bind (run row26365Orientation.signs 4 0x9072704274929132)) = box26365_11_gram25_run0 := by decide +kernel

private theorem box26365_11_gram25_run : box26365_11_gram24_left.bind (run row26365Orientation.signs 4 0x9072704274929132) = box26365_11_gram25_run0 :=
  box26365_11_gram25_run0_eq

private def box26365_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram25_run0 0 0 2 4 (-131941142088590) false).map Grid.toRows)
private def box26365_11_gram25_left : Option (Grid 12) := box26365_11_gram25_leftRows.map Grid.ofRows
private theorem box26365_11_gram25_left_eq : splitChild? row26365Orientation.signs box26365_11_gram25_run0 0 0 2 4 (-131941142088590) false = box26365_11_gram25_left := by decide +kernel

private def box26365_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram25_run0 0 0 2 4 (-131941142088590) true).map Grid.toRows)
private def box26365_11_gram25_right : Option (Grid 12) := box26365_11_gram25_rightRows.map Grid.ofRows
private theorem box26365_11_gram25_right_eq : splitChild? row26365Orientation.signs box26365_11_gram25_run0 0 0 2 4 (-131941142088590) true = box26365_11_gram25_right := by decide +kernel

private def box26365_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram25_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_11_gram26_run0 : Option (Grid 12) := box26365_11_gram26_run0Rows.map Grid.ofRows
private theorem box26365_11_gram26_run0_eq : (box26365_11_gram25_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_11_gram26_run0 := by decide +kernel

private theorem box26365_11_gram26_run : box26365_11_gram25_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_11_gram26_run0 :=
  box26365_11_gram26_run0_eq

def box26365_11_gram26 : Tree 12 := .close 1 0x4120
private theorem box26365_11_gram26_checked : box26365_11_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram26_run (by decide +kernel)

private def box26365_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram25_right.bind (run row26365Orientation.signs 32 0xb287a16587b265a1b287a16587b265a1b287a16587b265a18761a26182617196a186a821a297b287a16561949162a74276427142a26165219140749296429042))).map Grid.toRows)
private def box26365_11_gram27_run0 : Option (Grid 12) := box26365_11_gram27_run0Rows.map Grid.ofRows
private theorem box26365_11_gram27_run0_eq : (box26365_11_gram25_right.bind (run row26365Orientation.signs 32 0xb287a16587b265a1b287a16587b265a1b287a16587b265a18761a26182617196a186a821a297b287a16561949162a74276427142a26165219140749296429042)) = box26365_11_gram27_run0 := by decide +kernel

private theorem box26365_11_gram27_run : box26365_11_gram25_right.bind (run row26365Orientation.signs 32 0xb287a16587b265a1b287a16587b265a1b287a16587b265a18761a26182617196a186a821a297b287a16561949162a74276427142a26165219140749296429042) = box26365_11_gram27_run0 :=
  box26365_11_gram27_run0_eq

private def box26365_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram27_run0 0 0 2 9 (-179670310331612) false).map Grid.toRows)
private def box26365_11_gram27_left : Option (Grid 12) := box26365_11_gram27_leftRows.map Grid.ofRows
private theorem box26365_11_gram27_left_eq : splitChild? row26365Orientation.signs box26365_11_gram27_run0 0 0 2 9 (-179670310331612) false = box26365_11_gram27_left := by decide +kernel

private def box26365_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram27_run0 0 0 2 9 (-179670310331612) true).map Grid.toRows)
private def box26365_11_gram27_right : Option (Grid 12) := box26365_11_gram27_rightRows.map Grid.ofRows
private theorem box26365_11_gram27_right_eq : splitChild? row26365Orientation.signs box26365_11_gram27_run0 0 0 2 9 (-179670310331612) true = box26365_11_gram27_right := by decide +kernel

private def box26365_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram27_left.bind (run row26365Orientation.signs 26 0x82b7b281876182617140b1a67196b1a5a16561947042b53265a19140b287a18661948764529387b276927492907291629642a821))).map Grid.toRows)
private def box26365_11_gram28_run0 : Option (Grid 12) := box26365_11_gram28_run0Rows.map Grid.ofRows
private theorem box26365_11_gram28_run0_eq : (box26365_11_gram27_left.bind (run row26365Orientation.signs 26 0x82b7b281876182617140b1a67196b1a5a16561947042b53265a19140b287a18661948764529387b276927492907291629642a821)) = box26365_11_gram28_run0 := by decide +kernel

private theorem box26365_11_gram28_run : box26365_11_gram27_left.bind (run row26365Orientation.signs 26 0x82b7b281876182617140b1a67196b1a5a16561947042b53265a19140b287a18661948764529387b276927492907291629642a821) = box26365_11_gram28_run0 :=
  box26365_11_gram28_run0_eq

def box26365_11_gram28 : Tree 12 := .close 26 0x82b7b281876182617140b1a67196b1a5a16561947042b53265a19140b287a18661948764529387b276927492907291629642a821
private theorem box26365_11_gram28_checked : box26365_11_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram28_run (by decide +kernel)

private def box26365_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram27_right.bind (run row26365Orientation.signs 28 0x82b7b281876182617140b1a6b1a5a1657194619471427042b53265a153219140b287a18661948764529387b276927492907291629642a821))).map Grid.toRows)
private def box26365_11_gram29_run0 : Option (Grid 12) := box26365_11_gram29_run0Rows.map Grid.ofRows
private theorem box26365_11_gram29_run0_eq : (box26365_11_gram27_right.bind (run row26365Orientation.signs 28 0x82b7b281876182617140b1a6b1a5a1657194619471427042b53265a153219140b287a18661948764529387b276927492907291629642a821)) = box26365_11_gram29_run0 := by decide +kernel

private theorem box26365_11_gram29_run : box26365_11_gram27_right.bind (run row26365Orientation.signs 28 0x82b7b281876182617140b1a6b1a5a1657194619471427042b53265a153219140b287a18661948764529387b276927492907291629642a821) = box26365_11_gram29_run0 :=
  box26365_11_gram29_run0_eq

def box26365_11_gram29 : Tree 12 := .close 28 0x82b7b281876182617140b1a6b1a5a1657194619471427042b53265a153219140b287a18661948764529387b276927492907291629642a821
private theorem box26365_11_gram29_checked : box26365_11_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram29_run (by decide +kernel)

def box26365_11_gram27 : Tree 12 := .split 32 0xb287a16587b265a1b287a16587b265a1b287a16587b265a18761a26182617196a186a821a297b287a16561949162a74276427142a26165219140749296429042 2 9 (-179670310331612) box26365_11_gram28 box26365_11_gram29
private theorem box26365_11_gram27_checked : box26365_11_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram27_run box26365_11_gram27_left_eq box26365_11_gram27_right_eq box26365_11_gram28_checked box26365_11_gram29_checked

def box26365_11_gram25 : Tree 12 := .split 4 0x9072704274929132 2 4 (-131941142088590) box26365_11_gram26 box26365_11_gram27
private theorem box26365_11_gram25_checked : box26365_11_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram25_run box26365_11_gram25_left_eq box26365_11_gram25_right_eq box26365_11_gram26_checked box26365_11_gram27_checked

private def box26365_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram24_right.bind (run row26365Orientation.signs 11 0x5321529390727042a261a8215321a297529374929132))).map Grid.toRows)
private def box26365_11_gram30_run0 : Option (Grid 12) := box26365_11_gram30_run0Rows.map Grid.ofRows
private theorem box26365_11_gram30_run0_eq : (box26365_11_gram24_right.bind (run row26365Orientation.signs 11 0x5321529390727042a261a8215321a297529374929132)) = box26365_11_gram30_run0 := by decide +kernel

private theorem box26365_11_gram30_run : box26365_11_gram24_right.bind (run row26365Orientation.signs 11 0x5321529390727042a261a8215321a297529374929132) = box26365_11_gram30_run0 :=
  box26365_11_gram30_run0_eq

private def box26365_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram30_run0 0 0 2 4 (-131941142088590) false).map Grid.toRows)
private def box26365_11_gram30_left : Option (Grid 12) := box26365_11_gram30_leftRows.map Grid.ofRows
private theorem box26365_11_gram30_left_eq : splitChild? row26365Orientation.signs box26365_11_gram30_run0 0 0 2 4 (-131941142088590) false = box26365_11_gram30_left := by decide +kernel

private def box26365_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram30_run0 0 0 2 4 (-131941142088590) true).map Grid.toRows)
private def box26365_11_gram30_right : Option (Grid 12) := box26365_11_gram30_rightRows.map Grid.ofRows
private theorem box26365_11_gram30_right_eq : splitChild? row26365Orientation.signs box26365_11_gram30_run0 0 0 2 4 (-131941142088590) true = box26365_11_gram30_right := by decide +kernel

private def box26365_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram30_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_11_gram31_run0 : Option (Grid 12) := box26365_11_gram31_run0Rows.map Grid.ofRows
private theorem box26365_11_gram31_run0_eq : (box26365_11_gram30_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_11_gram31_run0 := by decide +kernel

private theorem box26365_11_gram31_run : box26365_11_gram30_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_11_gram31_run0 :=
  box26365_11_gram31_run0_eq

def box26365_11_gram31 : Tree 12 := .close 1 0x4120
private theorem box26365_11_gram31_checked : box26365_11_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram31_run (by decide +kernel)

private def box26365_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram30_right.bind (run row26365Orientation.signs 28 0xb28787b2b28787b2b28787b2b2878761a8217196a186a165619487b276427142a82165219140a297b287a186876476927492a74296429042))).map Grid.toRows)
private def box26365_11_gram32_run0 : Option (Grid 12) := box26365_11_gram32_run0Rows.map Grid.ofRows
private theorem box26365_11_gram32_run0_eq : (box26365_11_gram30_right.bind (run row26365Orientation.signs 28 0xb28787b2b28787b2b28787b2b2878761a8217196a186a165619487b276427142a82165219140a297b287a186876476927492a74296429042)) = box26365_11_gram32_run0 := by decide +kernel

private theorem box26365_11_gram32_run : box26365_11_gram30_right.bind (run row26365Orientation.signs 28 0xb28787b2b28787b2b28787b2b2878761a8217196a186a165619487b276427142a82165219140a297b287a186876476927492a74296429042) = box26365_11_gram32_run0 :=
  box26365_11_gram32_run0_eq

private def box26365_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram32_run0 0 0 2 9 (-168249988855574) false).map Grid.toRows)
private def box26365_11_gram32_left : Option (Grid 12) := box26365_11_gram32_leftRows.map Grid.ofRows
private theorem box26365_11_gram32_left_eq : splitChild? row26365Orientation.signs box26365_11_gram32_run0 0 0 2 9 (-168249988855574) false = box26365_11_gram32_left := by decide +kernel

private def box26365_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram32_run0 0 0 2 9 (-168249988855574) true).map Grid.toRows)
private def box26365_11_gram32_right : Option (Grid 12) := box26365_11_gram32_rightRows.map Grid.ofRows
private theorem box26365_11_gram32_right_eq : splitChild? row26365Orientation.signs box26365_11_gram32_run0 0 0 2 9 (-168249988855574) true = box26365_11_gram32_right := by decide +kernel

private def box26365_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram32_left.bind (run row26365Orientation.signs 32 0xb392b382b972b28182b7b287b1a6a186b1a5a165619487b2b53265a1b28187618261b32191407140b287b1a6a186b1a5a165619487b2907271427042b53265a187618261b3219140b287b1a6a186b1a5719461948764529387b2769274929072916296429042b532))).map Grid.toRows)
private def box26365_11_gram33_run0 : Option (Grid 12) := box26365_11_gram33_run0Rows.map Grid.ofRows
private theorem box26365_11_gram33_run0_eq : (box26365_11_gram32_left.bind (run row26365Orientation.signs 32 0xb392b382b972b28182b7b287b1a6a186b1a5a165619487b2b53265a1b28187618261b32191407140b287b1a6a186b1a5a165619487b2907271427042b53265a187618261b3219140b287b1a6a186b1a5719461948764529387b2769274929072916296429042b532)) = box26365_11_gram33_run0 := by decide +kernel

private def box26365_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram33_run0.bind (run row26365Orientation.signs 20 0xb392b382b972b28182b7b287b1a6a186b1a5a165619487b2b53265a1b28187618261b32191407140))).map Grid.toRows)
private def box26365_11_gram33_run32 : Option (Grid 12) := box26365_11_gram33_run32Rows.map Grid.ofRows
private theorem box26365_11_gram33_run32_eq : (box26365_11_gram33_run0.bind (run row26365Orientation.signs 20 0xb392b382b972b28182b7b287b1a6a186b1a5a165619487b2b53265a1b28187618261b32191407140)) = box26365_11_gram33_run32 := by decide +kernel

private theorem box26365_11_gram33_run : box26365_11_gram32_left.bind (run row26365Orientation.signs 52 0xb392b382b972b28182b7b287b1a6a186b1a5a165619487b2b53265a1b28187618261b32191407140b287b1a6a186b1a5a165619487b2907271427042b53265a187618261b3219140b287b1a6a186b1a5719461948764529387b2769274929072916296429042b532) = box26365_11_gram33_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0xb392b382b972b28182b7b287b1a6a186b1a5a165619487b2b53265a1b28187618261b32191407140b287b1a6a186b1a5a165619487b2907271427042b53265a187618261b3219140b287b1a6a186b1a5719461948764529387b2769274929072916296429042b532 box26365_11_gram33_run0_eq (box26365_11_gram33_run32_eq)

def box26365_11_gram33 : Tree 12 := .close 52 0xb392b382b972b28182b7b287b1a6a186b1a5a165619487b2b53265a1b28187618261b32191407140b287b1a6a186b1a5a165619487b2907271427042b53265a187618261b3219140b287b1a6a186b1a5719461948764529387b2769274929072916296429042b532
private theorem box26365_11_gram33_checked : box26365_11_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram33_run (by decide +kernel)

private def box26365_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram32_right.bind (run row26365Orientation.signs 28 0x82b7b281876182b7b1a6a186b1a5a1656174b53265a1876153217140b287a186719470428761914071946194529376927492907291629642))).map Grid.toRows)
private def box26365_11_gram34_run0 : Option (Grid 12) := box26365_11_gram34_run0Rows.map Grid.ofRows
private theorem box26365_11_gram34_run0_eq : (box26365_11_gram32_right.bind (run row26365Orientation.signs 28 0x82b7b281876182b7b1a6a186b1a5a1656174b53265a1876153217140b287a186719470428761914071946194529376927492907291629642)) = box26365_11_gram34_run0 := by decide +kernel

private theorem box26365_11_gram34_run : box26365_11_gram32_right.bind (run row26365Orientation.signs 28 0x82b7b281876182b7b1a6a186b1a5a1656174b53265a1876153217140b287a186719470428761914071946194529376927492907291629642) = box26365_11_gram34_run0 :=
  box26365_11_gram34_run0_eq

def box26365_11_gram34 : Tree 12 := .close 28 0x82b7b281876182b7b1a6a186b1a5a1656174b53265a1876153217140b287a186719470428761914071946194529376927492907291629642
private theorem box26365_11_gram34_checked : box26365_11_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram34_run (by decide +kernel)

def box26365_11_gram32 : Tree 12 := .split 28 0xb28787b2b28787b2b28787b2b2878761a8217196a186a165619487b276427142a82165219140a297b287a186876476927492a74296429042 2 9 (-168249988855574) box26365_11_gram33 box26365_11_gram34
private theorem box26365_11_gram32_checked : box26365_11_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram32_run box26365_11_gram32_left_eq box26365_11_gram32_right_eq box26365_11_gram33_checked box26365_11_gram34_checked

def box26365_11_gram30 : Tree 12 := .split 11 0x5321529390727042a261a8215321a297529374929132 2 4 (-131941142088590) box26365_11_gram31 box26365_11_gram32
private theorem box26365_11_gram30_checked : box26365_11_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram30_run box26365_11_gram30_left_eq box26365_11_gram30_right_eq box26365_11_gram31_checked box26365_11_gram32_checked

def box26365_11_gram24 : Tree 12 := .split 5 0x53215293843232402140 2 9 (-173960149593593) box26365_11_gram25 box26365_11_gram30
private theorem box26365_11_gram24_checked : box26365_11_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram24_run box26365_11_gram24_left_eq box26365_11_gram24_right_eq box26365_11_gram25_checked box26365_11_gram30_checked

private theorem box26365_11_gram35_run : box26365_11_gram23_right.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram23_right :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram23_right

private def box26365_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram23_right 0 0 2 9 (-173960149593593) false).map Grid.toRows)
private def box26365_11_gram35_left : Option (Grid 12) := box26365_11_gram35_leftRows.map Grid.ofRows
private theorem box26365_11_gram35_left_eq : splitChild? row26365Orientation.signs box26365_11_gram23_right 0 0 2 9 (-173960149593593) false = box26365_11_gram35_left := by decide +kernel

private def box26365_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram23_right 0 0 2 9 (-173960149593593) true).map Grid.toRows)
private def box26365_11_gram35_right : Option (Grid 12) := box26365_11_gram35_rightRows.map Grid.ofRows
private theorem box26365_11_gram35_right_eq : splitChild? row26365Orientation.signs box26365_11_gram23_right 0 0 2 9 (-173960149593593) true = box26365_11_gram35_right := by decide +kernel

private def box26365_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram35_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_11_gram36_run0 : Option (Grid 12) := box26365_11_gram36_run0Rows.map Grid.ofRows
private theorem box26365_11_gram36_run0_eq : (box26365_11_gram35_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_11_gram36_run0 := by decide +kernel

private theorem box26365_11_gram36_run : box26365_11_gram35_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_11_gram36_run0 :=
  box26365_11_gram36_run0_eq

private def box26365_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram36_run0 0 0 2 4 (-115851546014421) false).map Grid.toRows)
private def box26365_11_gram36_left : Option (Grid 12) := box26365_11_gram36_leftRows.map Grid.ofRows
private theorem box26365_11_gram36_left_eq : splitChild? row26365Orientation.signs box26365_11_gram36_run0 0 0 2 4 (-115851546014421) false = box26365_11_gram36_left := by decide +kernel

private def box26365_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram36_run0 0 0 2 4 (-115851546014421) true).map Grid.toRows)
private def box26365_11_gram36_right : Option (Grid 12) := box26365_11_gram36_rightRows.map Grid.ofRows
private theorem box26365_11_gram36_right_eq : splitChild? row26365Orientation.signs box26365_11_gram36_run0 0 0 2 4 (-115851546014421) true = box26365_11_gram36_right := by decide +kernel

private def box26365_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram36_left.bind (run row26365Orientation.signs 10 0x6340a18663949072964270426042a82132402140))).map Grid.toRows)
private def box26365_11_gram37_run0 : Option (Grid 12) := box26365_11_gram37_run0Rows.map Grid.ofRows
private theorem box26365_11_gram37_run0_eq : (box26365_11_gram36_left.bind (run row26365Orientation.signs 10 0x6340a18663949072964270426042a82132402140)) = box26365_11_gram37_run0 := by decide +kernel

private theorem box26365_11_gram37_run : box26365_11_gram36_left.bind (run row26365Orientation.signs 10 0x6340a18663949072964270426042a82132402140) = box26365_11_gram37_run0 :=
  box26365_11_gram37_run0_eq

private def box26365_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram37_run0 0 0 2 9 (-179670310331612) false).map Grid.toRows)
private def box26365_11_gram37_left : Option (Grid 12) := box26365_11_gram37_leftRows.map Grid.ofRows
private theorem box26365_11_gram37_left_eq : splitChild? row26365Orientation.signs box26365_11_gram37_run0 0 0 2 9 (-179670310331612) false = box26365_11_gram37_left := by decide +kernel

private def box26365_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram37_run0 0 0 2 9 (-179670310331612) true).map Grid.toRows)
private def box26365_11_gram37_right : Option (Grid 12) := box26365_11_gram37_rightRows.map Grid.ofRows
private theorem box26365_11_gram37_right_eq : splitChild? row26365Orientation.signs box26365_11_gram37_run0 0 0 2 9 (-179670310331612) true = box26365_11_gram37_right := by decide +kernel

private def box26365_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram37_left.bind (run row26365Orientation.signs 32 0x71b881b7b1a6a186b1a5a1656194b683b3829162b3527142b532813265a152a18761a26182613241a821872163215321634071402140b28781a67196a186a165619421948764659352939162714270426042a821846093406340914061409130a276a1656094659376927492709296429042a261))).map Grid.toRows)
private def box26365_11_gram38_run0 : Option (Grid 12) := box26365_11_gram38_run0Rows.map Grid.ofRows
private theorem box26365_11_gram38_run0_eq : (box26365_11_gram37_left.bind (run row26365Orientation.signs 32 0x71b881b7b1a6a186b1a5a1656194b683b3829162b3527142b532813265a152a18761a26182613241a821872163215321634071402140b28781a67196a186a165619421948764659352939162714270426042a821846093406340914061409130a276a1656094659376927492709296429042a261)) = box26365_11_gram38_run0 := by decide +kernel

private def box26365_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram38_run0.bind (run row26365Orientation.signs 26 0x71b881b7b1a6a186b1a5a1656194b683b3829162b3527142b532813265a152a18761a26182613241a82187216321532163407140))).map Grid.toRows)
private def box26365_11_gram38_run32 : Option (Grid 12) := box26365_11_gram38_run32Rows.map Grid.ofRows
private theorem box26365_11_gram38_run32_eq : (box26365_11_gram38_run0.bind (run row26365Orientation.signs 26 0x71b881b7b1a6a186b1a5a1656194b683b3829162b3527142b532813265a152a18761a26182613241a82187216321532163407140)) = box26365_11_gram38_run32 := by decide +kernel

private theorem box26365_11_gram38_run : box26365_11_gram37_left.bind (run row26365Orientation.signs 58 0x71b881b7b1a6a186b1a5a1656194b683b3829162b3527142b532813265a152a18761a26182613241a821872163215321634071402140b28781a67196a186a165619421948764659352939162714270426042a821846093406340914061409130a276a1656094659376927492709296429042a261) = box26365_11_gram38_run32 :=
  run_from_eq row26365Orientation.signs 32 26 0x71b881b7b1a6a186b1a5a1656194b683b3829162b3527142b532813265a152a18761a26182613241a821872163215321634071402140b28781a67196a186a165619421948764659352939162714270426042a821846093406340914061409130a276a1656094659376927492709296429042a261 box26365_11_gram38_run0_eq (box26365_11_gram38_run32_eq)

def box26365_11_gram38 : Tree 12 := .close 58 0x71b881b7b1a6a186b1a5a1656194b683b3829162b3527142b532813265a152a18761a26182613241a821872163215321634071402140b28781a67196a186a165619421948764659352939162714270426042a821846093406340914061409130a276a1656094659376927492709296429042a261
private theorem box26365_11_gram38_checked : box26365_11_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram38_run (by decide +kernel)

private def box26365_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram37_right.bind (run row26365Orientation.signs 29 0x91a5a962a261a2512140a186a165619421945293916265a1a82193409140a186a1656194219465939042a82191409130a276769290729642a261))).map Grid.toRows)
private def box26365_11_gram39_run0 : Option (Grid 12) := box26365_11_gram39_run0Rows.map Grid.ofRows
private theorem box26365_11_gram39_run0_eq : (box26365_11_gram37_right.bind (run row26365Orientation.signs 29 0x91a5a962a261a2512140a186a165619421945293916265a1a82193409140a186a1656194219465939042a82191409130a276769290729642a261)) = box26365_11_gram39_run0 := by decide +kernel

private theorem box26365_11_gram39_run : box26365_11_gram37_right.bind (run row26365Orientation.signs 29 0x91a5a962a261a2512140a186a165619421945293916265a1a82193409140a186a1656194219465939042a82191409130a276769290729642a261) = box26365_11_gram39_run0 :=
  box26365_11_gram39_run0_eq

def box26365_11_gram39 : Tree 12 := .close 29 0x91a5a962a261a2512140a186a165619421945293916265a1a82193409140a186a1656194219465939042a82191409130a276769290729642a261
private theorem box26365_11_gram39_checked : box26365_11_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram39_run (by decide +kernel)

def box26365_11_gram37 : Tree 12 := .split 10 0x6340a18663949072964270426042a82132402140 2 9 (-179670310331612) box26365_11_gram38 box26365_11_gram39
private theorem box26365_11_gram37_checked : box26365_11_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram37_run box26365_11_gram37_left_eq box26365_11_gram37_right_eq box26365_11_gram38_checked box26365_11_gram39_checked

private def box26365_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram36_right.bind (run row26365Orientation.signs 32 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b3826142b532813265a152a18761a26182613241a821872153212140b287a186a1656174217465935293764271428761a821872171407130a1656394a2747364a264659374929642764271427042))).map Grid.toRows)
private def box26365_11_gram40_run0 : Option (Grid 12) := box26365_11_gram40_run0Rows.map Grid.ofRows
private theorem box26365_11_gram40_run0_eq : (box26365_11_gram36_right.bind (run row26365Orientation.signs 32 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b3826142b532813265a152a18761a26182613241a821872153212140b287a186a1656174217465935293764271428761a821872171407130a1656394a2747364a264659374929642764271427042)) = box26365_11_gram40_run0 := by decide +kernel

private def box26365_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram40_run0.bind (run row26365Orientation.signs 18 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b3826142b532813265a152a18761))).map Grid.toRows)
private def box26365_11_gram40_run32 : Option (Grid 12) := box26365_11_gram40_run32Rows.map Grid.ofRows
private theorem box26365_11_gram40_run32_eq : (box26365_11_gram40_run0.bind (run row26365Orientation.signs 18 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b3826142b532813265a152a18761)) = box26365_11_gram40_run32 := by decide +kernel

private theorem box26365_11_gram40_run : box26365_11_gram36_right.bind (run row26365Orientation.signs 50 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b3826142b532813265a152a18761a26182613241a821872153212140b287a186a1656174217465935293764271428761a821872171407130a1656394a2747364a264659374929642764271427042) = box26365_11_gram40_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b3826142b532813265a152a18761a26182613241a821872153212140b287a186a1656174217465935293764271428761a821872171407130a1656394a2747364a264659374929642764271427042 box26365_11_gram40_run0_eq (box26365_11_gram40_run32_eq)

def box26365_11_gram40 : Tree 12 := .close 50 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b3826142b532813265a152a18761a26182613241a821872153212140b287a186a1656174217465935293764271428761a821872171407130a1656394a2747364a264659374929642764271427042
private theorem box26365_11_gram40_checked : box26365_11_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram40_run (by decide +kernel)

def box26365_11_gram36 : Tree 12 := .split 1 0x7492 2 4 (-115851546014421) box26365_11_gram37 box26365_11_gram40
private theorem box26365_11_gram36_checked : box26365_11_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram36_run box26365_11_gram36_left_eq box26365_11_gram36_right_eq box26365_11_gram37_checked box26365_11_gram40_checked

private def box26365_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_11_gram41_run0 : Option (Grid 12) := box26365_11_gram41_run0Rows.map Grid.ofRows
private theorem box26365_11_gram41_run0_eq : (box26365_11_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_11_gram41_run0 := by decide +kernel

private theorem box26365_11_gram41_run : box26365_11_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_11_gram41_run0 :=
  box26365_11_gram41_run0_eq

private def box26365_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram41_run0 0 0 2 4 (-115851546014421) false).map Grid.toRows)
private def box26365_11_gram41_left : Option (Grid 12) := box26365_11_gram41_leftRows.map Grid.ofRows
private theorem box26365_11_gram41_left_eq : splitChild? row26365Orientation.signs box26365_11_gram41_run0 0 0 2 4 (-115851546014421) false = box26365_11_gram41_left := by decide +kernel

private def box26365_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram41_run0 0 0 2 4 (-115851546014421) true).map Grid.toRows)
private def box26365_11_gram41_right : Option (Grid 12) := box26365_11_gram41_rightRows.map Grid.ofRows
private theorem box26365_11_gram41_right_eq : splitChild? row26365Orientation.signs box26365_11_gram41_run0 0 0 2 4 (-115851546014421) true = box26365_11_gram41_right := by decide +kernel

private def box26365_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram41_left.bind (run row26365Orientation.signs 2 0x7042a261))).map Grid.toRows)
private def box26365_11_gram42_run0 : Option (Grid 12) := box26365_11_gram42_run0Rows.map Grid.ofRows
private theorem box26365_11_gram42_run0_eq : (box26365_11_gram41_left.bind (run row26365Orientation.signs 2 0x7042a261)) = box26365_11_gram42_run0 := by decide +kernel

private theorem box26365_11_gram42_run : box26365_11_gram41_left.bind (run row26365Orientation.signs 2 0x7042a261) = box26365_11_gram42_run0 :=
  box26365_11_gram42_run0_eq

private def box26365_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram42_run0 0 0 2 9 (-168249988855574) false).map Grid.toRows)
private def box26365_11_gram42_left : Option (Grid 12) := box26365_11_gram42_leftRows.map Grid.ofRows
private theorem box26365_11_gram42_left_eq : splitChild? row26365Orientation.signs box26365_11_gram42_run0 0 0 2 9 (-168249988855574) false = box26365_11_gram42_left := by decide +kernel

private def box26365_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram42_run0 0 0 2 9 (-168249988855574) true).map Grid.toRows)
private def box26365_11_gram42_right : Option (Grid 12) := box26365_11_gram42_rightRows.map Grid.ofRows
private theorem box26365_11_gram42_right_eq : splitChild? row26365Orientation.signs box26365_11_gram42_run0 0 0 2 9 (-168249988855574) true = box26365_11_gram42_right := by decide +kernel

private def box26365_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram42_left.bind (run row26365Orientation.signs 32 0xa195a962a261a951a2512140a186a16521946174529365a1a821934091407140a297a1867194619421947092a742714290427042a82191409130a297a1656593769274926392907296429042))).map Grid.toRows)
private def box26365_11_gram43_run0 : Option (Grid 12) := box26365_11_gram43_run0Rows.map Grid.ofRows
private theorem box26365_11_gram43_run0_eq : (box26365_11_gram42_left.bind (run row26365Orientation.signs 32 0xa195a962a261a951a2512140a186a16521946174529365a1a821934091407140a297a1867194619421947092a742714290427042a82191409130a297a1656593769274926392907296429042)) = box26365_11_gram43_run0 := by decide +kernel

private def box26365_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram43_run0.bind (run row26365Orientation.signs 6 0xa195a962a261a951a2512140))).map Grid.toRows)
private def box26365_11_gram43_run32 : Option (Grid 12) := box26365_11_gram43_run32Rows.map Grid.ofRows
private theorem box26365_11_gram43_run32_eq : (box26365_11_gram43_run0.bind (run row26365Orientation.signs 6 0xa195a962a261a951a2512140)) = box26365_11_gram43_run32 := by decide +kernel

private theorem box26365_11_gram43_run : box26365_11_gram42_left.bind (run row26365Orientation.signs 38 0xa195a962a261a951a2512140a186a16521946174529365a1a821934091407140a297a1867194619421947092a742714290427042a82191409130a297a1656593769274926392907296429042) = box26365_11_gram43_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0xa195a962a261a951a2512140a186a16521946174529365a1a821934091407140a297a1867194619421947092a742714290427042a82191409130a297a1656593769274926392907296429042 box26365_11_gram43_run0_eq (box26365_11_gram43_run32_eq)

def box26365_11_gram43 : Tree 12 := .close 38 0xa195a962a261a951a2512140a186a16521946174529365a1a821934091407140a297a1867194619421947092a742714290427042a82191409130a297a1656593769274926392907296429042
private theorem box26365_11_gram43_checked : box26365_11_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram43_run (by decide +kernel)

private def box26365_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram42_right.bind (run row26365Orientation.signs 5 0x91409130a29752939072))).map Grid.toRows)
private def box26365_11_gram44_run0 : Option (Grid 12) := box26365_11_gram44_run0Rows.map Grid.ofRows
private theorem box26365_11_gram44_run0_eq : (box26365_11_gram42_right.bind (run row26365Orientation.signs 5 0x91409130a29752939072)) = box26365_11_gram44_run0 := by decide +kernel

private theorem box26365_11_gram44_run : box26365_11_gram42_right.bind (run row26365Orientation.signs 5 0x91409130a29752939072) = box26365_11_gram44_run0 :=
  box26365_11_gram44_run0_eq

private def box26365_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram44_run0 0 0 2 4 (-119873945032963) false).map Grid.toRows)
private def box26365_11_gram44_left : Option (Grid 12) := box26365_11_gram44_leftRows.map Grid.ofRows
private theorem box26365_11_gram44_left_eq : splitChild? row26365Orientation.signs box26365_11_gram44_run0 0 0 2 4 (-119873945032963) false = box26365_11_gram44_left := by decide +kernel

private def box26365_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram44_run0 0 0 2 4 (-119873945032963) true).map Grid.toRows)
private def box26365_11_gram44_right : Option (Grid 12) := box26365_11_gram44_rightRows.map Grid.ofRows
private theorem box26365_11_gram44_right_eq : splitChild? row26365Orientation.signs box26365_11_gram44_run0 0 0 2 4 (-119873945032963) true = box26365_11_gram44_right := by decide +kernel

private def box26365_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram44_left.bind (run row26365Orientation.signs 14 0x61a5659393406340a18663946194609496429042a821532132402140))).map Grid.toRows)
private def box26365_11_gram45_run0 : Option (Grid 12) := box26365_11_gram45_run0Rows.map Grid.ofRows
private theorem box26365_11_gram45_run0_eq : (box26365_11_gram44_left.bind (run row26365Orientation.signs 14 0x61a5659393406340a18663946194609496429042a821532132402140)) = box26365_11_gram45_run0 := by decide +kernel

private theorem box26365_11_gram45_run : box26365_11_gram44_left.bind (run row26365Orientation.signs 14 0x61a5659393406340a18663946194609496429042a821532132402140) = box26365_11_gram45_run0 :=
  box26365_11_gram45_run0_eq

def box26365_11_gram45 : Tree 12 := .close 14 0x61a5659393406340a18663946194609496429042a821532132402140
private theorem box26365_11_gram45_checked : box26365_11_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram45_run (by decide +kernel)

private def box26365_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram44_right.bind (run row26365Orientation.signs 14 0x61a5659353212160934063406310a18661946094964290426042a821))).map Grid.toRows)
private def box26365_11_gram46_run0 : Option (Grid 12) := box26365_11_gram46_run0Rows.map Grid.ofRows
private theorem box26365_11_gram46_run0_eq : (box26365_11_gram44_right.bind (run row26365Orientation.signs 14 0x61a5659353212160934063406310a18661946094964290426042a821)) = box26365_11_gram46_run0 := by decide +kernel

private theorem box26365_11_gram46_run : box26365_11_gram44_right.bind (run row26365Orientation.signs 14 0x61a5659353212160934063406310a18661946094964290426042a821) = box26365_11_gram46_run0 :=
  box26365_11_gram46_run0_eq

def box26365_11_gram46 : Tree 12 := .close 14 0x61a5659353212160934063406310a18661946094964290426042a821
private theorem box26365_11_gram46_checked : box26365_11_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram46_run (by decide +kernel)

def box26365_11_gram44 : Tree 12 := .split 5 0x91409130a29752939072 2 4 (-119873945032963) box26365_11_gram45 box26365_11_gram46
private theorem box26365_11_gram44_checked : box26365_11_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram44_run box26365_11_gram44_left_eq box26365_11_gram44_right_eq box26365_11_gram45_checked box26365_11_gram46_checked

def box26365_11_gram42 : Tree 12 := .split 2 0x7042a261 2 9 (-168249988855574) box26365_11_gram43 box26365_11_gram44
private theorem box26365_11_gram42_checked : box26365_11_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram42_run box26365_11_gram42_left_eq box26365_11_gram42_right_eq box26365_11_gram43_checked box26365_11_gram44_checked

private def box26365_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram41_right.bind (run row26365Orientation.signs 32 0x21b8b29781a6b1a561a5a1656593b983b3829832b53265a152a1a261826163215321634032402140b287b1a6a186a16532946194219498646593529360428761a821872132908460934063409140714091307120a297a264769274926072a74296427642714290427042a261))).map Grid.toRows)
private def box26365_11_gram47_run0 : Option (Grid 12) := box26365_11_gram47_run0Rows.map Grid.ofRows
private theorem box26365_11_gram47_run0_eq : (box26365_11_gram41_right.bind (run row26365Orientation.signs 32 0x21b8b29781a6b1a561a5a1656593b983b3829832b53265a152a1a261826163215321634032402140b287b1a6a186a16532946194219498646593529360428761a821872132908460934063409140714091307120a297a264769274926072a74296427642714290427042a261)) = box26365_11_gram47_run0 := by decide +kernel

private def box26365_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram47_run0.bind (run row26365Orientation.signs 22 0x21b8b29781a6b1a561a5a1656593b983b3829832b53265a152a1a261826163215321634032402140b287b1a6))).map Grid.toRows)
private def box26365_11_gram47_run32 : Option (Grid 12) := box26365_11_gram47_run32Rows.map Grid.ofRows
private theorem box26365_11_gram47_run32_eq : (box26365_11_gram47_run0.bind (run row26365Orientation.signs 22 0x21b8b29781a6b1a561a5a1656593b983b3829832b53265a152a1a261826163215321634032402140b287b1a6)) = box26365_11_gram47_run32 := by decide +kernel

private theorem box26365_11_gram47_run : box26365_11_gram41_right.bind (run row26365Orientation.signs 54 0x21b8b29781a6b1a561a5a1656593b983b3829832b53265a152a1a261826163215321634032402140b287b1a6a186a16532946194219498646593529360428761a821872132908460934063409140714091307120a297a264769274926072a74296427642714290427042a261) = box26365_11_gram47_run32 :=
  run_from_eq row26365Orientation.signs 32 22 0x21b8b29781a6b1a561a5a1656593b983b3829832b53265a152a1a261826163215321634032402140b287b1a6a186a16532946194219498646593529360428761a821872132908460934063409140714091307120a297a264769274926072a74296427642714290427042a261 box26365_11_gram47_run0_eq (box26365_11_gram47_run32_eq)

def box26365_11_gram47 : Tree 12 := .close 54 0x21b8b29781a6b1a561a5a1656593b983b3829832b53265a152a1a261826163215321634032402140b287b1a6a186a16532946194219498646593529360428761a821872132908460934063409140714091307120a297a264769274926072a74296427642714290427042a261
private theorem box26365_11_gram47_checked : box26365_11_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram47_run (by decide +kernel)

def box26365_11_gram41 : Tree 12 := .split 3 0x907270427492 2 4 (-115851546014421) box26365_11_gram42 box26365_11_gram47
private theorem box26365_11_gram41_checked : box26365_11_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram41_run box26365_11_gram41_left_eq box26365_11_gram41_right_eq box26365_11_gram42_checked box26365_11_gram47_checked

def box26365_11_gram35 : Tree 12 := .split 0 0x0 2 9 (-173960149593593) box26365_11_gram36 box26365_11_gram41
private theorem box26365_11_gram35_checked : box26365_11_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram35_run box26365_11_gram35_left_eq box26365_11_gram35_right_eq box26365_11_gram36_checked box26365_11_gram41_checked

def box26365_11_gram23 : Tree 12 := .split 0 0x0 2 4 (-123896344051505) box26365_11_gram24 box26365_11_gram35
theorem box26365_11_gram23_checked : box26365_11_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram23_run box26365_11_gram23_left_eq box26365_11_gram23_right_eq box26365_11_gram24_checked box26365_11_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
