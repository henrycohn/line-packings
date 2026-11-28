module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

/-! # Gram checks for row 26365 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram23_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26365_12_gram24_run0 : Option (Grid 12) := box26365_12_gram24_run0Rows.map Grid.ofRows
private theorem box26365_12_gram24_run0_eq : (box26365_12_gram23_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_12_gram24_run0 := by decide +kernel

private theorem box26365_12_gram24_run : box26365_12_gram23_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_12_gram24_run0 :=
  box26365_12_gram24_run0_eq

private def box26365_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram24_run0 0 0 2 9 (-174465102095357) false).map Grid.toRows)
private def box26365_12_gram24_left : Option (Grid 12) := box26365_12_gram24_leftRows.map Grid.ofRows
private theorem box26365_12_gram24_left_eq : splitChild? row26365Orientation.signs box26365_12_gram24_run0 0 0 2 9 (-174465102095357) false = box26365_12_gram24_left := by decide +kernel

private def box26365_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram24_run0 0 0 2 9 (-174465102095357) true).map Grid.toRows)
private def box26365_12_gram24_right : Option (Grid 12) := box26365_12_gram24_rightRows.map Grid.ofRows
private theorem box26365_12_gram24_right_eq : splitChild? row26365Orientation.signs box26365_12_gram24_run0 0 0 2 9 (-174465102095357) true = box26365_12_gram24_right := by decide +kernel

private def box26365_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram24_left.bind (run row26365Orientation.signs 4 0x9072704274929132))).map Grid.toRows)
private def box26365_12_gram25_run0 : Option (Grid 12) := box26365_12_gram25_run0Rows.map Grid.ofRows
private theorem box26365_12_gram25_run0_eq : (box26365_12_gram24_left.bind (run row26365Orientation.signs 4 0x9072704274929132)) = box26365_12_gram25_run0 := by decide +kernel

private theorem box26365_12_gram25_run : box26365_12_gram24_left.bind (run row26365Orientation.signs 4 0x9072704274929132) = box26365_12_gram25_run0 :=
  box26365_12_gram25_run0_eq

private def box26365_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram25_run0 0 0 2 4 (-131015488189820) false).map Grid.toRows)
private def box26365_12_gram25_left : Option (Grid 12) := box26365_12_gram25_leftRows.map Grid.ofRows
private theorem box26365_12_gram25_left_eq : splitChild? row26365Orientation.signs box26365_12_gram25_run0 0 0 2 4 (-131015488189820) false = box26365_12_gram25_left := by decide +kernel

private def box26365_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram25_run0 0 0 2 4 (-131015488189820) true).map Grid.toRows)
private def box26365_12_gram25_right : Option (Grid 12) := box26365_12_gram25_rightRows.map Grid.ofRows
private theorem box26365_12_gram25_right_eq : splitChild? row26365Orientation.signs box26365_12_gram25_run0 0 0 2 4 (-131015488189820) true = box26365_12_gram25_right := by decide +kernel

private def box26365_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram25_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_12_gram26_run0 : Option (Grid 12) := box26365_12_gram26_run0Rows.map Grid.ofRows
private theorem box26365_12_gram26_run0_eq : (box26365_12_gram25_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_12_gram26_run0 := by decide +kernel

private theorem box26365_12_gram26_run : box26365_12_gram25_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_12_gram26_run0 :=
  box26365_12_gram26_run0_eq

def box26365_12_gram26 : Tree 12 := .close 1 0x4120
private theorem box26365_12_gram26_checked : box26365_12_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram26_run (by decide +kernel)

private def box26365_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram25_right.bind (run row26365Orientation.signs 19 0xa2615321a186a16561945293a821652153219140a29752938043a7429642714290428432a261))).map Grid.toRows)
private def box26365_12_gram27_run0 : Option (Grid 12) := box26365_12_gram27_run0Rows.map Grid.ofRows
private theorem box26365_12_gram27_run0_eq : (box26365_12_gram25_right.bind (run row26365Orientation.signs 19 0xa2615321a186a16561945293a821652153219140a29752938043a7429642714290428432a261)) = box26365_12_gram27_run0 := by decide +kernel

private theorem box26365_12_gram27_run : box26365_12_gram25_right.bind (run row26365Orientation.signs 19 0xa2615321a186a16561945293a821652153219140a29752938043a7429642714290428432a261) = box26365_12_gram27_run0 :=
  box26365_12_gram27_run0_eq

private def box26365_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram27_run0 0 0 2 9 (-180152676734238) false).map Grid.toRows)
private def box26365_12_gram27_left : Option (Grid 12) := box26365_12_gram27_leftRows.map Grid.ofRows
private theorem box26365_12_gram27_left_eq : splitChild? row26365Orientation.signs box26365_12_gram27_run0 0 0 2 9 (-180152676734238) false = box26365_12_gram27_left := by decide +kernel

private def box26365_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram27_run0 0 0 2 9 (-180152676734238) true).map Grid.toRows)
private def box26365_12_gram27_right : Option (Grid 12) := box26365_12_gram27_rightRows.map Grid.ofRows
private theorem box26365_12_gram27_right_eq : splitChild? row26365Orientation.signs box26365_12_gram27_run0 0 0 2 9 (-180152676734238) true = box26365_12_gram27_right := by decide +kernel

private def box26365_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram27_left.bind (run row26365Orientation.signs 32 0xb093b963b04393b2b392b382b082b972b472b072b681b281b6a882b7b287b1a5a165b48387b2b53265a1a86187618261a821b32163407140b287b1a6a186b1a5a165619487b2907271427042b53265a18761a261826163219140b2877196a186a276a165619487645293769274926092907291629642904265a1a821))).map Grid.toRows)
private def box26365_12_gram28_run0 : Option (Grid 12) := box26365_12_gram28_run0Rows.map Grid.ofRows
private theorem box26365_12_gram28_run0_eq : (box26365_12_gram27_left.bind (run row26365Orientation.signs 32 0xb093b963b04393b2b392b382b082b972b472b072b681b281b6a882b7b287b1a5a165b48387b2b53265a1a86187618261a821b32163407140b287b1a6a186b1a5a165619487b2907271427042b53265a18761a261826163219140b2877196a186a276a165619487645293769274926092907291629642904265a1a821)) = box26365_12_gram28_run0 := by decide +kernel

private def box26365_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram28_run0.bind (run row26365Orientation.signs 30 0xb093b963b04393b2b392b382b082b972b472b072b681b281b6a882b7b287b1a5a165b48387b2b53265a1a86187618261a821b32163407140b287b1a6))).map Grid.toRows)
private def box26365_12_gram28_run32 : Option (Grid 12) := box26365_12_gram28_run32Rows.map Grid.ofRows
private theorem box26365_12_gram28_run32_eq : (box26365_12_gram28_run0.bind (run row26365Orientation.signs 30 0xb093b963b04393b2b392b382b082b972b472b072b681b281b6a882b7b287b1a5a165b48387b2b53265a1a86187618261a821b32163407140b287b1a6)) = box26365_12_gram28_run32 := by decide +kernel

private theorem box26365_12_gram28_run : box26365_12_gram27_left.bind (run row26365Orientation.signs 62 0xb093b963b04393b2b392b382b082b972b472b072b681b281b6a882b7b287b1a5a165b48387b2b53265a1a86187618261a821b32163407140b287b1a6a186b1a5a165619487b2907271427042b53265a18761a261826163219140b2877196a186a276a165619487645293769274926092907291629642904265a1a821) = box26365_12_gram28_run32 :=
  run_from_eq row26365Orientation.signs 32 30 0xb093b963b04393b2b392b382b082b972b472b072b681b281b6a882b7b287b1a5a165b48387b2b53265a1a86187618261a821b32163407140b287b1a6a186b1a5a165619487b2907271427042b53265a18761a261826163219140b2877196a186a276a165619487645293769274926092907291629642904265a1a821 box26365_12_gram28_run0_eq (box26365_12_gram28_run32_eq)

def box26365_12_gram28 : Tree 12 := .close 62 0xb093b963b04393b2b392b382b082b972b472b072b681b281b6a882b7b287b1a5a165b48387b2b53265a1a86187618261a821b32163407140b287b1a6a186b1a5a165619487b2907271427042b53265a18761a261826163219140b2877196a186a276a165619487645293769274926092907291629642904265a1a821
private theorem box26365_12_gram28_checked : box26365_12_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram28_run (by decide +kernel)

private def box26365_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram27_right.bind (run row26365Orientation.signs 32 0xb074b093b483b043b392b382b082b972b472b072b28182b7b287b1a5a165b48387b2b53265a187618261b3217140b287b1a67196a186b1a5a1656194529387b271427042b53265a18761826153219140b2877196a18661948764529376927492907291629642a821))).map Grid.toRows)
private def box26365_12_gram29_run0 : Option (Grid 12) := box26365_12_gram29_run0Rows.map Grid.ofRows
private theorem box26365_12_gram29_run0_eq : (box26365_12_gram27_right.bind (run row26365Orientation.signs 32 0xb074b093b483b043b392b382b082b972b472b072b28182b7b287b1a5a165b48387b2b53265a187618261b3217140b287b1a67196a186b1a5a1656194529387b271427042b53265a18761826153219140b2877196a18661948764529376927492907291629642a821)) = box26365_12_gram29_run0 := by decide +kernel

private def box26365_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram29_run0.bind (run row26365Orientation.signs 20 0xb074b093b483b043b392b382b082b972b472b072b28182b7b287b1a5a165b48387b2b53265a18761))).map Grid.toRows)
private def box26365_12_gram29_run32 : Option (Grid 12) := box26365_12_gram29_run32Rows.map Grid.ofRows
private theorem box26365_12_gram29_run32_eq : (box26365_12_gram29_run0.bind (run row26365Orientation.signs 20 0xb074b093b483b043b392b382b082b972b472b072b28182b7b287b1a5a165b48387b2b53265a18761)) = box26365_12_gram29_run32 := by decide +kernel

private theorem box26365_12_gram29_run : box26365_12_gram27_right.bind (run row26365Orientation.signs 52 0xb074b093b483b043b392b382b082b972b472b072b28182b7b287b1a5a165b48387b2b53265a187618261b3217140b287b1a67196a186b1a5a1656194529387b271427042b53265a18761826153219140b2877196a18661948764529376927492907291629642a821) = box26365_12_gram29_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0xb074b093b483b043b392b382b082b972b472b072b28182b7b287b1a5a165b48387b2b53265a187618261b3217140b287b1a67196a186b1a5a1656194529387b271427042b53265a18761826153219140b2877196a18661948764529376927492907291629642a821 box26365_12_gram29_run0_eq (box26365_12_gram29_run32_eq)

def box26365_12_gram29 : Tree 12 := .close 52 0xb074b093b483b043b392b382b082b972b472b072b28182b7b287b1a5a165b48387b2b53265a187618261b3217140b287b1a67196a186b1a5a1656194529387b271427042b53265a18761826153219140b2877196a18661948764529376927492907291629642a821
private theorem box26365_12_gram29_checked : box26365_12_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram29_run (by decide +kernel)

def box26365_12_gram27 : Tree 12 := .split 19 0xa2615321a186a16561945293a821652153219140a29752938043a7429642714290428432a261 2 9 (-180152676734238) box26365_12_gram28 box26365_12_gram29
private theorem box26365_12_gram27_checked : box26365_12_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram27_run box26365_12_gram27_left_eq box26365_12_gram27_right_eq box26365_12_gram28_checked box26365_12_gram29_checked

def box26365_12_gram25 : Tree 12 := .split 4 0x9072704274929132 2 4 (-131015488189820) box26365_12_gram26 box26365_12_gram27
private theorem box26365_12_gram25_checked : box26365_12_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram25_run box26365_12_gram25_left_eq box26365_12_gram25_right_eq box26365_12_gram26_checked box26365_12_gram27_checked

private def box26365_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram24_right.bind (run row26365Orientation.signs 4 0x9072704274929132))).map Grid.toRows)
private def box26365_12_gram30_run0 : Option (Grid 12) := box26365_12_gram30_run0Rows.map Grid.ofRows
private theorem box26365_12_gram30_run0_eq : (box26365_12_gram24_right.bind (run row26365Orientation.signs 4 0x9072704274929132)) = box26365_12_gram30_run0 := by decide +kernel

private theorem box26365_12_gram30_run : box26365_12_gram24_right.bind (run row26365Orientation.signs 4 0x9072704274929132) = box26365_12_gram30_run0 :=
  box26365_12_gram30_run0_eq

private def box26365_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram30_run0 0 0 2 4 (-131015488189820) false).map Grid.toRows)
private def box26365_12_gram30_left : Option (Grid 12) := box26365_12_gram30_leftRows.map Grid.ofRows
private theorem box26365_12_gram30_left_eq : splitChild? row26365Orientation.signs box26365_12_gram30_run0 0 0 2 4 (-131015488189820) false = box26365_12_gram30_left := by decide +kernel

private def box26365_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram30_run0 0 0 2 4 (-131015488189820) true).map Grid.toRows)
private def box26365_12_gram30_right : Option (Grid 12) := box26365_12_gram30_rightRows.map Grid.ofRows
private theorem box26365_12_gram30_right_eq : splitChild? row26365Orientation.signs box26365_12_gram30_run0 0 0 2 4 (-131015488189820) true = box26365_12_gram30_right := by decide +kernel

private def box26365_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram30_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_12_gram31_run0 : Option (Grid 12) := box26365_12_gram31_run0Rows.map Grid.ofRows
private theorem box26365_12_gram31_run0_eq : (box26365_12_gram30_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_12_gram31_run0 := by decide +kernel

private theorem box26365_12_gram31_run : box26365_12_gram30_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_12_gram31_run0 :=
  box26365_12_gram31_run0_eq

def box26365_12_gram31 : Tree 12 := .close 1 0x4120
private theorem box26365_12_gram31_checked : box26365_12_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram31_run (by decide +kernel)

private def box26365_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram30_right.bind (run row26365Orientation.signs 12 0xa8215321a29752939140a742904260428432a26132402140))).map Grid.toRows)
private def box26365_12_gram32_run0 : Option (Grid 12) := box26365_12_gram32_run0Rows.map Grid.ofRows
private theorem box26365_12_gram32_run0_eq : (box26365_12_gram30_right.bind (run row26365Orientation.signs 12 0xa8215321a29752939140a742904260428432a26132402140)) = box26365_12_gram32_run0 := by decide +kernel

private theorem box26365_12_gram32_run : box26365_12_gram30_right.bind (run row26365Orientation.signs 12 0xa8215321a29752939140a742904260428432a26132402140) = box26365_12_gram32_run0 :=
  box26365_12_gram32_run0_eq

private def box26365_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram32_run0 0 0 2 9 (-168777527456476) false).map Grid.toRows)
private def box26365_12_gram32_left : Option (Grid 12) := box26365_12_gram32_leftRows.map Grid.ofRows
private theorem box26365_12_gram32_left_eq : splitChild? row26365Orientation.signs box26365_12_gram32_run0 0 0 2 9 (-168777527456476) false = box26365_12_gram32_left := by decide +kernel

private def box26365_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram32_run0 0 0 2 9 (-168777527456476) true).map Grid.toRows)
private def box26365_12_gram32_right : Option (Grid 12) := box26365_12_gram32_rightRows.map Grid.ofRows
private theorem box26365_12_gram32_right_eq : splitChild? row26365Orientation.signs box26365_12_gram32_run0 0 0 2 9 (-168777527456476) true = box26365_12_gram32_right := by decide +kernel

private def box26365_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram32_left.bind (run row26365Orientation.signs 32 0xb186b1a5b674b683b483b582b382b472b372b53285328132b28185ba82b7b287b1a5b5328761a821b3217140b287b1a6a186b1a5a16571946194736487b271427042b5328261a821652163409140b287a18663946194876452937692749260929072916296429042))).map Grid.toRows)
private def box26365_12_gram33_run0 : Option (Grid 12) := box26365_12_gram33_run0Rows.map Grid.ofRows
private theorem box26365_12_gram33_run0_eq : (box26365_12_gram32_left.bind (run row26365Orientation.signs 32 0xb186b1a5b674b683b483b582b382b472b372b53285328132b28185ba82b7b287b1a5b5328761a821b3217140b287b1a6a186b1a5a16571946194736487b271427042b5328261a821652163409140b287a18663946194876452937692749260929072916296429042)) = box26365_12_gram33_run0 := by decide +kernel

private def box26365_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram33_run0.bind (run row26365Orientation.signs 20 0xb186b1a5b674b683b483b582b382b472b372b53285328132b28185ba82b7b287b1a5b5328761a821))).map Grid.toRows)
private def box26365_12_gram33_run32 : Option (Grid 12) := box26365_12_gram33_run32Rows.map Grid.ofRows
private theorem box26365_12_gram33_run32_eq : (box26365_12_gram33_run0.bind (run row26365Orientation.signs 20 0xb186b1a5b674b683b483b582b382b472b372b53285328132b28185ba82b7b287b1a5b5328761a821)) = box26365_12_gram33_run32 := by decide +kernel

private theorem box26365_12_gram33_run : box26365_12_gram32_left.bind (run row26365Orientation.signs 52 0xb186b1a5b674b683b483b582b382b472b372b53285328132b28185ba82b7b287b1a5b5328761a821b3217140b287b1a6a186b1a5a16571946194736487b271427042b5328261a821652163409140b287a18663946194876452937692749260929072916296429042) = box26365_12_gram33_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0xb186b1a5b674b683b483b582b382b472b372b53285328132b28185ba82b7b287b1a5b5328761a821b3217140b287b1a6a186b1a5a16571946194736487b271427042b5328261a821652163409140b287a18663946194876452937692749260929072916296429042 box26365_12_gram33_run0_eq (box26365_12_gram33_run32_eq)

def box26365_12_gram33 : Tree 12 := .close 52 0xb186b1a5b674b683b483b582b382b472b372b53285328132b28185ba82b7b287b1a5b5328761a821b3217140b287b1a6a186b1a5a16571946194736487b271427042b5328261a821652163409140b287a18663946194876452937692749260929072916296429042
private theorem box26365_12_gram33_checked : box26365_12_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram33_run (by decide +kernel)

private def box26365_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram32_right.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a6a186b1a5a1656194b53265a18761b321532191407140b287b1a6a186b1a5a16571946194529387b2907271427042b532a821652153219140a297b287a18661948764529376927492907291629642))).map Grid.toRows)
private def box26365_12_gram34_run0 : Option (Grid 12) := box26365_12_gram34_run0Rows.map Grid.ofRows
private theorem box26365_12_gram34_run0_eq : (box26365_12_gram32_right.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a6a186b1a5a1656194b53265a18761b321532191407140b287b1a6a186b1a5a16571946194529387b2907271427042b532a821652153219140a297b287a18661948764529376927492907291629642)) = box26365_12_gram34_run0 := by decide +kernel

private def box26365_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram34_run0.bind (run row26365Orientation.signs 11 0x82b7b28182b7b1a6a186b1a5a1656194b53265a18761))).map Grid.toRows)
private def box26365_12_gram34_run32 : Option (Grid 12) := box26365_12_gram34_run32Rows.map Grid.ofRows
private theorem box26365_12_gram34_run32_eq : (box26365_12_gram34_run0.bind (run row26365Orientation.signs 11 0x82b7b28182b7b1a6a186b1a5a1656194b53265a18761)) = box26365_12_gram34_run32 := by decide +kernel

private theorem box26365_12_gram34_run : box26365_12_gram32_right.bind (run row26365Orientation.signs 43 0x82b7b28182b7b1a6a186b1a5a1656194b53265a18761b321532191407140b287b1a6a186b1a5a16571946194529387b2907271427042b532a821652153219140a297b287a18661948764529376927492907291629642) = box26365_12_gram34_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0x82b7b28182b7b1a6a186b1a5a1656194b53265a18761b321532191407140b287b1a6a186b1a5a16571946194529387b2907271427042b532a821652153219140a297b287a18661948764529376927492907291629642 box26365_12_gram34_run0_eq (box26365_12_gram34_run32_eq)

def box26365_12_gram34 : Tree 12 := .close 43 0x82b7b28182b7b1a6a186b1a5a1656194b53265a18761b321532191407140b287b1a6a186b1a5a16571946194529387b2907271427042b532a821652153219140a297b287a18661948764529376927492907291629642
private theorem box26365_12_gram34_checked : box26365_12_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram34_run (by decide +kernel)

def box26365_12_gram32 : Tree 12 := .split 12 0xa8215321a29752939140a742904260428432a26132402140 2 9 (-168777527456476) box26365_12_gram33 box26365_12_gram34
private theorem box26365_12_gram32_checked : box26365_12_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram32_run box26365_12_gram32_left_eq box26365_12_gram32_right_eq box26365_12_gram33_checked box26365_12_gram34_checked

def box26365_12_gram30 : Tree 12 := .split 4 0x9072704274929132 2 4 (-131015488189820) box26365_12_gram31 box26365_12_gram32
private theorem box26365_12_gram30_checked : box26365_12_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram30_run box26365_12_gram30_left_eq box26365_12_gram30_right_eq box26365_12_gram31_checked box26365_12_gram32_checked

def box26365_12_gram24 : Tree 12 := .split 2 0x32402140 2 9 (-174465102095357) box26365_12_gram25 box26365_12_gram30
theorem box26365_12_gram24_checked : box26365_12_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram24_run box26365_12_gram24_left_eq box26365_12_gram24_right_eq box26365_12_gram25_checked box26365_12_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
