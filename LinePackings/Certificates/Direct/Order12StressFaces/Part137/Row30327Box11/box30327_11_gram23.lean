module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.Bounds

/-! # Gram checks for row 30327 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_11_gram23_run : box30327_11_gram22_left.bind (run row30327Orientation.signs 0 0x0) = box30327_11_gram22_left :=
  run_from_zero row30327Orientation.signs 0 box30327_11_gram22_left

private def box30327_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram22_left 0 0 0 8 (162539828117554) false).map Grid.toRows)
private def box30327_11_gram23_left : Option (Grid 12) := box30327_11_gram23_leftRows.map Grid.ofRows
private theorem box30327_11_gram23_left_eq : splitChild? row30327Orientation.signs box30327_11_gram22_left 0 0 0 8 (162539828117554) false = box30327_11_gram23_left := by decide +kernel

private def box30327_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram22_left 0 0 0 8 (162539828117554) true).map Grid.toRows)
private def box30327_11_gram23_right : Option (Grid 12) := box30327_11_gram23_rightRows.map Grid.ofRows
private theorem box30327_11_gram23_right_eq : splitChild? row30327Orientation.signs box30327_11_gram22_left 0 0 0 8 (162539828117554) true = box30327_11_gram23_right := by decide +kernel

private theorem box30327_11_gram24_run : box30327_11_gram23_left.bind (run row30327Orientation.signs 0 0x0) = box30327_11_gram23_left :=
  run_from_zero row30327Orientation.signs 0 box30327_11_gram23_left

private def box30327_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram23_left 0 0 0 5 (139699185165478) false).map Grid.toRows)
private def box30327_11_gram24_left : Option (Grid 12) := box30327_11_gram24_leftRows.map Grid.ofRows
private theorem box30327_11_gram24_left_eq : splitChild? row30327Orientation.signs box30327_11_gram23_left 0 0 0 5 (139699185165478) false = box30327_11_gram24_left := by decide +kernel

private def box30327_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram23_left 0 0 0 5 (139699185165478) true).map Grid.toRows)
private def box30327_11_gram24_right : Option (Grid 12) := box30327_11_gram24_rightRows.map Grid.ofRows
private theorem box30327_11_gram24_right_eq : splitChild? row30327Orientation.signs box30327_11_gram23_left 0 0 0 5 (139699185165478) true = box30327_11_gram24_right := by decide +kernel

private def box30327_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram24_left.bind (run row30327Orientation.signs 9 0x80535380532032a880528250821032102150))).map Grid.toRows)
private def box30327_11_gram25_run0 : Option (Grid 12) := box30327_11_gram25_run0Rows.map Grid.ofRows
private theorem box30327_11_gram25_run0_eq : (box30327_11_gram24_left.bind (run row30327Orientation.signs 9 0x80535380532032a880528250821032102150)) = box30327_11_gram25_run0 := by decide +kernel

private theorem box30327_11_gram25_run : box30327_11_gram24_left.bind (run row30327Orientation.signs 9 0x80535380532032a880528250821032102150) = box30327_11_gram25_run0 :=
  box30327_11_gram25_run0_eq

def box30327_11_gram25 : Tree 12 := .close 9 0x80535380532032a880528250821032102150
private theorem box30327_11_gram25_checked : box30327_11_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram25_run (by decide +kernel)

private def box30327_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram24_right.bind (run row30327Orientation.signs 32 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0b7a0b4a074a042a043808250532074a932a842a640a6a2b5b285b085a08570b3a08364a260a2a982a482b052a0528052a3b131b08250421042a640a6a2b5a0b5b285a185a08364a25482a082b0528052a3b131b0318082508150421092b642a640a6a2b582b5b285a085b05280528210b2a881528210a1856052405181502150))).map Grid.toRows)
private def box30327_11_gram26_run0 : Option (Grid 12) := box30327_11_gram26_run0Rows.map Grid.ofRows
private theorem box30327_11_gram26_run0_eq : (box30327_11_gram24_right.bind (run row30327Orientation.signs 32 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0b7a0b4a074a042a043808250532074a932a842a640a6a2b5b285b085a08570b3a08364a260a2a982a482b052a0528052a3b131b08250421042a640a6a2b5a0b5b285a185a08364a25482a082b0528052a3b131b0318082508150421092b642a640a6a2b582b5b285a085b05280528210b2a881528210a1856052405181502150)) = box30327_11_gram26_run0 := by decide +kernel

private def box30327_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram26_run0.bind (run row30327Orientation.signs 32 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0b7a0b4a074a042a043808250532074a932a842a640a6a2b5b285b085a08570b3a08364a260a2a982a482b052a0528052a3b131b08250421042a640a6a2b5a0b5))).map Grid.toRows)
private def box30327_11_gram26_run32 : Option (Grid 12) := box30327_11_gram26_run32Rows.map Grid.ofRows
private theorem box30327_11_gram26_run32_eq : (box30327_11_gram26_run0.bind (run row30327Orientation.signs 32 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0b7a0b4a074a042a043808250532074a932a842a640a6a2b5b285b085a08570b3a08364a260a2a982a482b052a0528052a3b131b08250421042a640a6a2b5a0b5)) = box30327_11_gram26_run32 := by decide +kernel

private def box30327_11_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram26_run32.bind (run row30327Orientation.signs 32 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0))).map Grid.toRows)
private def box30327_11_gram26_run64 : Option (Grid 12) := box30327_11_gram26_run64Rows.map Grid.ofRows
private theorem box30327_11_gram26_run64_eq : (box30327_11_gram26_run32.bind (run row30327Orientation.signs 32 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0)) = box30327_11_gram26_run64 := by decide +kernel

private def box30327_11_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram26_run64.bind (run row30327Orientation.signs 3 0xb076769470b3))).map Grid.toRows)
private def box30327_11_gram26_run96 : Option (Grid 12) := box30327_11_gram26_run96Rows.map Grid.ofRows
private theorem box30327_11_gram26_run96_eq : (box30327_11_gram26_run64.bind (run row30327Orientation.signs 3 0xb076769470b3)) = box30327_11_gram26_run96 := by decide +kernel

private theorem box30327_11_gram26_run : box30327_11_gram24_right.bind (run row30327Orientation.signs 99 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0b7a0b4a074a042a043808250532074a932a842a640a6a2b5b285b085a08570b3a08364a260a2a982a482b052a0528052a3b131b08250421042a640a6a2b5a0b5b285a185a08364a25482a082b0528052a3b131b0318082508150421092b642a640a6a2b582b5b285a085b05280528210b2a881528210a1856052405181502150) = box30327_11_gram26_run96 :=
  run_from_eq row30327Orientation.signs 32 67 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0b7a0b4a074a042a043808250532074a932a842a640a6a2b5b285b085a08570b3a08364a260a2a982a482b052a0528052a3b131b08250421042a640a6a2b5a0b5b285a185a08364a25482a082b0528052a3b131b0318082508150421092b642a640a6a2b582b5b285a085b05280528210b2a881528210a1856052405181502150 box30327_11_gram26_run0_eq (run_from_eq row30327Orientation.signs 32 35 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0b7a0b4a074a042a043808250532074a932a842a640a6a2b5b285b085a08570b3a08364a260a2a982a482b052a0528052a3b131b08250421042a640a6a2b5a0b5 box30327_11_gram26_run32_eq (run_from_eq row30327Orientation.signs 32 3 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0 box30327_11_gram26_run64_eq (box30327_11_gram26_run96_eq)))

def box30327_11_gram26 : Tree 12 := .close 99 0xb076769470b364a260a2b05276b0b7a074a042a0a4b8b3a842a640a67496a2b5b485a485a385b285a085769470b3a08364a260a2a482b05280525431a6b076b0a3b053b031b0b7a0b4a074a042a043808250532074a932a842a640a6a2b5b285b085a08570b3a08364a260a2a982a482b052a0528052a3b131b08250421042a640a6a2b5a0b5b285a185a08364a25482a082b0528052a3b131b0318082508150421092b642a640a6a2b582b5b285a085b05280528210b2a881528210a1856052405181502150
private theorem box30327_11_gram26_checked : box30327_11_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram26_run (by decide +kernel)

def box30327_11_gram24 : Tree 12 := .split 0 0x0 0 5 (139699185165478) box30327_11_gram25 box30327_11_gram26
private theorem box30327_11_gram24_checked : box30327_11_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box30327_11_gram24_run box30327_11_gram24_left_eq box30327_11_gram24_right_eq box30327_11_gram25_checked box30327_11_gram26_checked

private def box30327_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram23_right.bind (run row30327Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30327_11_gram27_run0 : Option (Grid 12) := box30327_11_gram27_run0Rows.map Grid.ofRows
private theorem box30327_11_gram27_run0_eq : (box30327_11_gram23_right.bind (run row30327Orientation.signs 1 0x8130)) = box30327_11_gram27_run0 := by decide +kernel

private theorem box30327_11_gram27_run : box30327_11_gram23_right.bind (run row30327Orientation.signs 1 0x8130) = box30327_11_gram27_run0 :=
  box30327_11_gram27_run0_eq

private def box30327_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram27_run0 0 0 0 8 (185380471069630) false).map Grid.toRows)
private def box30327_11_gram27_left : Option (Grid 12) := box30327_11_gram27_leftRows.map Grid.ofRows
private theorem box30327_11_gram27_left_eq : splitChild? row30327Orientation.signs box30327_11_gram27_run0 0 0 0 8 (185380471069630) false = box30327_11_gram27_left := by decide +kernel

private def box30327_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram27_run0 0 0 0 8 (185380471069630) true).map Grid.toRows)
private def box30327_11_gram27_right : Option (Grid 12) := box30327_11_gram27_rightRows.map Grid.ofRows
private theorem box30327_11_gram27_right_eq : splitChild? row30327Orientation.signs box30327_11_gram27_run0 0 0 0 8 (185380471069630) true = box30327_11_gram27_right := by decide +kernel

private theorem box30327_11_gram28_run : box30327_11_gram27_left.bind (run row30327Orientation.signs 0 0x0) = box30327_11_gram27_left :=
  run_from_zero row30327Orientation.signs 0 box30327_11_gram27_left

private def box30327_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram27_left 0 0 0 5 (139699185165478) false).map Grid.toRows)
private def box30327_11_gram28_left : Option (Grid 12) := box30327_11_gram28_leftRows.map Grid.ofRows
private theorem box30327_11_gram28_left_eq : splitChild? row30327Orientation.signs box30327_11_gram27_left 0 0 0 5 (139699185165478) false = box30327_11_gram28_left := by decide +kernel

private def box30327_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram27_left 0 0 0 5 (139699185165478) true).map Grid.toRows)
private def box30327_11_gram28_right : Option (Grid 12) := box30327_11_gram28_rightRows.map Grid.ofRows
private theorem box30327_11_gram28_right_eq : splitChild? row30327Orientation.signs box30327_11_gram27_left 0 0 0 5 (139699185165478) true = box30327_11_gram28_right := by decide +kernel

private def box30327_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram28_left.bind (run row30327Orientation.signs 8 0xa3b55310315053103150531031808150))).map Grid.toRows)
private def box30327_11_gram29_run0 : Option (Grid 12) := box30327_11_gram29_run0Rows.map Grid.ofRows
private theorem box30327_11_gram29_run0_eq : (box30327_11_gram28_left.bind (run row30327Orientation.signs 8 0xa3b55310315053103150531031808150)) = box30327_11_gram29_run0 := by decide +kernel

private theorem box30327_11_gram29_run : box30327_11_gram28_left.bind (run row30327Orientation.signs 8 0xa3b55310315053103150531031808150) = box30327_11_gram29_run0 :=
  box30327_11_gram29_run0_eq

private def box30327_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram29_run0 0 0 0 5 (128278863689440) false).map Grid.toRows)
private def box30327_11_gram29_left : Option (Grid 12) := box30327_11_gram29_leftRows.map Grid.ofRows
private theorem box30327_11_gram29_left_eq : splitChild? row30327Orientation.signs box30327_11_gram29_run0 0 0 0 5 (128278863689440) false = box30327_11_gram29_left := by decide +kernel

private def box30327_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram29_run0 0 0 0 5 (128278863689440) true).map Grid.toRows)
private def box30327_11_gram29_right : Option (Grid 12) := box30327_11_gram29_rightRows.map Grid.ofRows
private theorem box30327_11_gram29_right_eq : splitChild? row30327Orientation.signs box30327_11_gram29_run0 0 0 0 5 (128278863689440) true = box30327_11_gram29_right := by decide +kernel

private def box30327_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram29_left.bind (run row30327Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box30327_11_gram30_run0 : Option (Grid 12) := box30327_11_gram30_run0Rows.map Grid.ofRows
private theorem box30327_11_gram30_run0_eq : (box30327_11_gram29_left.bind (run row30327Orientation.signs 2 0x80535380)) = box30327_11_gram30_run0 := by decide +kernel

private theorem box30327_11_gram30_run : box30327_11_gram29_left.bind (run row30327Orientation.signs 2 0x80535380) = box30327_11_gram30_run0 :=
  box30327_11_gram30_run0_eq

def box30327_11_gram30 : Tree 12 := .close 2 0x80535380
private theorem box30327_11_gram30_checked : box30327_11_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram30_run (by decide +kernel)

private def box30327_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram29_right.bind (run row30327Orientation.signs 4 0x835053a8a3855380))).map Grid.toRows)
private def box30327_11_gram31_run0 : Option (Grid 12) := box30327_11_gram31_run0Rows.map Grid.ofRows
private theorem box30327_11_gram31_run0_eq : (box30327_11_gram29_right.bind (run row30327Orientation.signs 4 0x835053a8a3855380)) = box30327_11_gram31_run0 := by decide +kernel

private theorem box30327_11_gram31_run : box30327_11_gram29_right.bind (run row30327Orientation.signs 4 0x835053a8a3855380) = box30327_11_gram31_run0 :=
  box30327_11_gram31_run0_eq

def box30327_11_gram31 : Tree 12 := .close 4 0x835053a8a3855380
private theorem box30327_11_gram31_checked : box30327_11_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram31_run (by decide +kernel)

def box30327_11_gram29 : Tree 12 := .split 8 0xa3b55310315053103150531031808150 0 5 (128278863689440) box30327_11_gram30 box30327_11_gram31
private theorem box30327_11_gram29_checked : box30327_11_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box30327_11_gram29_run box30327_11_gram29_left_eq box30327_11_gram29_right_eq box30327_11_gram30_checked box30327_11_gram31_checked

private def box30327_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram28_right.bind (run row30327Orientation.signs 9 0x42a643854380541053104085405131808150))).map Grid.toRows)
private def box30327_11_gram32_run0 : Option (Grid 12) := box30327_11_gram32_run0Rows.map Grid.ofRows
private theorem box30327_11_gram32_run0_eq : (box30327_11_gram28_right.bind (run row30327Orientation.signs 9 0x42a643854380541053104085405131808150)) = box30327_11_gram32_run0 := by decide +kernel

private theorem box30327_11_gram32_run : box30327_11_gram28_right.bind (run row30327Orientation.signs 9 0x42a643854380541053104085405131808150) = box30327_11_gram32_run0 :=
  box30327_11_gram32_run0_eq

private def box30327_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram32_run0 0 0 0 5 (151119506641516) false).map Grid.toRows)
private def box30327_11_gram32_left : Option (Grid 12) := box30327_11_gram32_leftRows.map Grid.ofRows
private theorem box30327_11_gram32_left_eq : splitChild? row30327Orientation.signs box30327_11_gram32_run0 0 0 0 5 (151119506641516) false = box30327_11_gram32_left := by decide +kernel

private def box30327_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram32_run0 0 0 0 5 (151119506641516) true).map Grid.toRows)
private def box30327_11_gram32_right : Option (Grid 12) := box30327_11_gram32_rightRows.map Grid.ofRows
private theorem box30327_11_gram32_right_eq : splitChild? row30327Orientation.signs box30327_11_gram32_run0 0 0 0 5 (151119506641516) true = box30327_11_gram32_right := by decide +kernel

private def box30327_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram32_left.bind (run row30327Orientation.signs 32 0xa642a670421040a7649742a67496769470b3b3a864977496a385769464a276b074a053204210a4b842a67496b485769470b3a08364a240523251543176b031b074a074a9a4b8b3a842a6b485a485a38570b364a260a2b052a052a9425431b4a053203120a2b5b2853285a083b0528250b3a8b2a8a3858254543131504210321053a8a3b521505340))).map Grid.toRows)
private def box30327_11_gram33_run0 : Option (Grid 12) := box30327_11_gram33_run0Rows.map Grid.ofRows
private theorem box30327_11_gram33_run0_eq : (box30327_11_gram32_left.bind (run row30327Orientation.signs 32 0xa642a670421040a7649742a67496769470b3b3a864977496a385769464a276b074a053204210a4b842a67496b485769470b3a08364a240523251543176b031b074a074a9a4b8b3a842a6b485a485a38570b364a260a2b052a052a9425431b4a053203120a2b5b2853285a083b0528250b3a8b2a8a3858254543131504210321053a8a3b521505340)) = box30327_11_gram33_run0 := by decide +kernel

private def box30327_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram33_run0.bind (run row30327Orientation.signs 32 0xa642a670421040a7649742a67496769470b3b3a864977496a385769464a276b074a053204210a4b842a67496b485769470b3a08364a240523251543176b031b074a074a9a4b8b3a8))).map Grid.toRows)
private def box30327_11_gram33_run32 : Option (Grid 12) := box30327_11_gram33_run32Rows.map Grid.ofRows
private theorem box30327_11_gram33_run32_eq : (box30327_11_gram33_run0.bind (run row30327Orientation.signs 32 0xa642a670421040a7649742a67496769470b3b3a864977496a385769464a276b074a053204210a4b842a67496b485769470b3a08364a240523251543176b031b074a074a9a4b8b3a8)) = box30327_11_gram33_run32 := by decide +kernel

private def box30327_11_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram33_run32.bind (run row30327Orientation.signs 4 0xa642a670421040a7))).map Grid.toRows)
private def box30327_11_gram33_run64 : Option (Grid 12) := box30327_11_gram33_run64Rows.map Grid.ofRows
private theorem box30327_11_gram33_run64_eq : (box30327_11_gram33_run32.bind (run row30327Orientation.signs 4 0xa642a670421040a7)) = box30327_11_gram33_run64 := by decide +kernel

private theorem box30327_11_gram33_run : box30327_11_gram32_left.bind (run row30327Orientation.signs 68 0xa642a670421040a7649742a67496769470b3b3a864977496a385769464a276b074a053204210a4b842a67496b485769470b3a08364a240523251543176b031b074a074a9a4b8b3a842a6b485a485a38570b364a260a2b052a052a9425431b4a053203120a2b5b2853285a083b0528250b3a8b2a8a3858254543131504210321053a8a3b521505340) = box30327_11_gram33_run64 :=
  run_from_eq row30327Orientation.signs 32 36 0xa642a670421040a7649742a67496769470b3b3a864977496a385769464a276b074a053204210a4b842a67496b485769470b3a08364a240523251543176b031b074a074a9a4b8b3a842a6b485a485a38570b364a260a2b052a052a9425431b4a053203120a2b5b2853285a083b0528250b3a8b2a8a3858254543131504210321053a8a3b521505340 box30327_11_gram33_run0_eq (run_from_eq row30327Orientation.signs 32 4 0xa642a670421040a7649742a67496769470b3b3a864977496a385769464a276b074a053204210a4b842a67496b485769470b3a08364a240523251543176b031b074a074a9a4b8b3a8 box30327_11_gram33_run32_eq (box30327_11_gram33_run64_eq))

def box30327_11_gram33 : Tree 12 := .close 68 0xa642a670421040a7649742a67496769470b3b3a864977496a385769464a276b074a053204210a4b842a67496b485769470b3a08364a240523251543176b031b074a074a9a4b8b3a842a6b485a485a38570b364a260a2b052a052a9425431b4a053203120a2b5b2853285a083b0528250b3a8b2a8a3858254543131504210321053a8a3b521505340
private theorem box30327_11_gram33_checked : box30327_11_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram33_run (by decide +kernel)

private def box30327_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram32_right.bind (run row30327Orientation.signs 32 0x74b674a67496b485769464a274a054104210a4b864977496b4857694a05470b364a24052543176b031b074a0534074a9b3a842a6a3854385a96464a260a2b052a052a4b853a8a3b5a2b5b485b285b2a4825470b3a942b4a04380534054104210b485b085a0854085405121505410))).map Grid.toRows)
private def box30327_11_gram34_run0 : Option (Grid 12) := box30327_11_gram34_run0Rows.map Grid.ofRows
private theorem box30327_11_gram34_run0_eq : (box30327_11_gram32_right.bind (run row30327Orientation.signs 32 0x74b674a67496b485769464a274a054104210a4b864977496b4857694a05470b364a24052543176b031b074a0534074a9b3a842a6a3854385a96464a260a2b052a052a4b853a8a3b5a2b5b485b285b2a4825470b3a942b4a04380534054104210b485b085a0854085405121505410)) = box30327_11_gram34_run0 := by decide +kernel

private def box30327_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram34_run0.bind (run row30327Orientation.signs 23 0x74b674a67496b485769464a274a054104210a4b864977496b4857694a05470b364a24052543176b031b074a05340))).map Grid.toRows)
private def box30327_11_gram34_run32 : Option (Grid 12) := box30327_11_gram34_run32Rows.map Grid.ofRows
private theorem box30327_11_gram34_run32_eq : (box30327_11_gram34_run0.bind (run row30327Orientation.signs 23 0x74b674a67496b485769464a274a054104210a4b864977496b4857694a05470b364a24052543176b031b074a05340)) = box30327_11_gram34_run32 := by decide +kernel

private theorem box30327_11_gram34_run : box30327_11_gram32_right.bind (run row30327Orientation.signs 55 0x74b674a67496b485769464a274a054104210a4b864977496b4857694a05470b364a24052543176b031b074a0534074a9b3a842a6a3854385a96464a260a2b052a052a4b853a8a3b5a2b5b485b285b2a4825470b3a942b4a04380534054104210b485b085a0854085405121505410) = box30327_11_gram34_run32 :=
  run_from_eq row30327Orientation.signs 32 23 0x74b674a67496b485769464a274a054104210a4b864977496b4857694a05470b364a24052543176b031b074a0534074a9b3a842a6a3854385a96464a260a2b052a052a4b853a8a3b5a2b5b485b285b2a4825470b3a942b4a04380534054104210b485b085a0854085405121505410 box30327_11_gram34_run0_eq (box30327_11_gram34_run32_eq)

def box30327_11_gram34 : Tree 12 := .close 55 0x74b674a67496b485769464a274a054104210a4b864977496b4857694a05470b364a24052543176b031b074a0534074a9b3a842a6a3854385a96464a260a2b052a052a4b853a8a3b5a2b5b485b285b2a4825470b3a942b4a04380534054104210b485b085a0854085405121505410
private theorem box30327_11_gram34_checked : box30327_11_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram34_run (by decide +kernel)

def box30327_11_gram32 : Tree 12 := .split 9 0x42a643854380541053104085405131808150 0 5 (151119506641516) box30327_11_gram33 box30327_11_gram34
private theorem box30327_11_gram32_checked : box30327_11_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram32_run box30327_11_gram32_left_eq box30327_11_gram32_right_eq box30327_11_gram33_checked box30327_11_gram34_checked

def box30327_11_gram28 : Tree 12 := .split 0 0x0 0 5 (139699185165478) box30327_11_gram29 box30327_11_gram32
private theorem box30327_11_gram28_checked : box30327_11_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box30327_11_gram28_run box30327_11_gram28_left_eq box30327_11_gram28_right_eq box30327_11_gram29_checked box30327_11_gram32_checked

private def box30327_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram27_right.bind (run row30327Orientation.signs 4 0xa185408531808130))).map Grid.toRows)
private def box30327_11_gram35_run0 : Option (Grid 12) := box30327_11_gram35_run0Rows.map Grid.ofRows
private theorem box30327_11_gram35_run0_eq : (box30327_11_gram27_right.bind (run row30327Orientation.signs 4 0xa185408531808130)) = box30327_11_gram35_run0 := by decide +kernel

private theorem box30327_11_gram35_run : box30327_11_gram27_right.bind (run row30327Orientation.signs 4 0xa185408531808130) = box30327_11_gram35_run0 :=
  box30327_11_gram35_run0_eq

private def box30327_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram35_run0 0 0 0 5 (139699185165478) false).map Grid.toRows)
private def box30327_11_gram35_left : Option (Grid 12) := box30327_11_gram35_leftRows.map Grid.ofRows
private theorem box30327_11_gram35_left_eq : splitChild? row30327Orientation.signs box30327_11_gram35_run0 0 0 0 5 (139699185165478) false = box30327_11_gram35_left := by decide +kernel

private def box30327_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram35_run0 0 0 0 5 (139699185165478) true).map Grid.toRows)
private def box30327_11_gram35_right : Option (Grid 12) := box30327_11_gram35_rightRows.map Grid.ofRows
private theorem box30327_11_gram35_right_eq : splitChild? row30327Orientation.signs box30327_11_gram35_run0 0 0 0 5 (139699185165478) true = box30327_11_gram35_right := by decide +kernel

private def box30327_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram35_left.bind (run row30327Orientation.signs 3 0x321081502150))).map Grid.toRows)
private def box30327_11_gram36_run0 : Option (Grid 12) := box30327_11_gram36_run0Rows.map Grid.ofRows
private theorem box30327_11_gram36_run0_eq : (box30327_11_gram35_left.bind (run row30327Orientation.signs 3 0x321081502150)) = box30327_11_gram36_run0 := by decide +kernel

private theorem box30327_11_gram36_run : box30327_11_gram35_left.bind (run row30327Orientation.signs 3 0x321081502150) = box30327_11_gram36_run0 :=
  box30327_11_gram36_run0_eq

private def box30327_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram36_run0 0 0 0 8 (196800792545668) false).map Grid.toRows)
private def box30327_11_gram36_left : Option (Grid 12) := box30327_11_gram36_leftRows.map Grid.ofRows
private theorem box30327_11_gram36_left_eq : splitChild? row30327Orientation.signs box30327_11_gram36_run0 0 0 0 8 (196800792545668) false = box30327_11_gram36_left := by decide +kernel

private def box30327_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram36_run0 0 0 0 8 (196800792545668) true).map Grid.toRows)
private def box30327_11_gram36_right : Option (Grid 12) := box30327_11_gram36_rightRows.map Grid.ofRows
private theorem box30327_11_gram36_right_eq : splitChild? row30327Orientation.signs box30327_11_gram36_run0 0 0 0 8 (196800792545668) true = box30327_11_gram36_right := by decide +kernel

private def box30327_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram36_left.bind (run row30327Orientation.signs 32 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964a15471b370b3a083b153405364a260a25431b7a074a074a9a4b8b3a8b485a3854385428598b470b3a083405365b286a265a2a982b052543153104210b3a8a2b5b485a3854385b28554315380823072305320312032504385328554318230532032855320312053a892b6a3b5b28532855310b2a83251b4314380318053108210))).map Grid.toRows)
private def box30327_11_gram37_run0 : Option (Grid 12) := box30327_11_gram37_run0Rows.map Grid.ofRows
private theorem box30327_11_gram37_run0_eq : (box30327_11_gram36_left.bind (run row30327Orientation.signs 32 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964a15471b370b3a083b153405364a260a25431b7a074a074a9a4b8b3a8b485a3854385428598b470b3a083405365b286a265a2a982b052543153104210b3a8a2b5b485a3854385b28554315380823072305320312032504385328554318230532032855320312053a892b6a3b5b28532855310b2a83251b4314380318053108210)) = box30327_11_gram37_run0 := by decide +kernel

private def box30327_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram37_run0.bind (run row30327Orientation.signs 32 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964a15471b370b3a083b153405364a260a25431b7a074a074a9a4b8b3a8b485a3854385428598b470b3a083405365b286a265a2a982b052543153104210b3a8a2b5))).map Grid.toRows)
private def box30327_11_gram37_run32 : Option (Grid 12) := box30327_11_gram37_run32Rows.map Grid.ofRows
private theorem box30327_11_gram37_run32_eq : (box30327_11_gram37_run0.bind (run row30327Orientation.signs 32 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964a15471b370b3a083b153405364a260a25431b7a074a074a9a4b8b3a8b485a3854385428598b470b3a083405365b286a265a2a982b052543153104210b3a8a2b5)) = box30327_11_gram37_run32 := by decide +kernel

private def box30327_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram37_run32.bind (run row30327Orientation.signs 32 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964))).map Grid.toRows)
private def box30327_11_gram37_run64 : Option (Grid 12) := box30327_11_gram37_run64Rows.map Grid.ofRows
private theorem box30327_11_gram37_run64_eq : (box30327_11_gram37_run32.bind (run row30327Orientation.signs 32 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964)) = box30327_11_gram37_run64 := by decide +kernel

private def box30327_11_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram37_run64.bind (run row30327Orientation.signs 18 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586))).map Grid.toRows)
private def box30327_11_gram37_run96 : Option (Grid 12) := box30327_11_gram37_run96Rows.map Grid.ofRows
private theorem box30327_11_gram37_run96_eq : (box30327_11_gram37_run64.bind (run row30327Orientation.signs 18 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586)) = box30327_11_gram37_run96 := by decide +kernel

private theorem box30327_11_gram37_run : box30327_11_gram36_left.bind (run row30327Orientation.signs 114 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964a15471b370b3a083b153405364a260a25431b7a074a074a9a4b8b3a8b485a3854385428598b470b3a083405365b286a265a2a982b052543153104210b3a8a2b5b485a3854385b28554315380823072305320312032504385328554318230532032855320312053a892b6a3b5b28532855310b2a83251b4314380318053108210) = box30327_11_gram37_run96 :=
  run_from_eq row30327Orientation.signs 32 82 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964a15471b370b3a083b153405364a260a25431b7a074a074a9a4b8b3a8b485a3854385428598b470b3a083405365b286a265a2a982b052543153104210b3a8a2b5b485a3854385b28554315380823072305320312032504385328554318230532032855320312053a892b6a3b5b28532855310b2a83251b4314380318053108210 box30327_11_gram37_run0_eq (run_from_eq row30327Orientation.signs 32 50 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964a15471b370b3a083b153405364a260a25431b7a074a074a9a4b8b3a8b485a3854385428598b470b3a083405365b286a265a2a982b052543153104210b3a8a2b5 box30327_11_gram37_run32_eq (run_from_eq row30327Orientation.signs 32 18 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964 box30327_11_gram37_run64_eq (box30327_11_gram37_run96_eq)))

private def box30327_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram37_run96 0 0 0 5 (128278863689440) false).map Grid.toRows)
private def box30327_11_gram37_left : Option (Grid 12) := box30327_11_gram37_leftRows.map Grid.ofRows
private theorem box30327_11_gram37_left_eq : splitChild? row30327Orientation.signs box30327_11_gram37_run96 0 0 0 5 (128278863689440) false = box30327_11_gram37_left := by decide +kernel

private def box30327_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram37_run96 0 0 0 5 (128278863689440) true).map Grid.toRows)
private def box30327_11_gram37_right : Option (Grid 12) := box30327_11_gram37_rightRows.map Grid.ofRows
private theorem box30327_11_gram37_right_eq : splitChild? row30327Orientation.signs box30327_11_gram37_run96 0 0 0 5 (128278863689440) true = box30327_11_gram37_right := by decide +kernel

private def box30327_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram37_left.bind (run row30327Orientation.signs 1 0x8350))).map Grid.toRows)
private def box30327_11_gram38_run0 : Option (Grid 12) := box30327_11_gram38_run0Rows.map Grid.ofRows
private theorem box30327_11_gram38_run0_eq : (box30327_11_gram37_left.bind (run row30327Orientation.signs 1 0x8350)) = box30327_11_gram38_run0 := by decide +kernel

private theorem box30327_11_gram38_run : box30327_11_gram37_left.bind (run row30327Orientation.signs 1 0x8350) = box30327_11_gram38_run0 :=
  box30327_11_gram38_run0_eq

def box30327_11_gram38 : Tree 12 := .close 1 0x8350
private theorem box30327_11_gram38_checked : box30327_11_gram38.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram38_run (by decide +kernel)

private def box30327_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram37_right.bind (run row30327Orientation.signs 14 0xa09790a4a05470b3b0524052a942425140515431b7a05380a9702150))).map Grid.toRows)
private def box30327_11_gram39_run0 : Option (Grid 12) := box30327_11_gram39_run0Rows.map Grid.ofRows
private theorem box30327_11_gram39_run0_eq : (box30327_11_gram37_right.bind (run row30327Orientation.signs 14 0xa09790a4a05470b3b0524052a942425140515431b7a05380a9702150)) = box30327_11_gram39_run0 := by decide +kernel

private theorem box30327_11_gram39_run : box30327_11_gram37_right.bind (run row30327Orientation.signs 14 0xa09790a4a05470b3b0524052a942425140515431b7a05380a9702150) = box30327_11_gram39_run0 :=
  box30327_11_gram39_run0_eq

def box30327_11_gram39 : Tree 12 := .close 14 0xa09790a4a05470b3b0524052a942425140515431b7a05380a9702150
private theorem box30327_11_gram39_checked : box30327_11_gram39.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram39_run (by decide +kernel)

def box30327_11_gram37 : Tree 12 := .split 114 0xa4b892b642a69054b9739063405363b1543193a7649763977694b964935474a964979586b485438586b495a4769498545431a970649770b364a261a2958290729041b7a076a074a072a074a9a4b891a792b642a6b4854385428595a461a47694a974b964a15471b370b3a083b153405364a260a25431b7a074a074a9a4b8b3a8b485a3854385428598b470b3a083405365b286a265a2a982b052543153104210b3a8a2b5b485a3854385b28554315380823072305320312032504385328554318230532032855320312053a892b6a3b5b28532855310b2a83251b4314380318053108210 0 5 (128278863689440) box30327_11_gram38 box30327_11_gram39
private theorem box30327_11_gram37_checked : box30327_11_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box30327_11_gram37_run box30327_11_gram37_left_eq box30327_11_gram37_right_eq box30327_11_gram38_checked box30327_11_gram39_checked

private def box30327_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram36_right.bind (run row30327Orientation.signs 32 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b370b3a083b15365b286a265a2b052543174a0531074a9a4b8b3a8a2b5b485a3854385b285428595a470b3a083a9829582b0525431823053203120a4b8b3a8b485a385438598b4b96464a25431325053203120a4b842a6a2b532b5b4854385b285b2a15431438053108210421053a8a185b0854085a3b1b4314380318081508130))).map Grid.toRows)
private def box30327_11_gram40_run0 : Option (Grid 12) := box30327_11_gram40_run0Rows.map Grid.ofRows
private theorem box30327_11_gram40_run0_eq : (box30327_11_gram36_right.bind (run row30327Orientation.signs 32 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b370b3a083b15365b286a265a2b052543174a0531074a9a4b8b3a8a2b5b485a3854385b285428595a470b3a083a9829582b0525431823053203120a4b8b3a8b485a385438598b4b96464a25431325053203120a4b842a6a2b532b5b4854385b285b2a15431438053108210421053a8a185b0854085a3b1b4314380318081508130)) = box30327_11_gram40_run0 := by decide +kernel

private def box30327_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram40_run0.bind (run row30327Orientation.signs 32 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b370b3a083b15365b286a265a2b052543174a0531074a9a4b8b3a8a2b5b485a3854385b285428595a470b3a083a9829582b0525431823053203120a4b8b3a8b485))).map Grid.toRows)
private def box30327_11_gram40_run32 : Option (Grid 12) := box30327_11_gram40_run32Rows.map Grid.ofRows
private theorem box30327_11_gram40_run32_eq : (box30327_11_gram40_run0.bind (run row30327Orientation.signs 32 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b370b3a083b15365b286a265a2b052543174a0531074a9a4b8b3a8a2b5b485a3854385b285428595a470b3a083a9829582b0525431823053203120a4b8b3a8b485)) = box30327_11_gram40_run32 := by decide +kernel

private def box30327_11_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram40_run32.bind (run row30327Orientation.signs 32 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b3))).map Grid.toRows)
private def box30327_11_gram40_run64 : Option (Grid 12) := box30327_11_gram40_run64Rows.map Grid.ofRows
private theorem box30327_11_gram40_run64_eq : (box30327_11_gram40_run32.bind (run row30327Orientation.signs 32 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b3)) = box30327_11_gram40_run64 := by decide +kernel

private def box30327_11_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram40_run64.bind (run row30327Orientation.signs 9 0xa39793549582a942984292b695a4b973a970))).map Grid.toRows)
private def box30327_11_gram40_run96 : Option (Grid 12) := box30327_11_gram40_run96Rows.map Grid.ofRows
private theorem box30327_11_gram40_run96_eq : (box30327_11_gram40_run64.bind (run row30327Orientation.signs 9 0xa39793549582a942984292b695a4b973a970)) = box30327_11_gram40_run96 := by decide +kernel

private theorem box30327_11_gram40_run : box30327_11_gram36_right.bind (run row30327Orientation.signs 105 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b370b3a083b15365b286a265a2b052543174a0531074a9a4b8b3a8a2b5b485a3854385b285428595a470b3a083a9829582b0525431823053203120a4b8b3a8b485a385438598b4b96464a25431325053203120a4b842a6a2b532b5b4854385b285b2a15431438053108210421053a8a185b0854085a3b1b4314380318081508130) = box30327_11_gram40_run96 :=
  run_from_eq row30327Orientation.signs 32 73 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b370b3a083b15365b286a265a2b052543174a0531074a9a4b8b3a8a2b5b485a3854385b285428595a470b3a083a9829582b0525431823053203120a4b8b3a8b485a385438598b4b96464a25431325053203120a4b842a6a2b532b5b4854385b285b2a15431438053108210421053a8a185b0854085a3b1b4314380318081508130 box30327_11_gram40_run0_eq (run_from_eq row30327Orientation.signs 32 41 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b370b3a083b15365b286a265a2b052543174a0531074a9a4b8b3a8a2b5b485a3854385b285428595a470b3a083a9829582b0525431823053203120a4b8b3a8b485 box30327_11_gram40_run32_eq (run_from_eq row30327Orientation.signs 32 9 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b3 box30327_11_gram40_run64_eq (box30327_11_gram40_run96_eq)))

def box30327_11_gram40 : Tree 12 := .close 105 0xa39793549582a942984292b695a4b973a9709354905493a79586438595a45431b7a0a9704385a9749854905470b3a083408390415431b7a074a074a9a4b8b3a891a7958686b5b485a3854385a974985471b370b3a083b15365b286a265a2b052543174a0531074a9a4b8b3a8a2b5b485a3854385b285428595a470b3a083a9829582b0525431823053203120a4b8b3a8b485a385438598b4b96464a25431325053203120a4b842a6a2b532b5b4854385b285b2a15431438053108210421053a8a185b0854085a3b1b4314380318081508130
private theorem box30327_11_gram40_checked : box30327_11_gram40.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram40_run (by decide +kernel)

def box30327_11_gram36 : Tree 12 := .split 3 0x321081502150 0 8 (196800792545668) box30327_11_gram37 box30327_11_gram40
private theorem box30327_11_gram36_checked : box30327_11_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box30327_11_gram36_run box30327_11_gram36_left_eq box30327_11_gram36_right_eq box30327_11_gram37_checked box30327_11_gram40_checked

private def box30327_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram35_right.bind (run row30327Orientation.signs 30 0x64977496769464a276b0b7a074a074a9a08460a2a982b052a4b842a6a2b5b485b285825470b3b2a1b430541082104210b085a0854085405181502150))).map Grid.toRows)
private def box30327_11_gram41_run0 : Option (Grid 12) := box30327_11_gram41_run0Rows.map Grid.ofRows
private theorem box30327_11_gram41_run0_eq : (box30327_11_gram35_right.bind (run row30327Orientation.signs 30 0x64977496769464a276b0b7a074a074a9a08460a2a982b052a4b842a6a2b5b485b285825470b3b2a1b430541082104210b085a0854085405181502150)) = box30327_11_gram41_run0 := by decide +kernel

private theorem box30327_11_gram41_run : box30327_11_gram35_right.bind (run row30327Orientation.signs 30 0x64977496769464a276b0b7a074a074a9a08460a2a982b052a4b842a6a2b5b485b285825470b3b2a1b430541082104210b085a0854085405181502150) = box30327_11_gram41_run0 :=
  box30327_11_gram41_run0_eq

def box30327_11_gram41 : Tree 12 := .close 30 0x64977496769464a276b0b7a074a074a9a08460a2a982b052a4b842a6a2b5b485b285825470b3b2a1b430541082104210b085a0854085405181502150
private theorem box30327_11_gram41_checked : box30327_11_gram41.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram41_run (by decide +kernel)

def box30327_11_gram35 : Tree 12 := .split 4 0xa185408531808130 0 5 (139699185165478) box30327_11_gram36 box30327_11_gram41
private theorem box30327_11_gram35_checked : box30327_11_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram35_run box30327_11_gram35_left_eq box30327_11_gram35_right_eq box30327_11_gram36_checked box30327_11_gram41_checked

def box30327_11_gram27 : Tree 12 := .split 1 0x8130 0 8 (185380471069630) box30327_11_gram28 box30327_11_gram35
private theorem box30327_11_gram27_checked : box30327_11_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram27_run box30327_11_gram27_left_eq box30327_11_gram27_right_eq box30327_11_gram28_checked box30327_11_gram35_checked

def box30327_11_gram23 : Tree 12 := .split 0 0x0 0 8 (162539828117554) box30327_11_gram24 box30327_11_gram27
theorem box30327_11_gram23_checked : box30327_11_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box30327_11_gram23_run box30327_11_gram23_left_eq box30327_11_gram23_right_eq box30327_11_gram24_checked box30327_11_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
