module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11968_4_start : Option (Grid 12) := box11968_4_startRows.map Grid.ofRows
private theorem box11968_4_start_eq : (some (angleStart row11968Pattern row11968Cuts (205265626766245, 205635062673177))) = box11968_4_start := by decide +kernel

private def box11968_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_start.bind (run row11968Orientation.signs 7 0xb4a86173b2636592b37260729762))).map Grid.toRows)
private def box11968_4_gram0_run0 : Option (Grid 12) := box11968_4_gram0_run0Rows.map Grid.ofRows
private theorem box11968_4_gram0_run0_eq : (box11968_4_start.bind (run row11968Orientation.signs 7 0xb4a86173b2636592b37260729762)) = box11968_4_gram0_run0 := by decide +kernel

private theorem box11968_4_gram0_run : box11968_4_start.bind (run row11968Orientation.signs 7 0xb4a86173b2636592b37260729762) = box11968_4_gram0_run0 :=
  box11968_4_gram0_run0_eq

private def box11968_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram0_run0 0 0 5 11 (-111685412854302) false).map Grid.toRows)
private def box11968_4_gram0_left : Option (Grid 12) := box11968_4_gram0_leftRows.map Grid.ofRows
private theorem box11968_4_gram0_left_eq : splitChild? row11968Orientation.signs box11968_4_gram0_run0 0 0 5 11 (-111685412854302) false = box11968_4_gram0_left := by decide +kernel

private def box11968_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram0_run0 0 0 5 11 (-111685412854302) true).map Grid.toRows)
private def box11968_4_gram0_right : Option (Grid 12) := box11968_4_gram0_rightRows.map Grid.ofRows
private theorem box11968_4_gram0_right_eq : splitChild? row11968Orientation.signs box11968_4_gram0_run0 0 0 5 11 (-111685412854302) true = box11968_4_gram0_right := by decide +kernel

private def box11968_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram0_left.bind (run row11968Orientation.signs 2 0x53b853b7))).map Grid.toRows)
private def box11968_4_gram1_run0 : Option (Grid 12) := box11968_4_gram1_run0Rows.map Grid.ofRows
private theorem box11968_4_gram1_run0_eq : (box11968_4_gram0_left.bind (run row11968Orientation.signs 2 0x53b853b7)) = box11968_4_gram1_run0 := by decide +kernel

private theorem box11968_4_gram1_run : box11968_4_gram0_left.bind (run row11968Orientation.signs 2 0x53b853b7) = box11968_4_gram1_run0 :=
  box11968_4_gram1_run0_eq

private def box11968_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram1_run0 0 0 5 6 (92980762494586) false).map Grid.toRows)
private def box11968_4_gram1_left : Option (Grid 12) := box11968_4_gram1_leftRows.map Grid.ofRows
private theorem box11968_4_gram1_left_eq : splitChild? row11968Orientation.signs box11968_4_gram1_run0 0 0 5 6 (92980762494586) false = box11968_4_gram1_left := by decide +kernel

private def box11968_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram1_run0 0 0 5 6 (92980762494586) true).map Grid.toRows)
private def box11968_4_gram1_right : Option (Grid 12) := box11968_4_gram1_rightRows.map Grid.ofRows
private theorem box11968_4_gram1_right_eq : splitChild? row11968Orientation.signs box11968_4_gram1_run0 0 0 5 6 (92980762494586) true = box11968_4_gram1_right := by decide +kernel

private def box11968_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram1_left.bind (run row11968Orientation.signs 32 0x639853869365b263639853b7b3729365b263b130639853b7b085b37593658265b063b3725062609853b7b596958653866032903163983285b9659365b2636592b3729172905297322130512063982197b596958653869286328593658265a19497836592908291725062973287326032213053b7b59653869286328593658265))).map Grid.toRows)
private def box11968_4_gram2_run0 : Option (Grid 12) := box11968_4_gram2_run0Rows.map Grid.ofRows
private theorem box11968_4_gram2_run0_eq : (box11968_4_gram1_left.bind (run row11968Orientation.signs 32 0x639853869365b263639853b7b3729365b263b130639853b7b085b37593658265b063b3725062609853b7b596958653866032903163983285b9659365b2636592b3729172905297322130512063982197b596958653869286328593658265a19497836592908291725062973287326032213053b7b59653869286328593658265)) = box11968_4_gram2_run0 := by decide +kernel

private def box11968_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram2_run0.bind (run row11968Orientation.signs 32 0x639853869365b263639853b7b3729365b263b130639853b7b085b37593658265b063b3725062609853b7b596958653866032903163983285b9659365b2636592))).map Grid.toRows)
private def box11968_4_gram2_run32 : Option (Grid 12) := box11968_4_gram2_run32Rows.map Grid.ofRows
private theorem box11968_4_gram2_run32_eq : (box11968_4_gram2_run0.bind (run row11968Orientation.signs 32 0x639853869365b263639853b7b3729365b263b130639853b7b085b37593658265b063b3725062609853b7b596958653866032903163983285b9659365b2636592)) = box11968_4_gram2_run32 := by decide +kernel

private theorem box11968_4_gram2_run : box11968_4_gram1_left.bind (run row11968Orientation.signs 64 0x639853869365b263639853b7b3729365b263b130639853b7b085b37593658265b063b3725062609853b7b596958653866032903163983285b9659365b2636592b3729172905297322130512063982197b596958653869286328593658265a19497836592908291725062973287326032213053b7b59653869286328593658265) = box11968_4_gram2_run32 :=
  run_from_eq row11968Orientation.signs 32 32 0x639853869365b263639853b7b3729365b263b130639853b7b085b37593658265b063b3725062609853b7b596958653866032903163983285b9659365b2636592b3729172905297322130512063982197b596958653869286328593658265a19497836592908291725062973287326032213053b7b59653869286328593658265 box11968_4_gram2_run0_eq (box11968_4_gram2_run32_eq)

private def box11968_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram2_run32 0 0 5 11 (-143150879563908) false).map Grid.toRows)
private def box11968_4_gram2_left : Option (Grid 12) := box11968_4_gram2_leftRows.map Grid.ofRows
private theorem box11968_4_gram2_left_eq : splitChild? row11968Orientation.signs box11968_4_gram2_run32 0 0 5 11 (-143150879563908) false = box11968_4_gram2_left := by decide +kernel

private def box11968_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram2_run32 0 0 5 11 (-143150879563908) true).map Grid.toRows)
private def box11968_4_gram2_right : Option (Grid 12) := box11968_4_gram2_rightRows.map Grid.ofRows
private theorem box11968_4_gram2_right_eq : splitChild? row11968Orientation.signs box11968_4_gram2_run32 0 0 5 11 (-143150879563908) true = box11968_4_gram2_right := by decide +kernel

private def box11968_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b821973286a7b582b5b285))).map Grid.toRows)
private def box11968_4_gram3_run0 : Option (Grid 12) := box11968_4_gram3_run0Rows.map Grid.ofRows
private theorem box11968_4_gram3_run0_eq : (box11968_4_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b821973286a7b582b5b285)) = box11968_4_gram3_run0 := by decide +kernel

private theorem box11968_4_gram3_run : box11968_4_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b821973286a7b582b5b285) = box11968_4_gram3_run0 :=
  box11968_4_gram3_run0_eq

def box11968_4_gram3 : Tree 12 := .close 11 0xa194a172a952a2712130a2b821973286a7b582b5b285
private theorem box11968_4_gram3_checked : box11968_4_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11968_4_gram3_run (by decide +kernel)

private def box11968_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram2_right.bind (run row11968Orientation.signs 32 0x53212130321051ba51b721a7a2b5a275b1a4a194b26351636172b132a9416170213063982197b2763285a975b37593659783b263b372a172917261729732763270322130639853b721975386a7b587b5a2b5328593659783b263b372))).map Grid.toRows)
private def box11968_4_gram4_run0 : Option (Grid 12) := box11968_4_gram4_run0Rows.map Grid.ofRows
private theorem box11968_4_gram4_run0_eq : (box11968_4_gram2_right.bind (run row11968Orientation.signs 32 0x53212130321051ba51b721a7a2b5a275b1a4a194b26351636172b132a9416170213063982197b2763285a975b37593659783b263b372a172917261729732763270322130639853b721975386a7b587b5a2b5328593659783b263b372)) = box11968_4_gram4_run0 := by decide +kernel

private def box11968_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram4_run0.bind (run row11968Orientation.signs 14 0x53212130321051ba51b721a7a2b5a275b1a4a194b26351636172b132))).map Grid.toRows)
private def box11968_4_gram4_run32 : Option (Grid 12) := box11968_4_gram4_run32Rows.map Grid.ofRows
private theorem box11968_4_gram4_run32_eq : (box11968_4_gram4_run0.bind (run row11968Orientation.signs 14 0x53212130321051ba51b721a7a2b5a275b1a4a194b26351636172b132)) = box11968_4_gram4_run32 := by decide +kernel

private theorem box11968_4_gram4_run : box11968_4_gram2_right.bind (run row11968Orientation.signs 46 0x53212130321051ba51b721a7a2b5a275b1a4a194b26351636172b132a9416170213063982197b2763285a975b37593659783b263b372a172917261729732763270322130639853b721975386a7b587b5a2b5328593659783b263b372) = box11968_4_gram4_run32 :=
  run_from_eq row11968Orientation.signs 32 14 0x53212130321051ba51b721a7a2b5a275b1a4a194b26351636172b132a9416170213063982197b2763285a975b37593659783b263b372a172917261729732763270322130639853b721975386a7b587b5a2b5328593659783b263b372 box11968_4_gram4_run0_eq (box11968_4_gram4_run32_eq)

def box11968_4_gram4 : Tree 12 := .close 46 0x53212130321051ba51b721a7a2b5a275b1a4a194b26351636172b132a9416170213063982197b2763285a975b37593659783b263b372a172917261729732763270322130639853b721975386a7b587b5a2b5328593659783b263b372
private theorem box11968_4_gram4_checked : box11968_4_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box11968_4_gram4_run (by decide +kernel)

def box11968_4_gram2 : Tree 12 := .split 64 0x639853869365b263639853b7b3729365b263b130639853b7b085b37593658265b063b3725062609853b7b596958653866032903163983285b9659365b2636592b3729172905297322130512063982197b596958653869286328593658265a19497836592908291725062973287326032213053b7b59653869286328593658265 5 11 (-143150879563908) box11968_4_gram3 box11968_4_gram4
private theorem box11968_4_gram2_checked : box11968_4_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11968_4_gram2_run box11968_4_gram2_left_eq box11968_4_gram2_right_eq box11968_4_gram3_checked box11968_4_gram4_checked

private def box11968_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram1_right.bind (run row11968Orientation.signs 3 0xb596958665b8))).map Grid.toRows)
private def box11968_4_gram5_run0 : Option (Grid 12) := box11968_4_gram5_run0Rows.map Grid.ofRows
private theorem box11968_4_gram5_run0_eq : (box11968_4_gram1_right.bind (run row11968Orientation.signs 3 0xb596958665b8)) = box11968_4_gram5_run0 := by decide +kernel

private theorem box11968_4_gram5_run : box11968_4_gram1_right.bind (run row11968Orientation.signs 3 0xb596958665b8) = box11968_4_gram5_run0 :=
  box11968_4_gram5_run0_eq

private def box11968_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram5_run0 0 0 5 6 (115201471643964) false).map Grid.toRows)
private def box11968_4_gram5_left : Option (Grid 12) := box11968_4_gram5_leftRows.map Grid.ofRows
private theorem box11968_4_gram5_left_eq : splitChild? row11968Orientation.signs box11968_4_gram5_run0 0 0 5 6 (115201471643964) false = box11968_4_gram5_left := by decide +kernel

private def box11968_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram5_run0 0 0 5 6 (115201471643964) true).map Grid.toRows)
private def box11968_4_gram5_right : Option (Grid 12) := box11968_4_gram5_rightRows.map Grid.ofRows
private theorem box11968_4_gram5_right_eq : splitChild? row11968Orientation.signs box11968_4_gram5_run0 0 0 5 6 (115201471643964) true = box11968_4_gram5_right := by decide +kernel

private def box11968_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram5_left.bind (run row11968Orientation.signs 32 0xa32121303210a3b8a2b821a7b896a7b5a2b57285a375b965b265a1949172a95297328732213053b8a2b8b896b59695869286a7b53285b9659365b265a2658265))).map Grid.toRows)
private def box11968_4_gram6_run0 : Option (Grid 12) := box11968_4_gram6_run0Rows.map Grid.ofRows
private theorem box11968_4_gram6_run0_eq : (box11968_4_gram5_left.bind (run row11968Orientation.signs 32 0xa32121303210a3b8a2b821a7b896a7b5a2b57285a375b965b265a1949172a95297328732213053b8a2b8b896b59695869286a7b53285b9659365b265a2658265)) = box11968_4_gram6_run0 := by decide +kernel

private theorem box11968_4_gram6_run : box11968_4_gram5_left.bind (run row11968Orientation.signs 32 0xa32121303210a3b8a2b821a7b896a7b5a2b57285a375b965b265a1949172a95297328732213053b8a2b8b896b59695869286a7b53285b9659365b265a2658265) = box11968_4_gram6_run0 :=
  box11968_4_gram6_run0_eq

def box11968_4_gram6 : Tree 12 := .close 32 0xa32121303210a3b8a2b821a7b896a7b5a2b57285a375b965b265a1949172a95297328732213053b8a2b8b896b59695869286a7b53285b9659365b265a2658265
private theorem box11968_4_gram6_checked : box11968_4_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box11968_4_gram6_run (by decide +kernel)

private def box11968_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram5_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_4_gram7_run0 : Option (Grid 12) := box11968_4_gram7_run0Rows.map Grid.ofRows
private theorem box11968_4_gram7_run0_eq : (box11968_4_gram5_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_4_gram7_run0 := by decide +kernel

private theorem box11968_4_gram7_run : box11968_4_gram5_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_4_gram7_run0 :=
  box11968_4_gram7_run0_eq

def box11968_4_gram7 : Tree 12 := .close 1 0xb065
private theorem box11968_4_gram7_checked : box11968_4_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_4_gram7_run (by decide +kernel)

def box11968_4_gram5 : Tree 12 := .split 3 0xb596958665b8 5 6 (115201471643964) box11968_4_gram6 box11968_4_gram7
private theorem box11968_4_gram5_checked : box11968_4_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11968_4_gram5_run box11968_4_gram5_left_eq box11968_4_gram5_right_eq box11968_4_gram6_checked box11968_4_gram7_checked

def box11968_4_gram1 : Tree 12 := .split 2 0x53b853b7 5 6 (92980762494586) box11968_4_gram2 box11968_4_gram5
private theorem box11968_4_gram1_checked : box11968_4_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_4_gram1_run box11968_4_gram1_left_eq box11968_4_gram1_right_eq box11968_4_gram2_checked box11968_4_gram5_checked

private theorem box11968_4_gram8_run : box11968_4_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_4_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_4_gram0_right

private def box11968_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram0_right 0 0 5 6 (126825762067798) false).map Grid.toRows)
private def box11968_4_gram8_left : Option (Grid 12) := box11968_4_gram8_leftRows.map Grid.ofRows
private theorem box11968_4_gram8_left_eq : splitChild? row11968Orientation.signs box11968_4_gram0_right 0 0 5 6 (126825762067798) false = box11968_4_gram8_left := by decide +kernel

private def box11968_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram0_right 0 0 5 6 (126825762067798) true).map Grid.toRows)
private def box11968_4_gram8_right : Option (Grid 12) := box11968_4_gram8_rightRows.map Grid.ofRows
private theorem box11968_4_gram8_right_eq : splitChild? row11968Orientation.signs box11968_4_gram0_right 0 0 5 6 (126825762067798) true = box11968_4_gram8_right := by decide +kernel

private def box11968_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram8_left.bind (run row11968Orientation.signs 2 0x53868265))).map Grid.toRows)
private def box11968_4_gram9_run0 : Option (Grid 12) := box11968_4_gram9_run0Rows.map Grid.ofRows
private theorem box11968_4_gram9_run0_eq : (box11968_4_gram8_left.bind (run row11968Orientation.signs 2 0x53868265)) = box11968_4_gram9_run0 := by decide +kernel

private theorem box11968_4_gram9_run : box11968_4_gram8_left.bind (run row11968Orientation.signs 2 0x53868265) = box11968_4_gram9_run0 :=
  box11968_4_gram9_run0_eq

private def box11968_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram9_run0 0 0 5 11 (-64795176391106) false).map Grid.toRows)
private def box11968_4_gram9_left : Option (Grid 12) := box11968_4_gram9_leftRows.map Grid.ofRows
private theorem box11968_4_gram9_left_eq : splitChild? row11968Orientation.signs box11968_4_gram9_run0 0 0 5 11 (-64795176391106) false = box11968_4_gram9_left := by decide +kernel

private def box11968_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram9_run0 0 0 5 11 (-64795176391106) true).map Grid.toRows)
private def box11968_4_gram9_right : Option (Grid 12) := box11968_4_gram9_rightRows.map Grid.ofRows
private theorem box11968_4_gram9_right_eq : splitChild? row11968Orientation.signs box11968_4_gram9_run0 0 0 5 11 (-64795176391106) true = box11968_4_gram9_right := by decide +kernel

private theorem box11968_4_gram10_run : box11968_4_gram9_left.bind (run row11968Orientation.signs 0 0x0) = box11968_4_gram9_left :=
  run_from_zero row11968Orientation.signs 0 box11968_4_gram9_left

private def box11968_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram9_left 0 0 5 6 (87421111765109) false).map Grid.toRows)
private def box11968_4_gram10_left : Option (Grid 12) := box11968_4_gram10_leftRows.map Grid.ofRows
private theorem box11968_4_gram10_left_eq : splitChild? row11968Orientation.signs box11968_4_gram9_left 0 0 5 6 (87421111765109) false = box11968_4_gram10_left := by decide +kernel

private def box11968_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram9_left 0 0 5 6 (87421111765109) true).map Grid.toRows)
private def box11968_4_gram10_right : Option (Grid 12) := box11968_4_gram10_rightRows.map Grid.ofRows
private theorem box11968_4_gram10_right_eq : splitChild? row11968Orientation.signs box11968_4_gram9_left 0 0 5 6 (87421111765109) true = box11968_4_gram10_right := by decide +kernel

private def box11968_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram10_left.bind (run row11968Orientation.signs 32 0x93212130321021977295976591729732763297219321213063982197958632859365826597836592917253629732873221306398538692863286936582655362))).map Grid.toRows)
private def box11968_4_gram11_run0 : Option (Grid 12) := box11968_4_gram11_run0Rows.map Grid.ofRows
private theorem box11968_4_gram11_run0_eq : (box11968_4_gram10_left.bind (run row11968Orientation.signs 32 0x93212130321021977295976591729732763297219321213063982197958632859365826597836592917253629732873221306398538692863286936582655362)) = box11968_4_gram11_run0 := by decide +kernel

private theorem box11968_4_gram11_run : box11968_4_gram10_left.bind (run row11968Orientation.signs 32 0x93212130321021977295976591729732763297219321213063982197958632859365826597836592917253629732873221306398538692863286936582655362) = box11968_4_gram11_run0 :=
  box11968_4_gram11_run0_eq

def box11968_4_gram11 : Tree 12 := .close 32 0x93212130321021977295976591729732763297219321213063982197958632859365826597836592917253629732873221306398538692863286936582655362
private theorem box11968_4_gram11_checked : box11968_4_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box11968_4_gram11_run (by decide +kernel)

private def box11968_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram10_right.bind (run row11968Orientation.signs 2 0x95865376))).map Grid.toRows)
private def box11968_4_gram12_run0 : Option (Grid 12) := box11968_4_gram12_run0Rows.map Grid.ofRows
private theorem box11968_4_gram12_run0_eq : (box11968_4_gram10_right.bind (run row11968Orientation.signs 2 0x95865376)) = box11968_4_gram12_run0 := by decide +kernel

private theorem box11968_4_gram12_run : box11968_4_gram10_right.bind (run row11968Orientation.signs 2 0x95865376) = box11968_4_gram12_run0 :=
  box11968_4_gram12_run0_eq

private def box11968_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram12_run0 0 0 5 11 (-88240294622704) false).map Grid.toRows)
private def box11968_4_gram12_left : Option (Grid 12) := box11968_4_gram12_leftRows.map Grid.ofRows
private theorem box11968_4_gram12_left_eq : splitChild? row11968Orientation.signs box11968_4_gram12_run0 0 0 5 11 (-88240294622704) false = box11968_4_gram12_left := by decide +kernel

private def box11968_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram12_run0 0 0 5 11 (-88240294622704) true).map Grid.toRows)
private def box11968_4_gram12_right : Option (Grid 12) := box11968_4_gram12_rightRows.map Grid.ofRows
private theorem box11968_4_gram12_right_eq : splitChild? row11968Orientation.signs box11968_4_gram12_run0 0 0 5 11 (-88240294622704) true = box11968_4_gram12_right := by decide +kernel

private def box11968_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram12_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5))).map Grid.toRows)
private def box11968_4_gram13_run0 : Option (Grid 12) := box11968_4_gram13_run0Rows.map Grid.ofRows
private theorem box11968_4_gram13_run0_eq : (box11968_4_gram12_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5)) = box11968_4_gram13_run0 := by decide +kernel

private theorem box11968_4_gram13_run : box11968_4_gram12_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5) = box11968_4_gram13_run0 :=
  box11968_4_gram13_run0_eq

private def box11968_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram13_run0 0 0 5 6 (107123436916453) false).map Grid.toRows)
private def box11968_4_gram13_left : Option (Grid 12) := box11968_4_gram13_leftRows.map Grid.ofRows
private theorem box11968_4_gram13_left_eq : splitChild? row11968Orientation.signs box11968_4_gram13_run0 0 0 5 6 (107123436916453) false = box11968_4_gram13_left := by decide +kernel

private def box11968_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram13_run0 0 0 5 6 (107123436916453) true).map Grid.toRows)
private def box11968_4_gram13_right : Option (Grid 12) := box11968_4_gram13_rightRows.map Grid.ofRows
private theorem box11968_4_gram13_right_eq : splitChild? row11968Orientation.signs box11968_4_gram13_run0 0 0 5 6 (107123436916453) true = box11968_4_gram13_right := by decide +kernel

private def box11968_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram13_left.bind (run row11968Orientation.signs 24 0x923193212130321021a72197a2857285a875a194978387b5a97591729732873221309586928632868765936582655362))).map Grid.toRows)
private def box11968_4_gram14_run0 : Option (Grid 12) := box11968_4_gram14_run0Rows.map Grid.ofRows
private theorem box11968_4_gram14_run0_eq : (box11968_4_gram13_left.bind (run row11968Orientation.signs 24 0x923193212130321021a72197a2857285a875a194978387b5a97591729732873221309586928632868765936582655362)) = box11968_4_gram14_run0 := by decide +kernel

private theorem box11968_4_gram14_run : box11968_4_gram13_left.bind (run row11968Orientation.signs 24 0x923193212130321021a72197a2857285a875a194978387b5a97591729732873221309586928632868765936582655362) = box11968_4_gram14_run0 :=
  box11968_4_gram14_run0_eq

def box11968_4_gram14 : Tree 12 := .close 24 0x923193212130321021a72197a2857285a875a194978387b5a97591729732873221309586928632868765936582655362
private theorem box11968_4_gram14_checked : box11968_4_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box11968_4_gram14_run (by decide +kernel)

private def box11968_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram13_right.bind (run row11968Orientation.signs 20 0x91a4a172917221303276a9b5a98597857685a2857285a87587b5a2b5b96587329586b28692868265))).map Grid.toRows)
private def box11968_4_gram15_run0 : Option (Grid 12) := box11968_4_gram15_run0Rows.map Grid.ofRows
private theorem box11968_4_gram15_run0_eq : (box11968_4_gram13_right.bind (run row11968Orientation.signs 20 0x91a4a172917221303276a9b5a98597857685a2857285a87587b5a2b5b96587329586b28692868265)) = box11968_4_gram15_run0 := by decide +kernel

private theorem box11968_4_gram15_run : box11968_4_gram13_right.bind (run row11968Orientation.signs 20 0x91a4a172917221303276a9b5a98597857685a2857285a87587b5a2b5b96587329586b28692868265) = box11968_4_gram15_run0 :=
  box11968_4_gram15_run0_eq

def box11968_4_gram15 : Tree 12 := .close 20 0x91a4a172917221303276a9b5a98597857685a2857285a87587b5a2b5b96587329586b28692868265
private theorem box11968_4_gram15_checked : box11968_4_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box11968_4_gram15_run (by decide +kernel)

def box11968_4_gram13 : Tree 12 := .split 2 0xa7b5a2b5 5 6 (107123436916453) box11968_4_gram14 box11968_4_gram15
private theorem box11968_4_gram13_checked : box11968_4_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box11968_4_gram13_run box11968_4_gram13_left_eq box11968_4_gram13_right_eq box11968_4_gram14_checked box11968_4_gram15_checked

private def box11968_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_4_gram16_run0 : Option (Grid 12) := box11968_4_gram16_run0Rows.map Grid.ofRows
private theorem box11968_4_gram16_run0_eq : (box11968_4_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_4_gram16_run0 := by decide +kernel

private theorem box11968_4_gram16_run : box11968_4_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_4_gram16_run0 :=
  box11968_4_gram16_run0_eq

private def box11968_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram16_run0 0 0 5 6 (107123436916453) false).map Grid.toRows)
private def box11968_4_gram16_left : Option (Grid 12) := box11968_4_gram16_leftRows.map Grid.ofRows
private theorem box11968_4_gram16_left_eq : splitChild? row11968Orientation.signs box11968_4_gram16_run0 0 0 5 6 (107123436916453) false = box11968_4_gram16_left := by decide +kernel

private def box11968_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram16_run0 0 0 5 6 (107123436916453) true).map Grid.toRows)
private def box11968_4_gram16_right : Option (Grid 12) := box11968_4_gram16_rightRows.map Grid.ofRows
private theorem box11968_4_gram16_right_eq : splitChild? row11968Orientation.signs box11968_4_gram16_run0 0 0 5 6 (107123436916453) true = box11968_4_gram16_right := by decide +kernel

private def box11968_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram16_left.bind (run row11968Orientation.signs 30 0x9732972193212130321021a721977285a19497839172213087b572853285a97597659365973287329586538692863286a2b5b2858765936582655362))).map Grid.toRows)
private def box11968_4_gram17_run0 : Option (Grid 12) := box11968_4_gram17_run0Rows.map Grid.ofRows
private theorem box11968_4_gram17_run0_eq : (box11968_4_gram16_left.bind (run row11968Orientation.signs 30 0x9732972193212130321021a721977285a19497839172213087b572853285a97597659365973287329586538692863286a2b5b2858765936582655362)) = box11968_4_gram17_run0 := by decide +kernel

private theorem box11968_4_gram17_run : box11968_4_gram16_left.bind (run row11968Orientation.signs 30 0x9732972193212130321021a721977285a19497839172213087b572853285a97597659365973287329586538692863286a2b5b2858765936582655362) = box11968_4_gram17_run0 :=
  box11968_4_gram17_run0_eq

def box11968_4_gram17 : Tree 12 := .close 30 0x9732972193212130321021a721977285a19497839172213087b572853285a97597659365973287329586538692863286a2b5b2858765936582655362
private theorem box11968_4_gram17_checked : box11968_4_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box11968_4_gram17_run (by decide +kernel)

private def box11968_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram16_right.bind (run row11968Orientation.signs 5 0x87329586928697658265))).map Grid.toRows)
private def box11968_4_gram18_run0 : Option (Grid 12) := box11968_4_gram18_run0Rows.map Grid.ofRows
private theorem box11968_4_gram18_run0_eq : (box11968_4_gram16_right.bind (run row11968Orientation.signs 5 0x87329586928697658265)) = box11968_4_gram18_run0 := by decide +kernel

private theorem box11968_4_gram18_run : box11968_4_gram16_right.bind (run row11968Orientation.signs 5 0x87329586928697658265) = box11968_4_gram18_run0 :=
  box11968_4_gram18_run0_eq

private def box11968_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram18_run0 0 0 5 11 (-76517735506905) false).map Grid.toRows)
private def box11968_4_gram18_left : Option (Grid 12) := box11968_4_gram18_leftRows.map Grid.ofRows
private theorem box11968_4_gram18_left_eq : splitChild? row11968Orientation.signs box11968_4_gram18_run0 0 0 5 11 (-76517735506905) false = box11968_4_gram18_left := by decide +kernel

private def box11968_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram18_run0 0 0 5 11 (-76517735506905) true).map Grid.toRows)
private def box11968_4_gram18_right : Option (Grid 12) := box11968_4_gram18_rightRows.map Grid.ofRows
private theorem box11968_4_gram18_right_eq : splitChild? row11968Orientation.signs box11968_4_gram18_run0 0 0 5 11 (-76517735506905) true = box11968_4_gram18_right := by decide +kernel

private def box11968_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram18_left.bind (run row11968Orientation.signs 7 0x3120219797b59785728587b5b965))).map Grid.toRows)
private def box11968_4_gram19_run0 : Option (Grid 12) := box11968_4_gram19_run0Rows.map Grid.ofRows
private theorem box11968_4_gram19_run0_eq : (box11968_4_gram18_left.bind (run row11968Orientation.signs 7 0x3120219797b59785728587b5b965)) = box11968_4_gram19_run0 := by decide +kernel

private theorem box11968_4_gram19_run : box11968_4_gram18_left.bind (run row11968Orientation.signs 7 0x3120219797b59785728587b5b965) = box11968_4_gram19_run0 :=
  box11968_4_gram19_run0_eq

def box11968_4_gram19 : Tree 12 := .close 7 0x3120219797b59785728587b5b965
private theorem box11968_4_gram19_checked : box11968_4_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box11968_4_gram19_run (by decide +kernel)

private def box11968_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram18_right.bind (run row11968Orientation.signs 7 0x3120219797b59785728587b5b965))).map Grid.toRows)
private def box11968_4_gram20_run0 : Option (Grid 12) := box11968_4_gram20_run0Rows.map Grid.ofRows
private theorem box11968_4_gram20_run0_eq : (box11968_4_gram18_right.bind (run row11968Orientation.signs 7 0x3120219797b59785728587b5b965)) = box11968_4_gram20_run0 := by decide +kernel

private theorem box11968_4_gram20_run : box11968_4_gram18_right.bind (run row11968Orientation.signs 7 0x3120219797b59785728587b5b965) = box11968_4_gram20_run0 :=
  box11968_4_gram20_run0_eq

def box11968_4_gram20 : Tree 12 := .close 7 0x3120219797b59785728587b5b965
private theorem box11968_4_gram20_checked : box11968_4_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box11968_4_gram20_run (by decide +kernel)

def box11968_4_gram18 : Tree 12 := .split 5 0x87329586928697658265 5 11 (-76517735506905) box11968_4_gram19 box11968_4_gram20
private theorem box11968_4_gram18_checked : box11968_4_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box11968_4_gram18_run box11968_4_gram18_left_eq box11968_4_gram18_right_eq box11968_4_gram19_checked box11968_4_gram20_checked

def box11968_4_gram16 : Tree 12 := .split 1 0xa7b5 5 6 (107123436916453) box11968_4_gram17 box11968_4_gram18
private theorem box11968_4_gram16_checked : box11968_4_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box11968_4_gram16_run box11968_4_gram16_left_eq box11968_4_gram16_right_eq box11968_4_gram17_checked box11968_4_gram18_checked

def box11968_4_gram12 : Tree 12 := .split 2 0x95865376 5 11 (-88240294622704) box11968_4_gram13 box11968_4_gram16
private theorem box11968_4_gram12_checked : box11968_4_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box11968_4_gram12_run box11968_4_gram12_left_eq box11968_4_gram12_right_eq box11968_4_gram13_checked box11968_4_gram16_checked

def box11968_4_gram10 : Tree 12 := .split 0 0x0 5 6 (87421111765109) box11968_4_gram11 box11968_4_gram12
private theorem box11968_4_gram10_checked : box11968_4_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box11968_4_gram10_run box11968_4_gram10_left_eq box11968_4_gram10_right_eq box11968_4_gram11_checked box11968_4_gram12_checked

private def box11968_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram9_right.bind (run row11968Orientation.signs 32 0x91a4a172a952a271213032107285a1949172a941213032102197a975a1949783a1729172a94121303210a9759365a1949783a1729172213053a8a3b7219753873276a7b587b5a2b57285a975a875936597837683b5a75387a7b587b59365b5a75387a7b587b5b5a7a7b5b5a7a7b5b5a7a7b5b37287bab5a7a7b5b285))).map Grid.toRows)
private def box11968_4_gram21_run0 : Option (Grid 12) := box11968_4_gram21_run0Rows.map Grid.ofRows
private theorem box11968_4_gram21_run0_eq : (box11968_4_gram9_right.bind (run row11968Orientation.signs 32 0x91a4a172a952a271213032107285a1949172a941213032102197a975a1949783a1729172a94121303210a9759365a1949783a1729172213053a8a3b7219753873276a7b587b5a2b57285a975a875936597837683b5a75387a7b587b59365b5a75387a7b587b5b5a7a7b5b5a7a7b5b5a7a7b5b37287bab5a7a7b5b285)) = box11968_4_gram21_run0 := by decide +kernel

private def box11968_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram21_run0.bind (run row11968Orientation.signs 30 0x91a4a172a952a271213032107285a1949172a941213032102197a975a1949783a1729172a94121303210a9759365a1949783a1729172213053a8a3b7))).map Grid.toRows)
private def box11968_4_gram21_run32 : Option (Grid 12) := box11968_4_gram21_run32Rows.map Grid.ofRows
private theorem box11968_4_gram21_run32_eq : (box11968_4_gram21_run0.bind (run row11968Orientation.signs 30 0x91a4a172a952a271213032107285a1949172a941213032102197a975a1949783a1729172a94121303210a9759365a1949783a1729172213053a8a3b7)) = box11968_4_gram21_run32 := by decide +kernel

private theorem box11968_4_gram21_run : box11968_4_gram9_right.bind (run row11968Orientation.signs 62 0x91a4a172a952a271213032107285a1949172a941213032102197a975a1949783a1729172a94121303210a9759365a1949783a1729172213053a8a3b7219753873276a7b587b5a2b57285a975a875936597837683b5a75387a7b587b59365b5a75387a7b587b5b5a7a7b5b5a7a7b5b5a7a7b5b37287bab5a7a7b5b285) = box11968_4_gram21_run32 :=
  run_from_eq row11968Orientation.signs 32 30 0x91a4a172a952a271213032107285a1949172a941213032102197a975a1949783a1729172a94121303210a9759365a1949783a1729172213053a8a3b7219753873276a7b587b5a2b57285a975a875936597837683b5a75387a7b587b59365b5a75387a7b587b5b5a7a7b5b5a7a7b5b5a7a7b5b37287bab5a7a7b5b285 box11968_4_gram21_run0_eq (box11968_4_gram21_run32_eq)

def box11968_4_gram21 : Tree 12 := .close 62 0x91a4a172a952a271213032107285a1949172a941213032102197a975a1949783a1729172a94121303210a9759365a1949783a1729172213053a8a3b7219753873276a7b587b5a2b57285a975a875936597837683b5a75387a7b587b59365b5a75387a7b587b5b5a7a7b5b5a7a7b5b5a7a7b5b37287bab5a7a7b5b285
private theorem box11968_4_gram21_checked : box11968_4_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box11968_4_gram21_run (by decide +kernel)

def box11968_4_gram9 : Tree 12 := .split 2 0x53868265 5 11 (-64795176391106) box11968_4_gram10 box11968_4_gram21
private theorem box11968_4_gram9_checked : box11968_4_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box11968_4_gram9_run box11968_4_gram9_left_eq box11968_4_gram9_right_eq box11968_4_gram10_checked box11968_4_gram21_checked

private def box11968_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram8_right.bind (run row11968Orientation.signs 1 0x5376))).map Grid.toRows)
private def box11968_4_gram22_run0 : Option (Grid 12) := box11968_4_gram22_run0Rows.map Grid.ofRows
private theorem box11968_4_gram22_run0_eq : (box11968_4_gram8_right.bind (run row11968Orientation.signs 1 0x5376)) = box11968_4_gram22_run0 := by decide +kernel

private theorem box11968_4_gram22_run : box11968_4_gram8_right.bind (run row11968Orientation.signs 1 0x5376) = box11968_4_gram22_run0 :=
  box11968_4_gram22_run0_eq

private def box11968_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram22_run0 0 0 5 11 (-64795176391106) false).map Grid.toRows)
private def box11968_4_gram22_left : Option (Grid 12) := box11968_4_gram22_leftRows.map Grid.ofRows
private theorem box11968_4_gram22_left_eq : splitChild? row11968Orientation.signs box11968_4_gram22_run0 0 0 5 11 (-64795176391106) false = box11968_4_gram22_left := by decide +kernel

private def box11968_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram22_run0 0 0 5 11 (-64795176391106) true).map Grid.toRows)
private def box11968_4_gram22_right : Option (Grid 12) := box11968_4_gram22_rightRows.map Grid.ofRows
private theorem box11968_4_gram22_right_eq : splitChild? row11968Orientation.signs box11968_4_gram22_run0 0 0 5 11 (-64795176391106) true = box11968_4_gram22_right := by decide +kernel

private theorem box11968_4_gram23_run : box11968_4_gram22_left.bind (run row11968Orientation.signs 0 0x0) = box11968_4_gram22_left :=
  run_from_zero row11968Orientation.signs 0 box11968_4_gram22_left

private def box11968_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram22_left 0 0 5 6 (152038494619587) false).map Grid.toRows)
private def box11968_4_gram23_left : Option (Grid 12) := box11968_4_gram23_leftRows.map Grid.ofRows
private theorem box11968_4_gram23_left_eq : splitChild? row11968Orientation.signs box11968_4_gram22_left 0 0 5 6 (152038494619587) false = box11968_4_gram23_left := by decide +kernel

private def box11968_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram22_left 0 0 5 6 (152038494619587) true).map Grid.toRows)
private def box11968_4_gram23_right : Option (Grid 12) := box11968_4_gram23_rightRows.map Grid.ofRows
private theorem box11968_4_gram23_right_eq : splitChild? row11968Orientation.signs box11968_4_gram22_left 0 0 5 6 (152038494619587) true = box11968_4_gram23_right := by decide +kernel

private def box11968_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram23_left.bind (run row11968Orientation.signs 2 0x92868265))).map Grid.toRows)
private def box11968_4_gram24_run0 : Option (Grid 12) := box11968_4_gram24_run0Rows.map Grid.ofRows
private theorem box11968_4_gram24_run0_eq : (box11968_4_gram23_left.bind (run row11968Orientation.signs 2 0x92868265)) = box11968_4_gram24_run0 := by decide +kernel

private theorem box11968_4_gram24_run : box11968_4_gram23_left.bind (run row11968Orientation.signs 2 0x92868265) = box11968_4_gram24_run0 :=
  box11968_4_gram24_run0_eq

private def box11968_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram24_run0 0 0 5 11 (-88240294622704) false).map Grid.toRows)
private def box11968_4_gram24_left : Option (Grid 12) := box11968_4_gram24_leftRows.map Grid.ofRows
private theorem box11968_4_gram24_left_eq : splitChild? row11968Orientation.signs box11968_4_gram24_run0 0 0 5 11 (-88240294622704) false = box11968_4_gram24_left := by decide +kernel

private def box11968_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram24_run0 0 0 5 11 (-88240294622704) true).map Grid.toRows)
private def box11968_4_gram24_right : Option (Grid 12) := box11968_4_gram24_rightRows.map Grid.ofRows
private theorem box11968_4_gram24_right_eq : splitChild? row11968Orientation.signs box11968_4_gram24_run0 0 0 5 11 (-88240294622704) true = box11968_4_gram24_right := by decide +kernel

private def box11968_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram24_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_4_gram25_run0 : Option (Grid 12) := box11968_4_gram25_run0Rows.map Grid.ofRows
private theorem box11968_4_gram25_run0_eq : (box11968_4_gram24_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_4_gram25_run0 := by decide +kernel

private theorem box11968_4_gram25_run : box11968_4_gram24_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_4_gram25_run0 :=
  box11968_4_gram25_run0_eq

def box11968_4_gram25 : Tree 12 := .close 1 0xb065
private theorem box11968_4_gram25_checked : box11968_4_gram25.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box11968_4_gram25_run (by decide +kernel)

private def box11968_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram24_right.bind (run row11968Orientation.signs 11 0xa375a1949172213087ba97b6a9863276a7b5a6b576b5))).map Grid.toRows)
private def box11968_4_gram26_run0 : Option (Grid 12) := box11968_4_gram26_run0Rows.map Grid.ofRows
private theorem box11968_4_gram26_run0_eq : (box11968_4_gram24_right.bind (run row11968Orientation.signs 11 0xa375a1949172213087ba97b6a9863276a7b5a6b576b5)) = box11968_4_gram26_run0 := by decide +kernel

private theorem box11968_4_gram26_run : box11968_4_gram24_right.bind (run row11968Orientation.signs 11 0xa375a1949172213087ba97b6a9863276a7b5a6b576b5) = box11968_4_gram26_run0 :=
  box11968_4_gram26_run0_eq

private def box11968_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram26_run0 0 0 5 6 (139432128343692) false).map Grid.toRows)
private def box11968_4_gram26_left : Option (Grid 12) := box11968_4_gram26_leftRows.map Grid.ofRows
private theorem box11968_4_gram26_left_eq : splitChild? row11968Orientation.signs box11968_4_gram26_run0 0 0 5 6 (139432128343692) false = box11968_4_gram26_left := by decide +kernel

private def box11968_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_4_gram26_run0 0 0 5 6 (139432128343692) true).map Grid.toRows)
private def box11968_4_gram26_right : Option (Grid 12) := box11968_4_gram26_rightRows.map Grid.ofRows
private theorem box11968_4_gram26_right_eq : splitChild? row11968Orientation.signs box11968_4_gram26_run0 0 0 5 6 (139432128343692) true = box11968_4_gram26_right := by decide +kernel

private def box11968_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram26_left.bind (run row11968Orientation.signs 15 0xa3212130321021a7a2b5a194a952a2719586b2869286a285a37582655362))).map Grid.toRows)
private def box11968_4_gram27_run0 : Option (Grid 12) := box11968_4_gram27_run0Rows.map Grid.ofRows
private theorem box11968_4_gram27_run0_eq : (box11968_4_gram26_left.bind (run row11968Orientation.signs 15 0xa3212130321021a7a2b5a194a952a2719586b2869286a285a37582655362)) = box11968_4_gram27_run0 := by decide +kernel

private theorem box11968_4_gram27_run : box11968_4_gram26_left.bind (run row11968Orientation.signs 15 0xa3212130321021a7a2b5a194a952a2719586b2869286a285a37582655362) = box11968_4_gram27_run0 :=
  box11968_4_gram27_run0_eq

def box11968_4_gram27 : Tree 12 := .close 15 0xa3212130321021a7a2b5a194a952a2719586b2869286a285a37582655362
private theorem box11968_4_gram27_checked : box11968_4_gram27.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box11968_4_gram27_run (by decide +kernel)

private def box11968_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram26_right.bind (run row11968Orientation.signs 17 0x91a4a18391728172a952a271978695869286a376a27687b5a6b576b5b86587658265))).map Grid.toRows)
private def box11968_4_gram28_run0 : Option (Grid 12) := box11968_4_gram28_run0Rows.map Grid.ofRows
private theorem box11968_4_gram28_run0_eq : (box11968_4_gram26_right.bind (run row11968Orientation.signs 17 0x91a4a18391728172a952a271978695869286a376a27687b5a6b576b5b86587658265)) = box11968_4_gram28_run0 := by decide +kernel

private theorem box11968_4_gram28_run : box11968_4_gram26_right.bind (run row11968Orientation.signs 17 0x91a4a18391728172a952a271978695869286a376a27687b5a6b576b5b86587658265) = box11968_4_gram28_run0 :=
  box11968_4_gram28_run0_eq

def box11968_4_gram28 : Tree 12 := .close 17 0x91a4a18391728172a952a271978695869286a376a27687b5a6b576b5b86587658265
private theorem box11968_4_gram28_checked : box11968_4_gram28.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box11968_4_gram28_run (by decide +kernel)

def box11968_4_gram26 : Tree 12 := .split 11 0xa375a1949172213087ba97b6a9863276a7b5a6b576b5 5 6 (139432128343692) box11968_4_gram27 box11968_4_gram28
private theorem box11968_4_gram26_checked : box11968_4_gram26.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box11968_4_gram26_run box11968_4_gram26_left_eq box11968_4_gram26_right_eq box11968_4_gram27_checked box11968_4_gram28_checked

def box11968_4_gram24 : Tree 12 := .split 2 0x92868265 5 11 (-88240294622704) box11968_4_gram25 box11968_4_gram26
private theorem box11968_4_gram24_checked : box11968_4_gram24.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box11968_4_gram24_run box11968_4_gram24_left_eq box11968_4_gram24_right_eq box11968_4_gram25_checked box11968_4_gram26_checked

private def box11968_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram23_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_4_gram29_run0 : Option (Grid 12) := box11968_4_gram29_run0Rows.map Grid.ofRows
private theorem box11968_4_gram29_run0_eq : (box11968_4_gram23_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_4_gram29_run0 := by decide +kernel

private theorem box11968_4_gram29_run : box11968_4_gram23_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_4_gram29_run0 :=
  box11968_4_gram29_run0_eq

def box11968_4_gram29 : Tree 12 := .close 1 0xb065
private theorem box11968_4_gram29_checked : box11968_4_gram29.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box11968_4_gram29_run (by decide +kernel)

def box11968_4_gram23 : Tree 12 := .split 0 0x0 5 6 (152038494619587) box11968_4_gram24 box11968_4_gram29
private theorem box11968_4_gram23_checked : box11968_4_gram23.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box11968_4_gram23_run box11968_4_gram23_left_eq box11968_4_gram23_right_eq box11968_4_gram24_checked box11968_4_gram29_checked

private def box11968_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_4_gram22_right.bind (run row11968Orientation.signs 30 0xa831816061a7a376a176a7b5a6b57685a875a194917261722130b5a765a7a98697863276a7b587b5a6b57685a875b5a7a7b587b587ba65b8b5a7a7b5))).map Grid.toRows)
private def box11968_4_gram30_run0 : Option (Grid 12) := box11968_4_gram30_run0Rows.map Grid.ofRows
private theorem box11968_4_gram30_run0_eq : (box11968_4_gram22_right.bind (run row11968Orientation.signs 30 0xa831816061a7a376a176a7b5a6b57685a875a194917261722130b5a765a7a98697863276a7b587b5a6b57685a875b5a7a7b587b587ba65b8b5a7a7b5)) = box11968_4_gram30_run0 := by decide +kernel

private theorem box11968_4_gram30_run : box11968_4_gram22_right.bind (run row11968Orientation.signs 30 0xa831816061a7a376a176a7b5a6b57685a875a194917261722130b5a765a7a98697863276a7b587b5a6b57685a875b5a7a7b587b587ba65b8b5a7a7b5) = box11968_4_gram30_run0 :=
  box11968_4_gram30_run0_eq

def box11968_4_gram30 : Tree 12 := .close 30 0xa831816061a7a376a176a7b5a6b57685a875a194917261722130b5a765a7a98697863276a7b587b5a6b57685a875b5a7a7b587b587ba65b8b5a7a7b5
private theorem box11968_4_gram30_checked : box11968_4_gram30.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box11968_4_gram30_run (by decide +kernel)

def box11968_4_gram22 : Tree 12 := .split 1 0x5376 5 11 (-64795176391106) box11968_4_gram23 box11968_4_gram30
private theorem box11968_4_gram22_checked : box11968_4_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box11968_4_gram22_run box11968_4_gram22_left_eq box11968_4_gram22_right_eq box11968_4_gram23_checked box11968_4_gram30_checked

def box11968_4_gram8 : Tree 12 := .split 0 0x0 5 6 (126825762067798) box11968_4_gram9 box11968_4_gram22
private theorem box11968_4_gram8_checked : box11968_4_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_4_gram8_run box11968_4_gram8_left_eq box11968_4_gram8_right_eq box11968_4_gram9_checked box11968_4_gram22_checked

def box11968_4_gram0 : Tree 12 := .split 7 0xb4a86173b2636592b37260729762 5 11 (-111685412854302) box11968_4_gram1 box11968_4_gram8
private theorem box11968_4_gram0_checked : box11968_4_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_4_start = true :=
  Tree.checkToFrom_split_eq box11968_4_gram0_run box11968_4_gram0_left_eq box11968_4_gram0_right_eq box11968_4_gram1_checked box11968_4_gram8_checked

def box11968_4 : CoherenceTree 12 := .box box11968_4_gram0

theorem box11968_4_checked : box11968_4.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11968_4_gram0)
    box11968_4_start_eq box11968_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
