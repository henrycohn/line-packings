module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box00.Bounds

/-! # Gram checks for row 12268 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_0_gram4_run : box12268_0_gram0_right.bind (run row12268Orientation.signs 0 0x0) = box12268_0_gram0_right :=
  run_from_zero row12268Orientation.signs 0 box12268_0_gram0_right

private def box12268_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram0_right 0 0 6 11 (-108883598559678) false).map Grid.toRows)
private def box12268_0_gram4_left : Option (Grid 12) := box12268_0_gram4_leftRows.map Grid.ofRows
private theorem box12268_0_gram4_left_eq : splitChild? row12268Orientation.signs box12268_0_gram0_right 0 0 6 11 (-108883598559678) false = box12268_0_gram4_left := by decide +kernel

private def box12268_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram0_right 0 0 6 11 (-108883598559678) true).map Grid.toRows)
private def box12268_0_gram4_right : Option (Grid 12) := box12268_0_gram4_rightRows.map Grid.ofRows
private theorem box12268_0_gram4_right_eq : splitChild? row12268Orientation.signs box12268_0_gram0_right 0 0 6 11 (-108883598559678) true = box12268_0_gram4_right := by decide +kernel

private def box12268_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram4_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386))).map Grid.toRows)
private def box12268_0_gram5_run0 : Option (Grid 12) := box12268_0_gram5_run0Rows.map Grid.ofRows
private theorem box12268_0_gram5_run0_eq : (box12268_0_gram4_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386)) = box12268_0_gram5_run0 := by decide +kernel

private theorem box12268_0_gram5_run : box12268_0_gram4_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386) = box12268_0_gram5_run0 :=
  box12268_0_gram5_run0_eq

private def box12268_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram5_run0 0 0 6 8 (-61246738316794) false).map Grid.toRows)
private def box12268_0_gram5_left : Option (Grid 12) := box12268_0_gram5_leftRows.map Grid.ofRows
private theorem box12268_0_gram5_left_eq : splitChild? row12268Orientation.signs box12268_0_gram5_run0 0 0 6 8 (-61246738316794) false = box12268_0_gram5_left := by decide +kernel

private def box12268_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram5_run0 0 0 6 8 (-61246738316794) true).map Grid.toRows)
private def box12268_0_gram5_right : Option (Grid 12) := box12268_0_gram5_rightRows.map Grid.ofRows
private theorem box12268_0_gram5_right_eq : splitChild? row12268Orientation.signs box12268_0_gram5_run0 0 0 6 8 (-61246738316794) true = box12268_0_gram5_right := by decide +kernel

private def box12268_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram5_left.bind (run row12268Orientation.signs 23 0x631061baa194b1836173a9b291b281a260826032213032b863b792b6928682b5b685b285b183b17365b882b6b386))).map Grid.toRows)
private def box12268_0_gram6_run0 : Option (Grid 12) := box12268_0_gram6_run0Rows.map Grid.ofRows
private theorem box12268_0_gram6_run0_eq : (box12268_0_gram5_left.bind (run row12268Orientation.signs 23 0x631061baa194b1836173a9b291b281a260826032213032b863b792b6928682b5b685b285b183b17365b882b6b386)) = box12268_0_gram6_run0 := by decide +kernel

private theorem box12268_0_gram6_run : box12268_0_gram5_left.bind (run row12268Orientation.signs 23 0x631061baa194b1836173a9b291b281a260826032213032b863b792b6928682b5b685b285b183b17365b882b6b386) = box12268_0_gram6_run0 :=
  box12268_0_gram6_run0_eq

def box12268_0_gram6 : Tree 12 := .close 23 0x631061baa194b1836173a9b291b281a260826032213032b863b792b6928682b5b685b285b183b17365b882b6b386
private theorem box12268_0_gram6_checked : box12268_0_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram6_run (by decide +kernel)

private theorem box12268_0_gram7_run : box12268_0_gram5_right.bind (run row12268Orientation.signs 0 0x0) = box12268_0_gram5_right :=
  run_from_zero row12268Orientation.signs 0 box12268_0_gram5_right

private def box12268_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram5_right 0 0 6 11 (-155914676889769) false).map Grid.toRows)
private def box12268_0_gram7_left : Option (Grid 12) := box12268_0_gram7_leftRows.map Grid.ofRows
private theorem box12268_0_gram7_left_eq : splitChild? row12268Orientation.signs box12268_0_gram5_right 0 0 6 11 (-155914676889769) false = box12268_0_gram7_left := by decide +kernel

private def box12268_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram5_right 0 0 6 11 (-155914676889769) true).map Grid.toRows)
private def box12268_0_gram7_right : Option (Grid 12) := box12268_0_gram7_rightRows.map Grid.ofRows
private theorem box12268_0_gram7_right_eq : splitChild? row12268Orientation.signs box12268_0_gram5_right 0 0 6 11 (-155914676889769) true = box12268_0_gram7_right := by decide +kernel

private def box12268_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram7_left.bind (run row12268Orientation.signs 18 0x3241213042b932b843b6b4a6b37682b5b685b28564ba64b965b863b792b682b6b4a6b386))).map Grid.toRows)
private def box12268_0_gram8_run0 : Option (Grid 12) := box12268_0_gram8_run0Rows.map Grid.ofRows
private theorem box12268_0_gram8_run0_eq : (box12268_0_gram7_left.bind (run row12268Orientation.signs 18 0x3241213042b932b843b6b4a6b37682b5b685b28564ba64b965b863b792b682b6b4a6b386)) = box12268_0_gram8_run0 := by decide +kernel

private theorem box12268_0_gram8_run : box12268_0_gram7_left.bind (run row12268Orientation.signs 18 0x3241213042b932b843b6b4a6b37682b5b685b28564ba64b965b863b792b682b6b4a6b386) = box12268_0_gram8_run0 :=
  box12268_0_gram8_run0_eq

def box12268_0_gram8 : Tree 12 := .close 18 0x3241213042b932b843b6b4a6b37682b5b685b28564ba64b965b863b792b682b6b4a6b386
private theorem box12268_0_gram8_checked : box12268_0_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram8_run (by decide +kernel)

private def box12268_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram7_right.bind (run row12268Orientation.signs 3 0xa3b763b7a7b6))).map Grid.toRows)
private def box12268_0_gram9_run0 : Option (Grid 12) := box12268_0_gram9_run0Rows.map Grid.ofRows
private theorem box12268_0_gram9_run0_eq : (box12268_0_gram7_right.bind (run row12268Orientation.signs 3 0xa3b763b7a7b6)) = box12268_0_gram9_run0 := by decide +kernel

private theorem box12268_0_gram9_run : box12268_0_gram7_right.bind (run row12268Orientation.signs 3 0xa3b763b7a7b6) = box12268_0_gram9_run0 :=
  box12268_0_gram9_run0_eq

private def box12268_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram9_run0 0 0 6 8 (-37428308195352) false).map Grid.toRows)
private def box12268_0_gram9_left : Option (Grid 12) := box12268_0_gram9_leftRows.map Grid.ofRows
private theorem box12268_0_gram9_left_eq : splitChild? row12268Orientation.signs box12268_0_gram9_run0 0 0 6 8 (-37428308195352) false = box12268_0_gram9_left := by decide +kernel

private def box12268_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram9_run0 0 0 6 8 (-37428308195352) true).map Grid.toRows)
private def box12268_0_gram9_right : Option (Grid 12) := box12268_0_gram9_rightRows.map Grid.ofRows
private theorem box12268_0_gram9_right_eq : splitChild? row12268Orientation.signs box12268_0_gram9_run0 0 0 6 8 (-37428308195352) true = box12268_0_gram9_right := by decide +kernel

private def box12268_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram9_left.bind (run row12268Orientation.signs 29 0xb19782b5b28591a4a9b2213032109286328682b5b285b1a4a13221303210328682b5b2852130328682b5b285a38682b5b285617363b782b6b386))).map Grid.toRows)
private def box12268_0_gram10_run0 : Option (Grid 12) := box12268_0_gram10_run0Rows.map Grid.ofRows
private theorem box12268_0_gram10_run0_eq : (box12268_0_gram9_left.bind (run row12268Orientation.signs 29 0xb19782b5b28591a4a9b2213032109286328682b5b285b1a4a13221303210328682b5b2852130328682b5b285a38682b5b285617363b782b6b386)) = box12268_0_gram10_run0 := by decide +kernel

private theorem box12268_0_gram10_run : box12268_0_gram9_left.bind (run row12268Orientation.signs 29 0xb19782b5b28591a4a9b2213032109286328682b5b285b1a4a13221303210328682b5b2852130328682b5b285a38682b5b285617363b782b6b386) = box12268_0_gram10_run0 :=
  box12268_0_gram10_run0_eq

private def box12268_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram10_run0 0 0 6 11 (-132399137724724) false).map Grid.toRows)
private def box12268_0_gram10_left : Option (Grid 12) := box12268_0_gram10_leftRows.map Grid.ofRows
private theorem box12268_0_gram10_left_eq : splitChild? row12268Orientation.signs box12268_0_gram10_run0 0 0 6 11 (-132399137724724) false = box12268_0_gram10_left := by decide +kernel

private def box12268_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram10_run0 0 0 6 11 (-132399137724724) true).map Grid.toRows)
private def box12268_0_gram10_right : Option (Grid 12) := box12268_0_gram10_rightRows.map Grid.ofRows
private theorem box12268_0_gram10_right_eq : splitChild? row12268Orientation.signs box12268_0_gram10_run0 0 0 6 11 (-132399137724724) true = box12268_0_gram10_right := by decide +kernel

private def box12268_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram10_left.bind (run row12268Orientation.signs 14 0xa17661a4a1946173a9b291b2b13264ba64b963b7a7b692b6b386b286))).map Grid.toRows)
private def box12268_0_gram11_run0 : Option (Grid 12) := box12268_0_gram11_run0Rows.map Grid.ofRows
private theorem box12268_0_gram11_run0_eq : (box12268_0_gram10_left.bind (run row12268Orientation.signs 14 0xa17661a4a1946173a9b291b2b13264ba64b963b7a7b692b6b386b286)) = box12268_0_gram11_run0 := by decide +kernel

private theorem box12268_0_gram11_run : box12268_0_gram10_left.bind (run row12268Orientation.signs 14 0xa17661a4a1946173a9b291b2b13264ba64b963b7a7b692b6b386b286) = box12268_0_gram11_run0 :=
  box12268_0_gram11_run0_eq

def box12268_0_gram11 : Tree 12 := .close 14 0xa17661a4a1946173a9b291b2b13264ba64b963b7a7b692b6b386b286
private theorem box12268_0_gram11_checked : box12268_0_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram11_run (by decide +kernel)

private def box12268_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram10_right.bind (run row12268Orientation.signs 32 0x2196928682b5b28591a46194826391b2b192b132a13261329271a3212130321021969286328682b5b28591a4619491b27291927121303210b19792863286a17682b5b2856194917491b29271213072a8b19787a674a69286328682b5b28591a491b2a1323210a9b7a3b7b197a7b692b682b672b6b38691a491b2a13221303210))).map Grid.toRows)
private def box12268_0_gram12_run0 : Option (Grid 12) := box12268_0_gram12_run0Rows.map Grid.ofRows
private theorem box12268_0_gram12_run0_eq : (box12268_0_gram10_right.bind (run row12268Orientation.signs 32 0x2196928682b5b28591a46194826391b2b192b132a13261329271a3212130321021969286328682b5b28591a4619491b27291927121303210b19792863286a17682b5b2856194917491b29271213072a8b19787a674a69286328682b5b28591a491b2a1323210a9b7a3b7b197a7b692b682b672b6b38691a491b2a13221303210)) = box12268_0_gram12_run0 := by decide +kernel

private def box12268_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram12_run0.bind (run row12268Orientation.signs 32 0x2196928682b5b28591a46194826391b2b192b132a13261329271a3212130321021969286328682b5b28591a4619491b27291927121303210b19792863286a176))).map Grid.toRows)
private def box12268_0_gram12_run32 : Option (Grid 12) := box12268_0_gram12_run32Rows.map Grid.ofRows
private theorem box12268_0_gram12_run32_eq : (box12268_0_gram12_run0.bind (run row12268Orientation.signs 32 0x2196928682b5b28591a46194826391b2b192b132a13261329271a3212130321021969286328682b5b28591a4619491b27291927121303210b19792863286a176)) = box12268_0_gram12_run32 := by decide +kernel

private theorem box12268_0_gram12_run : box12268_0_gram10_right.bind (run row12268Orientation.signs 64 0x2196928682b5b28591a46194826391b2b192b132a13261329271a3212130321021969286328682b5b28591a4619491b27291927121303210b19792863286a17682b5b2856194917491b29271213072a8b19787a674a69286328682b5b28591a491b2a1323210a9b7a3b7b197a7b692b682b672b6b38691a491b2a13221303210) = box12268_0_gram12_run32 :=
  run_from_eq row12268Orientation.signs 32 32 0x2196928682b5b28591a46194826391b2b192b132a13261329271a3212130321021969286328682b5b28591a4619491b27291927121303210b19792863286a17682b5b2856194917491b29271213072a8b19787a674a69286328682b5b28591a491b2a1323210a9b7a3b7b197a7b692b682b672b6b38691a491b2a13221303210 box12268_0_gram12_run0_eq (box12268_0_gram12_run32_eq)

def box12268_0_gram12 : Tree 12 := .close 64 0x2196928682b5b28591a46194826391b2b192b132a13261329271a3212130321021969286328682b5b28591a4619491b27291927121303210b19792863286a17682b5b2856194917491b29271213072a8b19787a674a69286328682b5b28591a491b2a1323210a9b7a3b7b197a7b692b682b672b6b38691a491b2a13221303210
private theorem box12268_0_gram12_checked : box12268_0_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram12_run (by decide +kernel)

def box12268_0_gram10 : Tree 12 := .split 29 0xb19782b5b28591a4a9b2213032109286328682b5b285b1a4a13221303210328682b5b2852130328682b5b285a38682b5b285617363b782b6b386 6 11 (-132399137724724) box12268_0_gram11 box12268_0_gram12
private theorem box12268_0_gram10_checked : box12268_0_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box12268_0_gram10_run box12268_0_gram10_left_eq box12268_0_gram10_right_eq box12268_0_gram11_checked box12268_0_gram12_checked

private def box12268_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram9_right.bind (run row12268Orientation.signs 1 0xb286))).map Grid.toRows)
private def box12268_0_gram13_run0 : Option (Grid 12) := box12268_0_gram13_run0Rows.map Grid.ofRows
private theorem box12268_0_gram13_run0_eq : (box12268_0_gram9_right.bind (run row12268Orientation.signs 1 0xb286)) = box12268_0_gram13_run0 := by decide +kernel

private theorem box12268_0_gram13_run : box12268_0_gram9_right.bind (run row12268Orientation.signs 1 0xb286) = box12268_0_gram13_run0 :=
  box12268_0_gram13_run0_eq

private def box12268_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram13_run0 0 0 6 11 (-132399137724724) false).map Grid.toRows)
private def box12268_0_gram13_left : Option (Grid 12) := box12268_0_gram13_leftRows.map Grid.ofRows
private theorem box12268_0_gram13_left_eq : splitChild? row12268Orientation.signs box12268_0_gram13_run0 0 0 6 11 (-132399137724724) false = box12268_0_gram13_left := by decide +kernel

private def box12268_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram13_run0 0 0 6 11 (-132399137724724) true).map Grid.toRows)
private def box12268_0_gram13_right : Option (Grid 12) := box12268_0_gram13_rightRows.map Grid.ofRows
private theorem box12268_0_gram13_right_eq : splitChild? row12268Orientation.signs box12268_0_gram13_run0 0 0 6 11 (-132399137724724) true = box12268_0_gram13_right := by decide +kernel

private def box12268_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram13_left.bind (run row12268Orientation.signs 32 0x63416431432142a0613021304310321061ba60a8b19721963286a086a176a07682b5b2854375b1a491a461a4a9b26082a042a13260324031213054ba549743b6b4a674a64296a5869586b386a3865386a2863286b37682b5b285617364ba64b965b863b7a7b692b682b6b38682b5))).map Grid.toRows)
private def box12268_0_gram14_run0 : Option (Grid 12) := box12268_0_gram14_run0Rows.map Grid.ofRows
private theorem box12268_0_gram14_run0_eq : (box12268_0_gram13_left.bind (run row12268Orientation.signs 32 0x63416431432142a0613021304310321061ba60a8b19721963286a086a176a07682b5b2854375b1a491a461a4a9b26082a042a13260324031213054ba549743b6b4a674a64296a5869586b386a3865386a2863286b37682b5b285617364ba64b965b863b7a7b692b682b6b38682b5)) = box12268_0_gram14_run0 := by decide +kernel

private def box12268_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram14_run0.bind (run row12268Orientation.signs 23 0x63416431432142a0613021304310321061ba60a8b19721963286a086a176a07682b5b2854375b1a491a461a4a9b2))).map Grid.toRows)
private def box12268_0_gram14_run32 : Option (Grid 12) := box12268_0_gram14_run32Rows.map Grid.ofRows
private theorem box12268_0_gram14_run32_eq : (box12268_0_gram14_run0.bind (run row12268Orientation.signs 23 0x63416431432142a0613021304310321061ba60a8b19721963286a086a176a07682b5b2854375b1a491a461a4a9b2)) = box12268_0_gram14_run32 := by decide +kernel

private theorem box12268_0_gram14_run : box12268_0_gram13_left.bind (run row12268Orientation.signs 55 0x63416431432142a0613021304310321061ba60a8b19721963286a086a176a07682b5b2854375b1a491a461a4a9b26082a042a13260324031213054ba549743b6b4a674a64296a5869586b386a3865386a2863286b37682b5b285617364ba64b965b863b7a7b692b682b6b38682b5) = box12268_0_gram14_run32 :=
  run_from_eq row12268Orientation.signs 32 23 0x63416431432142a0613021304310321061ba60a8b19721963286a086a176a07682b5b2854375b1a491a461a4a9b26082a042a13260324031213054ba549743b6b4a674a64296a5869586b386a3865386a2863286b37682b5b285617364ba64b965b863b7a7b692b682b6b38682b5 box12268_0_gram14_run0_eq (box12268_0_gram14_run32_eq)

def box12268_0_gram14 : Tree 12 := .close 55 0x63416431432142a0613021304310321061ba60a8b19721963286a086a176a07682b5b2854375b1a491a461a4a9b26082a042a13260324031213054ba549743b6b4a674a64296a5869586b386a3865386a2863286b37682b5b285617364ba64b965b863b7a7b692b682b6b38682b5
private theorem box12268_0_gram14_checked : box12268_0_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram14_run (by decide +kernel)

private def box12268_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram13_right.bind (run row12268Orientation.signs 21 0x5086605250866052508660525086605250866052508660525086605250866052508674a665b8a9b7a7b6))).map Grid.toRows)
private def box12268_0_gram15_run0 : Option (Grid 12) := box12268_0_gram15_run0Rows.map Grid.ofRows
private theorem box12268_0_gram15_run0_eq : (box12268_0_gram13_right.bind (run row12268Orientation.signs 21 0x5086605250866052508660525086605250866052508660525086605250866052508674a665b8a9b7a7b6)) = box12268_0_gram15_run0 := by decide +kernel

private theorem box12268_0_gram15_run : box12268_0_gram13_right.bind (run row12268Orientation.signs 21 0x5086605250866052508660525086605250866052508660525086605250866052508674a665b8a9b7a7b6) = box12268_0_gram15_run0 :=
  box12268_0_gram15_run0_eq

private def box12268_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram15_run0 0 0 6 8 (-25519093134631) false).map Grid.toRows)
private def box12268_0_gram15_left : Option (Grid 12) := box12268_0_gram15_leftRows.map Grid.ofRows
private theorem box12268_0_gram15_left_eq : splitChild? row12268Orientation.signs box12268_0_gram15_run0 0 0 6 8 (-25519093134631) false = box12268_0_gram15_left := by decide +kernel

private def box12268_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram15_run0 0 0 6 8 (-25519093134631) true).map Grid.toRows)
private def box12268_0_gram15_right : Option (Grid 12) := box12268_0_gram15_rightRows.map Grid.ofRows
private theorem box12268_0_gram15_right_eq : splitChild? row12268Orientation.signs box12268_0_gram15_run0 0 0 6 8 (-25519093134631) true = box12268_0_gram15_right := by decide +kernel

private def box12268_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram15_left.bind (run row12268Orientation.signs 32 0xa172a14272914271726142a02130321061bab197b186a086a17691a461a4b18381a26082a142a132403142a0613021304296a386a28692863286a086a07643758265605254ba65b853b863b75497a8b6a5869586b38650866052))).map Grid.toRows)
private def box12268_0_gram16_run0 : Option (Grid 12) := box12268_0_gram16_run0Rows.map Grid.ofRows
private theorem box12268_0_gram16_run0_eq : (box12268_0_gram15_left.bind (run row12268Orientation.signs 32 0xa172a14272914271726142a02130321061bab197b186a086a17691a461a4b18381a26082a142a132403142a0613021304296a386a28692863286a086a07643758265605254ba65b853b863b75497a8b6a5869586b38650866052)) = box12268_0_gram16_run0 := by decide +kernel

private def box12268_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram16_run0.bind (run row12268Orientation.signs 13 0xa172a14272914271726142a02130321061bab197b186a086a176))).map Grid.toRows)
private def box12268_0_gram16_run32 : Option (Grid 12) := box12268_0_gram16_run32Rows.map Grid.ofRows
private theorem box12268_0_gram16_run32_eq : (box12268_0_gram16_run0.bind (run row12268Orientation.signs 13 0xa172a14272914271726142a02130321061bab197b186a086a176)) = box12268_0_gram16_run32 := by decide +kernel

private theorem box12268_0_gram16_run : box12268_0_gram15_left.bind (run row12268Orientation.signs 45 0xa172a14272914271726142a02130321061bab197b186a086a17691a461a4b18381a26082a142a132403142a0613021304296a386a28692863286a086a07643758265605254ba65b853b863b75497a8b6a5869586b38650866052) = box12268_0_gram16_run32 :=
  run_from_eq row12268Orientation.signs 32 13 0xa172a14272914271726142a02130321061bab197b186a086a17691a461a4b18381a26082a142a132403142a0613021304296a386a28692863286a086a07643758265605254ba65b853b863b75497a8b6a5869586b38650866052 box12268_0_gram16_run0_eq (box12268_0_gram16_run32_eq)

def box12268_0_gram16 : Tree 12 := .close 45 0xa172a14272914271726142a02130321061bab197b186a086a17691a461a4b18381a26082a142a132403142a0613021304296a386a28692863286a086a07643758265605254ba65b853b863b75497a8b6a5869586b38650866052
private theorem box12268_0_gram16_checked : box12268_0_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram16_run (by decide +kernel)

private def box12268_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram15_right.bind (run row12268Orientation.signs 32 0x71a27192a142729142719261726142a061302130321061983286a08691a481a26082a1324031213063b7a986b386a386a28632864375826565b8549863b75497a8b6849642969586b3869286a076))).map Grid.toRows)
private def box12268_0_gram17_run0 : Option (Grid 12) := box12268_0_gram17_run0Rows.map Grid.ofRows
private theorem box12268_0_gram17_run0_eq : (box12268_0_gram15_right.bind (run row12268Orientation.signs 32 0x71a27192a142729142719261726142a061302130321061983286a08691a481a26082a1324031213063b7a986b386a386a28632864375826565b8549863b75497a8b6849642969586b3869286a076)) = box12268_0_gram17_run0 := by decide +kernel

private def box12268_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram17_run0.bind (run row12268Orientation.signs 7 0x71a27192a1427291427192617261))).map Grid.toRows)
private def box12268_0_gram17_run32 : Option (Grid 12) := box12268_0_gram17_run32Rows.map Grid.ofRows
private theorem box12268_0_gram17_run32_eq : (box12268_0_gram17_run0.bind (run row12268Orientation.signs 7 0x71a27192a1427291427192617261)) = box12268_0_gram17_run32 := by decide +kernel

private theorem box12268_0_gram17_run : box12268_0_gram15_right.bind (run row12268Orientation.signs 39 0x71a27192a142729142719261726142a061302130321061983286a08691a481a26082a1324031213063b7a986b386a386a28632864375826565b8549863b75497a8b6849642969586b3869286a076) = box12268_0_gram17_run32 :=
  run_from_eq row12268Orientation.signs 32 7 0x71a27192a142729142719261726142a061302130321061983286a08691a481a26082a1324031213063b7a986b386a386a28632864375826565b8549863b75497a8b6849642969586b3869286a076 box12268_0_gram17_run0_eq (box12268_0_gram17_run32_eq)

def box12268_0_gram17 : Tree 12 := .close 39 0x71a27192a142729142719261726142a061302130321061983286a08691a481a26082a1324031213063b7a986b386a386a28632864375826565b8549863b75497a8b6849642969586b3869286a076
private theorem box12268_0_gram17_checked : box12268_0_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram17_run (by decide +kernel)

def box12268_0_gram15 : Tree 12 := .split 21 0x5086605250866052508660525086605250866052508660525086605250866052508674a665b8a9b7a7b6 6 8 (-25519093134631) box12268_0_gram16 box12268_0_gram17
private theorem box12268_0_gram15_checked : box12268_0_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box12268_0_gram15_run box12268_0_gram15_left_eq box12268_0_gram15_right_eq box12268_0_gram16_checked box12268_0_gram17_checked

def box12268_0_gram13 : Tree 12 := .split 1 0xb286 6 11 (-132399137724724) box12268_0_gram14 box12268_0_gram15
private theorem box12268_0_gram13_checked : box12268_0_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box12268_0_gram13_run box12268_0_gram13_left_eq box12268_0_gram13_right_eq box12268_0_gram14_checked box12268_0_gram15_checked

def box12268_0_gram9 : Tree 12 := .split 3 0xa3b763b7a7b6 6 8 (-37428308195352) box12268_0_gram10 box12268_0_gram13
private theorem box12268_0_gram9_checked : box12268_0_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_0_gram9_run box12268_0_gram9_left_eq box12268_0_gram9_right_eq box12268_0_gram10_checked box12268_0_gram13_checked

def box12268_0_gram7 : Tree 12 := .split 0 0x0 6 11 (-155914676889769) box12268_0_gram8 box12268_0_gram9
private theorem box12268_0_gram7_checked : box12268_0_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_0_gram7_run box12268_0_gram7_left_eq box12268_0_gram7_right_eq box12268_0_gram8_checked box12268_0_gram9_checked

def box12268_0_gram5 : Tree 12 := .split 3 0x64ba64b9b386 6 8 (-61246738316794) box12268_0_gram6 box12268_0_gram7
private theorem box12268_0_gram5_checked : box12268_0_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box12268_0_gram5_run box12268_0_gram5_left_eq box12268_0_gram5_right_eq box12268_0_gram6_checked box12268_0_gram7_checked

private theorem box12268_0_gram18_run : box12268_0_gram4_right.bind (run row12268Orientation.signs 0 0x0) = box12268_0_gram4_right :=
  run_from_zero row12268Orientation.signs 0 box12268_0_gram4_right

private def box12268_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram4_right 0 0 6 8 (-61246738316794) false).map Grid.toRows)
private def box12268_0_gram18_left : Option (Grid 12) := box12268_0_gram18_leftRows.map Grid.ofRows
private theorem box12268_0_gram18_left_eq : splitChild? row12268Orientation.signs box12268_0_gram4_right 0 0 6 8 (-61246738316794) false = box12268_0_gram18_left := by decide +kernel

private def box12268_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram4_right 0 0 6 8 (-61246738316794) true).map Grid.toRows)
private def box12268_0_gram18_right : Option (Grid 12) := box12268_0_gram18_rightRows.map Grid.ofRows
private theorem box12268_0_gram18_right_eq : splitChild? row12268Orientation.signs box12268_0_gram4_right 0 0 6 8 (-61246738316794) true = box12268_0_gram18_right := by decide +kernel

private theorem box12268_0_gram19_run : box12268_0_gram18_left.bind (run row12268Orientation.signs 0 0x0) = box12268_0_gram18_left :=
  run_from_zero row12268Orientation.signs 0 box12268_0_gram18_left

private def box12268_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram18_left 0 0 6 11 (-61246738316794) false).map Grid.toRows)
private def box12268_0_gram19_left : Option (Grid 12) := box12268_0_gram19_leftRows.map Grid.ofRows
private theorem box12268_0_gram19_left_eq : splitChild? row12268Orientation.signs box12268_0_gram18_left 0 0 6 11 (-61246738316794) false = box12268_0_gram19_left := by decide +kernel

private def box12268_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram18_left 0 0 6 11 (-61246738316794) true).map Grid.toRows)
private def box12268_0_gram19_right : Option (Grid 12) := box12268_0_gram19_rightRows.map Grid.ofRows
private theorem box12268_0_gram19_right_eq : splitChild? row12268Orientation.signs box12268_0_gram18_left 0 0 6 11 (-61246738316794) true = box12268_0_gram19_right := by decide +kernel

private def box12268_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram19_left.bind (run row12268Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12268_0_gram20_run0 : Option (Grid 12) := box12268_0_gram20_run0Rows.map Grid.ofRows
private theorem box12268_0_gram20_run0_eq : (box12268_0_gram19_left.bind (run row12268Orientation.signs 1 0xb386)) = box12268_0_gram20_run0 := by decide +kernel

private theorem box12268_0_gram20_run : box12268_0_gram19_left.bind (run row12268Orientation.signs 1 0xb386) = box12268_0_gram20_run0 :=
  box12268_0_gram20_run0_eq

private def box12268_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram20_run0 0 0 6 8 (-85065168438236) false).map Grid.toRows)
private def box12268_0_gram20_left : Option (Grid 12) := box12268_0_gram20_leftRows.map Grid.ofRows
private theorem box12268_0_gram20_left_eq : splitChild? row12268Orientation.signs box12268_0_gram20_run0 0 0 6 8 (-85065168438236) false = box12268_0_gram20_left := by decide +kernel

private def box12268_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram20_run0 0 0 6 8 (-85065168438236) true).map Grid.toRows)
private def box12268_0_gram20_right : Option (Grid 12) := box12268_0_gram20_rightRows.map Grid.ofRows
private theorem box12268_0_gram20_right_eq : splitChild? row12268Orientation.signs box12268_0_gram20_run0 0 0 6 8 (-85065168438236) true = box12268_0_gram20_right := by decide +kernel

private def box12268_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram20_left.bind (run row12268Orientation.signs 3 0xb386a3869286))).map Grid.toRows)
private def box12268_0_gram21_run0 : Option (Grid 12) := box12268_0_gram21_run0Rows.map Grid.ofRows
private theorem box12268_0_gram21_run0_eq : (box12268_0_gram20_left.bind (run row12268Orientation.signs 3 0xb386a3869286)) = box12268_0_gram21_run0 := by decide +kernel

private theorem box12268_0_gram21_run : box12268_0_gram20_left.bind (run row12268Orientation.signs 3 0xb386a3869286) = box12268_0_gram21_run0 :=
  box12268_0_gram21_run0_eq

private def box12268_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram21_run0 0 0 6 11 (-85065168438236) false).map Grid.toRows)
private def box12268_0_gram21_left : Option (Grid 12) := box12268_0_gram21_leftRows.map Grid.ofRows
private theorem box12268_0_gram21_left_eq : splitChild? row12268Orientation.signs box12268_0_gram21_run0 0 0 6 11 (-85065168438236) false = box12268_0_gram21_left := by decide +kernel

private def box12268_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram21_run0 0 0 6 11 (-85065168438236) true).map Grid.toRows)
private def box12268_0_gram21_right : Option (Grid 12) := box12268_0_gram21_rightRows.map Grid.ofRows
private theorem box12268_0_gram21_right_eq : splitChild? row12268Orientation.signs box12268_0_gram21_run0 0 0 6 11 (-85065168438236) true = box12268_0_gram21_right := by decide +kernel

private def box12268_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram21_left.bind (run row12268Orientation.signs 14 0x312032b8219772b697a67296a986928682b5b285a9b7a7b682b6b386))).map Grid.toRows)
private def box12268_0_gram22_run0 : Option (Grid 12) := box12268_0_gram22_run0Rows.map Grid.ofRows
private theorem box12268_0_gram22_run0_eq : (box12268_0_gram21_left.bind (run row12268Orientation.signs 14 0x312032b8219772b697a67296a986928682b5b285a9b7a7b682b6b386)) = box12268_0_gram22_run0 := by decide +kernel

private theorem box12268_0_gram22_run : box12268_0_gram21_left.bind (run row12268Orientation.signs 14 0x312032b8219772b697a67296a986928682b5b285a9b7a7b682b6b386) = box12268_0_gram22_run0 :=
  box12268_0_gram22_run0_eq

def box12268_0_gram22 : Tree 12 := .close 14 0x312032b8219772b697a67296a986928682b5b285a9b7a7b682b6b386
private theorem box12268_0_gram22_checked : box12268_0_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram22_run (by decide +kernel)

private def box12268_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram21_right.bind (run row12268Orientation.signs 25 0x312032a82197928682b5b28591a482a3a1322130321021977296928682b5b29591a4a9b6958665b8a9b7a3b7a8b6a7b692b6))).map Grid.toRows)
private def box12268_0_gram23_run0 : Option (Grid 12) := box12268_0_gram23_run0Rows.map Grid.ofRows
private theorem box12268_0_gram23_run0_eq : (box12268_0_gram21_right.bind (run row12268Orientation.signs 25 0x312032a82197928682b5b28591a482a3a1322130321021977296928682b5b29591a4a9b6958665b8a9b7a3b7a8b6a7b692b6)) = box12268_0_gram23_run0 := by decide +kernel

private theorem box12268_0_gram23_run : box12268_0_gram21_right.bind (run row12268Orientation.signs 25 0x312032a82197928682b5b28591a482a3a1322130321021977296928682b5b29591a4a9b6958665b8a9b7a3b7a8b6a7b692b6) = box12268_0_gram23_run0 :=
  box12268_0_gram23_run0_eq

def box12268_0_gram23 : Tree 12 := .close 25 0x312032a82197928682b5b28591a482a3a1322130321021977296928682b5b29591a4a9b6958665b8a9b7a3b7a8b6a7b692b6
private theorem box12268_0_gram23_checked : box12268_0_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram23_run (by decide +kernel)

def box12268_0_gram21 : Tree 12 := .split 3 0xb386a3869286 6 11 (-85065168438236) box12268_0_gram22 box12268_0_gram23
private theorem box12268_0_gram21_checked : box12268_0_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box12268_0_gram21_run box12268_0_gram21_left_eq box12268_0_gram21_right_eq box12268_0_gram22_checked box12268_0_gram23_checked

private theorem box12268_0_gram24_run : box12268_0_gram20_right.bind (run row12268Orientation.signs 0 0x0) = box12268_0_gram20_right :=
  run_from_zero row12268Orientation.signs 0 box12268_0_gram20_right

private def box12268_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram20_right 0 0 6 11 (-85065168438236) false).map Grid.toRows)
private def box12268_0_gram24_left : Option (Grid 12) := box12268_0_gram24_leftRows.map Grid.ofRows
private theorem box12268_0_gram24_left_eq : splitChild? row12268Orientation.signs box12268_0_gram20_right 0 0 6 11 (-85065168438236) false = box12268_0_gram24_left := by decide +kernel

private def box12268_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram20_right 0 0 6 11 (-85065168438236) true).map Grid.toRows)
private def box12268_0_gram24_right : Option (Grid 12) := box12268_0_gram24_rightRows.map Grid.ofRows
private theorem box12268_0_gram24_right_eq : splitChild? row12268Orientation.signs box12268_0_gram20_right 0 0 6 11 (-85065168438236) true = box12268_0_gram24_right := by decide +kernel

private def box12268_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram24_left.bind (run row12268Orientation.signs 16 0x82b5b296928682b5b2969286937591a497a6a986958665b8a9b763b7a7b6b386))).map Grid.toRows)
private def box12268_0_gram25_run0 : Option (Grid 12) := box12268_0_gram25_run0Rows.map Grid.ofRows
private theorem box12268_0_gram25_run0_eq : (box12268_0_gram24_left.bind (run row12268Orientation.signs 16 0x82b5b296928682b5b2969286937591a497a6a986958665b8a9b763b7a7b6b386)) = box12268_0_gram25_run0 := by decide +kernel

private theorem box12268_0_gram25_run : box12268_0_gram24_left.bind (run row12268Orientation.signs 16 0x82b5b296928682b5b2969286937591a497a6a986958665b8a9b763b7a7b6b386) = box12268_0_gram25_run0 :=
  box12268_0_gram25_run0_eq

private def box12268_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram25_run0 0 0 6 8 (-73155953377515) false).map Grid.toRows)
private def box12268_0_gram25_left : Option (Grid 12) := box12268_0_gram25_leftRows.map Grid.ofRows
private theorem box12268_0_gram25_left_eq : splitChild? row12268Orientation.signs box12268_0_gram25_run0 0 0 6 8 (-73155953377515) false = box12268_0_gram25_left := by decide +kernel

private def box12268_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram25_run0 0 0 6 8 (-73155953377515) true).map Grid.toRows)
private def box12268_0_gram25_right : Option (Grid 12) := box12268_0_gram25_rightRows.map Grid.ofRows
private theorem box12268_0_gram25_right_eq : splitChild? row12268Orientation.signs box12268_0_gram25_run0 0 0 6 8 (-73155953377515) true = box12268_0_gram25_right := by decide +kernel

private def box12268_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram25_left.bind (run row12268Orientation.signs 23 0xa17661a4a194918381736173a1322130321064b964a9a3b763b7219797a687a67296b986a986b386a38693869286))).map Grid.toRows)
private def box12268_0_gram26_run0 : Option (Grid 12) := box12268_0_gram26_run0Rows.map Grid.ofRows
private theorem box12268_0_gram26_run0_eq : (box12268_0_gram25_left.bind (run row12268Orientation.signs 23 0xa17661a4a194918381736173a1322130321064b964a9a3b763b7219797a687a67296b986a986b386a38693869286)) = box12268_0_gram26_run0 := by decide +kernel

private theorem box12268_0_gram26_run : box12268_0_gram25_left.bind (run row12268Orientation.signs 23 0xa17661a4a194918381736173a1322130321064b964a9a3b763b7219797a687a67296b986a986b386a38693869286) = box12268_0_gram26_run0 :=
  box12268_0_gram26_run0_eq

def box12268_0_gram26 : Tree 12 := .close 23 0xa17661a4a194918381736173a1322130321064b964a9a3b763b7219797a687a67296b986a986b386a38693869286
private theorem box12268_0_gram26_checked : box12268_0_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram26_run (by decide +kernel)

private def box12268_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram25_right.bind (run row12268Orientation.signs 19 0x321021b9b197b296928632868265b1a491a4a194a132213065b8a3b7b986a986b386a3863286))).map Grid.toRows)
private def box12268_0_gram27_run0 : Option (Grid 12) := box12268_0_gram27_run0Rows.map Grid.ofRows
private theorem box12268_0_gram27_run0_eq : (box12268_0_gram25_right.bind (run row12268Orientation.signs 19 0x321021b9b197b296928632868265b1a491a4a194a132213065b8a3b7b986a986b386a3863286)) = box12268_0_gram27_run0 := by decide +kernel

private theorem box12268_0_gram27_run : box12268_0_gram25_right.bind (run row12268Orientation.signs 19 0x321021b9b197b296928632868265b1a491a4a194a132213065b8a3b7b986a986b386a3863286) = box12268_0_gram27_run0 :=
  box12268_0_gram27_run0_eq

def box12268_0_gram27 : Tree 12 := .close 19 0x321021b9b197b296928632868265b1a491a4a194a132213065b8a3b7b986a986b386a3863286
private theorem box12268_0_gram27_checked : box12268_0_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram27_run (by decide +kernel)

def box12268_0_gram25 : Tree 12 := .split 16 0x82b5b296928682b5b2969286937591a497a6a986958665b8a9b763b7a7b6b386 6 8 (-73155953377515) box12268_0_gram26 box12268_0_gram27
private theorem box12268_0_gram25_checked : box12268_0_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_0_gram25_run box12268_0_gram25_left_eq box12268_0_gram25_right_eq box12268_0_gram26_checked box12268_0_gram27_checked

private def box12268_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram24_right.bind (run row12268Orientation.signs 6 0x91a4a98665b8a9b7a8b6a7b6))).map Grid.toRows)
private def box12268_0_gram28_run0 : Option (Grid 12) := box12268_0_gram28_run0Rows.map Grid.ofRows
private theorem box12268_0_gram28_run0_eq : (box12268_0_gram24_right.bind (run row12268Orientation.signs 6 0x91a4a98665b8a9b7a8b6a7b6)) = box12268_0_gram28_run0 := by decide +kernel

private theorem box12268_0_gram28_run : box12268_0_gram24_right.bind (run row12268Orientation.signs 6 0x91a4a98665b8a9b7a8b6a7b6) = box12268_0_gram28_run0 :=
  box12268_0_gram28_run0_eq

private def box12268_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram28_run0 0 0 6 8 (-73155953377515) false).map Grid.toRows)
private def box12268_0_gram28_left : Option (Grid 12) := box12268_0_gram28_leftRows.map Grid.ofRows
private theorem box12268_0_gram28_left_eq : splitChild? row12268Orientation.signs box12268_0_gram28_run0 0 0 6 8 (-73155953377515) false = box12268_0_gram28_left := by decide +kernel

private def box12268_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram28_run0 0 0 6 8 (-73155953377515) true).map Grid.toRows)
private def box12268_0_gram28_right : Option (Grid 12) := box12268_0_gram28_rightRows.map Grid.ofRows
private theorem box12268_0_gram28_right_eq : splitChild? row12268Orientation.signs box12268_0_gram28_run0 0 0 6 8 (-73155953377515) true = box12268_0_gram28_right := by decide +kernel

private def box12268_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram28_left.bind (run row12268Orientation.signs 9 0x63526532321065b863b72197729692868265))).map Grid.toRows)
private def box12268_0_gram29_run0 : Option (Grid 12) := box12268_0_gram29_run0Rows.map Grid.ofRows
private theorem box12268_0_gram29_run0_eq : (box12268_0_gram28_left.bind (run row12268Orientation.signs 9 0x63526532321065b863b72197729692868265)) = box12268_0_gram29_run0 := by decide +kernel

private theorem box12268_0_gram29_run : box12268_0_gram28_left.bind (run row12268Orientation.signs 9 0x63526532321065b863b72197729692868265) = box12268_0_gram29_run0 :=
  box12268_0_gram29_run0_eq

def box12268_0_gram29 : Tree 12 := .close 9 0x63526532321065b863b72197729692868265
private theorem box12268_0_gram29_checked : box12268_0_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram29_run (by decide +kernel)

private def box12268_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram28_right.bind (run row12268Orientation.signs 18 0x21979286826591a4a194a1322130321065b832a8a3b72197a8b697a67296a98692868265))).map Grid.toRows)
private def box12268_0_gram30_run0 : Option (Grid 12) := box12268_0_gram30_run0Rows.map Grid.ofRows
private theorem box12268_0_gram30_run0_eq : (box12268_0_gram28_right.bind (run row12268Orientation.signs 18 0x21979286826591a4a194a1322130321065b832a8a3b72197a8b697a67296a98692868265)) = box12268_0_gram30_run0 := by decide +kernel

private theorem box12268_0_gram30_run : box12268_0_gram28_right.bind (run row12268Orientation.signs 18 0x21979286826591a4a194a1322130321065b832a8a3b72197a8b697a67296a98692868265) = box12268_0_gram30_run0 :=
  box12268_0_gram30_run0_eq

def box12268_0_gram30 : Tree 12 := .close 18 0x21979286826591a4a194a1322130321065b832a8a3b72197a8b697a67296a98692868265
private theorem box12268_0_gram30_checked : box12268_0_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram30_run (by decide +kernel)

def box12268_0_gram28 : Tree 12 := .split 6 0x91a4a98665b8a9b7a8b6a7b6 6 8 (-73155953377515) box12268_0_gram29 box12268_0_gram30
private theorem box12268_0_gram28_checked : box12268_0_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box12268_0_gram28_run box12268_0_gram28_left_eq box12268_0_gram28_right_eq box12268_0_gram29_checked box12268_0_gram30_checked

def box12268_0_gram24 : Tree 12 := .split 0 0x0 6 11 (-85065168438236) box12268_0_gram25 box12268_0_gram28
private theorem box12268_0_gram24_checked : box12268_0_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box12268_0_gram24_run box12268_0_gram24_left_eq box12268_0_gram24_right_eq box12268_0_gram25_checked box12268_0_gram28_checked

def box12268_0_gram20 : Tree 12 := .split 1 0xb386 6 8 (-85065168438236) box12268_0_gram21 box12268_0_gram24
private theorem box12268_0_gram20_checked : box12268_0_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box12268_0_gram20_run box12268_0_gram20_left_eq box12268_0_gram20_right_eq box12268_0_gram21_checked box12268_0_gram24_checked

private def box12268_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram19_right.bind (run row12268Orientation.signs 32 0x312032a8219772b6b296a296928682b5b28591a482a3a13292712130321032a882b5b28591a4a19482a32130321032a8a3b7a8b6a7b67296b3862130321032a8a3b7b6a7a9b6a8b6a7b672b697a6b386928682b5b2a5213032a8a3b7b6a7a9b6a8b6a7b6a5b6b38682b5b2a5b6a765a7a7b6b6a7a7b6a5b6b6a765a7a7b6b6a7a7b665b8a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_0_gram31_run0 : Option (Grid 12) := box12268_0_gram31_run0Rows.map Grid.ofRows
private theorem box12268_0_gram31_run0_eq : (box12268_0_gram19_right.bind (run row12268Orientation.signs 32 0x312032a8219772b6b296a296928682b5b28591a482a3a13292712130321032a882b5b28591a4a19482a32130321032a8a3b7a8b6a7b67296b3862130321032a8a3b7b6a7a9b6a8b6a7b672b697a6b386928682b5b2a5213032a8a3b7b6a7a9b6a8b6a7b6a5b6b38682b5b2a5b6a765a7a7b6b6a7a7b6a5b6b6a765a7a7b6b6a7a7b665b8a9b7b6a7a7b6)) = box12268_0_gram31_run0 := by decide +kernel

private def box12268_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram31_run0.bind (run row12268Orientation.signs 32 0x312032a8219772b6b296a296928682b5b28591a482a3a13292712130321032a882b5b28591a4a19482a32130321032a8a3b7a8b6a7b67296b3862130321032a8a3b7b6a7a9b6a8b6a7b6))).map Grid.toRows)
private def box12268_0_gram31_run32 : Option (Grid 12) := box12268_0_gram31_run32Rows.map Grid.ofRows
private theorem box12268_0_gram31_run32_eq : (box12268_0_gram31_run0.bind (run row12268Orientation.signs 32 0x312032a8219772b6b296a296928682b5b28591a482a3a13292712130321032a882b5b28591a4a19482a32130321032a8a3b7a8b6a7b67296b3862130321032a8a3b7b6a7a9b6a8b6a7b6)) = box12268_0_gram31_run32 := by decide +kernel

private def box12268_0_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram31_run32.bind (run row12268Orientation.signs 5 0x312032a8219772b6b296))).map Grid.toRows)
private def box12268_0_gram31_run64 : Option (Grid 12) := box12268_0_gram31_run64Rows.map Grid.ofRows
private theorem box12268_0_gram31_run64_eq : (box12268_0_gram31_run32.bind (run row12268Orientation.signs 5 0x312032a8219772b6b296)) = box12268_0_gram31_run64 := by decide +kernel

private theorem box12268_0_gram31_run : box12268_0_gram19_right.bind (run row12268Orientation.signs 69 0x312032a8219772b6b296a296928682b5b28591a482a3a13292712130321032a882b5b28591a4a19482a32130321032a8a3b7a8b6a7b67296b3862130321032a8a3b7b6a7a9b6a8b6a7b672b697a6b386928682b5b2a5213032a8a3b7b6a7a9b6a8b6a7b6a5b6b38682b5b2a5b6a765a7a7b6b6a7a7b6a5b6b6a765a7a7b6b6a7a7b665b8a9b7b6a7a7b6) = box12268_0_gram31_run64 :=
  run_from_eq row12268Orientation.signs 32 37 0x312032a8219772b6b296a296928682b5b28591a482a3a13292712130321032a882b5b28591a4a19482a32130321032a8a3b7a8b6a7b67296b3862130321032a8a3b7b6a7a9b6a8b6a7b672b697a6b386928682b5b2a5213032a8a3b7b6a7a9b6a8b6a7b6a5b6b38682b5b2a5b6a765a7a7b6b6a7a7b6a5b6b6a765a7a7b6b6a7a7b665b8a9b7b6a7a7b6 box12268_0_gram31_run0_eq (run_from_eq row12268Orientation.signs 32 5 0x312032a8219772b6b296a296928682b5b28591a482a3a13292712130321032a882b5b28591a4a19482a32130321032a8a3b7a8b6a7b67296b3862130321032a8a3b7b6a7a9b6a8b6a7b6 box12268_0_gram31_run32_eq (box12268_0_gram31_run64_eq))

def box12268_0_gram31 : Tree 12 := .close 69 0x312032a8219772b6b296a296928682b5b28591a482a3a13292712130321032a882b5b28591a4a19482a32130321032a8a3b7a8b6a7b67296b3862130321032a8a3b7b6a7a9b6a8b6a7b672b697a6b386928682b5b2a5213032a8a3b7b6a7a9b6a8b6a7b6a5b6b38682b5b2a5b6a765a7a7b6b6a7a7b6a5b6b6a765a7a7b6b6a7a7b665b8a9b7b6a7a7b6
private theorem box12268_0_gram31_checked : box12268_0_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram31_run (by decide +kernel)

def box12268_0_gram19 : Tree 12 := .split 0 0x0 6 11 (-61246738316794) box12268_0_gram20 box12268_0_gram31
private theorem box12268_0_gram19_checked : box12268_0_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box12268_0_gram19_run box12268_0_gram19_left_eq box12268_0_gram19_right_eq box12268_0_gram20_checked box12268_0_gram31_checked

private theorem box12268_0_gram32_run : box12268_0_gram18_right.bind (run row12268Orientation.signs 0 0x0) = box12268_0_gram18_right :=
  run_from_zero row12268Orientation.signs 0 box12268_0_gram18_right

private def box12268_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram18_right 0 0 6 11 (-61246738316794) false).map Grid.toRows)
private def box12268_0_gram32_left : Option (Grid 12) := box12268_0_gram32_leftRows.map Grid.ofRows
private theorem box12268_0_gram32_left_eq : splitChild? row12268Orientation.signs box12268_0_gram18_right 0 0 6 11 (-61246738316794) false = box12268_0_gram32_left := by decide +kernel

private def box12268_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram18_right 0 0 6 11 (-61246738316794) true).map Grid.toRows)
private def box12268_0_gram32_right : Option (Grid 12) := box12268_0_gram32_rightRows.map Grid.ofRows
private theorem box12268_0_gram32_right_eq : splitChild? row12268Orientation.signs box12268_0_gram18_right 0 0 6 11 (-61246738316794) true = box12268_0_gram32_right := by decide +kernel

private def box12268_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram32_left.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_0_gram33_run0 : Option (Grid 12) := box12268_0_gram33_run0Rows.map Grid.ofRows
private theorem box12268_0_gram33_run0_eq : (box12268_0_gram32_left.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_0_gram33_run0 := by decide +kernel

private theorem box12268_0_gram33_run : box12268_0_gram32_left.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_0_gram33_run0 :=
  box12268_0_gram33_run0_eq

private def box12268_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram33_run0 0 0 6 8 (-37428308195352) false).map Grid.toRows)
private def box12268_0_gram33_left : Option (Grid 12) := box12268_0_gram33_leftRows.map Grid.ofRows
private theorem box12268_0_gram33_left_eq : splitChild? row12268Orientation.signs box12268_0_gram33_run0 0 0 6 8 (-37428308195352) false = box12268_0_gram33_left := by decide +kernel

private def box12268_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram33_run0 0 0 6 8 (-37428308195352) true).map Grid.toRows)
private def box12268_0_gram33_right : Option (Grid 12) := box12268_0_gram33_rightRows.map Grid.ofRows
private theorem box12268_0_gram33_right_eq : splitChild? row12268Orientation.signs box12268_0_gram33_run0 0 0 6 8 (-37428308195352) true = box12268_0_gram33_right := by decide +kernel

private def box12268_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram33_left.bind (run row12268Orientation.signs 5 0xa58665b863b7a986b386))).map Grid.toRows)
private def box12268_0_gram34_run0 : Option (Grid 12) := box12268_0_gram34_run0Rows.map Grid.ofRows
private theorem box12268_0_gram34_run0_eq : (box12268_0_gram33_left.bind (run row12268Orientation.signs 5 0xa58665b863b7a986b386)) = box12268_0_gram34_run0 := by decide +kernel

private theorem box12268_0_gram34_run : box12268_0_gram33_left.bind (run row12268Orientation.signs 5 0xa58665b863b7a986b386) = box12268_0_gram34_run0 :=
  box12268_0_gram34_run0_eq

private def box12268_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram34_run0 0 0 6 11 (-85065168438236) false).map Grid.toRows)
private def box12268_0_gram34_left : Option (Grid 12) := box12268_0_gram34_leftRows.map Grid.ofRows
private theorem box12268_0_gram34_left_eq : splitChild? row12268Orientation.signs box12268_0_gram34_run0 0 0 6 11 (-85065168438236) false = box12268_0_gram34_left := by decide +kernel

private def box12268_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram34_run0 0 0 6 11 (-85065168438236) true).map Grid.toRows)
private def box12268_0_gram34_right : Option (Grid 12) := box12268_0_gram34_rightRows.map Grid.ofRows
private theorem box12268_0_gram34_right_eq : splitChild? row12268Orientation.signs box12268_0_gram34_run0 0 0 6 11 (-85065168438236) true = box12268_0_gram34_right := by decide +kernel

private def box12268_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram34_left.bind (run row12268Orientation.signs 5 0xa9b6a9b763b7a7b6b386))).map Grid.toRows)
private def box12268_0_gram35_run0 : Option (Grid 12) := box12268_0_gram35_run0Rows.map Grid.ofRows
private theorem box12268_0_gram35_run0_eq : (box12268_0_gram34_left.bind (run row12268Orientation.signs 5 0xa9b6a9b763b7a7b6b386)) = box12268_0_gram35_run0 := by decide +kernel

private theorem box12268_0_gram35_run : box12268_0_gram34_left.bind (run row12268Orientation.signs 5 0xa9b6a9b763b7a7b6b386) = box12268_0_gram35_run0 :=
  box12268_0_gram35_run0_eq

private def box12268_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram35_run0 0 0 6 8 (-49337523256073) false).map Grid.toRows)
private def box12268_0_gram35_left : Option (Grid 12) := box12268_0_gram35_leftRows.map Grid.ofRows
private theorem box12268_0_gram35_left_eq : splitChild? row12268Orientation.signs box12268_0_gram35_run0 0 0 6 8 (-49337523256073) false = box12268_0_gram35_left := by decide +kernel

private def box12268_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram35_run0 0 0 6 8 (-49337523256073) true).map Grid.toRows)
private def box12268_0_gram35_right : Option (Grid 12) := box12268_0_gram35_rightRows.map Grid.ofRows
private theorem box12268_0_gram35_right_eq : splitChild? row12268Orientation.signs box12268_0_gram35_run0 0 0 6 8 (-49337523256073) true = box12268_0_gram35_right := by decide +kernel

private def box12268_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram35_left.bind (run row12268Orientation.signs 14 0x86535362635265323210219772969286826591a4a19465b897a6a986))).map Grid.toRows)
private def box12268_0_gram36_run0 : Option (Grid 12) := box12268_0_gram36_run0Rows.map Grid.ofRows
private theorem box12268_0_gram36_run0_eq : (box12268_0_gram35_left.bind (run row12268Orientation.signs 14 0x86535362635265323210219772969286826591a4a19465b897a6a986)) = box12268_0_gram36_run0 := by decide +kernel

private theorem box12268_0_gram36_run : box12268_0_gram35_left.bind (run row12268Orientation.signs 14 0x86535362635265323210219772969286826591a4a19465b897a6a986) = box12268_0_gram36_run0 :=
  box12268_0_gram36_run0_eq

def box12268_0_gram36 : Tree 12 := .close 14 0x86535362635265323210219772969286826591a4a19465b897a6a986
private theorem box12268_0_gram36_checked : box12268_0_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram36_run (by decide +kernel)

private def box12268_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram35_right.bind (run row12268Orientation.signs 16 0xa19491a29172a1322130a986a28692863286826591a4a19465b8a3b7b386a386))).map Grid.toRows)
private def box12268_0_gram37_run0 : Option (Grid 12) := box12268_0_gram37_run0Rows.map Grid.ofRows
private theorem box12268_0_gram37_run0_eq : (box12268_0_gram35_right.bind (run row12268Orientation.signs 16 0xa19491a29172a1322130a986a28692863286826591a4a19465b8a3b7b386a386)) = box12268_0_gram37_run0 := by decide +kernel

private theorem box12268_0_gram37_run : box12268_0_gram35_right.bind (run row12268Orientation.signs 16 0xa19491a29172a1322130a986a28692863286826591a4a19465b8a3b7b386a386) = box12268_0_gram37_run0 :=
  box12268_0_gram37_run0_eq

def box12268_0_gram37 : Tree 12 := .close 16 0xa19491a29172a1322130a986a28692863286826591a4a19465b8a3b7b386a386
private theorem box12268_0_gram37_checked : box12268_0_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram37_run (by decide +kernel)

def box12268_0_gram35 : Tree 12 := .split 5 0xa9b6a9b763b7a7b6b386 6 8 (-49337523256073) box12268_0_gram36 box12268_0_gram37
private theorem box12268_0_gram35_checked : box12268_0_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box12268_0_gram35_run box12268_0_gram35_left_eq box12268_0_gram35_right_eq box12268_0_gram36_checked box12268_0_gram37_checked

private def box12268_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram34_right.bind (run row12268Orientation.signs 28 0x9652653292719721213032102197729691a4a1322130321032a897a6a375213032a8a9b6a5869586a2869286a375826565b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_0_gram38_run0 : Option (Grid 12) := box12268_0_gram38_run0Rows.map Grid.ofRows
private theorem box12268_0_gram38_run0_eq : (box12268_0_gram34_right.bind (run row12268Orientation.signs 28 0x9652653292719721213032102197729691a4a1322130321032a897a6a375213032a8a9b6a5869586a2869286a375826565b8a9b7a3b7a7b6)) = box12268_0_gram38_run0 := by decide +kernel

private theorem box12268_0_gram38_run : box12268_0_gram34_right.bind (run row12268Orientation.signs 28 0x9652653292719721213032102197729691a4a1322130321032a897a6a375213032a8a9b6a5869586a2869286a375826565b8a9b7a3b7a7b6) = box12268_0_gram38_run0 :=
  box12268_0_gram38_run0_eq

def box12268_0_gram38 : Tree 12 := .close 28 0x9652653292719721213032102197729691a4a1322130321032a897a6a375213032a8a9b6a5869586a2869286a375826565b8a9b7a3b7a7b6
private theorem box12268_0_gram38_checked : box12268_0_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram38_run (by decide +kernel)

def box12268_0_gram34 : Tree 12 := .split 5 0xa58665b863b7a986b386 6 11 (-85065168438236) box12268_0_gram35 box12268_0_gram38
private theorem box12268_0_gram34_checked : box12268_0_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box12268_0_gram34_run box12268_0_gram34_left_eq box12268_0_gram34_right_eq box12268_0_gram35_checked box12268_0_gram38_checked

private def box12268_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram33_right.bind (run row12268Orientation.signs 4 0xa58665b887a6a986))).map Grid.toRows)
private def box12268_0_gram39_run0 : Option (Grid 12) := box12268_0_gram39_run0Rows.map Grid.ofRows
private theorem box12268_0_gram39_run0_eq : (box12268_0_gram33_right.bind (run row12268Orientation.signs 4 0xa58665b887a6a986)) = box12268_0_gram39_run0 := by decide +kernel

private theorem box12268_0_gram39_run : box12268_0_gram33_right.bind (run row12268Orientation.signs 4 0xa58665b887a6a986) = box12268_0_gram39_run0 :=
  box12268_0_gram39_run0_eq

private def box12268_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram39_run0 0 0 6 11 (-85065168438236) false).map Grid.toRows)
private def box12268_0_gram39_left : Option (Grid 12) := box12268_0_gram39_leftRows.map Grid.ofRows
private theorem box12268_0_gram39_left_eq : splitChild? row12268Orientation.signs box12268_0_gram39_run0 0 0 6 11 (-85065168438236) false = box12268_0_gram39_left := by decide +kernel

private def box12268_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram39_run0 0 0 6 11 (-85065168438236) true).map Grid.toRows)
private def box12268_0_gram39_right : Option (Grid 12) := box12268_0_gram39_rightRows.map Grid.ofRows
private theorem box12268_0_gram39_right_eq : splitChild? row12268Orientation.signs box12268_0_gram39_run0 0 0 6 11 (-85065168438236) true = box12268_0_gram39_right := by decide +kernel

private def box12268_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram39_left.bind (run row12268Orientation.signs 32 0x61a4a194918364816180816061ba81b9b197a1969375b1a491a461a460526130a12097a6a0865086a076a1946082a9b69586826564b965b8a9b763b7a8b6a7b6))).map Grid.toRows)
private def box12268_0_gram40_run0 : Option (Grid 12) := box12268_0_gram40_run0Rows.map Grid.ofRows
private theorem box12268_0_gram40_run0_eq : (box12268_0_gram39_left.bind (run row12268Orientation.signs 32 0x61a4a194918364816180816061ba81b9b197a1969375b1a491a461a460526130a12097a6a0865086a076a1946082a9b69586826564b965b8a9b763b7a8b6a7b6)) = box12268_0_gram40_run0 := by decide +kernel

private theorem box12268_0_gram40_run : box12268_0_gram39_left.bind (run row12268Orientation.signs 32 0x61a4a194918364816180816061ba81b9b197a1969375b1a491a461a460526130a12097a6a0865086a076a1946082a9b69586826564b965b8a9b763b7a8b6a7b6) = box12268_0_gram40_run0 :=
  box12268_0_gram40_run0_eq

def box12268_0_gram40 : Tree 12 := .close 32 0x61a4a194918364816180816061ba81b9b197a1969375b1a491a461a460526130a12097a6a0865086a076a1946082a9b69586826564b965b8a9b763b7a8b6a7b6
private theorem box12268_0_gram40_checked : box12268_0_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram40_run (by decide +kernel)

private def box12268_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram39_right.bind (run row12268Orientation.signs 32 0x217661a4a194a183718391b281a272919271a32121306120321081b932a8b198b19797a6a37591a4a194b18381a2a1826082213064a932a8a9b672b6a586b286a286b285a375826564b965b8a9b7a3b7b387a7b687b6b986))).map Grid.toRows)
private def box12268_0_gram41_run0 : Option (Grid 12) := box12268_0_gram41_run0Rows.map Grid.ofRows
private theorem box12268_0_gram41_run0_eq : (box12268_0_gram39_right.bind (run row12268Orientation.signs 32 0x217661a4a194a183718391b281a272919271a32121306120321081b932a8b198b19797a6a37591a4a194b18381a2a1826082213064a932a8a9b672b6a586b286a286b285a375826564b965b8a9b7a3b7b387a7b687b6b986)) = box12268_0_gram41_run0 := by decide +kernel

private def box12268_0_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram41_run0.bind (run row12268Orientation.signs 12 0x217661a4a194a183718391b281a272919271a32121306120))).map Grid.toRows)
private def box12268_0_gram41_run32 : Option (Grid 12) := box12268_0_gram41_run32Rows.map Grid.ofRows
private theorem box12268_0_gram41_run32_eq : (box12268_0_gram41_run0.bind (run row12268Orientation.signs 12 0x217661a4a194a183718391b281a272919271a32121306120)) = box12268_0_gram41_run32 := by decide +kernel

private theorem box12268_0_gram41_run : box12268_0_gram39_right.bind (run row12268Orientation.signs 44 0x217661a4a194a183718391b281a272919271a32121306120321081b932a8b198b19797a6a37591a4a194b18381a2a1826082213064a932a8a9b672b6a586b286a286b285a375826564b965b8a9b7a3b7b387a7b687b6b986) = box12268_0_gram41_run32 :=
  run_from_eq row12268Orientation.signs 32 12 0x217661a4a194a183718391b281a272919271a32121306120321081b932a8b198b19797a6a37591a4a194b18381a2a1826082213064a932a8a9b672b6a586b286a286b285a375826564b965b8a9b7a3b7b387a7b687b6b986 box12268_0_gram41_run0_eq (box12268_0_gram41_run32_eq)

def box12268_0_gram41 : Tree 12 := .close 44 0x217661a4a194a183718391b281a272919271a32121306120321081b932a8b198b19797a6a37591a4a194b18381a2a1826082213064a932a8a9b672b6a586b286a286b285a375826564b965b8a9b7a3b7b387a7b687b6b986
private theorem box12268_0_gram41_checked : box12268_0_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram41_run (by decide +kernel)

def box12268_0_gram39 : Tree 12 := .split 4 0xa58665b887a6a986 6 11 (-85065168438236) box12268_0_gram40 box12268_0_gram41
private theorem box12268_0_gram39_checked : box12268_0_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram33_right = true :=
  Tree.checkToFrom_split_eq box12268_0_gram39_run box12268_0_gram39_left_eq box12268_0_gram39_right_eq box12268_0_gram40_checked box12268_0_gram41_checked

def box12268_0_gram33 : Tree 12 := .split 1 0xa7b6 6 8 (-37428308195352) box12268_0_gram34 box12268_0_gram39
private theorem box12268_0_gram33_checked : box12268_0_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box12268_0_gram33_run box12268_0_gram33_left_eq box12268_0_gram33_right_eq box12268_0_gram34_checked box12268_0_gram39_checked

private def box12268_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram32_right.bind (run row12268Orientation.signs 26 0x219792b672b6b286b28591a482a3a1322130321032a8a3758265213065b832a8a3b7b6a7a9b6a7b6a5b6826565b8a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_0_gram42_run0 : Option (Grid 12) := box12268_0_gram42_run0Rows.map Grid.ofRows
private theorem box12268_0_gram42_run0_eq : (box12268_0_gram32_right.bind (run row12268Orientation.signs 26 0x219792b672b6b286b28591a482a3a1322130321032a8a3758265213065b832a8a3b7b6a7a9b6a7b6a5b6826565b8a9b7b6a7a7b6)) = box12268_0_gram42_run0 := by decide +kernel

private theorem box12268_0_gram42_run : box12268_0_gram32_right.bind (run row12268Orientation.signs 26 0x219792b672b6b286b28591a482a3a1322130321032a8a3758265213065b832a8a3b7b6a7a9b6a7b6a5b6826565b8a9b7b6a7a7b6) = box12268_0_gram42_run0 :=
  box12268_0_gram42_run0_eq

def box12268_0_gram42 : Tree 12 := .close 26 0x219792b672b6b286b28591a482a3a1322130321032a8a3758265213065b832a8a3b7b6a7a9b6a7b6a5b6826565b8a9b7b6a7a7b6
private theorem box12268_0_gram42_checked : box12268_0_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram42_run (by decide +kernel)

def box12268_0_gram32 : Tree 12 := .split 0 0x0 6 11 (-61246738316794) box12268_0_gram33 box12268_0_gram42
private theorem box12268_0_gram32_checked : box12268_0_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_0_gram32_run box12268_0_gram32_left_eq box12268_0_gram32_right_eq box12268_0_gram33_checked box12268_0_gram42_checked

def box12268_0_gram18 : Tree 12 := .split 0 0x0 6 8 (-61246738316794) box12268_0_gram19 box12268_0_gram32
private theorem box12268_0_gram18_checked : box12268_0_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box12268_0_gram18_run box12268_0_gram18_left_eq box12268_0_gram18_right_eq box12268_0_gram19_checked box12268_0_gram32_checked

def box12268_0_gram4 : Tree 12 := .split 0 0x0 6 11 (-108883598559678) box12268_0_gram5 box12268_0_gram18
theorem box12268_0_gram4_checked : box12268_0_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_0_gram4_run box12268_0_gram4_left_eq box12268_0_gram4_right_eq box12268_0_gram5_checked box12268_0_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
