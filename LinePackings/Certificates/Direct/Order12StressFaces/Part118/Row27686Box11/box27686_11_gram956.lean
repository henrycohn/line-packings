module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram888_right.bind (run row27686Orientation.signs 5 0x954154a1a471a9319230))).map Grid.toRows)
private def box27686_11_gram956_run0 : Option (Grid 12) := box27686_11_gram956_run0Rows.map Grid.ofRows
private theorem box27686_11_gram956_run0_eq : (box27686_11_gram888_right.bind (run row27686Orientation.signs 5 0x954154a1a471a9319230)) = box27686_11_gram956_run0 := by decide +kernel

private theorem box27686_11_gram956_run : box27686_11_gram888_right.bind (run row27686Orientation.signs 5 0x954154a1a471a9319230) = box27686_11_gram956_run0 :=
  box27686_11_gram956_run0_eq

private def box27686_11_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram956_run0 0 0 3 7 (37895192257486) false).map Grid.toRows)
private def box27686_11_gram956_left : Option (Grid 12) := box27686_11_gram956_leftRows.map Grid.ofRows
private theorem box27686_11_gram956_left_eq : splitChild? row27686Orientation.signs box27686_11_gram956_run0 0 0 3 7 (37895192257486) false = box27686_11_gram956_left := by decide +kernel

private def box27686_11_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram956_run0 0 0 3 7 (37895192257486) true).map Grid.toRows)
private def box27686_11_gram956_right : Option (Grid 12) := box27686_11_gram956_rightRows.map Grid.ofRows
private theorem box27686_11_gram956_right_eq : splitChild? row27686Orientation.signs box27686_11_gram956_run0 0 0 3 7 (37895192257486) true = box27686_11_gram956_right := by decide +kernel

private def box27686_11_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram956_left.bind (run row27686Orientation.signs 32 0x61a52173a65376a2635221303210a27352732173213032102173403132a0a94021306320321075a3a273a173217332a0a273a072607287a1a37153714371a03170314031213043a775a371a3a173a371))).map Grid.toRows)
private def box27686_11_gram957_run0 : Option (Grid 12) := box27686_11_gram957_run0Rows.map Grid.ofRows
private theorem box27686_11_gram957_run0_eq : (box27686_11_gram956_left.bind (run row27686Orientation.signs 32 0x61a52173a65376a2635221303210a27352732173213032102173403132a0a94021306320321075a3a273a173217332a0a273a072607287a1a37153714371a03170314031213043a775a371a3a173a371)) = box27686_11_gram957_run0 := by decide +kernel

private def box27686_11_gram957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram957_run0.bind (run row27686Orientation.signs 8 0x61a52173a65376a2635221303210a273))).map Grid.toRows)
private def box27686_11_gram957_run32 : Option (Grid 12) := box27686_11_gram957_run32Rows.map Grid.ofRows
private theorem box27686_11_gram957_run32_eq : (box27686_11_gram957_run0.bind (run row27686Orientation.signs 8 0x61a52173a65376a2635221303210a273)) = box27686_11_gram957_run32 := by decide +kernel

private theorem box27686_11_gram957_run : box27686_11_gram956_left.bind (run row27686Orientation.signs 40 0x61a52173a65376a2635221303210a27352732173213032102173403132a0a94021306320321075a3a273a173217332a0a273a072607287a1a37153714371a03170314031213043a775a371a3a173a371) = box27686_11_gram957_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a52173a65376a2635221303210a27352732173213032102173403132a0a94021306320321075a3a273a173217332a0a273a072607287a1a37153714371a03170314031213043a775a371a3a173a371 box27686_11_gram957_run0_eq (box27686_11_gram957_run32_eq)

private def box27686_11_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram957_run32 0 0 1 7 (-53279010722265) false).map Grid.toRows)
private def box27686_11_gram957_left : Option (Grid 12) := box27686_11_gram957_leftRows.map Grid.ofRows
private theorem box27686_11_gram957_left_eq : splitChild? row27686Orientation.signs box27686_11_gram957_run32 0 0 1 7 (-53279010722265) false = box27686_11_gram957_left := by decide +kernel

private def box27686_11_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram957_run32 0 0 1 7 (-53279010722265) true).map Grid.toRows)
private def box27686_11_gram957_right : Option (Grid 12) := box27686_11_gram957_rightRows.map Grid.ofRows
private theorem box27686_11_gram957_right_eq : splitChild? row27686Orientation.signs box27686_11_gram957_run32 0 0 1 7 (-53279010722265) true = box27686_11_gram957_right := by decide +kernel

private def box27686_11_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram957_left.bind (run row27686Orientation.signs 32 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a382735273217380739143a13287a19671847153719741a34150414231a0314031762132a0a94098409140213043a781a761a5a67597a387a375a390a380a3a27321738073a6539143635287a1a471847154715371a341a031403132a0a94084a743a781a787a375a390a3a2735273a17376a2a072a471a3715371437170313210))).map Grid.toRows)
private def box27686_11_gram958_run0 : Option (Grid 12) := box27686_11_gram958_run0Rows.map Grid.ofRows
private theorem box27686_11_gram958_run0_eq : (box27686_11_gram957_left.bind (run row27686Orientation.signs 32 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a382735273217380739143a13287a19671847153719741a34150414231a0314031762132a0a94098409140213043a781a761a5a67597a387a375a390a380a3a27321738073a6539143635287a1a471847154715371a341a031403132a0a94084a743a781a787a375a390a3a2735273a17376a2a072a471a3715371437170313210)) = box27686_11_gram958_run0 := by decide +kernel

private def box27686_11_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram958_run0.bind (run row27686Orientation.signs 32 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a382735273217380739143a13287a19671847153719741a34150414231a0314031762132a0a94098409140213043a781a761a5a67597a387a375a390a380a3a273))).map Grid.toRows)
private def box27686_11_gram958_run32 : Option (Grid 12) := box27686_11_gram958_run32Rows.map Grid.ofRows
private theorem box27686_11_gram958_run32_eq : (box27686_11_gram958_run0.bind (run row27686Orientation.signs 32 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a382735273217380739143a13287a19671847153719741a34150414231a0314031762132a0a94098409140213043a781a761a5a67597a387a375a390a380a3a273)) = box27686_11_gram958_run32 := by decide +kernel

private def box27686_11_gram958_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram958_run32.bind (run row27686Orientation.signs 32 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a3))).map Grid.toRows)
private def box27686_11_gram958_run64 : Option (Grid 12) := box27686_11_gram958_run64Rows.map Grid.ofRows
private theorem box27686_11_gram958_run64_eq : (box27686_11_gram958_run32.bind (run row27686Orientation.signs 32 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a3)) = box27686_11_gram958_run64 := by decide +kernel

private def box27686_11_gram958_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram958_run64.bind (run row27686Orientation.signs 3 0x876176416490))).map Grid.toRows)
private def box27686_11_gram958_run96 : Option (Grid 12) := box27686_11_gram958_run96Rows.map Grid.ofRows
private theorem box27686_11_gram958_run96_eq : (box27686_11_gram958_run64.bind (run row27686Orientation.signs 3 0x876176416490)) = box27686_11_gram958_run96 := by decide +kernel

private theorem box27686_11_gram958_run : box27686_11_gram957_left.bind (run row27686Orientation.signs 99 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a382735273217380739143a13287a19671847153719741a34150414231a0314031762132a0a94098409140213043a781a761a5a67597a387a375a390a380a3a27321738073a6539143635287a1a471847154715371a341a031403132a0a94084a743a781a787a375a390a3a2735273a17376a2a072a471a3715371437170313210) = box27686_11_gram958_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a382735273217380739143a13287a19671847153719741a34150414231a0314031762132a0a94098409140213043a781a761a5a67597a387a375a390a380a3a27321738073a6539143635287a1a471847154715371a341a031403132a0a94084a743a781a787a375a390a3a2735273a17376a2a072a471a3715371437170313210 box27686_11_gram958_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a382735273217380739143a13287a19671847153719741a34150414231a0314031762132a0a94098409140213043a781a761a5a67597a387a375a390a380a3a273 box27686_11_gram958_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a3 box27686_11_gram958_run64_eq (box27686_11_gram958_run96_eq)))

def box27686_11_gram958 : Tree 12 := .close 99 0x87617641649086b996b898b6617587a375a390a3649260529671647164519741a34150318621762192a0a94098409140213086b942a781a7617597a387a375a392a390a380a382735273217380739143a13287a19671847153719741a34150414231a0314031762132a0a94098409140213043a781a761a5a67597a387a375a390a380a3a27321738073a6539143635287a1a471847154715371a341a031403132a0a94084a743a781a787a375a390a3a2735273a17376a2a072a471a3715371437170313210
private theorem box27686_11_gram958_checked : box27686_11_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram957_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram958_run (by decide +kernel)

private def box27686_11_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram957_right.bind (run row27686Orientation.signs 32 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273527397539543956287a173a1b78196715471a37153714371762192a032a0a9402130321081a721a7b375b165b79497a387a375a352a371a390a3b193b783a2735273a1739143a07287a173a1a471a371537143717031))).map Grid.toRows)
private def box27686_11_gram959_run0 : Option (Grid 12) := box27686_11_gram959_run0Rows.map Grid.ofRows
private theorem box27686_11_gram959_run0_eq : (box27686_11_gram957_right.bind (run row27686Orientation.signs 32 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273527397539543956287a173a1b78196715471a37153714371762192a032a0a9402130321081a721a7b375b165b79497a387a375a352a371a390a3b193b783a2735273a1739143a07287a173a1a471a371537143717031)) = box27686_11_gram959_run0 := by decide +kernel

private def box27686_11_gram959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram959_run0.bind (run row27686Orientation.signs 25 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273527397539543956287a173a1b78196715471a3715371))).map Grid.toRows)
private def box27686_11_gram959_run32 : Option (Grid 12) := box27686_11_gram959_run32Rows.map Grid.ofRows
private theorem box27686_11_gram959_run32_eq : (box27686_11_gram959_run0.bind (run row27686Orientation.signs 25 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273527397539543956287a173a1b78196715471a3715371)) = box27686_11_gram959_run32 := by decide +kernel

private theorem box27686_11_gram959_run : box27686_11_gram957_right.bind (run row27686Orientation.signs 57 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273527397539543956287a173a1b78196715471a37153714371762192a032a0a9402130321081a721a7b375b165b79497a387a375a352a371a390a3b193b783a2735273a1739143a07287a173a1a471a371537143717031) = box27686_11_gram959_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273527397539543956287a173a1b78196715471a37153714371762192a032a0a9402130321081a721a7b375b165b79497a387a375a352a371a390a3b193b783a2735273a1739143a07287a173a1a471a371537143717031 box27686_11_gram959_run0_eq (box27686_11_gram959_run32_eq)

def box27686_11_gram959 : Tree 12 := .close 57 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273527397539543956287a173a1b78196715471a37153714371762192a032a0a9402130321081a721a7b375b165b79497a387a375a352a371a390a3b193b783a2735273a1739143a07287a173a1a471a371537143717031
private theorem box27686_11_gram959_checked : box27686_11_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram957_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram959_run (by decide +kernel)

def box27686_11_gram957 : Tree 12 := .split 40 0x61a52173a65376a2635221303210a27352732173213032102173403132a0a94021306320321075a3a273a173217332a0a273a072607287a1a37153714371a03170314031213043a775a371a3a173a371 1 7 (-53279010722265) box27686_11_gram958 box27686_11_gram959
private theorem box27686_11_gram957_checked : box27686_11_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram956_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram957_run box27686_11_gram957_left_eq box27686_11_gram957_right_eq box27686_11_gram958_checked box27686_11_gram959_checked

private def box27686_11_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram956_right.bind (run row27686Orientation.signs 21 0xa27332a0a27332a0a27332a0a273a03132a0a940a072a371a0317031403143a771a5a17575a3a273a371))).map Grid.toRows)
private def box27686_11_gram960_run0 : Option (Grid 12) := box27686_11_gram960_run0Rows.map Grid.ofRows
private theorem box27686_11_gram960_run0_eq : (box27686_11_gram956_right.bind (run row27686Orientation.signs 21 0xa27332a0a27332a0a27332a0a273a03132a0a940a072a371a0317031403143a771a5a17575a3a273a371)) = box27686_11_gram960_run0 := by decide +kernel

private theorem box27686_11_gram960_run : box27686_11_gram956_right.bind (run row27686Orientation.signs 21 0xa27332a0a27332a0a27332a0a273a03132a0a940a072a371a0317031403143a771a5a17575a3a273a371) = box27686_11_gram960_run0 :=
  box27686_11_gram960_run0_eq

private def box27686_11_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram960_run0 0 0 1 7 (-45267714038114) false).map Grid.toRows)
private def box27686_11_gram960_left : Option (Grid 12) := box27686_11_gram960_leftRows.map Grid.ofRows
private theorem box27686_11_gram960_left_eq : splitChild? row27686Orientation.signs box27686_11_gram960_run0 0 0 1 7 (-45267714038114) false = box27686_11_gram960_left := by decide +kernel

private def box27686_11_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram960_run0 0 0 1 7 (-45267714038114) true).map Grid.toRows)
private def box27686_11_gram960_right : Option (Grid 12) := box27686_11_gram960_rightRows.map Grid.ofRows
private theorem box27686_11_gram960_right_eq : splitChild? row27686Orientation.signs box27686_11_gram960_run0 0 0 1 7 (-45267714038114) true = box27686_11_gram960_right := by decide +kernel

private def box27686_11_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram960_left.bind (run row27686Orientation.signs 4 0x32a0a2736372a371))).map Grid.toRows)
private def box27686_11_gram961_run0 : Option (Grid 12) := box27686_11_gram961_run0Rows.map Grid.ofRows
private theorem box27686_11_gram961_run0_eq : (box27686_11_gram960_left.bind (run row27686Orientation.signs 4 0x32a0a2736372a371)) = box27686_11_gram961_run0 := by decide +kernel

private theorem box27686_11_gram961_run : box27686_11_gram960_left.bind (run row27686Orientation.signs 4 0x32a0a2736372a371) = box27686_11_gram961_run0 :=
  box27686_11_gram961_run0_eq

private def box27686_11_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram961_run0 0 0 1 10 (173539069938142) false).map Grid.toRows)
private def box27686_11_gram961_left : Option (Grid 12) := box27686_11_gram961_leftRows.map Grid.ofRows
private theorem box27686_11_gram961_left_eq : splitChild? row27686Orientation.signs box27686_11_gram961_run0 0 0 1 10 (173539069938142) false = box27686_11_gram961_left := by decide +kernel

private def box27686_11_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram961_run0 0 0 1 10 (173539069938142) true).map Grid.toRows)
private def box27686_11_gram961_right : Option (Grid 12) := box27686_11_gram961_rightRows.map Grid.ofRows
private theorem box27686_11_gram961_right_eq : splitChild? row27686Orientation.signs box27686_11_gram961_run0 0 0 1 10 (173539069938142) true = box27686_11_gram961_right := by decide +kernel

private def box27686_11_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram961_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_11_gram962_run0 : Option (Grid 12) := box27686_11_gram962_run0Rows.map Grid.ofRows
private theorem box27686_11_gram962_run0_eq : (box27686_11_gram961_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_11_gram962_run0 := by decide +kernel

private theorem box27686_11_gram962_run : box27686_11_gram961_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_11_gram962_run0 :=
  box27686_11_gram962_run0_eq

private def box27686_11_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram962_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram962_left : Option (Grid 12) := box27686_11_gram962_leftRows.map Grid.ofRows
private theorem box27686_11_gram962_left_eq : splitChild? row27686Orientation.signs box27686_11_gram962_run0 0 0 3 7 (49902999851959) false = box27686_11_gram962_left := by decide +kernel

private def box27686_11_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram962_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram962_right : Option (Grid 12) := box27686_11_gram962_rightRows.map Grid.ofRows
private theorem box27686_11_gram962_right_eq : splitChild? row27686Orientation.signs box27686_11_gram962_run0 0 0 3 7 (49902999851959) true = box27686_11_gram962_right := by decide +kernel

private def box27686_11_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram962_left.bind (run row27686Orientation.signs 32 0x61a5a6518621984084a761a5a62161a5807381a282a1a62132a0a940914021a761a590a3a27382732173a62132a0a94021a761a5a67575a380a3a2732173914376a2a031403132a043a787a3a273a072a371537143717031))).map Grid.toRows)
private def box27686_11_gram963_run0 : Option (Grid 12) := box27686_11_gram963_run0Rows.map Grid.ofRows
private theorem box27686_11_gram963_run0_eq : (box27686_11_gram962_left.bind (run row27686Orientation.signs 32 0x61a5a6518621984084a761a5a62161a5807381a282a1a62132a0a940914021a761a590a3a27382732173a62132a0a94021a761a5a67575a380a3a2732173914376a2a031403132a043a787a3a273a072a371537143717031)) = box27686_11_gram963_run0 := by decide +kernel

private def box27686_11_gram963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram963_run0.bind (run row27686Orientation.signs 12 0x61a5a6518621984084a761a5a62161a5807381a282a1a621))).map Grid.toRows)
private def box27686_11_gram963_run32 : Option (Grid 12) := box27686_11_gram963_run32Rows.map Grid.ofRows
private theorem box27686_11_gram963_run32_eq : (box27686_11_gram963_run0.bind (run row27686Orientation.signs 12 0x61a5a6518621984084a761a5a62161a5807381a282a1a621)) = box27686_11_gram963_run32 := by decide +kernel

private theorem box27686_11_gram963_run : box27686_11_gram962_left.bind (run row27686Orientation.signs 44 0x61a5a6518621984084a761a5a62161a5807381a282a1a62132a0a940914021a761a590a3a27382732173a62132a0a94021a761a5a67575a380a3a2732173914376a2a031403132a043a787a3a273a072a371537143717031) = box27686_11_gram963_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a5a6518621984084a761a5a62161a5807381a282a1a62132a0a940914021a761a590a3a27382732173a62132a0a94021a761a5a67575a380a3a2732173914376a2a031403132a043a787a3a273a072a371537143717031 box27686_11_gram963_run0_eq (box27686_11_gram963_run32_eq)

private def box27686_11_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram963_run32 0 0 1 7 (-55705765111390) false).map Grid.toRows)
private def box27686_11_gram963_left : Option (Grid 12) := box27686_11_gram963_leftRows.map Grid.ofRows
private theorem box27686_11_gram963_left_eq : splitChild? row27686Orientation.signs box27686_11_gram963_run32 0 0 1 7 (-55705765111390) false = box27686_11_gram963_left := by decide +kernel

private def box27686_11_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram963_run32 0 0 1 7 (-55705765111390) true).map Grid.toRows)
private def box27686_11_gram963_right : Option (Grid 12) := box27686_11_gram963_rightRows.map Grid.ofRows
private theorem box27686_11_gram963_right_eq : splitChild? row27686Orientation.signs box27686_11_gram963_run32 0 0 1 7 (-55705765111390) true = box27686_11_gram963_right := by decide +kernel

private def box27686_11_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram963_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a39671537197419731862176219840914086b921a798b6617575a390a380a3a273217380739143a07296718471a371537143719741973170317621))).map Grid.toRows)
private def box27686_11_gram964_run0 : Option (Grid 12) := box27686_11_gram964_run0Rows.map Grid.ofRows
private theorem box27686_11_gram964_run0_eq : (box27686_11_gram963_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a39671537197419731862176219840914086b921a798b6617575a390a380a3a273217380739143a07296718471a371537143719741973170317621)) = box27686_11_gram964_run0 := by decide +kernel

private def box27686_11_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram964_run0.bind (run row27686Orientation.signs 2 0x63b8b398))).map Grid.toRows)
private def box27686_11_gram964_run32 : Option (Grid 12) := box27686_11_gram964_run32Rows.map Grid.ofRows
private theorem box27686_11_gram964_run32_eq : (box27686_11_gram964_run0.bind (run row27686Orientation.signs 2 0x63b8b398)) = box27686_11_gram964_run32 := by decide +kernel

private theorem box27686_11_gram964_run : box27686_11_gram963_left.bind (run row27686Orientation.signs 34 0x63b8b39898b6637575a39671537197419731862176219840914086b921a798b6617575a390a380a3a273217380739143a07296718471a371537143719741973170317621) = box27686_11_gram964_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b8b39898b6637575a39671537197419731862176219840914086b921a798b6617575a390a380a3a273217380739143a07296718471a371537143719741973170317621 box27686_11_gram964_run0_eq (box27686_11_gram964_run32_eq)

def box27686_11_gram964 : Tree 12 := .close 34 0x63b8b39898b6637575a39671537197419731862176219840914086b921a798b6617575a390a380a3a273217380739143a07296718471a371537143719741973170317621
private theorem box27686_11_gram964_checked : box27686_11_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram963_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram964_run (by decide +kernel)

private def box27686_11_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram963_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b794b19397539562b1627632b7817621632192a032a0a94063b921a7b37563756175b79475a352a390a3b193b783a27352739143a07287a19671a471a371537143719741973170317621))).map Grid.toRows)
private def box27686_11_gram965_run0 : Option (Grid 12) := box27686_11_gram965_run0Rows.map Grid.ofRows
private theorem box27686_11_gram965_run0_eq : (box27686_11_gram963_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b794b19397539562b1627632b7817621632192a032a0a94063b921a7b37563756175b79475a352a390a3b193b783a27352739143a07287a19671a471a371537143719741973170317621)) = box27686_11_gram965_run0 := by decide +kernel

private def box27686_11_gram965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram965_run0.bind (run row27686Orientation.signs 8 0x81b6b1766175b794b19397539562b162))).map Grid.toRows)
private def box27686_11_gram965_run32 : Option (Grid 12) := box27686_11_gram965_run32Rows.map Grid.ofRows
private theorem box27686_11_gram965_run32_eq : (box27686_11_gram965_run0.bind (run row27686Orientation.signs 8 0x81b6b1766175b794b19397539562b162)) = box27686_11_gram965_run32 := by decide +kernel

private theorem box27686_11_gram965_run : box27686_11_gram963_right.bind (run row27686Orientation.signs 40 0x81b6b1766175b794b19397539562b1627632b7817621632192a032a0a94063b921a7b37563756175b79475a352a390a3b193b783a27352739143a07287a19671a471a371537143719741973170317621) = box27686_11_gram965_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x81b6b1766175b794b19397539562b1627632b7817621632192a032a0a94063b921a7b37563756175b79475a352a390a3b193b783a27352739143a07287a19671a471a371537143719741973170317621 box27686_11_gram965_run0_eq (box27686_11_gram965_run32_eq)

def box27686_11_gram965 : Tree 12 := .close 40 0x81b6b1766175b794b19397539562b1627632b7817621632192a032a0a94063b921a7b37563756175b79475a352a390a3b193b783a27352739143a07287a19671a471a371537143719741973170317621
private theorem box27686_11_gram965_checked : box27686_11_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram963_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram965_run (by decide +kernel)

def box27686_11_gram963 : Tree 12 := .split 44 0x61a5a6518621984084a761a5a62161a5807381a282a1a62132a0a940914021a761a590a3a27382732173a62132a0a94021a761a5a67575a380a3a2732173914376a2a031403132a043a787a3a273a072a371537143717031 1 7 (-55705765111390) box27686_11_gram964 box27686_11_gram965
private theorem box27686_11_gram963_checked : box27686_11_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram962_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram963_run box27686_11_gram963_left_eq box27686_11_gram963_right_eq box27686_11_gram964_checked box27686_11_gram965_checked

private def box27686_11_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram962_right.bind (run row27686Orientation.signs 25 0x61a5a62161a58273a62132a021a761a5a273217382a132a0a27376a2a031403132a043a721a787a3a273a072a37143717031))).map Grid.toRows)
private def box27686_11_gram966_run0 : Option (Grid 12) := box27686_11_gram966_run0Rows.map Grid.ofRows
private theorem box27686_11_gram966_run0_eq : (box27686_11_gram962_right.bind (run row27686Orientation.signs 25 0x61a5a62161a58273a62132a021a761a5a273217382a132a0a27376a2a031403132a043a721a787a3a273a072a37143717031)) = box27686_11_gram966_run0 := by decide +kernel

private theorem box27686_11_gram966_run : box27686_11_gram962_right.bind (run row27686Orientation.signs 25 0x61a5a62161a58273a62132a021a761a5a273217382a132a0a27376a2a031403132a043a721a787a3a273a072a37143717031) = box27686_11_gram966_run0 :=
  box27686_11_gram966_run0_eq

private def box27686_11_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram966_run0 0 0 1 7 (-55705765111390) false).map Grid.toRows)
private def box27686_11_gram966_left : Option (Grid 12) := box27686_11_gram966_leftRows.map Grid.ofRows
private theorem box27686_11_gram966_left_eq : splitChild? row27686Orientation.signs box27686_11_gram966_run0 0 0 1 7 (-55705765111390) false = box27686_11_gram966_left := by decide +kernel

private def box27686_11_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram966_run0 0 0 1 7 (-55705765111390) true).map Grid.toRows)
private def box27686_11_gram966_right : Option (Grid 12) := box27686_11_gram966_rightRows.map Grid.ofRows
private theorem box27686_11_gram966_right_eq : splitChild? row27686Orientation.signs box27686_11_gram966_run0 0 0 1 7 (-55705765111390) true = box27686_11_gram966_right := by decide +kernel

private def box27686_11_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram966_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b66375967153719741973186217621984091402130321084a732a721a7617587a3a27321738073914375a1a471a371437170317621))).map Grid.toRows)
private def box27686_11_gram967_run0 : Option (Grid 12) := box27686_11_gram967_run0Rows.map Grid.ofRows
private theorem box27686_11_gram967_run0_eq : (box27686_11_gram966_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b66375967153719741973186217621984091402130321084a732a721a7617587a3a27321738073914375a1a471a371437170317621)) = box27686_11_gram967_run0 := by decide +kernel

private theorem box27686_11_gram967_run : box27686_11_gram966_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b66375967153719741973186217621984091402130321084a732a721a7617587a3a27321738073914375a1a471a371437170317621) = box27686_11_gram967_run0 :=
  box27686_11_gram967_run0_eq

def box27686_11_gram967 : Tree 12 := .close 30 0x63b996b8b39898b66375967153719741973186217621984091402130321084a732a721a7617587a3a27321738073914375a1a471a371437170317621
private theorem box27686_11_gram967_checked : box27686_11_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram966_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram967_run (by decide +kernel)

private def box27686_11_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram966_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_11_gram968_run0 : Option (Grid 12) := box27686_11_gram968_run0Rows.map Grid.ofRows
private theorem box27686_11_gram968_run0_eq : (box27686_11_gram966_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_11_gram968_run0 := by decide +kernel

private theorem box27686_11_gram968_run : box27686_11_gram966_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_11_gram968_run0 :=
  box27686_11_gram968_run0_eq

def box27686_11_gram968 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_11_gram968_checked : box27686_11_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram966_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram968_run (by decide +kernel)

def box27686_11_gram966 : Tree 12 := .split 25 0x61a5a62161a58273a62132a021a761a5a273217382a132a0a27376a2a031403132a043a721a787a3a273a072a37143717031 1 7 (-55705765111390) box27686_11_gram967 box27686_11_gram968
private theorem box27686_11_gram966_checked : box27686_11_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram962_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram966_run box27686_11_gram966_left_eq box27686_11_gram966_right_eq box27686_11_gram967_checked box27686_11_gram968_checked

def box27686_11_gram962 : Tree 12 := .split 1 0x87a1 3 7 (49902999851959) box27686_11_gram963 box27686_11_gram966
private theorem box27686_11_gram962_checked : box27686_11_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram961_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram962_run box27686_11_gram962_left_eq box27686_11_gram962_right_eq box27686_11_gram963_checked box27686_11_gram966_checked

private def box27686_11_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram961_right.bind (run row27686Orientation.signs 7 0x321032a721a721a3a27373a1a371))).map Grid.toRows)
private def box27686_11_gram969_run0 : Option (Grid 12) := box27686_11_gram969_run0Rows.map Grid.ofRows
private theorem box27686_11_gram969_run0_eq : (box27686_11_gram961_right.bind (run row27686Orientation.signs 7 0x321032a721a721a3a27373a1a371)) = box27686_11_gram969_run0 := by decide +kernel

private theorem box27686_11_gram969_run : box27686_11_gram961_right.bind (run row27686Orientation.signs 7 0x321032a721a721a3a27373a1a371) = box27686_11_gram969_run0 :=
  box27686_11_gram969_run0_eq

def box27686_11_gram969 : Tree 12 := .close 7 0x321032a721a721a3a27373a1a371
private theorem box27686_11_gram969_checked : box27686_11_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram961_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram969_run (by decide +kernel)

def box27686_11_gram961 : Tree 12 := .split 4 0x32a0a2736372a371 1 10 (173539069938142) box27686_11_gram962 box27686_11_gram969
private theorem box27686_11_gram961_checked : box27686_11_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram960_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram961_run box27686_11_gram961_left_eq box27686_11_gram961_right_eq box27686_11_gram962_checked box27686_11_gram969_checked

private def box27686_11_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram960_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5a67587a375a352a321a390a380a350a3a2735273a6537653a072635287a154a180a1a471a3715371a0317031403132a0a9406320321043a721a771a5a17575a352a390a3a2735273a0726072a471a3715371703132a0))).map Grid.toRows)
private def box27686_11_gram970_run0 : Option (Grid 12) := box27686_11_gram970_run0Rows.map Grid.ofRows
private theorem box27686_11_gram970_run0_eq : (box27686_11_gram960_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5a67587a375a352a321a390a380a350a3a2735273a6537653a072635287a154a180a1a471a3715371a0317031403132a0a9406320321043a721a771a5a17575a352a390a3a2735273a0726072a471a3715371703132a0)) = box27686_11_gram970_run0 := by decide +kernel

private def box27686_11_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram970_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5a67587a375a352a321a390a380a350a3a2735273a653))).map Grid.toRows)
private def box27686_11_gram970_run32 : Option (Grid 12) := box27686_11_gram970_run32Rows.map Grid.ofRows
private theorem box27686_11_gram970_run32_eq : (box27686_11_gram970_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5a67587a375a352a321a390a380a350a3a2735273a653)) = box27686_11_gram970_run32 := by decide +kernel

private def box27686_11_gram970_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram970_run32.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375))).map Grid.toRows)
private def box27686_11_gram970_run64 : Option (Grid 12) := box27686_11_gram970_run64Rows.map Grid.ofRows
private theorem box27686_11_gram970_run64_eq : (box27686_11_gram970_run32.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375)) = box27686_11_gram970_run64 := by decide +kernel

private theorem box27686_11_gram970_run : box27686_11_gram960_right.bind (run row27686Orientation.signs 70 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5a67587a375a352a321a390a380a350a3a2735273a6537653a072635287a154a180a1a471a3715371a0317031403132a0a9406320321043a721a771a5a17575a352a390a3a2735273a0726072a471a3715371703132a0) = box27686_11_gram970_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5a67587a375a352a321a390a380a350a3a2735273a6537653a072635287a154a180a1a471a3715371a0317031403132a0a9406320321043a721a771a5a17575a352a390a3a2735273a0726072a471a3715371703132a0 box27686_11_gram970_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5a67587a375a352a321a390a380a350a3a2735273a653 box27686_11_gram970_run32_eq (box27686_11_gram970_run64_eq))

def box27686_11_gram970 : Tree 12 := .close 70 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5a67587a375a352a321a390a380a350a3a2735273a6537653a072635287a154a180a1a471a3715371a0317031403132a0a9406320321043a721a771a5a17575a352a390a3a2735273a0726072a471a3715371703132a0
private theorem box27686_11_gram970_checked : box27686_11_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram960_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram970_run (by decide +kernel)

def box27686_11_gram960 : Tree 12 := .split 21 0xa27332a0a27332a0a27332a0a273a03132a0a940a072a371a0317031403143a771a5a17575a3a273a371 1 7 (-45267714038114) box27686_11_gram961 box27686_11_gram970
private theorem box27686_11_gram960_checked : box27686_11_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram956_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram960_run box27686_11_gram960_left_eq box27686_11_gram960_right_eq box27686_11_gram961_checked box27686_11_gram970_checked

def box27686_11_gram956 : Tree 12 := .split 5 0x954154a1a471a9319230 3 7 (37895192257486) box27686_11_gram957 box27686_11_gram960
theorem box27686_11_gram956_checked : box27686_11_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram888_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram956_run box27686_11_gram956_left_eq box27686_11_gram956_right_eq box27686_11_gram957_checked box27686_11_gram960_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
