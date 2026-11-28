module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram202_left.bind (run row36647Orientation.signs 3 0xa49686946194))).map Grid.toRows)
private def box36647_10_gram203_run0 : Option (Grid 11) := box36647_10_gram203_run0Rows.map Grid.ofRows
private theorem box36647_10_gram203_run0_eq : (box36647_10_gram202_left.bind (run row36647Orientation.signs 3 0xa49686946194)) = box36647_10_gram203_run0 := by decide +kernel

private theorem box36647_10_gram203_run : box36647_10_gram202_left.bind (run row36647Orientation.signs 3 0xa49686946194) = box36647_10_gram203_run0 :=
  box36647_10_gram203_run0_eq

private def box36647_10_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram203_run0 0 0 5 6 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram203_left : Option (Grid 11) := box36647_10_gram203_leftRows.map Grid.ofRows
private theorem box36647_10_gram203_left_eq : splitChild? row36647Orientation.signs box36647_10_gram203_run0 0 0 5 6 (123794306852360) false = box36647_10_gram203_left := by decide +kernel

private def box36647_10_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram203_run0 0 0 5 6 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram203_right : Option (Grid 11) := box36647_10_gram203_rightRows.map Grid.ofRows
private theorem box36647_10_gram203_right_eq : splitChild? row36647Orientation.signs box36647_10_gram203_run0 0 0 5 6 (123794306852360) true = box36647_10_gram203_right := by decide +kernel

private def box36647_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram203_left.bind (run row36647Orientation.signs 8 0x986486a461949154615243a821a6a465a2659564))).map Grid.toRows)
private def box36647_10_gram204_run0 : Option (Grid 11) := box36647_10_gram204_run0Rows.map Grid.ofRows
private theorem box36647_10_gram204_run0_eq : (box36647_10_gram203_left.bind (run row36647Orientation.signs 8 0x986486a461949154615243a821a6a465a2659564)) = box36647_10_gram204_run0 := by decide +kernel

private def box36647_10_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram204_run0.bind (run row36647Orientation.signs 2 0x986486a4))).map Grid.toRows)
private def box36647_10_gram204_run8 : Option (Grid 11) := box36647_10_gram204_run8Rows.map Grid.ofRows
private theorem box36647_10_gram204_run8_eq : (box36647_10_gram204_run0.bind (run row36647Orientation.signs 2 0x986486a4)) = box36647_10_gram204_run8 := by decide +kernel

private theorem box36647_10_gram204_run : box36647_10_gram203_left.bind (run row36647Orientation.signs 10 0x986486a461949154615243a821a6a465a2659564) = box36647_10_gram204_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x986486a461949154615243a821a6a465a2659564 box36647_10_gram204_run0_eq (box36647_10_gram204_run8_eq)

private def box36647_10_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram204_run8 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram204_left : Option (Grid 11) := box36647_10_gram204_leftRows.map Grid.ofRows
private theorem box36647_10_gram204_left_eq : splitChild? row36647Orientation.signs box36647_10_gram204_run8 0 0 4 5 (11066392646450) false = box36647_10_gram204_left := by decide +kernel

private def box36647_10_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram204_run8 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram204_right : Option (Grid 11) := box36647_10_gram204_rightRows.map Grid.ofRows
private theorem box36647_10_gram204_right_eq : splitChild? row36647Orientation.signs box36647_10_gram204_run8 0 0 4 5 (11066392646450) true = box36647_10_gram204_right := by decide +kernel

private def box36647_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram204_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6819486549154506185a6956460525041))).map Grid.toRows)
private def box36647_10_gram205_run0 : Option (Grid 11) := box36647_10_gram205_run0Rows.map Grid.ofRows
private theorem box36647_10_gram205_run0_eq : (box36647_10_gram204_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6819486549154506185a6956460525041)) = box36647_10_gram205_run0 := by decide +kernel

private def box36647_10_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram205_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_10_gram205_run8 : Option (Grid 11) := box36647_10_gram205_run8Rows.map Grid.ofRows
private theorem box36647_10_gram205_run8_eq : (box36647_10_gram205_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_10_gram205_run8 := by decide +kernel

private theorem box36647_10_gram205_run : box36647_10_gram204_left.bind (run row36647Orientation.signs 15 0x85a6865485a6865485a6865485a6819486549154506185a6956460525041) = box36647_10_gram205_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6819486549154506185a6956460525041 box36647_10_gram205_run0_eq (box36647_10_gram205_run8_eq)

private def box36647_10_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram205_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram205_left : Option (Grid 11) := box36647_10_gram205_leftRows.map Grid.ofRows
private theorem box36647_10_gram205_left_eq : splitChild? row36647Orientation.signs box36647_10_gram205_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram205_left := by decide +kernel

private def box36647_10_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram205_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram205_right : Option (Grid 11) := box36647_10_gram205_rightRows.map Grid.ofRows
private theorem box36647_10_gram205_right_eq : splitChild? row36647Orientation.signs box36647_10_gram205_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram205_right := by decide +kernel

private def box36647_10_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram205_left.bind (run row36647Orientation.signs 8 0x80528542504240818120821085a642a6a4865086816521658065819486548254915485a682a642a6a486869485946194986495648654))).map Grid.toRows)
private def box36647_10_gram206_run0 : Option (Grid 11) := box36647_10_gram206_run0Rows.map Grid.ofRows
private theorem box36647_10_gram206_run0_eq : (box36647_10_gram205_left.bind (run row36647Orientation.signs 8 0x80528542504240818120821085a642a6a4865086816521658065819486548254915485a682a642a6a486869485946194986495648654)) = box36647_10_gram206_run0 := by decide +kernel

private def box36647_10_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram206_run0.bind (run row36647Orientation.signs 8 0x80528542504240818120821085a642a6a4865086816521658065819486548254915485a682a6))).map Grid.toRows)
private def box36647_10_gram206_run8 : Option (Grid 11) := box36647_10_gram206_run8Rows.map Grid.ofRows
private theorem box36647_10_gram206_run8_eq : (box36647_10_gram206_run0.bind (run row36647Orientation.signs 8 0x80528542504240818120821085a642a6a4865086816521658065819486548254915485a682a6)) = box36647_10_gram206_run8 := by decide +kernel

private def box36647_10_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram206_run8.bind (run row36647Orientation.signs 8 0x80528542504240818120821085a642a6a48650868165))).map Grid.toRows)
private def box36647_10_gram206_run16 : Option (Grid 11) := box36647_10_gram206_run16Rows.map Grid.ofRows
private theorem box36647_10_gram206_run16_eq : (box36647_10_gram206_run8.bind (run row36647Orientation.signs 8 0x80528542504240818120821085a642a6a48650868165)) = box36647_10_gram206_run16 := by decide +kernel

private def box36647_10_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram206_run16.bind (run row36647Orientation.signs 3 0x805285425042))).map Grid.toRows)
private def box36647_10_gram206_run24 : Option (Grid 11) := box36647_10_gram206_run24Rows.map Grid.ofRows
private theorem box36647_10_gram206_run24_eq : (box36647_10_gram206_run16.bind (run row36647Orientation.signs 3 0x805285425042)) = box36647_10_gram206_run24 := by decide +kernel

private theorem box36647_10_gram206_run : box36647_10_gram205_left.bind (run row36647Orientation.signs 27 0x80528542504240818120821085a642a6a4865086816521658065819486548254915485a682a642a6a486869485946194986495648654) = box36647_10_gram206_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x80528542504240818120821085a642a6a4865086816521658065819486548254915485a682a642a6a486869485946194986495648654 box36647_10_gram206_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x80528542504240818120821085a642a6a4865086816521658065819486548254915485a682a6 box36647_10_gram206_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x80528542504240818120821085a642a6a48650868165 box36647_10_gram206_run16_eq (box36647_10_gram206_run24_eq)))

def box36647_10_gram206 : Tree 11 := .close 27 0x80528542504240818120821085a642a6a4865086816521658065819486548254915485a682a642a6a486869485946194986495648654
private theorem box36647_10_gram206_checked : box36647_10_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram205_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram206_run (by decide +kernel)

private def box36647_10_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram205_right.bind (run row36647Orientation.signs 8 0x8275728385738273875353423270872082105397816580658254708393824382874280615061821085a682a642a6749542658165806561949864956485648654))).map Grid.toRows)
private def box36647_10_gram207_run0 : Option (Grid 11) := box36647_10_gram207_run0Rows.map Grid.ofRows
private theorem box36647_10_gram207_run0_eq : (box36647_10_gram205_right.bind (run row36647Orientation.signs 8 0x8275728385738273875353423270872082105397816580658254708393824382874280615061821085a682a642a6749542658165806561949864956485648654)) = box36647_10_gram207_run0 := by decide +kernel

private def box36647_10_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram207_run0.bind (run row36647Orientation.signs 8 0x8275728385738273875353423270872082105397816580658254708393824382874280615061821085a682a642a67495))).map Grid.toRows)
private def box36647_10_gram207_run8 : Option (Grid 11) := box36647_10_gram207_run8Rows.map Grid.ofRows
private theorem box36647_10_gram207_run8_eq : (box36647_10_gram207_run0.bind (run row36647Orientation.signs 8 0x8275728385738273875353423270872082105397816580658254708393824382874280615061821085a682a642a67495)) = box36647_10_gram207_run8 := by decide +kernel

private def box36647_10_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram207_run8.bind (run row36647Orientation.signs 8 0x8275728385738273875353423270872082105397816580658254708393824382))).map Grid.toRows)
private def box36647_10_gram207_run16 : Option (Grid 11) := box36647_10_gram207_run16Rows.map Grid.ofRows
private theorem box36647_10_gram207_run16_eq : (box36647_10_gram207_run8.bind (run row36647Orientation.signs 8 0x8275728385738273875353423270872082105397816580658254708393824382)) = box36647_10_gram207_run16 := by decide +kernel

private def box36647_10_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram207_run16.bind (run row36647Orientation.signs 8 0x82757283857382738753534232708720))).map Grid.toRows)
private def box36647_10_gram207_run24 : Option (Grid 11) := box36647_10_gram207_run24Rows.map Grid.ofRows
private theorem box36647_10_gram207_run24_eq : (box36647_10_gram207_run16.bind (run row36647Orientation.signs 8 0x82757283857382738753534232708720)) = box36647_10_gram207_run24 := by decide +kernel

private theorem box36647_10_gram207_run : box36647_10_gram205_right.bind (run row36647Orientation.signs 32 0x8275728385738273875353423270872082105397816580658254708393824382874280615061821085a682a642a6749542658165806561949864956485648654) = box36647_10_gram207_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x8275728385738273875353423270872082105397816580658254708393824382874280615061821085a682a642a6749542658165806561949864956485648654 box36647_10_gram207_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x8275728385738273875353423270872082105397816580658254708393824382874280615061821085a682a642a67495 box36647_10_gram207_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x8275728385738273875353423270872082105397816580658254708393824382 box36647_10_gram207_run16_eq (box36647_10_gram207_run24_eq)))

def box36647_10_gram207 : Tree 11 := .close 32 0x8275728385738273875353423270872082105397816580658254708393824382874280615061821085a682a642a6749542658165806561949864956485648654
private theorem box36647_10_gram207_checked : box36647_10_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram205_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram207_run (by decide +kernel)

def box36647_10_gram205 : Tree 11 := .split 15 0x85a6865485a6865485a6865485a6819486549154506185a6956460525041 4 6 (-186420925855644) box36647_10_gram206 box36647_10_gram207
private theorem box36647_10_gram205_checked : box36647_10_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram204_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram205_run box36647_10_gram205_left_eq box36647_10_gram205_right_eq box36647_10_gram206_checked box36647_10_gram207_checked

private def box36647_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram204_right.bind (run row36647Orientation.signs 8 0x865485a6865485a6865485a642515041))).map Grid.toRows)
private def box36647_10_gram208_run0 : Option (Grid 11) := box36647_10_gram208_run0Rows.map Grid.ofRows
private theorem box36647_10_gram208_run0_eq : (box36647_10_gram204_right.bind (run row36647Orientation.signs 8 0x865485a6865485a6865485a642515041)) = box36647_10_gram208_run0 := by decide +kernel

private theorem box36647_10_gram208_run : box36647_10_gram204_right.bind (run row36647Orientation.signs 8 0x865485a6865485a6865485a642515041) = box36647_10_gram208_run0 :=
  box36647_10_gram208_run0_eq

private def box36647_10_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram208_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram208_left : Option (Grid 11) := box36647_10_gram208_leftRows.map Grid.ofRows
private theorem box36647_10_gram208_left_eq : splitChild? row36647Orientation.signs box36647_10_gram208_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram208_left := by decide +kernel

private def box36647_10_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram208_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram208_right : Option (Grid 11) := box36647_10_gram208_rightRows.map Grid.ofRows
private theorem box36647_10_gram208_right_eq : splitChild? row36647Orientation.signs box36647_10_gram208_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram208_right := by decide +kernel

private def box36647_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram208_left.bind (run row36647Orientation.signs 8 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6a986a486986486549254825485a682a642a68564865485a62165869495646154))).map Grid.toRows)
private def box36647_10_gram209_run0 : Option (Grid 11) := box36647_10_gram209_run0Rows.map Grid.ofRows
private theorem box36647_10_gram209_run0_eq : (box36647_10_gram208_left.bind (run row36647Orientation.signs 8 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6a986a486986486549254825485a682a642a68564865485a62165869495646154)) = box36647_10_gram209_run0 := by decide +kernel

private def box36647_10_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram209_run0.bind (run row36647Orientation.signs 8 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6a986a486986486549254825485a682a6))).map Grid.toRows)
private def box36647_10_gram209_run8 : Option (Grid 11) := box36647_10_gram209_run8Rows.map Grid.ofRows
private theorem box36647_10_gram209_run8_eq : (box36647_10_gram209_run0.bind (run row36647Orientation.signs 8 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6a986a486986486549254825485a682a6)) = box36647_10_gram209_run8 := by decide +kernel

private def box36647_10_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram209_run8.bind (run row36647Orientation.signs 8 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6))).map Grid.toRows)
private def box36647_10_gram209_run16 : Option (Grid 11) := box36647_10_gram209_run16Rows.map Grid.ofRows
private theorem box36647_10_gram209_run16_eq : (box36647_10_gram209_run8.bind (run row36647Orientation.signs 8 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6)) = box36647_10_gram209_run16 := by decide +kernel

private def box36647_10_gram209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram209_run16.bind (run row36647Orientation.signs 8 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586))).map Grid.toRows)
private def box36647_10_gram209_run24 : Option (Grid 11) := box36647_10_gram209_run24Rows.map Grid.ofRows
private theorem box36647_10_gram209_run24_eq : (box36647_10_gram209_run16.bind (run row36647Orientation.signs 8 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586)) = box36647_10_gram209_run24 := by decide +kernel

private def box36647_10_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram209_run24.bind (run row36647Orientation.signs 8 0x8230321082543254315480545342539785a642a6938543858065986486546052))).map Grid.toRows)
private def box36647_10_gram209_run32 : Option (Grid 11) := box36647_10_gram209_run32Rows.map Grid.ofRows
private theorem box36647_10_gram209_run32_eq : (box36647_10_gram209_run24.bind (run row36647Orientation.signs 8 0x8230321082543254315480545342539785a642a6938543858065986486546052)) = box36647_10_gram209_run32 := by decide +kernel

private def box36647_10_gram209_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram209_run32.bind (run row36647Orientation.signs 8 0x82303210825432543154805453425397))).map Grid.toRows)
private def box36647_10_gram209_run40 : Option (Grid 11) := box36647_10_gram209_run40Rows.map Grid.ofRows
private theorem box36647_10_gram209_run40_eq : (box36647_10_gram209_run32.bind (run row36647Orientation.signs 8 0x82303210825432543154805453425397)) = box36647_10_gram209_run40 := by decide +kernel

private theorem box36647_10_gram209_run : box36647_10_gram208_left.bind (run row36647Orientation.signs 48 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6a986a486986486549254825485a682a642a68564865485a62165869495646154) = box36647_10_gram209_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6a986a486986486549254825485a682a642a68564865485a62165869495646154 box36647_10_gram209_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6a986a486986486549254825485a682a6 box36647_10_gram209_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6 box36647_10_gram209_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586 box36647_10_gram209_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x8230321082543254315480545342539785a642a6938543858065986486546052 box36647_10_gram209_run32_eq (box36647_10_gram209_run40_eq)))))

def box36647_10_gram209 : Tree 11 := .close 48 0x8230321082543254315480545342539785a642a69385438580659864865460524051502143a8a498539785a6a9869586986486542154938285a692a682a642a6a986a486986486549254825485a682a642a68564865485a62165869495646154
private theorem box36647_10_gram209_checked : box36647_10_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram208_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram209_run (by decide +kernel)

private def box36647_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram208_right.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a986816580659864865460525061405150213120321085a68194865492549154215460525021312085a642a621659564856486546154))).map Grid.toRows)
private def box36647_10_gram210_run0 : Option (Grid 11) := box36647_10_gram210_run0Rows.map Grid.ofRows
private theorem box36647_10_gram210_run0_eq : (box36647_10_gram208_right.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a986816580659864865460525061405150213120321085a68194865492549154215460525021312085a642a621659564856486546154)) = box36647_10_gram210_run0 := by decide +kernel

private def box36647_10_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram210_run0.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a986816580659864865460525061405150213120321085a68194865492549154215460525021))).map Grid.toRows)
private def box36647_10_gram210_run8 : Option (Grid 11) := box36647_10_gram210_run8Rows.map Grid.ofRows
private theorem box36647_10_gram210_run8_eq : (box36647_10_gram210_run0.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a986816580659864865460525061405150213120321085a68194865492549154215460525021)) = box36647_10_gram210_run8 := by decide +kernel

private def box36647_10_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram210_run8.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a9868165806598648654605250614051502131203210))).map Grid.toRows)
private def box36647_10_gram210_run16 : Option (Grid 11) := box36647_10_gram210_run16Rows.map Grid.ofRows
private theorem box36647_10_gram210_run16_eq : (box36647_10_gram210_run8.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a9868165806598648654605250614051502131203210)) = box36647_10_gram210_run16 := by decide +kernel

private def box36647_10_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram210_run16.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a98681658065))).map Grid.toRows)
private def box36647_10_gram210_run24 : Option (Grid 11) := box36647_10_gram210_run24Rows.map Grid.ofRows
private theorem box36647_10_gram210_run24_eq : (box36647_10_gram210_run16.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a98681658065)) = box36647_10_gram210_run24 := by decide +kernel

private def box36647_10_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram210_run24.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a6865482543254438231208210539785a68654825480549382))).map Grid.toRows)
private def box36647_10_gram210_run32 : Option (Grid 11) := box36647_10_gram210_run32Rows.map Grid.ofRows
private theorem box36647_10_gram210_run32_eq : (box36647_10_gram210_run24.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a6865482543254438231208210539785a68654825480549382)) = box36647_10_gram210_run32 := by decide +kernel

private def box36647_10_gram210_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram210_run32.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a68654825432544382))).map Grid.toRows)
private def box36647_10_gram210_run40 : Option (Grid 11) := box36647_10_gram210_run40Rows.map Grid.ofRows
private theorem box36647_10_gram210_run40_eq : (box36647_10_gram210_run32.bind (run row36647Orientation.signs 8 0xa864a48286528230321085a68654825432544382)) = box36647_10_gram210_run40 := by decide +kernel

private def box36647_10_gram210_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram210_run40.bind (run row36647Orientation.signs 2 0xa864a482))).map Grid.toRows)
private def box36647_10_gram210_run48 : Option (Grid 11) := box36647_10_gram210_run48Rows.map Grid.ofRows
private theorem box36647_10_gram210_run48_eq : (box36647_10_gram210_run40.bind (run row36647Orientation.signs 2 0xa864a482)) = box36647_10_gram210_run48 := by decide +kernel

private theorem box36647_10_gram210_run : box36647_10_gram208_right.bind (run row36647Orientation.signs 50 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a986816580659864865460525061405150213120321085a68194865492549154215460525021312085a642a621659564856486546154) = box36647_10_gram210_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a986816580659864865460525061405150213120321085a68194865492549154215460525021312085a642a621659564856486546154 box36647_10_gram210_run0_eq (run_from_eq row36647Orientation.signs 8 34 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a986816580659864865460525061405150213120321085a68194865492549154215460525021 box36647_10_gram210_run8_eq (run_from_eq row36647Orientation.signs 8 26 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a9868165806598648654605250614051502131203210 box36647_10_gram210_run16_eq (run_from_eq row36647Orientation.signs 8 18 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a98681658065 box36647_10_gram210_run24_eq (run_from_eq row36647Orientation.signs 8 10 0xa864a48286528230321085a6865482543254438231208210539785a68654825480549382 box36647_10_gram210_run32_eq (run_from_eq row36647Orientation.signs 8 2 0xa864a48286528230321085a68654825432544382 box36647_10_gram210_run40_eq (box36647_10_gram210_run48_eq))))))

def box36647_10_gram210 : Tree 11 := .close 50 0xa864a48286528230321085a6865482543254438231208210539785a686548254805493828210321085a692a682a6a986816580659864865460525061405150213120321085a68194865492549154215460525021312085a642a621659564856486546154
private theorem box36647_10_gram210_checked : box36647_10_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram208_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram210_run (by decide +kernel)

def box36647_10_gram208 : Tree 11 := .split 8 0x865485a6865485a6865485a642515041 4 6 (-186420925855644) box36647_10_gram209 box36647_10_gram210
private theorem box36647_10_gram208_checked : box36647_10_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram204_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram208_run box36647_10_gram208_left_eq box36647_10_gram208_right_eq box36647_10_gram209_checked box36647_10_gram210_checked

def box36647_10_gram204 : Tree 11 := .split 10 0x986486a461949154615243a821a6a465a2659564 4 5 (11066392646450) box36647_10_gram205 box36647_10_gram208
private theorem box36647_10_gram204_checked : box36647_10_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram203_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram204_run box36647_10_gram204_left_eq box36647_10_gram204_right_eq box36647_10_gram205_checked box36647_10_gram208_checked

private def box36647_10_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram203_right.bind (run row36647Orientation.signs 3 0x42a6a2655062))).map Grid.toRows)
private def box36647_10_gram211_run0 : Option (Grid 11) := box36647_10_gram211_run0Rows.map Grid.ofRows
private theorem box36647_10_gram211_run0_eq : (box36647_10_gram203_right.bind (run row36647Orientation.signs 3 0x42a6a2655062)) = box36647_10_gram211_run0 := by decide +kernel

private theorem box36647_10_gram211_run : box36647_10_gram203_right.bind (run row36647Orientation.signs 3 0x42a6a2655062) = box36647_10_gram211_run0 :=
  box36647_10_gram211_run0_eq

private def box36647_10_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram211_run0 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram211_left : Option (Grid 11) := box36647_10_gram211_leftRows.map Grid.ofRows
private theorem box36647_10_gram211_left_eq : splitChild? row36647Orientation.signs box36647_10_gram211_run0 0 0 4 5 (11066392646450) false = box36647_10_gram211_left := by decide +kernel

private def box36647_10_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram211_run0 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram211_right : Option (Grid 11) := box36647_10_gram211_rightRows.map Grid.ofRows
private theorem box36647_10_gram211_right_eq : splitChild? row36647Orientation.signs box36647_10_gram211_run0 0 0 4 5 (11066392646450) true = box36647_10_gram211_right := by decide +kernel

private def box36647_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram211_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4915443a8a46560525041))).map Grid.toRows)
private def box36647_10_gram212_run0 : Option (Grid 11) := box36647_10_gram212_run0Rows.map Grid.ofRows
private theorem box36647_10_gram212_run0_eq : (box36647_10_gram211_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4915443a8a46560525041)) = box36647_10_gram212_run0 := by decide +kernel

private def box36647_10_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram212_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_10_gram212_run8 : Option (Grid 11) := box36647_10_gram212_run8Rows.map Grid.ofRows
private theorem box36647_10_gram212_run8_eq : (box36647_10_gram212_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_10_gram212_run8 := by decide +kernel

private theorem box36647_10_gram212_run : box36647_10_gram211_left.bind (run row36647Orientation.signs 15 0x85a6865485a6865485a6865485a6865485a686a4915443a8a46560525041) = box36647_10_gram212_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a686a4915443a8a46560525041 box36647_10_gram212_run0_eq (box36647_10_gram212_run8_eq)

private def box36647_10_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram212_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram212_left : Option (Grid 11) := box36647_10_gram212_leftRows.map Grid.ofRows
private theorem box36647_10_gram212_left_eq : splitChild? row36647Orientation.signs box36647_10_gram212_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram212_left := by decide +kernel

private def box36647_10_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram212_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram212_right : Option (Grid 11) := box36647_10_gram212_rightRows.map Grid.ofRows
private theorem box36647_10_gram212_right_eq : splitChild? row36647Orientation.signs box36647_10_gram212_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram212_right := by decide +kernel

private def box36647_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram212_left.bind (run row36647Orientation.signs 8 0x8541816085a680658654605285a6508681948654915485a6869485946194986495646154))).map Grid.toRows)
private def box36647_10_gram213_run0 : Option (Grid 11) := box36647_10_gram213_run0Rows.map Grid.ofRows
private theorem box36647_10_gram213_run0_eq : (box36647_10_gram212_left.bind (run row36647Orientation.signs 8 0x8541816085a680658654605285a6508681948654915485a6869485946194986495646154)) = box36647_10_gram213_run0 := by decide +kernel

private def box36647_10_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram213_run0.bind (run row36647Orientation.signs 8 0x8541816085a680658654605285a6508681948654))).map Grid.toRows)
private def box36647_10_gram213_run8 : Option (Grid 11) := box36647_10_gram213_run8Rows.map Grid.ofRows
private theorem box36647_10_gram213_run8_eq : (box36647_10_gram213_run0.bind (run row36647Orientation.signs 8 0x8541816085a680658654605285a6508681948654)) = box36647_10_gram213_run8 := by decide +kernel

private def box36647_10_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram213_run8.bind (run row36647Orientation.signs 2 0x85418160))).map Grid.toRows)
private def box36647_10_gram213_run16 : Option (Grid 11) := box36647_10_gram213_run16Rows.map Grid.ofRows
private theorem box36647_10_gram213_run16_eq : (box36647_10_gram213_run8.bind (run row36647Orientation.signs 2 0x85418160)) = box36647_10_gram213_run16 := by decide +kernel

private theorem box36647_10_gram213_run : box36647_10_gram212_left.bind (run row36647Orientation.signs 18 0x8541816085a680658654605285a6508681948654915485a6869485946194986495646154) = box36647_10_gram213_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x8541816085a680658654605285a6508681948654915485a6869485946194986495646154 box36647_10_gram213_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x8541816085a680658654605285a6508681948654 box36647_10_gram213_run8_eq (box36647_10_gram213_run16_eq))

def box36647_10_gram213 : Tree 11 := .close 18 0x8541816085a680658654605285a6508681948654915485a6869485946194986495646154
private theorem box36647_10_gram213_checked : box36647_10_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram212_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram213_run (by decide +kernel)

private def box36647_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram212_right.bind (run row36647Orientation.signs 8 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a650862165806581949864865482549154815485a682a621a642656194956485648654))).map Grid.toRows)
private def box36647_10_gram214_run0 : Option (Grid 11) := box36647_10_gram214_run0Rows.map Grid.ofRows
private theorem box36647_10_gram214_run0_eq : (box36647_10_gram212_right.bind (run row36647Orientation.signs 8 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a650862165806581949864865482549154815485a682a621a642656194956485648654)) = box36647_10_gram214_run0 := by decide +kernel

private def box36647_10_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram214_run0.bind (run row36647Orientation.signs 8 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a6508621658065819498648654825491548154))).map Grid.toRows)
private def box36647_10_gram214_run8 : Option (Grid 11) := box36647_10_gram214_run8Rows.map Grid.ofRows
private theorem box36647_10_gram214_run8_eq : (box36647_10_gram214_run0.bind (run row36647Orientation.signs 8 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a6508621658065819498648654825491548154)) = box36647_10_gram214_run8 := by decide +kernel

private def box36647_10_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram214_run8.bind (run row36647Orientation.signs 8 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a65086))).map Grid.toRows)
private def box36647_10_gram214_run16 : Option (Grid 11) := box36647_10_gram214_run16Rows.map Grid.ofRows
private theorem box36647_10_gram214_run16_eq : (box36647_10_gram214_run8.bind (run row36647Orientation.signs 8 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a65086)) = box36647_10_gram214_run16 := by decide +kernel

private def box36647_10_gram214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram214_run16.bind (run row36647Orientation.signs 8 0x3062605263a1a381508180618541327081603160632085a650868065638486548154))).map Grid.toRows)
private def box36647_10_gram214_run24 : Option (Grid 11) := box36647_10_gram214_run24Rows.map Grid.ofRows
private theorem box36647_10_gram214_run24_eq : (box36647_10_gram214_run16.bind (run row36647Orientation.signs 8 0x3062605263a1a381508180618541327081603160632085a650868065638486548154)) = box36647_10_gram214_run24 := by decide +kernel

private def box36647_10_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram214_run24.bind (run row36647Orientation.signs 8 0x3062605263a1a38150818061854132708160))).map Grid.toRows)
private def box36647_10_gram214_run32 : Option (Grid 11) := box36647_10_gram214_run32Rows.map Grid.ofRows
private theorem box36647_10_gram214_run32_eq : (box36647_10_gram214_run24.bind (run row36647Orientation.signs 8 0x3062605263a1a38150818061854132708160)) = box36647_10_gram214_run32 := by decide +kernel

private def box36647_10_gram214_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram214_run32.bind (run row36647Orientation.signs 1 0x3062))).map Grid.toRows)
private def box36647_10_gram214_run40 : Option (Grid 11) := box36647_10_gram214_run40Rows.map Grid.ofRows
private theorem box36647_10_gram214_run40_eq : (box36647_10_gram214_run32.bind (run row36647Orientation.signs 1 0x3062)) = box36647_10_gram214_run40 := by decide +kernel

private theorem box36647_10_gram214_run : box36647_10_gram212_right.bind (run row36647Orientation.signs 41 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a650862165806581949864865482549154815485a682a621a642656194956485648654) = box36647_10_gram214_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a650862165806581949864865482549154815485a682a621a642656194956485648654 box36647_10_gram214_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a6508621658065819498648654825491548154 box36647_10_gram214_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a65086 box36647_10_gram214_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x3062605263a1a381508180618541327081603160632085a650868065638486548154 box36647_10_gram214_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x3062605263a1a38150818061854132708160 box36647_10_gram214_run32_eq (box36647_10_gram214_run40_eq)))))

def box36647_10_gram214 : Tree 11 := .close 41 0x3062605263a1a381508180618541327081603160632085a65086806563848654815431544382706261526052821085a650862165806581949864865482549154815485a682a621a642656194956485648654
private theorem box36647_10_gram214_checked : box36647_10_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram212_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram214_run (by decide +kernel)

def box36647_10_gram212 : Tree 11 := .split 15 0x85a6865485a6865485a6865485a6865485a686a4915443a8a46560525041 4 6 (-186420925855644) box36647_10_gram213 box36647_10_gram214
private theorem box36647_10_gram212_checked : box36647_10_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram211_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram212_run box36647_10_gram212_left_eq box36647_10_gram212_right_eq box36647_10_gram213_checked box36647_10_gram214_checked

private def box36647_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram211_right.bind (run row36647Orientation.signs 2 0xa4658154))).map Grid.toRows)
private def box36647_10_gram215_run0 : Option (Grid 11) := box36647_10_gram215_run0Rows.map Grid.ofRows
private theorem box36647_10_gram215_run0_eq : (box36647_10_gram211_right.bind (run row36647Orientation.signs 2 0xa4658154)) = box36647_10_gram215_run0 := by decide +kernel

private theorem box36647_10_gram215_run : box36647_10_gram211_right.bind (run row36647Orientation.signs 2 0xa4658154) = box36647_10_gram215_run0 :=
  box36647_10_gram215_run0_eq

private def box36647_10_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram215_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram215_left : Option (Grid 11) := box36647_10_gram215_leftRows.map Grid.ofRows
private theorem box36647_10_gram215_left_eq : splitChild? row36647Orientation.signs box36647_10_gram215_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram215_left := by decide +kernel

private def box36647_10_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram215_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram215_right : Option (Grid 11) := box36647_10_gram215_rightRows.map Grid.ofRows
private theorem box36647_10_gram215_right_eq : splitChild? row36647Orientation.signs box36647_10_gram215_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram215_right := by decide +kernel

private def box36647_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram215_left.bind (run row36647Orientation.signs 8 0x85a6865485a68065865485a6865485a686546052506185a68654615285a62165865421a66194915485a686a486949564))).map Grid.toRows)
private def box36647_10_gram216_run0 : Option (Grid 11) := box36647_10_gram216_run0Rows.map Grid.ofRows
private theorem box36647_10_gram216_run0_eq : (box36647_10_gram215_left.bind (run row36647Orientation.signs 8 0x85a6865485a68065865485a6865485a686546052506185a68654615285a62165865421a66194915485a686a486949564)) = box36647_10_gram216_run0 := by decide +kernel

private def box36647_10_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram216_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68065865485a6865485a686546052506185a68654615285a62165))).map Grid.toRows)
private def box36647_10_gram216_run8 : Option (Grid 11) := box36647_10_gram216_run8Rows.map Grid.ofRows
private theorem box36647_10_gram216_run8_eq : (box36647_10_gram216_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68065865485a6865485a686546052506185a68654615285a62165)) = box36647_10_gram216_run8 := by decide +kernel

private def box36647_10_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram216_run8.bind (run row36647Orientation.signs 8 0x85a6865485a68065865485a6865485a6))).map Grid.toRows)
private def box36647_10_gram216_run16 : Option (Grid 11) := box36647_10_gram216_run16Rows.map Grid.ofRows
private theorem box36647_10_gram216_run16_eq : (box36647_10_gram216_run8.bind (run row36647Orientation.signs 8 0x85a6865485a68065865485a6865485a6)) = box36647_10_gram216_run16 := by decide +kernel

private theorem box36647_10_gram216_run : box36647_10_gram215_left.bind (run row36647Orientation.signs 24 0x85a6865485a68065865485a6865485a686546052506185a68654615285a62165865421a66194915485a686a486949564) = box36647_10_gram216_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x85a6865485a68065865485a6865485a686546052506185a68654615285a62165865421a66194915485a686a486949564 box36647_10_gram216_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x85a6865485a68065865485a6865485a686546052506185a68654615285a62165 box36647_10_gram216_run8_eq (box36647_10_gram216_run16_eq))

private def box36647_10_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram216_run16 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram216_left : Option (Grid 11) := box36647_10_gram216_leftRows.map Grid.ofRows
private theorem box36647_10_gram216_left_eq : splitChild? row36647Orientation.signs box36647_10_gram216_run16 0 0 5 6 (136319630653016) false = box36647_10_gram216_left := by decide +kernel

private def box36647_10_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram216_run16 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram216_right : Option (Grid 11) := box36647_10_gram216_rightRows.map Grid.ofRows
private theorem box36647_10_gram216_right_eq : splitChild? row36647Orientation.signs box36647_10_gram216_run16 0 0 5 6 (136319630653016) true = box36647_10_gram216_right := by decide +kernel

private def box36647_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram216_left.bind (run row36647Orientation.signs 8 0x8041812082a680658194508486549154805460524081506140515021812085a682a681a6a265a1652165806595648564865461546152605250618230))).map Grid.toRows)
private def box36647_10_gram217_run0 : Option (Grid 11) := box36647_10_gram217_run0Rows.map Grid.ofRows
private theorem box36647_10_gram217_run0_eq : (box36647_10_gram216_left.bind (run row36647Orientation.signs 8 0x8041812082a680658194508486549154805460524081506140515021812085a682a681a6a265a1652165806595648564865461546152605250618230)) = box36647_10_gram217_run0 := by decide +kernel

private def box36647_10_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram217_run0.bind (run row36647Orientation.signs 8 0x8041812082a680658194508486549154805460524081506140515021812085a682a681a6a265a16521658065))).map Grid.toRows)
private def box36647_10_gram217_run8 : Option (Grid 11) := box36647_10_gram217_run8Rows.map Grid.ofRows
private theorem box36647_10_gram217_run8_eq : (box36647_10_gram217_run0.bind (run row36647Orientation.signs 8 0x8041812082a680658194508486549154805460524081506140515021812085a682a681a6a265a16521658065)) = box36647_10_gram217_run8 := by decide +kernel

private def box36647_10_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram217_run8.bind (run row36647Orientation.signs 8 0x8041812082a680658194508486549154805460524081506140515021))).map Grid.toRows)
private def box36647_10_gram217_run16 : Option (Grid 11) := box36647_10_gram217_run16Rows.map Grid.ofRows
private theorem box36647_10_gram217_run16_eq : (box36647_10_gram217_run8.bind (run row36647Orientation.signs 8 0x8041812082a680658194508486549154805460524081506140515021)) = box36647_10_gram217_run16 := by decide +kernel

private def box36647_10_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram217_run16.bind (run row36647Orientation.signs 6 0x8041812082a6806581945084))).map Grid.toRows)
private def box36647_10_gram217_run24 : Option (Grid 11) := box36647_10_gram217_run24Rows.map Grid.ofRows
private theorem box36647_10_gram217_run24_eq : (box36647_10_gram217_run16.bind (run row36647Orientation.signs 6 0x8041812082a6806581945084)) = box36647_10_gram217_run24 := by decide +kernel

private theorem box36647_10_gram217_run : box36647_10_gram216_left.bind (run row36647Orientation.signs 30 0x8041812082a680658194508486549154805460524081506140515021812085a682a681a6a265a1652165806595648564865461546152605250618230) = box36647_10_gram217_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x8041812082a680658194508486549154805460524081506140515021812085a682a681a6a265a1652165806595648564865461546152605250618230 box36647_10_gram217_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x8041812082a680658194508486549154805460524081506140515021812085a682a681a6a265a16521658065 box36647_10_gram217_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x8041812082a680658194508486549154805460524081506140515021 box36647_10_gram217_run16_eq (box36647_10_gram217_run24_eq)))

def box36647_10_gram217 : Tree 11 := .close 30 0x8041812082a680658194508486549154805460524081506140515021812085a682a681a6a265a1652165806595648564865461546152605250618230
private theorem box36647_10_gram217_checked : box36647_10_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram216_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram217_run (by decide +kernel)

private def box36647_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram216_right.bind (run row36647Orientation.signs 8 0x40854065508460525042408150618120821085a681a6216580656194865482549154615260525061405185a682a6426595645062))).map Grid.toRows)
private def box36647_10_gram218_run0 : Option (Grid 11) := box36647_10_gram218_run0Rows.map Grid.ofRows
private theorem box36647_10_gram218_run0_eq : (box36647_10_gram216_right.bind (run row36647Orientation.signs 8 0x40854065508460525042408150618120821085a681a6216580656194865482549154615260525061405185a682a6426595645062)) = box36647_10_gram218_run0 := by decide +kernel

private def box36647_10_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram218_run0.bind (run row36647Orientation.signs 8 0x40854065508460525042408150618120821085a681a62165806561948654825491546152))).map Grid.toRows)
private def box36647_10_gram218_run8 : Option (Grid 11) := box36647_10_gram218_run8Rows.map Grid.ofRows
private theorem box36647_10_gram218_run8_eq : (box36647_10_gram218_run0.bind (run row36647Orientation.signs 8 0x40854065508460525042408150618120821085a681a62165806561948654825491546152)) = box36647_10_gram218_run8 := by decide +kernel

private def box36647_10_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram218_run8.bind (run row36647Orientation.signs 8 0x40854065508460525042408150618120821085a6))).map Grid.toRows)
private def box36647_10_gram218_run16 : Option (Grid 11) := box36647_10_gram218_run16Rows.map Grid.ofRows
private theorem box36647_10_gram218_run16_eq : (box36647_10_gram218_run8.bind (run row36647Orientation.signs 8 0x40854065508460525042408150618120821085a6)) = box36647_10_gram218_run16 := by decide +kernel

private def box36647_10_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram218_run16.bind (run row36647Orientation.signs 2 0x40854065))).map Grid.toRows)
private def box36647_10_gram218_run24 : Option (Grid 11) := box36647_10_gram218_run24Rows.map Grid.ofRows
private theorem box36647_10_gram218_run24_eq : (box36647_10_gram218_run16.bind (run row36647Orientation.signs 2 0x40854065)) = box36647_10_gram218_run24 := by decide +kernel

private theorem box36647_10_gram218_run : box36647_10_gram216_right.bind (run row36647Orientation.signs 26 0x40854065508460525042408150618120821085a681a6216580656194865482549154615260525061405185a682a6426595645062) = box36647_10_gram218_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40854065508460525042408150618120821085a681a6216580656194865482549154615260525061405185a682a6426595645062 box36647_10_gram218_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40854065508460525042408150618120821085a681a62165806561948654825491546152 box36647_10_gram218_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x40854065508460525042408150618120821085a6 box36647_10_gram218_run16_eq (box36647_10_gram218_run24_eq)))

def box36647_10_gram218 : Tree 11 := .close 26 0x40854065508460525042408150618120821085a681a6216580656194865482549154615260525061405185a682a6426595645062
private theorem box36647_10_gram218_checked : box36647_10_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram216_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram218_run (by decide +kernel)

def box36647_10_gram216 : Tree 11 := .split 24 0x85a6865485a68065865485a6865485a686546052506185a68654615285a62165865421a66194915485a686a486949564 5 6 (136319630653016) box36647_10_gram217 box36647_10_gram218
private theorem box36647_10_gram216_checked : box36647_10_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram215_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram216_run box36647_10_gram216_left_eq box36647_10_gram216_right_eq box36647_10_gram217_checked box36647_10_gram218_checked

private def box36647_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram215_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654502185a686542154615285a6216586546154425185a661948654915485a621a6426586a461949564))).map Grid.toRows)
private def box36647_10_gram219_run0 : Option (Grid 11) := box36647_10_gram219_run0Rows.map Grid.ofRows
private theorem box36647_10_gram219_run0_eq : (box36647_10_gram215_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654502185a686542154615285a6216586546154425185a661948654915485a621a6426586a461949564)) = box36647_10_gram219_run0 := by decide +kernel

private def box36647_10_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram219_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654502185a686542154615285a6216586546154425185a66194))).map Grid.toRows)
private def box36647_10_gram219_run8 : Option (Grid 11) := box36647_10_gram219_run8Rows.map Grid.ofRows
private theorem box36647_10_gram219_run8_eq : (box36647_10_gram219_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654502185a686542154615285a6216586546154425185a66194)) = box36647_10_gram219_run8 := by decide +kernel

private def box36647_10_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram219_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654502185a686542154))).map Grid.toRows)
private def box36647_10_gram219_run16 : Option (Grid 11) := box36647_10_gram219_run16Rows.map Grid.ofRows
private theorem box36647_10_gram219_run16_eq : (box36647_10_gram219_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654502185a686542154)) = box36647_10_gram219_run16 := by decide +kernel

private def box36647_10_gram219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram219_run16.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_10_gram219_run24 : Option (Grid 11) := box36647_10_gram219_run24Rows.map Grid.ofRows
private theorem box36647_10_gram219_run24_eq : (box36647_10_gram219_run16.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_10_gram219_run24 := by decide +kernel

private theorem box36647_10_gram219_run : box36647_10_gram215_right.bind (run row36647Orientation.signs 26 0x85a6865485a6865485a68654502185a686542154615285a6216586546154425185a661948654915485a621a6426586a461949564) = box36647_10_gram219_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x85a6865485a6865485a68654502185a686542154615285a6216586546154425185a661948654915485a621a6426586a461949564 box36647_10_gram219_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a68654502185a686542154615285a6216586546154425185a66194 box36647_10_gram219_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a68654502185a686542154 box36647_10_gram219_run16_eq (box36647_10_gram219_run24_eq)))

private def box36647_10_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram219_run24 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram219_left : Option (Grid 11) := box36647_10_gram219_leftRows.map Grid.ofRows
private theorem box36647_10_gram219_left_eq : splitChild? row36647Orientation.signs box36647_10_gram219_run24 0 0 5 6 (136319630653016) false = box36647_10_gram219_left := by decide +kernel

private def box36647_10_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram219_run24 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram219_right : Option (Grid 11) := box36647_10_gram219_rightRows.map Grid.ofRows
private theorem box36647_10_gram219_right_eq : splitChild? row36647Orientation.signs box36647_10_gram219_run24 0 0 5 6 (136319630653016) true = box36647_10_gram219_right := by decide +kernel

private def box36647_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram219_left.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495a26542658065819495648564916486546154615260525061))).map Grid.toRows)
private def box36647_10_gram220_run0 : Option (Grid 11) := box36647_10_gram220_run0Rows.map Grid.ofRows
private theorem box36647_10_gram220_run0_eq : (box36647_10_gram219_left.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495a26542658065819495648564916486546154615260525061)) = box36647_10_gram220_run0 := by decide +kernel

private def box36647_10_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram220_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495a265426580658194))).map Grid.toRows)
private def box36647_10_gram220_run8 : Option (Grid 11) := box36647_10_gram220_run8Rows.map Grid.ofRows
private theorem box36647_10_gram220_run8_eq : (box36647_10_gram220_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495a265426580658194)) = box36647_10_gram220_run8 := by decide +kernel

private def box36647_10_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram220_run8.bind (run row36647Orientation.signs 6 0x807387427042408180618120))).map Grid.toRows)
private def box36647_10_gram220_run16 : Option (Grid 11) := box36647_10_gram220_run16Rows.map Grid.ofRows
private theorem box36647_10_gram220_run16_eq : (box36647_10_gram220_run8.bind (run row36647Orientation.signs 6 0x807387427042408180618120)) = box36647_10_gram220_run16 := by decide +kernel

private theorem box36647_10_gram220_run : box36647_10_gram219_left.bind (run row36647Orientation.signs 22 0x807387427042408180618120821082a681a67495a26542658065819495648564916486546154615260525061) = box36647_10_gram220_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x807387427042408180618120821082a681a67495a26542658065819495648564916486546154615260525061 box36647_10_gram220_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x807387427042408180618120821082a681a67495a265426580658194 box36647_10_gram220_run8_eq (box36647_10_gram220_run16_eq))

def box36647_10_gram220 : Tree 11 := .close 22 0x807387427042408180618120821082a681a67495a26542658065819495648564916486546154615260525061
private theorem box36647_10_gram220_checked : box36647_10_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram219_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram220_run (by decide +kernel)

private def box36647_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram219_right.bind (run row36647Orientation.signs 8 0x40a84085a0658065a08450848054854250424081405150218120821085a682a681a6a2654265a16521658065615460525061))).map Grid.toRows)
private def box36647_10_gram221_run0 : Option (Grid 11) := box36647_10_gram221_run0Rows.map Grid.ofRows
private theorem box36647_10_gram221_run0_eq : (box36647_10_gram219_right.bind (run row36647Orientation.signs 8 0x40a84085a0658065a08450848054854250424081405150218120821085a682a681a6a2654265a16521658065615460525061)) = box36647_10_gram221_run0 := by decide +kernel

private def box36647_10_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram221_run0.bind (run row36647Orientation.signs 8 0x40a84085a0658065a08450848054854250424081405150218120821085a682a681a6))).map Grid.toRows)
private def box36647_10_gram221_run8 : Option (Grid 11) := box36647_10_gram221_run8Rows.map Grid.ofRows
private theorem box36647_10_gram221_run8_eq : (box36647_10_gram221_run0.bind (run row36647Orientation.signs 8 0x40a84085a0658065a08450848054854250424081405150218120821085a682a681a6)) = box36647_10_gram221_run8 := by decide +kernel

private def box36647_10_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram221_run8.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084805485425042))).map Grid.toRows)
private def box36647_10_gram221_run16 : Option (Grid 11) := box36647_10_gram221_run16Rows.map Grid.ofRows
private theorem box36647_10_gram221_run16_eq : (box36647_10_gram221_run8.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084805485425042)) = box36647_10_gram221_run16 := by decide +kernel

private def box36647_10_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram221_run16.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_10_gram221_run24 : Option (Grid 11) := box36647_10_gram221_run24Rows.map Grid.ofRows
private theorem box36647_10_gram221_run24_eq : (box36647_10_gram221_run16.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_10_gram221_run24 := by decide +kernel

private theorem box36647_10_gram221_run : box36647_10_gram219_right.bind (run row36647Orientation.signs 25 0x40a84085a0658065a08450848054854250424081405150218120821085a682a681a6a2654265a16521658065615460525061) = box36647_10_gram221_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x40a84085a0658065a08450848054854250424081405150218120821085a682a681a6a2654265a16521658065615460525061 box36647_10_gram221_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x40a84085a0658065a08450848054854250424081405150218120821085a682a681a6 box36647_10_gram221_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x40a84085a0658065a0845084805485425042 box36647_10_gram221_run16_eq (box36647_10_gram221_run24_eq)))

def box36647_10_gram221 : Tree 11 := .close 25 0x40a84085a0658065a08450848054854250424081405150218120821085a682a681a6a2654265a16521658065615460525061
private theorem box36647_10_gram221_checked : box36647_10_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram219_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram221_run (by decide +kernel)

def box36647_10_gram219 : Tree 11 := .split 26 0x85a6865485a6865485a68654502185a686542154615285a6216586546154425185a661948654915485a621a6426586a461949564 5 6 (136319630653016) box36647_10_gram220 box36647_10_gram221
private theorem box36647_10_gram219_checked : box36647_10_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram215_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram219_run box36647_10_gram219_left_eq box36647_10_gram219_right_eq box36647_10_gram220_checked box36647_10_gram221_checked

def box36647_10_gram215 : Tree 11 := .split 2 0xa4658154 4 6 (-186420925855644) box36647_10_gram216 box36647_10_gram219
private theorem box36647_10_gram215_checked : box36647_10_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram211_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram215_run box36647_10_gram215_left_eq box36647_10_gram215_right_eq box36647_10_gram216_checked box36647_10_gram219_checked

def box36647_10_gram211 : Tree 11 := .split 3 0x42a6a2655062 4 5 (11066392646450) box36647_10_gram212 box36647_10_gram215
private theorem box36647_10_gram211_checked : box36647_10_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram203_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram211_run box36647_10_gram211_left_eq box36647_10_gram211_right_eq box36647_10_gram212_checked box36647_10_gram215_checked

def box36647_10_gram203 : Tree 11 := .split 3 0xa49686946194 5 6 (123794306852360) box36647_10_gram204 box36647_10_gram211
theorem box36647_10_gram203_checked : box36647_10_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram202_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram203_run box36647_10_gram203_left_eq box36647_10_gram203_right_eq box36647_10_gram204_checked box36647_10_gram211_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
