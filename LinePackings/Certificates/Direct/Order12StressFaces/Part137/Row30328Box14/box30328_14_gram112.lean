module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_14_gram112_run : box30328_14_gram111_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram111_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram111_left

private def box30328_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram111_left 0 0 5 7 (-162901746980322) false).map Grid.toRows)
private def box30328_14_gram112_left : Option (Grid 12) := box30328_14_gram112_leftRows.map Grid.ofRows
private theorem box30328_14_gram112_left_eq : splitChild? row30328Orientation.signs box30328_14_gram111_left 0 0 5 7 (-162901746980322) false = box30328_14_gram112_left := by decide +kernel

private def box30328_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram111_left 0 0 5 7 (-162901746980322) true).map Grid.toRows)
private def box30328_14_gram112_right : Option (Grid 12) := box30328_14_gram112_rightRows.map Grid.ofRows
private theorem box30328_14_gram112_right_eq : splitChild? row30328Orientation.signs box30328_14_gram111_left 0 0 5 7 (-162901746980322) true = box30328_14_gram112_right := by decide +kernel

private def box30328_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram112_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram113_run0 : Option (Grid 12) := box30328_14_gram113_run0Rows.map Grid.ofRows
private theorem box30328_14_gram113_run0_eq : (box30328_14_gram112_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75)) = box30328_14_gram113_run0 := by decide +kernel

private theorem box30328_14_gram113_run : box30328_14_gram112_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75) = box30328_14_gram113_run0 :=
  box30328_14_gram113_run0_eq

private def box30328_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram113_run0 0 0 0 5 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram113_left : Option (Grid 12) := box30328_14_gram113_leftRows.map Grid.ofRows
private theorem box30328_14_gram113_left_eq : splitChild? row30328Orientation.signs box30328_14_gram113_run0 0 0 0 5 (137029133327610) false = box30328_14_gram113_left := by decide +kernel

private def box30328_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram113_run0 0 0 0 5 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram113_right : Option (Grid 12) := box30328_14_gram113_rightRows.map Grid.ofRows
private theorem box30328_14_gram113_right_eq : splitChild? row30328Orientation.signs box30328_14_gram113_run0 0 0 0 5 (137029133327610) true = box30328_14_gram113_right := by decide +kernel

private def box30328_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram113_left.bind (run row30328Orientation.signs 32 0x63a993b898b686536572a37263725372a6b076b065b0b9a053a072a032a0ba70a370a270ba50b31053b731b790a750a7907672b571a570a597a2b3a290a2a372a0726072b071a051a1b071b075a072a032a0a370a27092a672b571a5b0a570a5a672a072b052b271a051a1b072a0ba70a67072b5b2a5b0a5a0726072b052b271a05172a0ba70a1207120b0a5b052a0512150))).map Grid.toRows)
private def box30328_14_gram114_run0 : Option (Grid 12) := box30328_14_gram114_run0Rows.map Grid.ofRows
private theorem box30328_14_gram114_run0_eq : (box30328_14_gram113_left.bind (run row30328Orientation.signs 32 0x63a993b898b686536572a37263725372a6b076b065b0b9a053a072a032a0ba70a370a270ba50b31053b731b790a750a7907672b571a570a597a2b3a290a2a372a0726072b071a051a1b071b075a072a032a0a370a27092a672b571a5b0a570a5a672a072b052b271a051a1b072a0ba70a67072b5b2a5b0a5a0726072b052b271a05172a0ba70a1207120b0a5b052a0512150)) = box30328_14_gram114_run0 := by decide +kernel

private def box30328_14_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram114_run0.bind (run row30328Orientation.signs 32 0x63a993b898b686536572a37263725372a6b076b065b0b9a053a072a032a0ba70a370a270ba50b31053b731b790a750a7907672b571a570a597a2b3a290a2a372a0726072b071a051a1b071b075a072a032a0))).map Grid.toRows)
private def box30328_14_gram114_run32 : Option (Grid 12) := box30328_14_gram114_run32Rows.map Grid.ofRows
private theorem box30328_14_gram114_run32_eq : (box30328_14_gram114_run0.bind (run row30328Orientation.signs 32 0x63a993b898b686536572a37263725372a6b076b065b0b9a053a072a032a0ba70a370a270ba50b31053b731b790a750a7907672b571a570a597a2b3a290a2a372a0726072b071a051a1b071b075a072a032a0)) = box30328_14_gram114_run32 := by decide +kernel

private def box30328_14_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram114_run32.bind (run row30328Orientation.signs 9 0x63a993b898b686536572a37263725372a6b0))).map Grid.toRows)
private def box30328_14_gram114_run64 : Option (Grid 12) := box30328_14_gram114_run64Rows.map Grid.ofRows
private theorem box30328_14_gram114_run64_eq : (box30328_14_gram114_run32.bind (run row30328Orientation.signs 9 0x63a993b898b686536572a37263725372a6b0)) = box30328_14_gram114_run64 := by decide +kernel

private theorem box30328_14_gram114_run : box30328_14_gram113_left.bind (run row30328Orientation.signs 73 0x63a993b898b686536572a37263725372a6b076b065b0b9a053a072a032a0ba70a370a270ba50b31053b731b790a750a7907672b571a570a597a2b3a290a2a372a0726072b071a051a1b071b075a072a032a0a370a27092a672b571a5b0a570a5a672a072b052b271a051a1b072a0ba70a67072b5b2a5b0a5a0726072b052b271a05172a0ba70a1207120b0a5b052a0512150) = box30328_14_gram114_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x63a993b898b686536572a37263725372a6b076b065b0b9a053a072a032a0ba70a370a270ba50b31053b731b790a750a7907672b571a570a597a2b3a290a2a372a0726072b071a051a1b071b075a072a032a0a370a27092a672b571a5b0a570a5a672a072b052b271a051a1b072a0ba70a67072b5b2a5b0a5a0726072b052b271a05172a0ba70a1207120b0a5b052a0512150 box30328_14_gram114_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x63a993b898b686536572a37263725372a6b076b065b0b9a053a072a032a0ba70a370a270ba50b31053b731b790a750a7907672b571a570a597a2b3a290a2a372a0726072b071a051a1b071b075a072a032a0 box30328_14_gram114_run32_eq (box30328_14_gram114_run64_eq))

def box30328_14_gram114 : Tree 12 := .close 73 0x63a993b898b686536572a37263725372a6b076b065b0b9a053a072a032a0ba70a370a270ba50b31053b731b790a750a7907672b571a570a597a2b3a290a2a372a0726072b071a051a1b071b075a072a032a0a370a27092a672b571a5b0a570a5a672a072b052b271a051a1b072a0ba70a67072b5b2a5b0a5a0726072b052b271a05172a0ba70a1207120b0a5b052a0512150
private theorem box30328_14_gram114_checked : box30328_14_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram113_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram114_run (by decide +kernel)

private def box30328_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram113_right.bind (run row30328Orientation.signs 32 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba92a671a570a2a672a0726072b052b271b071a051a1b071b061b072a0ba70a670a270ba5072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a05172a0ba70712072b5a1b5b2a5a072b052b27172a0ba707120b052a05140512150))).map Grid.toRows)
private def box30328_14_gram115_run0 : Option (Grid 12) := box30328_14_gram115_run0Rows.map Grid.ofRows
private theorem box30328_14_gram115_run0_eq : (box30328_14_gram113_right.bind (run row30328Orientation.signs 32 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba92a671a570a2a672a0726072b052b271b071a051a1b071b061b072a0ba70a670a270ba5072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a05172a0ba70712072b5a1b5b2a5a072b052b27172a0ba707120b052a05140512150)) = box30328_14_gram115_run0 := by decide +kernel

private def box30328_14_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram115_run0.bind (run row30328Orientation.signs 32 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba92a671a570a2a672a0726072b052b271b071a051a1b071b061b072a0ba70a670a270ba5072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5))).map Grid.toRows)
private def box30328_14_gram115_run32 : Option (Grid 12) := box30328_14_gram115_run32Rows.map Grid.ofRows
private theorem box30328_14_gram115_run32_eq : (box30328_14_gram115_run0.bind (run row30328Orientation.signs 32 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba92a671a570a2a672a0726072b052b271b071a051a1b071b061b072a0ba70a670a270ba5072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5)) = box30328_14_gram115_run32 := by decide +kernel

private def box30328_14_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram115_run32.bind (run row30328Orientation.signs 32 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba))).map Grid.toRows)
private def box30328_14_gram115_run64 : Option (Grid 12) := box30328_14_gram115_run64Rows.map Grid.ofRows
private theorem box30328_14_gram115_run64_eq : (box30328_14_gram115_run32.bind (run row30328Orientation.signs 32 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba)) = box30328_14_gram115_run64 := by decide +kernel

private def box30328_14_gram115_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram115_run64.bind (run row30328Orientation.signs 32 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051))).map Grid.toRows)
private def box30328_14_gram115_run96 : Option (Grid 12) := box30328_14_gram115_run96Rows.map Grid.ofRows
private theorem box30328_14_gram115_run96_eq : (box30328_14_gram115_run64.bind (run row30328Orientation.signs 32 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051)) = box30328_14_gram115_run96 := by decide +kernel

private def box30328_14_gram115_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram115_run96.bind (run row30328Orientation.signs 21 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a0))).map Grid.toRows)
private def box30328_14_gram115_run128 : Option (Grid 12) := box30328_14_gram115_run128Rows.map Grid.ofRows
private theorem box30328_14_gram115_run128_eq : (box30328_14_gram115_run96.bind (run row30328Orientation.signs 21 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a0)) = box30328_14_gram115_run128 := by decide +kernel

private theorem box30328_14_gram115_run : box30328_14_gram113_right.bind (run row30328Orientation.signs 149 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba92a671a570a2a672a0726072b052b271b071a051a1b071b061b072a0ba70a670a270ba5072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a05172a0ba70712072b5a1b5b2a5a072b052b27172a0ba707120b052a05140512150) = box30328_14_gram115_run128 :=
  run_from_eq row30328Orientation.signs 32 117 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba92a671a570a2a672a0726072b052b271b071a051a1b071b061b072a0ba70a670a270ba5072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a05172a0ba70712072b5a1b5b2a5a072b052b27172a0ba707120b052a05140512150 box30328_14_gram115_run0_eq (run_from_eq row30328Orientation.signs 32 85 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba92a671a570a2a672a0726072b052b271b071a051a1b071b061b072a0ba70a670a270ba5072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5 box30328_14_gram115_run32_eq (run_from_eq row30328Orientation.signs 32 53 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba box30328_14_gram115_run64_eq (run_from_eq row30328Orientation.signs 32 21 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051 box30328_14_gram115_run96_eq (box30328_14_gram115_run128_eq))))

def box30328_14_gram115 : Tree 12 := .close 149 0x421040a9a496429692762176907672b571a597a2a6726472a072607276b192719071a451a1b071b097a072a0ba70a270b1707410421075ba21ba74a964a961a940a990a790a6429692769176907672b571a597a290a270a2a67291726172a0726072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b17075ba21ba64a9927672b571a597a26072b052b071a451a051a6b076b0a1b071b0b2a072a0ba70a270b170ba5075ba92a671a570a2a672a0726072b052b271b071a051a1b071b061b072a0ba70a670a270ba5072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a05172a0ba70712072b5a1b5b2a5a072b052b27172a0ba707120b052a05140512150
private theorem box30328_14_gram115_checked : box30328_14_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram113_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram115_run (by decide +kernel)

def box30328_14_gram113 : Tree 12 := .split 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75 0 5 (137029133327610) box30328_14_gram114 box30328_14_gram115
private theorem box30328_14_gram113_checked : box30328_14_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram113_run box30328_14_gram113_left_eq box30328_14_gram113_right_eq box30328_14_gram114_checked box30328_14_gram115_checked

private def box30328_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram112_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_14_gram116_run0 : Option (Grid 12) := box30328_14_gram116_run0Rows.map Grid.ofRows
private theorem box30328_14_gram116_run0_eq : (box30328_14_gram112_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_14_gram116_run0 := by decide +kernel

private theorem box30328_14_gram116_run : box30328_14_gram112_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_14_gram116_run0 :=
  box30328_14_gram116_run0_eq

private def box30328_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram116_run0 0 0 0 5 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram116_left : Option (Grid 12) := box30328_14_gram116_leftRows.map Grid.ofRows
private theorem box30328_14_gram116_left_eq : splitChild? row30328Orientation.signs box30328_14_gram116_run0 0 0 0 5 (137029133327610) false = box30328_14_gram116_left := by decide +kernel

private def box30328_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram116_run0 0 0 0 5 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram116_right : Option (Grid 12) := box30328_14_gram116_rightRows.map Grid.ofRows
private theorem box30328_14_gram116_right_eq : splitChild? row30328Orientation.signs box30328_14_gram116_run0 0 0 0 5 (137029133327610) true = box30328_14_gram116_right := by decide +kernel

private def box30328_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram116_left.bind (run row30328Orientation.signs 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_14_gram117_run0 : Option (Grid 12) := box30328_14_gram117_run0Rows.map Grid.ofRows
private theorem box30328_14_gram117_run0_eq : (box30328_14_gram116_left.bind (run row30328Orientation.signs 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150)) = box30328_14_gram117_run0 := by decide +kernel

private theorem box30328_14_gram117_run : box30328_14_gram116_left.bind (run row30328Orientation.signs 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150) = box30328_14_gram117_run0 :=
  box30328_14_gram117_run0_eq

def box30328_14_gram117 : Tree 12 := .close 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150
private theorem box30328_14_gram117_checked : box30328_14_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram116_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram117_run (by decide +kernel)

private def box30328_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram116_right.bind (run row30328Orientation.signs 5 0x72b5b052b251a0512150))).map Grid.toRows)
private def box30328_14_gram118_run0 : Option (Grid 12) := box30328_14_gram118_run0Rows.map Grid.ofRows
private theorem box30328_14_gram118_run0_eq : (box30328_14_gram116_right.bind (run row30328Orientation.signs 5 0x72b5b052b251a0512150)) = box30328_14_gram118_run0 := by decide +kernel

private theorem box30328_14_gram118_run : box30328_14_gram116_right.bind (run row30328Orientation.signs 5 0x72b5b052b251a0512150) = box30328_14_gram118_run0 :=
  box30328_14_gram118_run0_eq

private def box30328_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram118_run0 0 0 0 7 (44323107843746) false).map Grid.toRows)
private def box30328_14_gram118_left : Option (Grid 12) := box30328_14_gram118_leftRows.map Grid.ofRows
private theorem box30328_14_gram118_left_eq : splitChild? row30328Orientation.signs box30328_14_gram118_run0 0 0 0 7 (44323107843746) false = box30328_14_gram118_left := by decide +kernel

private def box30328_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram118_run0 0 0 0 7 (44323107843746) true).map Grid.toRows)
private def box30328_14_gram118_right : Option (Grid 12) := box30328_14_gram118_rightRows.map Grid.ofRows
private theorem box30328_14_gram118_right_eq : splitChild? row30328Orientation.signs box30328_14_gram118_run0 0 0 0 7 (44323107843746) true = box30328_14_gram118_right := by decide +kernel

private def box30328_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram118_left.bind (run row30328Orientation.signs 11 0xb0a7b075a075b052a051a120b210a0b7b0a7a07272a0))).map Grid.toRows)
private def box30328_14_gram119_run0 : Option (Grid 12) := box30328_14_gram119_run0Rows.map Grid.ofRows
private theorem box30328_14_gram119_run0_eq : (box30328_14_gram118_left.bind (run row30328Orientation.signs 11 0xb0a7b075a075b052a051a120b210a0b7b0a7a07272a0)) = box30328_14_gram119_run0 := by decide +kernel

private theorem box30328_14_gram119_run : box30328_14_gram118_left.bind (run row30328Orientation.signs 11 0xb0a7b075a075b052a051a120b210a0b7b0a7a07272a0) = box30328_14_gram119_run0 :=
  box30328_14_gram119_run0_eq

def box30328_14_gram119 : Tree 12 := .close 11 0xb0a7b075a075b052a051a120b210a0b7b0a7a07272a0
private theorem box30328_14_gram119_checked : box30328_14_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram118_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram119_run (by decide +kernel)

private theorem box30328_14_gram120_run : box30328_14_gram118_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram118_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram118_right

private def box30328_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram118_right 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram120_left : Option (Grid 12) := box30328_14_gram120_leftRows.map Grid.ofRows
private theorem box30328_14_gram120_left_eq : splitChild? row30328Orientation.signs box30328_14_gram118_right 0 0 5 7 (-141073294250229) false = box30328_14_gram120_left := by decide +kernel

private def box30328_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram118_right 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram120_right : Option (Grid 12) := box30328_14_gram120_rightRows.map Grid.ofRows
private theorem box30328_14_gram120_right_eq : splitChild? row30328Orientation.signs box30328_14_gram118_right 0 0 5 7 (-141073294250229) true = box30328_14_gram120_right := by decide +kernel

private def box30328_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram120_left.bind (run row30328Orientation.signs 10 0xa075a072a05172a0725072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram121_run0 : Option (Grid 12) := box30328_14_gram121_run0Rows.map Grid.ofRows
private theorem box30328_14_gram121_run0_eq : (box30328_14_gram120_left.bind (run row30328Orientation.signs 10 0xa075a072a05172a0725072b5a1b5a0b5b2a5ba75)) = box30328_14_gram121_run0 := by decide +kernel

private theorem box30328_14_gram121_run : box30328_14_gram120_left.bind (run row30328Orientation.signs 10 0xa075a072a05172a0725072b5a1b5a0b5b2a5ba75) = box30328_14_gram121_run0 :=
  box30328_14_gram121_run0_eq

def box30328_14_gram121 : Tree 12 := .close 10 0xa075a072a05172a0725072b5a1b5a0b5b2a5ba75
private theorem box30328_14_gram121_checked : box30328_14_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram121_run (by decide +kernel)

private def box30328_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram120_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_14_gram122_run0 : Option (Grid 12) := box30328_14_gram122_run0Rows.map Grid.ofRows
private theorem box30328_14_gram122_run0_eq : (box30328_14_gram120_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75)) = box30328_14_gram122_run0 := by decide +kernel

private theorem box30328_14_gram122_run : box30328_14_gram120_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75) = box30328_14_gram122_run0 :=
  box30328_14_gram122_run0_eq

def box30328_14_gram122 : Tree 12 := .close 7 0x70517150712072b5b2a571a5ba75
private theorem box30328_14_gram122_checked : box30328_14_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram122_run (by decide +kernel)

def box30328_14_gram120 : Tree 12 := .split 0 0x0 5 7 (-141073294250229) box30328_14_gram121 box30328_14_gram122
private theorem box30328_14_gram120_checked : box30328_14_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram118_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram120_run box30328_14_gram120_left_eq box30328_14_gram120_right_eq box30328_14_gram121_checked box30328_14_gram122_checked

def box30328_14_gram118 : Tree 12 := .split 5 0x72b5b052b251a0512150 0 7 (44323107843746) box30328_14_gram119 box30328_14_gram120
private theorem box30328_14_gram118_checked : box30328_14_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram116_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram118_run box30328_14_gram118_left_eq box30328_14_gram118_right_eq box30328_14_gram119_checked box30328_14_gram120_checked

def box30328_14_gram116 : Tree 12 := .split 2 0xa1b5ba75 0 5 (137029133327610) box30328_14_gram117 box30328_14_gram118
private theorem box30328_14_gram116_checked : box30328_14_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram116_run box30328_14_gram116_left_eq box30328_14_gram116_right_eq box30328_14_gram117_checked box30328_14_gram118_checked

def box30328_14_gram112 : Tree 12 := .split 0 0x0 5 7 (-162901746980322) box30328_14_gram113 box30328_14_gram116
theorem box30328_14_gram112_checked : box30328_14_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram111_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram112_run box30328_14_gram112_left_eq box30328_14_gram112_right_eq box30328_14_gram113_checked box30328_14_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
