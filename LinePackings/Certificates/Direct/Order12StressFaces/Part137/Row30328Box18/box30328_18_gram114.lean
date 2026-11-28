module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_18_gram114_run : box30328_18_gram113_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram113_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram113_left

private def box30328_18_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram113_left 0 0 5 7 (-164549377530908) false).map Grid.toRows)
private def box30328_18_gram114_left : Option (Grid 12) := box30328_18_gram114_leftRows.map Grid.ofRows
private theorem box30328_18_gram114_left_eq : splitChild? row30328Orientation.signs box30328_18_gram113_left 0 0 5 7 (-164549377530908) false = box30328_18_gram114_left := by decide +kernel

private def box30328_18_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram113_left 0 0 5 7 (-164549377530908) true).map Grid.toRows)
private def box30328_18_gram114_right : Option (Grid 12) := box30328_18_gram114_rightRows.map Grid.ofRows
private theorem box30328_18_gram114_right_eq : splitChild? row30328Orientation.signs box30328_18_gram113_left 0 0 5 7 (-164549377530908) true = box30328_18_gram114_right := by decide +kernel

private def box30328_18_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram114_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram115_run0 : Option (Grid 12) := box30328_18_gram115_run0Rows.map Grid.ofRows
private theorem box30328_18_gram115_run0_eq : (box30328_18_gram114_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75)) = box30328_18_gram115_run0 := by decide +kernel

private theorem box30328_18_gram115_run : box30328_18_gram114_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75) = box30328_18_gram115_run0 :=
  box30328_18_gram115_run0_eq

private def box30328_18_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram115_run0 0 0 0 5 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram115_left : Option (Grid 12) := box30328_18_gram115_leftRows.map Grid.ofRows
private theorem box30328_18_gram115_left_eq : splitChild? row30328Orientation.signs box30328_18_gram115_run0 0 0 0 5 (138304980232201) false = box30328_18_gram115_left := by decide +kernel

private def box30328_18_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram115_run0 0 0 0 5 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram115_right : Option (Grid 12) := box30328_18_gram115_rightRows.map Grid.ofRows
private theorem box30328_18_gram115_right_eq : splitChild? row30328Orientation.signs box30328_18_gram115_run0 0 0 0 5 (138304980232201) true = box30328_18_gram115_right := by decide +kernel

private def box30328_18_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram115_left.bind (run row30328Orientation.signs 32 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6907697a2b3a290a270a2a672a372a07260726052b071a6b076b065b071b0b2a072a032a0a370a270b17092a672b571a570a2a672a0726072b07171b075a072a0ba70a670a27072b571a5b0a5a0726072b052b271a05172a0ba70a12072b5a072b052b271a05172a0712072b5a1b5b2a571a5a051ba70a120b0a5b052a0512150))).map Grid.toRows)
private def box30328_18_gram116_run0 : Option (Grid 12) := box30328_18_gram116_run0Rows.map Grid.ofRows
private theorem box30328_18_gram116_run0_eq : (box30328_18_gram115_left.bind (run row30328Orientation.signs 32 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6907697a2b3a290a270a2a672a372a07260726052b071a6b076b065b071b0b2a072a032a0a370a270b17092a672b571a570a2a672a0726072b07171b075a072a0ba70a670a27072b571a5b0a5a0726072b052b271a05172a0ba70a12072b5a072b052b271a05172a0712072b5a1b5b2a571a5a051ba70a120b0a5b052a0512150)) = box30328_18_gram116_run0 := by decide +kernel

private def box30328_18_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram116_run0.bind (run row30328Orientation.signs 32 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6907697a2b3a290a270a2a672a372a07260726052b071a6b076b065b071b0b2a072a032a0a370a270b17092a672b571a570a2a672a0726072b07171b075a072a0))).map Grid.toRows)
private def box30328_18_gram116_run32 : Option (Grid 12) := box30328_18_gram116_run32Rows.map Grid.ofRows
private theorem box30328_18_gram116_run32_eq : (box30328_18_gram116_run0.bind (run row30328Orientation.signs 32 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6907697a2b3a290a270a2a672a372a07260726052b071a6b076b065b071b0b2a072a032a0a370a270b17092a672b571a570a2a672a0726072b07171b075a072a0)) = box30328_18_gram116_run32 := by decide +kernel

private def box30328_18_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram116_run32.bind (run row30328Orientation.signs 32 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6))).map Grid.toRows)
private def box30328_18_gram116_run64 : Option (Grid 12) := box30328_18_gram116_run64Rows.map Grid.ofRows
private theorem box30328_18_gram116_run64_eq : (box30328_18_gram116_run32.bind (run row30328Orientation.signs 32 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6)) = box30328_18_gram116_run64 := by decide +kernel

private def box30328_18_gram116_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram116_run64.bind (run row30328Orientation.signs 1 0x6341))).map Grid.toRows)
private def box30328_18_gram116_run96 : Option (Grid 12) := box30328_18_gram116_run96Rows.map Grid.ofRows
private theorem box30328_18_gram116_run96_eq : (box30328_18_gram116_run64.bind (run row30328Orientation.signs 1 0x6341)) = box30328_18_gram116_run96 := by decide +kernel

private theorem box30328_18_gram116_run : box30328_18_gram115_left.bind (run row30328Orientation.signs 97 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6907697a2b3a290a270a2a672a372a07260726052b071a6b076b065b071b0b2a072a032a0a370a270b17092a672b571a570a2a672a0726072b07171b075a072a0ba70a670a27072b571a5b0a5a0726072b052b271a05172a0ba70a12072b5a072b052b271a05172a0712072b5a1b5b2a571a5a051ba70a120b0a5b052a0512150) = box30328_18_gram116_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6907697a2b3a290a270a2a672a372a07260726052b071a6b076b065b071b0b2a072a032a0a370a270b17092a672b571a570a2a672a0726072b07171b075a072a0ba70a670a27072b571a5b0a5a0726072b052b271a05172a0ba70a12072b5a072b052b271a05172a0712072b5a1b5b2a571a5a051ba70a120b0a5b052a0512150 box30328_18_gram116_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6907697a2b3a290a270a2a672a372a07260726052b071a6b076b065b071b0b2a072a032a0a370a270b17092a672b571a570a2a672a0726072b07171b075a072a0 box30328_18_gram116_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6 box30328_18_gram116_run64_eq (box30328_18_gram116_run96_eq)))

def box30328_18_gram116 : Tree 12 := .close 97 0x6341431064a961a940a943b831b79176907671a56385865363726172a072a451a6b076b065b0a1b071b097a075a072a032a0b3702170b310531053b731b790a790a6907697a2b3a290a270a2a672a372a07260726052b071a6b076b065b071b0b2a072a032a0a370a270b17092a672b571a570a2a672a0726072b07171b075a072a0ba70a670a27072b571a5b0a5a0726072b052b271a05172a0ba70a12072b5a072b052b271a05172a0712072b5a1b5b2a571a5a051ba70a120b0a5b052a0512150
private theorem box30328_18_gram116_checked : box30328_18_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram115_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram116_run (by decide +kernel)

private def box30328_18_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram115_right.bind (run row30328Orientation.signs 5 0x4210b0a5b05240512150))).map Grid.toRows)
private def box30328_18_gram117_run0 : Option (Grid 12) := box30328_18_gram117_run0Rows.map Grid.ofRows
private theorem box30328_18_gram117_run0_eq : (box30328_18_gram115_right.bind (run row30328Orientation.signs 5 0x4210b0a5b05240512150)) = box30328_18_gram117_run0 := by decide +kernel

private theorem box30328_18_gram117_run : box30328_18_gram115_right.bind (run row30328Orientation.signs 5 0x4210b0a5b05240512150) = box30328_18_gram117_run0 :=
  box30328_18_gram117_run0_eq

private def box30328_18_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram117_run0 0 0 0 7 (46314921535971) false).map Grid.toRows)
private def box30328_18_gram117_left : Option (Grid 12) := box30328_18_gram117_leftRows.map Grid.ofRows
private theorem box30328_18_gram117_left_eq : splitChild? row30328Orientation.signs box30328_18_gram117_run0 0 0 0 7 (46314921535971) false = box30328_18_gram117_left := by decide +kernel

private def box30328_18_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram117_run0 0 0 0 7 (46314921535971) true).map Grid.toRows)
private def box30328_18_gram117_right : Option (Grid 12) := box30328_18_gram117_rightRows.map Grid.ofRows
private theorem box30328_18_gram117_right_eq : splitChild? row30328Orientation.signs box30328_18_gram117_run0 0 0 0 7 (46314921535971) true = box30328_18_gram117_right := by decide +kernel

private def box30328_18_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram117_left.bind (run row30328Orientation.signs 27 0xa571a1b071b0ba70b17071a5a072b052b271b071a051a1b071b0ba70b17021707120721072b571a5a172a072b052b27171b072a07120))).map Grid.toRows)
private def box30328_18_gram118_run0 : Option (Grid 12) := box30328_18_gram118_run0Rows.map Grid.ofRows
private theorem box30328_18_gram118_run0_eq : (box30328_18_gram117_left.bind (run row30328Orientation.signs 27 0xa571a1b071b0ba70b17071a5a072b052b271b071a051a1b071b0ba70b17021707120721072b571a5a172a072b052b27171b072a07120)) = box30328_18_gram118_run0 := by decide +kernel

private theorem box30328_18_gram118_run : box30328_18_gram117_left.bind (run row30328Orientation.signs 27 0xa571a1b071b0ba70b17071a5a072b052b271b071a051a1b071b0ba70b17021707120721072b571a5a172a072b052b27171b072a07120) = box30328_18_gram118_run0 :=
  box30328_18_gram118_run0_eq

def box30328_18_gram118 : Tree 12 := .close 27 0xa571a1b071b0ba70b17071a5a072b052b271b071a051a1b071b0ba70b17021707120721072b571a5a172a072b052b27171b072a07120
private theorem box30328_18_gram118_checked : box30328_18_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram117_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram118_run (by decide +kernel)

private theorem box30328_18_gram119_run : box30328_18_gram117_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram117_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram117_right

private def box30328_18_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram117_right 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram119_left : Option (Grid 12) := box30328_18_gram119_leftRows.map Grid.ofRows
private theorem box30328_18_gram119_left_eq : splitChild? row30328Orientation.signs box30328_18_gram117_right 0 0 5 7 (-185923450892641) false = box30328_18_gram119_left := by decide +kernel

private def box30328_18_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram117_right 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram119_right : Option (Grid 12) := box30328_18_gram119_rightRows.map Grid.ofRows
private theorem box30328_18_gram119_right_eq : splitChild? row30328Orientation.signs box30328_18_gram117_right 0 0 5 7 (-185923450892641) true = box30328_18_gram119_right := by decide +kernel

private def box30328_18_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram119_left.bind (run row30328Orientation.signs 32 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071a451a051a6b076b0a1b071b0b2a072a032a0ba70b370a270b170b31031b792a6a672a372a0726072b05274b1b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_18_gram120_run0 : Option (Grid 12) := box30328_18_gram120_run0Rows.map Grid.ofRows
private theorem box30328_18_gram120_run0_eq : (box30328_18_gram119_left.bind (run row30328Orientation.signs 32 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071a451a051a6b076b0a1b071b0b2a072a032a0ba70b370a270b170b31031b792a6a672a372a0726072b05274b1b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_18_gram120_run0 := by decide +kernel

private def box30328_18_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram120_run0.bind (run row30328Orientation.signs 32 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071a451a051a6b076b0a1b071b0b2a072a032a0ba70b370a270b170b31031b792a6a672a372a0726072b05274b1b071a051a6b076b0a1b071b065a0b3a0b2a072a0))).map Grid.toRows)
private def box30328_18_gram120_run32 : Option (Grid 12) := box30328_18_gram120_run32Rows.map Grid.ofRows
private theorem box30328_18_gram120_run32_eq : (box30328_18_gram120_run0.bind (run row30328Orientation.signs 32 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071a451a051a6b076b0a1b071b0b2a072a032a0ba70b370a270b170b31031b792a6a672a372a0726072b05274b1b071a051a6b076b0a1b071b065a0b3a0b2a072a0)) = box30328_18_gram120_run32 := by decide +kernel

private def box30328_18_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram120_run32.bind (run row30328Orientation.signs 32 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071))).map Grid.toRows)
private def box30328_18_gram120_run64 : Option (Grid 12) := box30328_18_gram120_run64Rows.map Grid.ofRows
private theorem box30328_18_gram120_run64_eq : (box30328_18_gram120_run32.bind (run row30328Orientation.signs 32 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071)) = box30328_18_gram120_run64 := by decide +kernel

private def box30328_18_gram120_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram120_run64.bind (run row30328Orientation.signs 27 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a3726372))).map Grid.toRows)
private def box30328_18_gram120_run96 : Option (Grid 12) := box30328_18_gram120_run96Rows.map Grid.ofRows
private theorem box30328_18_gram120_run96_eq : (box30328_18_gram120_run64.bind (run row30328Orientation.signs 27 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a3726372)) = box30328_18_gram120_run96 := by decide +kernel

private theorem box30328_18_gram120_run : box30328_18_gram119_left.bind (run row30328Orientation.signs 123 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071a451a051a6b076b0a1b071b0b2a072a032a0ba70b370a270b170b31031b792a6a672a372a0726072b05274b1b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75) = box30328_18_gram120_run96 :=
  run_from_eq row30328Orientation.signs 32 91 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071a451a051a6b076b0a1b071b0b2a072a032a0ba70b370a270b170b31031b792a6a672a372a0726072b05274b1b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75 box30328_18_gram120_run0_eq (run_from_eq row30328Orientation.signs 32 59 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071a451a051a6b076b0a1b071b0b2a072a032a0ba70b370a270b170b31031b792a6a672a372a0726072b05274b1b071a051a6b076b0a1b071b065a0b3a0b2a072a0 box30328_18_gram120_run32_eq (run_from_eq row30328Orientation.signs 32 27 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071 box30328_18_gram120_run64_eq (box30328_18_gram120_run96_eq)))

def box30328_18_gram120 : Tree 12 := .close 123 0xa742a432743243717461643132a04310421064a961a940a963b843b831b790a77496429692769076865397a290a2a6726472a372637291726172a451a0514231a6b076b065b0a1b071b072a032a0ba70a270b1703170ba507410b310531021ba64a942a943b853b731b7927697a2a3726072b052b071a451a051a6b076b0a1b071b0b2a072a032a0ba70b370a270b170b31031b792a6a672a372a0726072b05274b1b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_18_gram120_checked : box30328_18_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram119_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram120_run (by decide +kernel)

private def box30328_18_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram119_right.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a0a370a270a0726072b05270b1b271b071a051a1b0a270b170721072b571a5a172a072b052b271b071a05172a07120a0b7b0a772b5a1b5b2a571a5ba755370))).map Grid.toRows)
private def box30328_18_gram121_run0 : Option (Grid 12) := box30328_18_gram121_run0Rows.map Grid.ofRows
private theorem box30328_18_gram121_run0_eq : (box30328_18_gram119_right.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a0a370a270a0726072b05270b1b271b071a051a1b0a270b170721072b571a5a172a072b052b271b071a05172a07120a0b7b0a772b5a1b5b2a571a5ba755370)) = box30328_18_gram121_run0 := by decide +kernel

private def box30328_18_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram121_run0.bind (run row30328Orientation.signs 8 0x6583865365726372537276b053a072a0))).map Grid.toRows)
private def box30328_18_gram121_run32 : Option (Grid 12) := box30328_18_gram121_run32Rows.map Grid.ofRows
private theorem box30328_18_gram121_run32_eq : (box30328_18_gram121_run0.bind (run row30328Orientation.signs 8 0x6583865365726372537276b053a072a0)) = box30328_18_gram121_run32 := by decide +kernel

private theorem box30328_18_gram121_run : box30328_18_gram119_right.bind (run row30328Orientation.signs 40 0x6583865365726372537276b053a072a032a0a370a270a0726072b05270b1b271b071a051a1b0a270b170721072b571a5a172a072b052b271b071a05172a07120a0b7b0a772b5a1b5b2a571a5ba755370) = box30328_18_gram121_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x6583865365726372537276b053a072a032a0a370a270a0726072b05270b1b271b071a051a1b0a270b170721072b571a5a172a072b052b271b071a05172a07120a0b7b0a772b5a1b5b2a571a5ba755370 box30328_18_gram121_run0_eq (box30328_18_gram121_run32_eq)

def box30328_18_gram121 : Tree 12 := .close 40 0x6583865365726372537276b053a072a032a0a370a270a0726072b05270b1b271b071a051a1b0a270b170721072b571a5a172a072b052b271b071a05172a07120a0b7b0a772b5a1b5b2a571a5ba755370
private theorem box30328_18_gram121_checked : box30328_18_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram119_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram121_run (by decide +kernel)

def box30328_18_gram119 : Tree 12 := .split 0 0x0 5 7 (-185923450892641) box30328_18_gram120 box30328_18_gram121
private theorem box30328_18_gram119_checked : box30328_18_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram117_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram119_run box30328_18_gram119_left_eq box30328_18_gram119_right_eq box30328_18_gram120_checked box30328_18_gram121_checked

def box30328_18_gram117 : Tree 12 := .split 5 0x4210b0a5b05240512150 0 7 (46314921535971) box30328_18_gram118 box30328_18_gram119
private theorem box30328_18_gram117_checked : box30328_18_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram115_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram117_run box30328_18_gram117_left_eq box30328_18_gram117_right_eq box30328_18_gram118_checked box30328_18_gram119_checked

def box30328_18_gram115 : Tree 12 := .split 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75 0 5 (138304980232201) box30328_18_gram116 box30328_18_gram117
private theorem box30328_18_gram115_checked : box30328_18_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram115_run box30328_18_gram115_left_eq box30328_18_gram115_right_eq box30328_18_gram116_checked box30328_18_gram117_checked

private def box30328_18_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram114_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram122_run0 : Option (Grid 12) := box30328_18_gram122_run0Rows.map Grid.ofRows
private theorem box30328_18_gram122_run0_eq : (box30328_18_gram114_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_18_gram122_run0 := by decide +kernel

private theorem box30328_18_gram122_run : box30328_18_gram114_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_18_gram122_run0 :=
  box30328_18_gram122_run0_eq

private def box30328_18_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram122_run0 0 0 0 5 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram122_left : Option (Grid 12) := box30328_18_gram122_leftRows.map Grid.ofRows
private theorem box30328_18_gram122_left_eq : splitChild? row30328Orientation.signs box30328_18_gram122_run0 0 0 0 5 (138304980232201) false = box30328_18_gram122_left := by decide +kernel

private def box30328_18_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram122_run0 0 0 0 5 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram122_right : Option (Grid 12) := box30328_18_gram122_rightRows.map Grid.ofRows
private theorem box30328_18_gram122_right_eq : splitChild? row30328Orientation.signs box30328_18_gram122_run0 0 0 0 5 (138304980232201) true = box30328_18_gram122_right := by decide +kernel

private def box30328_18_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram122_left.bind (run row30328Orientation.signs 17 0x50b7b0a770a5a075a051a120a0b7a07272a072b5a0b5b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_18_gram123_run0 : Option (Grid 12) := box30328_18_gram123_run0Rows.map Grid.ofRows
private theorem box30328_18_gram123_run0_eq : (box30328_18_gram122_left.bind (run row30328Orientation.signs 17 0x50b7b0a770a5a075a051a120a0b7a07272a072b5a0b5b052b210b0a7b052a0512150)) = box30328_18_gram123_run0 := by decide +kernel

private theorem box30328_18_gram123_run : box30328_18_gram122_left.bind (run row30328Orientation.signs 17 0x50b7b0a770a5a075a051a120a0b7a07272a072b5a0b5b052b210b0a7b052a0512150) = box30328_18_gram123_run0 :=
  box30328_18_gram123_run0_eq

def box30328_18_gram123 : Tree 12 := .close 17 0x50b7b0a770a5a075a051a120a0b7a07272a072b5a0b5b052b210b0a7b052a0512150
private theorem box30328_18_gram123_checked : box30328_18_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram122_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram123_run (by decide +kernel)

private def box30328_18_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram122_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150))).map Grid.toRows)
private def box30328_18_gram124_run0 : Option (Grid 12) := box30328_18_gram124_run0Rows.map Grid.ofRows
private theorem box30328_18_gram124_run0_eq : (box30328_18_gram122_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150)) = box30328_18_gram124_run0 := by decide +kernel

private theorem box30328_18_gram124_run : box30328_18_gram122_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150) = box30328_18_gram124_run0 :=
  box30328_18_gram124_run0_eq

private def box30328_18_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram124_run0 0 0 0 7 (46314921535971) false).map Grid.toRows)
private def box30328_18_gram124_left : Option (Grid 12) := box30328_18_gram124_leftRows.map Grid.ofRows
private theorem box30328_18_gram124_left_eq : splitChild? row30328Orientation.signs box30328_18_gram124_run0 0 0 0 7 (46314921535971) false = box30328_18_gram124_left := by decide +kernel

private def box30328_18_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram124_run0 0 0 0 7 (46314921535971) true).map Grid.toRows)
private def box30328_18_gram124_right : Option (Grid 12) := box30328_18_gram124_rightRows.map Grid.ofRows
private theorem box30328_18_gram124_right_eq : splitChild? row30328Orientation.signs box30328_18_gram124_run0 0 0 0 7 (46314921535971) true = box30328_18_gram124_right := by decide +kernel

private def box30328_18_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram124_left.bind (run row30328Orientation.signs 16 0x70a5a075a072a051a1207210a0b772b571a5b052a120b210a0b7b0a7a07272a0))).map Grid.toRows)
private def box30328_18_gram125_run0 : Option (Grid 12) := box30328_18_gram125_run0Rows.map Grid.ofRows
private theorem box30328_18_gram125_run0_eq : (box30328_18_gram124_left.bind (run row30328Orientation.signs 16 0x70a5a075a072a051a1207210a0b772b571a5b052a120b210a0b7b0a7a07272a0)) = box30328_18_gram125_run0 := by decide +kernel

private theorem box30328_18_gram125_run : box30328_18_gram124_left.bind (run row30328Orientation.signs 16 0x70a5a075a072a051a1207210a0b772b571a5b052a120b210a0b7b0a7a07272a0) = box30328_18_gram125_run0 :=
  box30328_18_gram125_run0_eq

def box30328_18_gram125 : Tree 12 := .close 16 0x70a5a075a072a051a1207210a0b772b571a5b052a120b210a0b7b0a7a07272a0
private theorem box30328_18_gram125_checked : box30328_18_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram124_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram125_run (by decide +kernel)

private theorem box30328_18_gram126_run : box30328_18_gram124_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram124_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram124_right

private def box30328_18_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram124_right 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram126_left : Option (Grid 12) := box30328_18_gram126_leftRows.map Grid.ofRows
private theorem box30328_18_gram126_left_eq : splitChild? row30328Orientation.signs box30328_18_gram124_right 0 0 5 7 (-143175304169175) false = box30328_18_gram126_left := by decide +kernel

private def box30328_18_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram124_right 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram126_right : Option (Grid 12) := box30328_18_gram126_rightRows.map Grid.ofRows
private theorem box30328_18_gram126_right_eq : splitChild? row30328Orientation.signs box30328_18_gram124_right 0 0 5 7 (-143175304169175) true = box30328_18_gram126_right := by decide +kernel

private def box30328_18_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram126_left.bind (run row30328Orientation.signs 12 0x70a5a075a072a0517210a1b771a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram127_run0 : Option (Grid 12) := box30328_18_gram127_run0Rows.map Grid.ofRows
private theorem box30328_18_gram127_run0_eq : (box30328_18_gram126_left.bind (run row30328Orientation.signs 12 0x70a5a075a072a0517210a1b771a5712072b5a1b5b2a5ba75)) = box30328_18_gram127_run0 := by decide +kernel

private theorem box30328_18_gram127_run : box30328_18_gram126_left.bind (run row30328Orientation.signs 12 0x70a5a075a072a0517210a1b771a5712072b5a1b5b2a5ba75) = box30328_18_gram127_run0 :=
  box30328_18_gram127_run0_eq

def box30328_18_gram127 : Tree 12 := .close 12 0x70a5a075a072a0517210a1b771a5712072b5a1b5b2a5ba75
private theorem box30328_18_gram127_checked : box30328_18_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram126_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram127_run (by decide +kernel)

private def box30328_18_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram126_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_18_gram128_run0 : Option (Grid 12) := box30328_18_gram128_run0Rows.map Grid.ofRows
private theorem box30328_18_gram128_run0_eq : (box30328_18_gram126_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75)) = box30328_18_gram128_run0 := by decide +kernel

private theorem box30328_18_gram128_run : box30328_18_gram126_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75) = box30328_18_gram128_run0 :=
  box30328_18_gram128_run0_eq

def box30328_18_gram128 : Tree 12 := .close 7 0x70517150712072b5b2a571a5ba75
private theorem box30328_18_gram128_checked : box30328_18_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram126_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram128_run (by decide +kernel)

def box30328_18_gram126 : Tree 12 := .split 0 0x0 5 7 (-143175304169175) box30328_18_gram127 box30328_18_gram128
private theorem box30328_18_gram126_checked : box30328_18_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram124_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram126_run box30328_18_gram126_left_eq box30328_18_gram126_right_eq box30328_18_gram127_checked box30328_18_gram128_checked

def box30328_18_gram124 : Tree 12 := .split 4 0xa0b5b052a0512150 0 7 (46314921535971) box30328_18_gram125 box30328_18_gram126
private theorem box30328_18_gram124_checked : box30328_18_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram122_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram124_run box30328_18_gram124_left_eq box30328_18_gram124_right_eq box30328_18_gram125_checked box30328_18_gram126_checked

def box30328_18_gram122 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (138304980232201) box30328_18_gram123 box30328_18_gram124
private theorem box30328_18_gram122_checked : box30328_18_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram122_run box30328_18_gram122_left_eq box30328_18_gram122_right_eq box30328_18_gram123_checked box30328_18_gram124_checked

def box30328_18_gram114 : Tree 12 := .split 0 0x0 5 7 (-164549377530908) box30328_18_gram115 box30328_18_gram122
theorem box30328_18_gram114_checked : box30328_18_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram114_run box30328_18_gram114_left_eq box30328_18_gram114_right_eq box30328_18_gram115_checked box30328_18_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
