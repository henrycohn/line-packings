module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_6_gram155_run : box30328_6_gram154_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram154_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram154_left

private def box30328_6_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram154_left 0 0 0 5 (181549328355761) false).map Grid.toRows)
private def box30328_6_gram155_left : Option (Grid 12) := box30328_6_gram155_leftRows.map Grid.ofRows
private theorem box30328_6_gram155_left_eq : splitChild? row30328Orientation.signs box30328_6_gram154_left 0 0 0 5 (181549328355761) false = box30328_6_gram155_left := by decide +kernel

private def box30328_6_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram154_left 0 0 0 5 (181549328355761) true).map Grid.toRows)
private def box30328_6_gram155_right : Option (Grid 12) := box30328_6_gram155_rightRows.map Grid.ofRows
private theorem box30328_6_gram155_right_eq : splitChild? row30328Orientation.signs box30328_6_gram154_left 0 0 0 5 (181549328355761) true = box30328_6_gram155_right := by decide +kernel

private def box30328_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram155_left.bind (run row30328Orientation.signs 3 0x612042102150))).map Grid.toRows)
private def box30328_6_gram156_run0 : Option (Grid 12) := box30328_6_gram156_run0Rows.map Grid.ofRows
private theorem box30328_6_gram156_run0_eq : (box30328_6_gram155_left.bind (run row30328Orientation.signs 3 0x612042102150)) = box30328_6_gram156_run0 := by decide +kernel

private theorem box30328_6_gram156_run : box30328_6_gram155_left.bind (run row30328Orientation.signs 3 0x612042102150) = box30328_6_gram156_run0 :=
  box30328_6_gram156_run0_eq

private def box30328_6_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram156_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram156_left : Option (Grid 12) := box30328_6_gram156_leftRows.map Grid.ofRows
private theorem box30328_6_gram156_left_eq : splitChild? row30328Orientation.signs box30328_6_gram156_run0 0 0 0 7 (87423006527693) false = box30328_6_gram156_left := by decide +kernel

private def box30328_6_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram156_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram156_right : Option (Grid 12) := box30328_6_gram156_rightRows.map Grid.ofRows
private theorem box30328_6_gram156_right_eq : splitChild? row30328Orientation.signs box30328_6_gram156_run0 0 0 0 7 (87423006527693) true = box30328_6_gram156_right := by decide +kernel

private theorem box30328_6_gram157_run : box30328_6_gram156_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram156_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram156_left

private def box30328_6_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram156_left 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram157_left : Option (Grid 12) := box30328_6_gram157_leftRows.map Grid.ofRows
private theorem box30328_6_gram157_left_eq : splitChild? row30328Orientation.signs box30328_6_gram156_left 0 0 5 7 (-182428832058430) false = box30328_6_gram157_left := by decide +kernel

private def box30328_6_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram156_left 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram157_right : Option (Grid 12) := box30328_6_gram157_rightRows.map Grid.ofRows
private theorem box30328_6_gram157_right_eq : splitChild? row30328Orientation.signs box30328_6_gram156_left 0 0 5 7 (-182428832058430) true = box30328_6_gram157_right := by decide +kernel

private def box30328_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram157_left.bind (run row30328Orientation.signs 19 0xa37092a672b5a0b571a5b0a5a672b052a051a1b0b2a0a0b5b0a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram158_run0 : Option (Grid 12) := box30328_6_gram158_run0Rows.map Grid.ofRows
private theorem box30328_6_gram158_run0_eq : (box30328_6_gram157_left.bind (run row30328Orientation.signs 19 0xa37092a672b5a0b571a5b0a5a672b052a051a1b0b2a0a0b5b0a5b052a05172b5a1b5b2a5ba75)) = box30328_6_gram158_run0 := by decide +kernel

private theorem box30328_6_gram158_run : box30328_6_gram157_left.bind (run row30328Orientation.signs 19 0xa37092a672b5a0b571a5b0a5a672b052a051a1b0b2a0a0b5b0a5b052a05172b5a1b5b2a5ba75) = box30328_6_gram158_run0 :=
  box30328_6_gram158_run0_eq

private def box30328_6_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram158_run0 0 0 0 5 (169783538127252) false).map Grid.toRows)
private def box30328_6_gram158_left : Option (Grid 12) := box30328_6_gram158_leftRows.map Grid.ofRows
private theorem box30328_6_gram158_left_eq : splitChild? row30328Orientation.signs box30328_6_gram158_run0 0 0 0 5 (169783538127252) false = box30328_6_gram158_left := by decide +kernel

private def box30328_6_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram158_run0 0 0 0 5 (169783538127252) true).map Grid.toRows)
private def box30328_6_gram158_right : Option (Grid 12) := box30328_6_gram158_rightRows.map Grid.ofRows
private theorem box30328_6_gram158_right_eq : splitChild? row30328Orientation.signs box30328_6_gram158_run0 0 0 0 5 (169783538127252) true = box30328_6_gram158_right := by decide +kernel

private def box30328_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram158_left.bind (run row30328Orientation.signs 32 0x6583865365b263725372b271b2617261762172a032a0531061a99176a2b5a0b5b1a597a2a37291726172b05286b1a051ba21a6b0a1b071b0b2a072a032a0317061a992a6a2b5a0b5b1a5b0a597a231a2a372917261726072b052a2b1a051ba21a6b0a1b071b0b2a072a032a0a0b5b0a597a26072b052a2b1a051ba21a1b0b2a072a02150))).map Grid.toRows)
private def box30328_6_gram159_run0 : Option (Grid 12) := box30328_6_gram159_run0Rows.map Grid.ofRows
private theorem box30328_6_gram159_run0_eq : (box30328_6_gram158_left.bind (run row30328Orientation.signs 32 0x6583865365b263725372b271b2617261762172a032a0531061a99176a2b5a0b5b1a597a2a37291726172b05286b1a051ba21a6b0a1b071b0b2a072a032a0317061a992a6a2b5a0b5b1a5b0a597a231a2a372917261726072b052a2b1a051ba21a6b0a1b071b0b2a072a032a0a0b5b0a597a26072b052a2b1a051ba21a1b0b2a072a02150)) = box30328_6_gram159_run0 := by decide +kernel

private def box30328_6_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram159_run0.bind (run row30328Orientation.signs 32 0x6583865365b263725372b271b2617261762172a032a0531061a99176a2b5a0b5b1a597a2a37291726172b05286b1a051ba21a6b0a1b071b0b2a072a032a0317061a992a6))).map Grid.toRows)
private def box30328_6_gram159_run32 : Option (Grid 12) := box30328_6_gram159_run32Rows.map Grid.ofRows
private theorem box30328_6_gram159_run32_eq : (box30328_6_gram159_run0.bind (run row30328Orientation.signs 32 0x6583865365b263725372b271b2617261762172a032a0531061a99176a2b5a0b5b1a597a2a37291726172b05286b1a051ba21a6b0a1b071b0b2a072a032a0317061a992a6)) = box30328_6_gram159_run32 := by decide +kernel

private def box30328_6_gram159_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram159_run32.bind (run row30328Orientation.signs 2 0x65838653))).map Grid.toRows)
private def box30328_6_gram159_run64 : Option (Grid 12) := box30328_6_gram159_run64Rows.map Grid.ofRows
private theorem box30328_6_gram159_run64_eq : (box30328_6_gram159_run32.bind (run row30328Orientation.signs 2 0x65838653)) = box30328_6_gram159_run64 := by decide +kernel

private theorem box30328_6_gram159_run : box30328_6_gram158_left.bind (run row30328Orientation.signs 66 0x6583865365b263725372b271b2617261762172a032a0531061a99176a2b5a0b5b1a597a2a37291726172b05286b1a051ba21a6b0a1b071b0b2a072a032a0317061a992a6a2b5a0b5b1a5b0a597a231a2a372917261726072b052a2b1a051ba21a6b0a1b071b0b2a072a032a0a0b5b0a597a26072b052a2b1a051ba21a1b0b2a072a02150) = box30328_6_gram159_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x6583865365b263725372b271b2617261762172a032a0531061a99176a2b5a0b5b1a597a2a37291726172b05286b1a051ba21a6b0a1b071b0b2a072a032a0317061a992a6a2b5a0b5b1a5b0a597a231a2a372917261726072b052a2b1a051ba21a6b0a1b071b0b2a072a032a0a0b5b0a597a26072b052a2b1a051ba21a1b0b2a072a02150 box30328_6_gram159_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x6583865365b263725372b271b2617261762172a032a0531061a99176a2b5a0b5b1a597a2a37291726172b05286b1a051ba21a6b0a1b071b0b2a072a032a0317061a992a6 box30328_6_gram159_run32_eq (box30328_6_gram159_run64_eq))

def box30328_6_gram159 : Tree 12 := .close 66 0x6583865365b263725372b271b2617261762172a032a0531061a99176a2b5a0b5b1a597a2a37291726172b05286b1a051ba21a6b0a1b071b0b2a072a032a0317061a992a6a2b5a0b5b1a5b0a597a231a2a372917261726072b052a2b1a051ba21a6b0a1b071b0b2a072a032a0a0b5b0a597a26072b052a2b1a051ba21a1b0b2a072a02150
private theorem box30328_6_gram159_checked : box30328_6_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram158_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram159_run (by decide +kernel)

private def box30328_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram158_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram160_run0 : Option (Grid 12) := box30328_6_gram160_run0Rows.map Grid.ofRows
private theorem box30328_6_gram160_run0_eq : (box30328_6_gram158_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram160_run0 := by decide +kernel

private theorem box30328_6_gram160_run : box30328_6_gram158_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram160_run0 :=
  box30328_6_gram160_run0_eq

def box30328_6_gram160 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram160_checked : box30328_6_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram158_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram160_run (by decide +kernel)

def box30328_6_gram158 : Tree 12 := .split 19 0xa37092a672b5a0b571a5b0a5a672b052a051a1b0b2a0a0b5b0a5b052a05172b5a1b5b2a5ba75 0 5 (169783538127252) box30328_6_gram159 box30328_6_gram160
private theorem box30328_6_gram158_checked : box30328_6_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram157_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram158_run box30328_6_gram158_left_eq box30328_6_gram158_right_eq box30328_6_gram159_checked box30328_6_gram160_checked

private def box30328_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram157_right.bind (run row30328Orientation.signs 32 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a072a032a0b370317092a697a2b3a290a2a672a37261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a6a672a372a072b052b271b071a051a6b0a1b071b072a0327072b571a5a0726072b052b071a051a1b0b2a072a0712072b571a5b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram161_run0 : Option (Grid 12) := box30328_6_gram161_run0Rows.map Grid.ofRows
private theorem box30328_6_gram161_run0_eq : (box30328_6_gram157_right.bind (run row30328Orientation.signs 32 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a072a032a0b370317092a697a2b3a290a2a672a37261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a6a672a372a072b052b271b071a051a6b0a1b071b072a0327072b571a5a0726072b052b071a051a1b0b2a072a0712072b571a5b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75)) = box30328_6_gram161_run0 := by decide +kernel

private def box30328_6_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram161_run0.bind (run row30328Orientation.signs 32 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a072a032a0b370317092a697a2b3a290a2a672a37261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a6a672a372a072b052b271b071a051a6b0))).map Grid.toRows)
private def box30328_6_gram161_run32 : Option (Grid 12) := box30328_6_gram161_run32Rows.map Grid.ofRows
private theorem box30328_6_gram161_run32_eq : (box30328_6_gram161_run0.bind (run row30328Orientation.signs 32 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a072a032a0b370317092a697a2b3a290a2a672a37261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a6a672a372a072b052b271b071a051a6b0)) = box30328_6_gram161_run32 := by decide +kernel

private def box30328_6_gram161_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram161_run32.bind (run row30328Orientation.signs 32 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a0))).map Grid.toRows)
private def box30328_6_gram161_run64 : Option (Grid 12) := box30328_6_gram161_run64Rows.map Grid.ofRows
private theorem box30328_6_gram161_run64_eq : (box30328_6_gram161_run32.bind (run row30328Orientation.signs 32 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a0)) = box30328_6_gram161_run64 := by decide +kernel

private def box30328_6_gram161_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram161_run64.bind (run row30328Orientation.signs 32 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a3726372))).map Grid.toRows)
private def box30328_6_gram161_run96 : Option (Grid 12) := box30328_6_gram161_run96Rows.map Grid.ofRows
private theorem box30328_6_gram161_run96_eq : (box30328_6_gram161_run64.bind (run row30328Orientation.signs 32 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a3726372)) = box30328_6_gram161_run96 := by decide +kernel

private def box30328_6_gram161_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram161_run96.bind (run row30328Orientation.signs 22 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b5))).map Grid.toRows)
private def box30328_6_gram161_run128 : Option (Grid 12) := box30328_6_gram161_run128Rows.map Grid.ofRows
private theorem box30328_6_gram161_run128_eq : (box30328_6_gram161_run96.bind (run row30328Orientation.signs 22 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b5)) = box30328_6_gram161_run128 := by decide +kernel

private theorem box30328_6_gram161_run : box30328_6_gram157_right.bind (run row30328Orientation.signs 150 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a072a032a0b370317092a697a2b3a290a2a672a37261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a6a672a372a072b052b271b071a051a6b0a1b071b072a0327072b571a5a0726072b052b071a051a1b0b2a072a0712072b571a5b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75) = box30328_6_gram161_run128 :=
  run_from_eq row30328Orientation.signs 32 118 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a072a032a0b370317092a697a2b3a290a2a672a37261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a6a672a372a072b052b271b071a051a6b0a1b071b072a0327072b571a5a0726072b052b071a051a1b0b2a072a0712072b571a5b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75 box30328_6_gram161_run0_eq (run_from_eq row30328Orientation.signs 32 86 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a072a032a0b370317092a697a2b3a290a2a672a37261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a6a672a372a072b052b271b071a051a6b0 box30328_6_gram161_run32_eq (run_from_eq row30328Orientation.signs 32 54 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a0 box30328_6_gram161_run64_eq (run_from_eq row30328Orientation.signs 32 22 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a3726372 box30328_6_gram161_run96_eq (box30328_6_gram161_run128_eq))))

def box30328_6_gram161 : Tree 12 := .close 150 0x94329271436193416431423132a07160316076306130312064a961a963b843b84296927632769176217672b56385b26565838653a25397a293a2a672a3726372a07260726532a432a6b0a1b072a032a0b3706510b31061a963b843b853b792a6429686738753a253a37263729172a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370b310531063b853b792a6a2b5b1a5a37293726072b05286b1b071a051a6b0a1b071b093a0b2a072a032a0b370317092a697a2b3a290a2a672a37261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a6a672a372a072b052b271b071a051a6b0a1b071b072a0327072b571a5a0726072b052b071a051a1b0b2a072a0712072b571a5b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75
private theorem box30328_6_gram161_checked : box30328_6_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram157_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram161_run (by decide +kernel)

def box30328_6_gram157 : Tree 12 := .split 0 0x0 5 7 (-182428832058430) box30328_6_gram158 box30328_6_gram161
private theorem box30328_6_gram157_checked : box30328_6_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram156_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram157_run box30328_6_gram157_left_eq box30328_6_gram157_right_eq box30328_6_gram158_checked box30328_6_gram161_checked

private theorem box30328_6_gram162_run : box30328_6_gram156_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram156_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram156_right

private def box30328_6_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram156_right 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram162_left : Option (Grid 12) := box30328_6_gram162_leftRows.map Grid.ofRows
private theorem box30328_6_gram162_left_eq : splitChild? row30328Orientation.signs box30328_6_gram156_right 0 0 5 7 (-182428832058430) false = box30328_6_gram162_left := by decide +kernel

private def box30328_6_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram156_right 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram162_right : Option (Grid 12) := box30328_6_gram162_rightRows.map Grid.ofRows
private theorem box30328_6_gram162_right_eq : splitChild? row30328Orientation.signs box30328_6_gram156_right 0 0 5 7 (-182428832058430) true = box30328_6_gram162_right := by decide +kernel

private def box30328_6_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram162_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram163_run0 : Option (Grid 12) := box30328_6_gram163_run0Rows.map Grid.ofRows
private theorem box30328_6_gram163_run0_eq : (box30328_6_gram162_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram163_run0 := by decide +kernel

private theorem box30328_6_gram163_run : box30328_6_gram162_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram163_run0 :=
  box30328_6_gram163_run0_eq

def box30328_6_gram163 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram163_checked : box30328_6_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram162_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram163_run (by decide +kernel)

private def box30328_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram162_right.bind (run row30328Orientation.signs 24 0x72b5a0b571a5b0a5b2a0b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram164_run0 : Option (Grid 12) := box30328_6_gram164_run0Rows.map Grid.ofRows
private theorem box30328_6_gram164_run0_eq : (box30328_6_gram162_right.bind (run row30328Orientation.signs 24 0x72b5a0b571a5b0a5b2a0b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_6_gram164_run0 := by decide +kernel

private theorem box30328_6_gram164_run : box30328_6_gram162_right.bind (run row30328Orientation.signs 24 0x72b5a0b571a5b0a5b2a0b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_6_gram164_run0 :=
  box30328_6_gram164_run0_eq

private def box30328_6_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram164_run0 0 0 0 5 (169783538127252) false).map Grid.toRows)
private def box30328_6_gram164_left : Option (Grid 12) := box30328_6_gram164_leftRows.map Grid.ofRows
private theorem box30328_6_gram164_left_eq : splitChild? row30328Orientation.signs box30328_6_gram164_run0 0 0 0 5 (169783538127252) false = box30328_6_gram164_left := by decide +kernel

private def box30328_6_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram164_run0 0 0 0 5 (169783538127252) true).map Grid.toRows)
private def box30328_6_gram164_right : Option (Grid 12) := box30328_6_gram164_rightRows.map Grid.ofRows
private theorem box30328_6_gram164_right_eq : splitChild? row30328Orientation.signs box30328_6_gram164_run0 0 0 0 5 (169783538127252) true = box30328_6_gram164_right := by decide +kernel

private def box30328_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram164_left.bind (run row30328Orientation.signs 32 0x80738762805282b6825386a032a082308073a8538753a672a37272a032a05310a8b753b7a372ba2187b032a0b3703170b310b0a5807331726072b052a05187b0a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_6_gram165_run0 : Option (Grid 12) := box30328_6_gram165_run0Rows.map Grid.ofRows
private theorem box30328_6_gram165_run0_eq : (box30328_6_gram164_left.bind (run row30328Orientation.signs 32 0x80738762805282b6825386a032a082308073a8538753a672a37272a032a05310a8b753b7a372ba2187b032a0b3703170b310b0a5807331726072b052a05187b0a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a02150)) = box30328_6_gram165_run0 := by decide +kernel

private def box30328_6_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram165_run0.bind (run row30328Orientation.signs 13 0x80738762805282b6825386a032a082308073a8538753a672a372))).map Grid.toRows)
private def box30328_6_gram165_run32 : Option (Grid 12) := box30328_6_gram165_run32Rows.map Grid.ofRows
private theorem box30328_6_gram165_run32_eq : (box30328_6_gram165_run0.bind (run row30328Orientation.signs 13 0x80738762805282b6825386a032a082308073a8538753a672a372)) = box30328_6_gram165_run32 := by decide +kernel

private theorem box30328_6_gram165_run : box30328_6_gram164_left.bind (run row30328Orientation.signs 45 0x80738762805282b6825386a032a082308073a8538753a672a37272a032a05310a8b753b7a372ba2187b032a0b3703170b310b0a5807331726072b052a05187b0a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a02150) = box30328_6_gram165_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x80738762805282b6825386a032a082308073a8538753a672a37272a032a05310a8b753b7a372ba2187b032a0b3703170b310b0a5807331726072b052a05187b0a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a02150 box30328_6_gram165_run0_eq (box30328_6_gram165_run32_eq)

def box30328_6_gram165 : Tree 12 := .close 45 0x80738762805282b6825386a032a082308073a8538753a672a37272a032a05310a8b753b7a372ba2187b032a0b3703170b310b0a5807331726072b052a05187b0a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a02150
private theorem box30328_6_gram165_checked : box30328_6_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram164_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram165_run (by decide +kernel)

private def box30328_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram164_right.bind (run row30328Orientation.signs 32 0x852082b6807386538253637287628052653232a0531063b882b6a2b58253a3726571a05132a08670b37031708230b310a0b5b0a580738753a372a172617231726072b052b271a051ba21a1b053703270725071502150))).map Grid.toRows)
private def box30328_6_gram166_run0 : Option (Grid 12) := box30328_6_gram166_run0Rows.map Grid.ofRows
private theorem box30328_6_gram166_run0_eq : (box30328_6_gram164_right.bind (run row30328Orientation.signs 32 0x852082b6807386538253637287628052653232a0531063b882b6a2b58253a3726571a05132a08670b37031708230b310a0b5b0a580738753a372a172617231726072b052b271a051ba21a1b053703270725071502150)) = box30328_6_gram166_run0 := by decide +kernel

private def box30328_6_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram166_run0.bind (run row30328Orientation.signs 11 0x852082b6807386538253637287628052653232a05310))).map Grid.toRows)
private def box30328_6_gram166_run32 : Option (Grid 12) := box30328_6_gram166_run32Rows.map Grid.ofRows
private theorem box30328_6_gram166_run32_eq : (box30328_6_gram166_run0.bind (run row30328Orientation.signs 11 0x852082b6807386538253637287628052653232a05310)) = box30328_6_gram166_run32 := by decide +kernel

private theorem box30328_6_gram166_run : box30328_6_gram164_right.bind (run row30328Orientation.signs 43 0x852082b6807386538253637287628052653232a0531063b882b6a2b58253a3726571a05132a08670b37031708230b310a0b5b0a580738753a372a172617231726072b052b271a051ba21a1b053703270725071502150) = box30328_6_gram166_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x852082b6807386538253637287628052653232a0531063b882b6a2b58253a3726571a05132a08670b37031708230b310a0b5b0a580738753a372a172617231726072b052b271a051ba21a1b053703270725071502150 box30328_6_gram166_run0_eq (box30328_6_gram166_run32_eq)

def box30328_6_gram166 : Tree 12 := .close 43 0x852082b6807386538253637287628052653232a0531063b882b6a2b58253a3726571a05132a08670b37031708230b310a0b5b0a580738753a372a172617231726072b052b271a051ba21a1b053703270725071502150
private theorem box30328_6_gram166_checked : box30328_6_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram164_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram166_run (by decide +kernel)

def box30328_6_gram164 : Tree 12 := .split 24 0x72b5a0b571a5b0a5b2a0b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (169783538127252) box30328_6_gram165 box30328_6_gram166
private theorem box30328_6_gram164_checked : box30328_6_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram162_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram164_run box30328_6_gram164_left_eq box30328_6_gram164_right_eq box30328_6_gram165_checked box30328_6_gram166_checked

def box30328_6_gram162 : Tree 12 := .split 0 0x0 5 7 (-182428832058430) box30328_6_gram163 box30328_6_gram164
private theorem box30328_6_gram162_checked : box30328_6_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram156_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram162_run box30328_6_gram162_left_eq box30328_6_gram162_right_eq box30328_6_gram163_checked box30328_6_gram164_checked

def box30328_6_gram156 : Tree 12 := .split 3 0x612042102150 0 7 (87423006527693) box30328_6_gram157 box30328_6_gram162
private theorem box30328_6_gram156_checked : box30328_6_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram155_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram156_run box30328_6_gram156_left_eq box30328_6_gram156_right_eq box30328_6_gram157_checked box30328_6_gram162_checked

private def box30328_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram155_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_6_gram167_run0 : Option (Grid 12) := box30328_6_gram167_run0Rows.map Grid.ofRows
private theorem box30328_6_gram167_run0_eq : (box30328_6_gram155_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_6_gram167_run0 := by decide +kernel

private theorem box30328_6_gram167_run : box30328_6_gram155_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_6_gram167_run0 :=
  box30328_6_gram167_run0_eq

private def box30328_6_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram167_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram167_left : Option (Grid 12) := box30328_6_gram167_leftRows.map Grid.ofRows
private theorem box30328_6_gram167_left_eq : splitChild? row30328Orientation.signs box30328_6_gram167_run0 0 0 0 7 (87423006527693) false = box30328_6_gram167_left := by decide +kernel

private def box30328_6_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram167_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram167_right : Option (Grid 12) := box30328_6_gram167_rightRows.map Grid.ofRows
private theorem box30328_6_gram167_right_eq : splitChild? row30328Orientation.signs box30328_6_gram167_run0 0 0 0 7 (87423006527693) true = box30328_6_gram167_right := by decide +kernel

private theorem box30328_6_gram168_run : box30328_6_gram167_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram167_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram167_left

private def box30328_6_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram167_left 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram168_left : Option (Grid 12) := box30328_6_gram168_leftRows.map Grid.ofRows
private theorem box30328_6_gram168_left_eq : splitChild? row30328Orientation.signs box30328_6_gram167_left 0 0 5 7 (-182428832058430) false = box30328_6_gram168_left := by decide +kernel

private def box30328_6_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram167_left 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram168_right : Option (Grid 12) := box30328_6_gram168_rightRows.map Grid.ofRows
private theorem box30328_6_gram168_right_eq : splitChild? row30328Orientation.signs box30328_6_gram167_left 0 0 5 7 (-182428832058430) true = box30328_6_gram168_right := by decide +kernel

private def box30328_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram168_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram169_run0 : Option (Grid 12) := box30328_6_gram169_run0Rows.map Grid.ofRows
private theorem box30328_6_gram169_run0_eq : (box30328_6_gram168_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram169_run0 := by decide +kernel

private theorem box30328_6_gram169_run : box30328_6_gram168_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram169_run0 :=
  box30328_6_gram169_run0_eq

def box30328_6_gram169 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram169_checked : box30328_6_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram168_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram169_run (by decide +kernel)

private def box30328_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram168_right.bind (run row30328Orientation.signs 32 0x92a6a0b571a5b0a5b0a2a672a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a072b5a0b5b0a5b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a0b0a2b052b2a0a1b5a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_6_gram170_run0 : Option (Grid 12) := box30328_6_gram170_run0Rows.map Grid.ofRows
private theorem box30328_6_gram170_run0_eq : (box30328_6_gram168_right.bind (run row30328Orientation.signs 32 0x92a6a0b571a5b0a5b0a2a672a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a072b5a0b5b0a5b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a0b0a2b052b2a0a1b5a0b5b0a5ba75b075)) = box30328_6_gram170_run0 := by decide +kernel

private def box30328_6_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram170_run0.bind (run row30328Orientation.signs 12 0x92a6a0b571a5b0a5b0a2a672a0b1ba21a1b0b2a0b0a2a0b1))).map Grid.toRows)
private def box30328_6_gram170_run32 : Option (Grid 12) := box30328_6_gram170_run32Rows.map Grid.ofRows
private theorem box30328_6_gram170_run32_eq : (box30328_6_gram170_run0.bind (run row30328Orientation.signs 12 0x92a6a0b571a5b0a5b0a2a672a0b1ba21a1b0b2a0b0a2a0b1)) = box30328_6_gram170_run32 := by decide +kernel

private theorem box30328_6_gram170_run : box30328_6_gram168_right.bind (run row30328Orientation.signs 44 0x92a6a0b571a5b0a5b0a2a672a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a072b5a0b5b0a5b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a0b0a2b052b2a0a1b5a0b5b0a5ba75b075) = box30328_6_gram170_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x92a6a0b571a5b0a5b0a2a672a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a072b5a0b5b0a5b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a0b0a2b052b2a0a1b5a0b5b0a5ba75b075 box30328_6_gram170_run0_eq (box30328_6_gram170_run32_eq)

private def box30328_6_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram170_run32 0 0 0 5 (193315118584269) false).map Grid.toRows)
private def box30328_6_gram170_left : Option (Grid 12) := box30328_6_gram170_leftRows.map Grid.ofRows
private theorem box30328_6_gram170_left_eq : splitChild? row30328Orientation.signs box30328_6_gram170_run32 0 0 0 5 (193315118584269) false = box30328_6_gram170_left := by decide +kernel

private def box30328_6_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram170_run32 0 0 0 5 (193315118584269) true).map Grid.toRows)
private def box30328_6_gram170_right : Option (Grid 12) := box30328_6_gram170_rightRows.map Grid.ofRows
private theorem box30328_6_gram170_right_eq : splitChild? row30328Orientation.signs box30328_6_gram170_run32 0 0 0 5 (193315118584269) true = box30328_6_gram170_right := by decide +kernel

private def box30328_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram170_left.bind (run row30328Orientation.signs 32 0x71a2a1727152a2b172b1b261a1b071b0b2a072a061a92176a2b5a0b5b1a5b0a5a672b052a051ba21a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b0527251a051ba21a6b0a1b0b2a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b0b2a02150))).map Grid.toRows)
private def box30328_6_gram171_run0 : Option (Grid 12) := box30328_6_gram171_run0Rows.map Grid.ofRows
private theorem box30328_6_gram171_run0_eq : (box30328_6_gram170_left.bind (run row30328Orientation.signs 32 0x71a2a1727152a2b172b1b261a1b071b0b2a072a061a92176a2b5a0b5b1a5b0a5a672b052a051ba21a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b0527251a051ba21a6b0a1b0b2a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b0b2a02150)) = box30328_6_gram171_run0 := by decide +kernel

private def box30328_6_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram171_run0.bind (run row30328Orientation.signs 22 0x71a2a1727152a2b172b1b261a1b071b0b2a072a061a92176a2b5a0b5b1a5b0a5a672b052a051ba21a6b0a1b0))).map Grid.toRows)
private def box30328_6_gram171_run32 : Option (Grid 12) := box30328_6_gram171_run32Rows.map Grid.ofRows
private theorem box30328_6_gram171_run32_eq : (box30328_6_gram171_run0.bind (run row30328Orientation.signs 22 0x71a2a1727152a2b172b1b261a1b071b0b2a072a061a92176a2b5a0b5b1a5b0a5a672b052a051ba21a6b0a1b0)) = box30328_6_gram171_run32 := by decide +kernel

private theorem box30328_6_gram171_run : box30328_6_gram170_left.bind (run row30328Orientation.signs 54 0x71a2a1727152a2b172b1b261a1b071b0b2a072a061a92176a2b5a0b5b1a5b0a5a672b052a051ba21a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b0527251a051ba21a6b0a1b0b2a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b0b2a02150) = box30328_6_gram171_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x71a2a1727152a2b172b1b261a1b071b0b2a072a061a92176a2b5a0b5b1a5b0a5a672b052a051ba21a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b0527251a051ba21a6b0a1b0b2a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b0b2a02150 box30328_6_gram171_run0_eq (box30328_6_gram171_run32_eq)

def box30328_6_gram171 : Tree 12 := .close 54 0x71a2a1727152a2b172b1b261a1b071b0b2a072a061a92176a2b5a0b5b1a5b0a5a672b052a051ba21a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b0527251a051ba21a6b0a1b0b2a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b0b2a02150
private theorem box30328_6_gram171_checked : box30328_6_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram170_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram171_run (by decide +kernel)

private def box30328_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram170_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram172_run0 : Option (Grid 12) := box30328_6_gram172_run0Rows.map Grid.ofRows
private theorem box30328_6_gram172_run0_eq : (box30328_6_gram170_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram172_run0 := by decide +kernel

private theorem box30328_6_gram172_run : box30328_6_gram170_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram172_run0 :=
  box30328_6_gram172_run0_eq

def box30328_6_gram172 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram172_checked : box30328_6_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram170_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram172_run (by decide +kernel)

def box30328_6_gram170 : Tree 12 := .split 44 0x92a6a0b571a5b0a5b0a2a672a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a072b5a0b5b0a5b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a0b0a2b052b2a0a1b5a0b5b0a5ba75b075 0 5 (193315118584269) box30328_6_gram171 box30328_6_gram172
private theorem box30328_6_gram170_checked : box30328_6_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram168_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram170_run box30328_6_gram170_left_eq box30328_6_gram170_right_eq box30328_6_gram171_checked box30328_6_gram172_checked

def box30328_6_gram168 : Tree 12 := .split 0 0x0 5 7 (-182428832058430) box30328_6_gram169 box30328_6_gram170
private theorem box30328_6_gram168_checked : box30328_6_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram167_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram168_run box30328_6_gram168_left_eq box30328_6_gram168_right_eq box30328_6_gram169_checked box30328_6_gram170_checked

private def box30328_6_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram167_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram173_run0 : Option (Grid 12) := box30328_6_gram173_run0Rows.map Grid.ofRows
private theorem box30328_6_gram173_run0_eq : (box30328_6_gram167_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram173_run0 := by decide +kernel

private theorem box30328_6_gram173_run : box30328_6_gram167_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram173_run0 :=
  box30328_6_gram173_run0_eq

def box30328_6_gram173 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram173_checked : box30328_6_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram167_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram173_run (by decide +kernel)

def box30328_6_gram167 : Tree 12 := .split 2 0x61202150 0 7 (87423006527693) box30328_6_gram168 box30328_6_gram173
private theorem box30328_6_gram167_checked : box30328_6_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram167_run box30328_6_gram167_left_eq box30328_6_gram167_right_eq box30328_6_gram168_checked box30328_6_gram173_checked

def box30328_6_gram155 : Tree 12 := .split 0 0x0 0 5 (181549328355761) box30328_6_gram156 box30328_6_gram167
theorem box30328_6_gram155_checked : box30328_6_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram154_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram155_run box30328_6_gram155_left_eq box30328_6_gram155_right_eq box30328_6_gram156_checked box30328_6_gram167_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
