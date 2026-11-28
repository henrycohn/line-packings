module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

/-! # Gram checks for row 29512 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_13_gram58_run : box29512_13_gram57_left.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram57_left :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram57_left

private def box29512_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram57_left 0 0 4 8 (-95661427252296) false).map Grid.toRows)
private def box29512_13_gram58_left : Option (Grid 12) := box29512_13_gram58_leftRows.map Grid.ofRows
private theorem box29512_13_gram58_left_eq : splitChild? row29512Orientation.signs box29512_13_gram57_left 0 0 4 8 (-95661427252296) false = box29512_13_gram58_left := by decide +kernel

private def box29512_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram57_left 0 0 4 8 (-95661427252296) true).map Grid.toRows)
private def box29512_13_gram58_right : Option (Grid 12) := box29512_13_gram58_rightRows.map Grid.ofRows
private theorem box29512_13_gram58_right_eq : splitChild? row29512Orientation.signs box29512_13_gram57_left 0 0 4 8 (-95661427252296) true = box29512_13_gram58_right := by decide +kernel

private def box29512_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram58_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_13_gram59_run0 : Option (Grid 12) := box29512_13_gram59_run0Rows.map Grid.ofRows
private theorem box29512_13_gram59_run0_eq : (box29512_13_gram58_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_13_gram59_run0 := by decide +kernel

private theorem box29512_13_gram59_run : box29512_13_gram58_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_13_gram59_run0 :=
  box29512_13_gram59_run0_eq

private def box29512_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram59_run0 0 0 0 8 (142481401950508) false).map Grid.toRows)
private def box29512_13_gram59_left : Option (Grid 12) := box29512_13_gram59_leftRows.map Grid.ofRows
private theorem box29512_13_gram59_left_eq : splitChild? row29512Orientation.signs box29512_13_gram59_run0 0 0 0 8 (142481401950508) false = box29512_13_gram59_left := by decide +kernel

private def box29512_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram59_run0 0 0 0 8 (142481401950508) true).map Grid.toRows)
private def box29512_13_gram59_right : Option (Grid 12) := box29512_13_gram59_rightRows.map Grid.ofRows
private theorem box29512_13_gram59_right_eq : splitChild? row29512Orientation.signs box29512_13_gram59_run0 0 0 0 8 (142481401950508) true = box29512_13_gram59_right := by decide +kernel

private def box29512_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram59_left.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280))).map Grid.toRows)
private def box29512_13_gram60_run0 : Option (Grid 12) := box29512_13_gram60_run0Rows.map Grid.ofRows
private theorem box29512_13_gram60_run0_eq : (box29512_13_gram59_left.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280)) = box29512_13_gram60_run0 := by decide +kernel

private theorem box29512_13_gram60_run : box29512_13_gram59_left.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280) = box29512_13_gram60_run0 :=
  box29512_13_gram60_run0_eq

def box29512_13_gram60 : Tree 12 := .close 6 0x40a8a087a784874087424280
private theorem box29512_13_gram60_checked : box29512_13_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram60_run (by decide +kernel)

private def box29512_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram59_right.bind (run row29512Orientation.signs 3 0x879181408130))).map Grid.toRows)
private def box29512_13_gram61_run0 : Option (Grid 12) := box29512_13_gram61_run0Rows.map Grid.ofRows
private theorem box29512_13_gram61_run0_eq : (box29512_13_gram59_right.bind (run row29512Orientation.signs 3 0x879181408130)) = box29512_13_gram61_run0 := by decide +kernel

private theorem box29512_13_gram61_run : box29512_13_gram59_right.bind (run row29512Orientation.signs 3 0x879181408130) = box29512_13_gram61_run0 :=
  box29512_13_gram61_run0_eq

private def box29512_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram61_run0 0 0 4 8 (-106991283110624) false).map Grid.toRows)
private def box29512_13_gram61_left : Option (Grid 12) := box29512_13_gram61_leftRows.map Grid.ofRows
private theorem box29512_13_gram61_left_eq : splitChild? row29512Orientation.signs box29512_13_gram61_run0 0 0 4 8 (-106991283110624) false = box29512_13_gram61_left := by decide +kernel

private def box29512_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram61_run0 0 0 4 8 (-106991283110624) true).map Grid.toRows)
private def box29512_13_gram61_right : Option (Grid 12) := box29512_13_gram61_rightRows.map Grid.ofRows
private theorem box29512_13_gram61_right_eq : splitChild? row29512Orientation.signs box29512_13_gram61_run0 0 0 4 8 (-106991283110624) true = box29512_13_gram61_right := by decide +kernel

private def box29512_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram61_left.bind (run row29512Orientation.signs 32 0x86718761618787a661a586326381a65163a761a5618464816381a65161a571846184647276816481a6516451872142803280a740a3408340a1408140618761a5a68581a480a4a184a08454a1a041a187a78471848721768087408140))).map Grid.toRows)
private def box29512_13_gram62_run0 : Option (Grid 12) := box29512_13_gram62_run0Rows.map Grid.ofRows
private theorem box29512_13_gram62_run0_eq : (box29512_13_gram61_left.bind (run row29512Orientation.signs 32 0x86718761618787a661a586326381a65163a761a5618464816381a65161a571846184647276816481a6516451872142803280a740a3408340a1408140618761a5a68581a480a4a184a08454a1a041a187a78471848721768087408140)) = box29512_13_gram62_run0 := by decide +kernel

private def box29512_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram62_run0.bind (run row29512Orientation.signs 14 0x86718761618787a661a586326381a65163a761a5618464816381a651))).map Grid.toRows)
private def box29512_13_gram62_run32 : Option (Grid 12) := box29512_13_gram62_run32Rows.map Grid.ofRows
private theorem box29512_13_gram62_run32_eq : (box29512_13_gram62_run0.bind (run row29512Orientation.signs 14 0x86718761618787a661a586326381a65163a761a5618464816381a651)) = box29512_13_gram62_run32 := by decide +kernel

private theorem box29512_13_gram62_run : box29512_13_gram61_left.bind (run row29512Orientation.signs 46 0x86718761618787a661a586326381a65163a761a5618464816381a65161a571846184647276816481a6516451872142803280a740a3408340a1408140618761a5a68581a480a4a184a08454a1a041a187a78471848721768087408140) = box29512_13_gram62_run32 :=
  run_from_eq row29512Orientation.signs 32 14 0x86718761618787a661a586326381a65163a761a5618464816381a65161a571846184647276816481a6516451872142803280a740a3408340a1408140618761a5a68581a480a4a184a08454a1a041a187a78471848721768087408140 box29512_13_gram62_run0_eq (box29512_13_gram62_run32_eq)

def box29512_13_gram62 : Tree 12 := .close 46 0x86718761618787a661a586326381a65163a761a5618464816381a65161a571846184647276816481a6516451872142803280a740a3408340a1408140618761a5a68581a480a4a184a08454a1a041a187a78471848721768087408140
private theorem box29512_13_gram62_checked : box29512_13_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram62_run (by decide +kernel)

private def box29512_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram61_right.bind (run row29512Orientation.signs 32 0x876161877186817661a571847681a6518721a1408140618761a581a480a47184a65353a16381a651a0416380a340a140a13061876087a0847682a08287406320a28487318721428083408140))).map Grid.toRows)
private def box29512_13_gram63_run0 : Option (Grid 12) := box29512_13_gram63_run0Rows.map Grid.ofRows
private theorem box29512_13_gram63_run0_eq : (box29512_13_gram61_right.bind (run row29512Orientation.signs 32 0x876161877186817661a571847681a6518721a1408140618761a581a480a47184a65353a16381a651a0416380a340a140a13061876087a0847682a08287406320a28487318721428083408140)) = box29512_13_gram63_run0 := by decide +kernel

private def box29512_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram63_run0.bind (run row29512Orientation.signs 6 0x876161877186817661a57184))).map Grid.toRows)
private def box29512_13_gram63_run32 : Option (Grid 12) := box29512_13_gram63_run32Rows.map Grid.ofRows
private theorem box29512_13_gram63_run32_eq : (box29512_13_gram63_run0.bind (run row29512Orientation.signs 6 0x876161877186817661a57184)) = box29512_13_gram63_run32 := by decide +kernel

private theorem box29512_13_gram63_run : box29512_13_gram61_right.bind (run row29512Orientation.signs 38 0x876161877186817661a571847681a6518721a1408140618761a581a480a47184a65353a16381a651a0416380a340a140a13061876087a0847682a08287406320a28487318721428083408140) = box29512_13_gram63_run32 :=
  run_from_eq row29512Orientation.signs 32 6 0x876161877186817661a571847681a6518721a1408140618761a581a480a47184a65353a16381a651a0416380a340a140a13061876087a0847682a08287406320a28487318721428083408140 box29512_13_gram63_run0_eq (box29512_13_gram63_run32_eq)

def box29512_13_gram63 : Tree 12 := .close 38 0x876161877186817661a571847681a6518721a1408140618761a581a480a47184a65353a16381a651a0416380a340a140a13061876087a0847682a08287406320a28487318721428083408140
private theorem box29512_13_gram63_checked : box29512_13_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram63_run (by decide +kernel)

def box29512_13_gram61 : Tree 12 := .split 3 0x879181408130 4 8 (-106991283110624) box29512_13_gram62 box29512_13_gram63
private theorem box29512_13_gram61_checked : box29512_13_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram61_run box29512_13_gram61_left_eq box29512_13_gram61_right_eq box29512_13_gram62_checked box29512_13_gram63_checked

def box29512_13_gram59 : Tree 12 := .split 1 0x8340 0 8 (142481401950508) box29512_13_gram60 box29512_13_gram61
private theorem box29512_13_gram59_checked : box29512_13_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram59_run box29512_13_gram59_left_eq box29512_13_gram59_right_eq box29512_13_gram60_checked box29512_13_gram61_checked

private theorem box29512_13_gram64_run : box29512_13_gram58_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram58_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram58_right

private def box29512_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram58_right 0 0 0 8 (142481401950508) false).map Grid.toRows)
private def box29512_13_gram64_left : Option (Grid 12) := box29512_13_gram64_leftRows.map Grid.ofRows
private theorem box29512_13_gram64_left_eq : splitChild? row29512Orientation.signs box29512_13_gram58_right 0 0 0 8 (142481401950508) false = box29512_13_gram64_left := by decide +kernel

private def box29512_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram58_right 0 0 0 8 (142481401950508) true).map Grid.toRows)
private def box29512_13_gram64_right : Option (Grid 12) := box29512_13_gram64_rightRows.map Grid.ofRows
private theorem box29512_13_gram64_right_eq : splitChild? row29512Orientation.signs box29512_13_gram58_right 0 0 0 8 (142481401950508) true = box29512_13_gram64_right := by decide +kernel

private def box29512_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram64_left.bind (run row29512Orientation.signs 4 0x8072874087424280))).map Grid.toRows)
private def box29512_13_gram65_run0 : Option (Grid 12) := box29512_13_gram65_run0Rows.map Grid.ofRows
private theorem box29512_13_gram65_run0_eq : (box29512_13_gram64_left.bind (run row29512Orientation.signs 4 0x8072874087424280)) = box29512_13_gram65_run0 := by decide +kernel

private theorem box29512_13_gram65_run : box29512_13_gram64_left.bind (run row29512Orientation.signs 4 0x8072874087424280) = box29512_13_gram65_run0 :=
  box29512_13_gram65_run0_eq

def box29512_13_gram65 : Tree 12 := .close 4 0x8072874087424280
private theorem box29512_13_gram65_checked : box29512_13_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram65_run (by decide +kernel)

private def box29512_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram64_right.bind (run row29512Orientation.signs 32 0x40a880628671a04161a5a16581a4a651a140618761a5a16581a47681a651a041618761a5a16581a47684a6516480a140a1306487618760877184a0847682a08264728740a284a2538742872142803280834081408130))).map Grid.toRows)
private def box29512_13_gram66_run0 : Option (Grid 12) := box29512_13_gram66_run0Rows.map Grid.ofRows
private theorem box29512_13_gram66_run0_eq : (box29512_13_gram64_right.bind (run row29512Orientation.signs 32 0x40a880628671a04161a5a16581a4a651a140618761a5a16581a47681a651a041618761a5a16581a47684a6516480a140a1306487618760877184a0847682a08264728740a284a2538742872142803280834081408130)) = box29512_13_gram66_run0 := by decide +kernel

private def box29512_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram66_run0.bind (run row29512Orientation.signs 11 0x40a880628671a04161a5a16581a4a651a140618761a5))).map Grid.toRows)
private def box29512_13_gram66_run32 : Option (Grid 12) := box29512_13_gram66_run32Rows.map Grid.ofRows
private theorem box29512_13_gram66_run32_eq : (box29512_13_gram66_run0.bind (run row29512Orientation.signs 11 0x40a880628671a04161a5a16581a4a651a140618761a5)) = box29512_13_gram66_run32 := by decide +kernel

private theorem box29512_13_gram66_run : box29512_13_gram64_right.bind (run row29512Orientation.signs 43 0x40a880628671a04161a5a16581a4a651a140618761a5a16581a47681a651a041618761a5a16581a47684a6516480a140a1306487618760877184a0847682a08264728740a284a2538742872142803280834081408130) = box29512_13_gram66_run32 :=
  run_from_eq row29512Orientation.signs 32 11 0x40a880628671a04161a5a16581a4a651a140618761a5a16581a47681a651a041618761a5a16581a47684a6516480a140a1306487618760877184a0847682a08264728740a284a2538742872142803280834081408130 box29512_13_gram66_run0_eq (box29512_13_gram66_run32_eq)

def box29512_13_gram66 : Tree 12 := .close 43 0x40a880628671a04161a5a16581a4a651a140618761a5a16581a47681a651a041618761a5a16581a47684a6516480a140a1306487618760877184a0847682a08264728740a284a2538742872142803280834081408130
private theorem box29512_13_gram66_checked : box29512_13_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram66_run (by decide +kernel)

def box29512_13_gram64 : Tree 12 := .split 0 0x0 0 8 (142481401950508) box29512_13_gram65 box29512_13_gram66
private theorem box29512_13_gram64_checked : box29512_13_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram64_run box29512_13_gram64_left_eq box29512_13_gram64_right_eq box29512_13_gram65_checked box29512_13_gram66_checked

def box29512_13_gram58 : Tree 12 := .split 0 0x0 4 8 (-95661427252296) box29512_13_gram59 box29512_13_gram64
theorem box29512_13_gram58_checked : box29512_13_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram58_run box29512_13_gram58_left_eq box29512_13_gram58_right_eq box29512_13_gram59_checked box29512_13_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
