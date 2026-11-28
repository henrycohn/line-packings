module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.Bounds

/-! # Gram checks for row 27924 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27924_11_gram44_run : box27924_11_gram16_right.bind (run row27924Orientation.signs 0 0x0) = box27924_11_gram16_right :=
  run_from_zero row27924Orientation.signs 0 box27924_11_gram16_right

private def box27924_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram16_right 0 0 1 7 (-91167507927412) false).map Grid.toRows)
private def box27924_11_gram44_left : Option (Grid 12) := box27924_11_gram44_leftRows.map Grid.ofRows
private theorem box27924_11_gram44_left_eq : splitChild? row27924Orientation.signs box27924_11_gram16_right 0 0 1 7 (-91167507927412) false = box27924_11_gram44_left := by decide +kernel

private def box27924_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram16_right 0 0 1 7 (-91167507927412) true).map Grid.toRows)
private def box27924_11_gram44_right : Option (Grid 12) := box27924_11_gram44_rightRows.map Grid.ofRows
private theorem box27924_11_gram44_right_eq : splitChild? row27924Orientation.signs box27924_11_gram16_right 0 0 1 7 (-91167507927412) true = box27924_11_gram44_right := by decide +kernel

private def box27924_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram44_left.bind (run row27924Orientation.signs 16 0x3210915221303210928382735021213032102130321021303210547182713271))).map Grid.toRows)
private def box27924_11_gram45_run0 : Option (Grid 12) := box27924_11_gram45_run0Rows.map Grid.ofRows
private theorem box27924_11_gram45_run0_eq : (box27924_11_gram44_left.bind (run row27924Orientation.signs 16 0x3210915221303210928382735021213032102130321021303210547182713271)) = box27924_11_gram45_run0 := by decide +kernel

private theorem box27924_11_gram45_run : box27924_11_gram44_left.bind (run row27924Orientation.signs 16 0x3210915221303210928382735021213032102130321021303210547182713271) = box27924_11_gram45_run0 :=
  box27924_11_gram45_run0_eq

private def box27924_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram45_run0 0 0 3 7 (81930719213122) false).map Grid.toRows)
private def box27924_11_gram45_left : Option (Grid 12) := box27924_11_gram45_leftRows.map Grid.ofRows
private theorem box27924_11_gram45_left_eq : splitChild? row27924Orientation.signs box27924_11_gram45_run0 0 0 3 7 (81930719213122) false = box27924_11_gram45_left := by decide +kernel

private def box27924_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram45_run0 0 0 3 7 (81930719213122) true).map Grid.toRows)
private def box27924_11_gram45_right : Option (Grid 12) := box27924_11_gram45_rightRows.map Grid.ofRows
private theorem box27924_11_gram45_right_eq : splitChild? row27924Orientation.signs box27924_11_gram45_run0 0 0 3 7 (81930719213122) true = box27924_11_gram45_right := by decide +kernel

private def box27924_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram45_left.bind (run row27924Orientation.signs 3 0x435085979783))).map Grid.toRows)
private def box27924_11_gram46_run0 : Option (Grid 12) := box27924_11_gram46_run0Rows.map Grid.ofRows
private theorem box27924_11_gram46_run0_eq : (box27924_11_gram45_left.bind (run row27924Orientation.signs 3 0x435085979783)) = box27924_11_gram46_run0 := by decide +kernel

private theorem box27924_11_gram46_run : box27924_11_gram45_left.bind (run row27924Orientation.signs 3 0x435085979783) = box27924_11_gram46_run0 :=
  box27924_11_gram46_run0_eq

private def box27924_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram46_run0 0 0 1 7 (-102112764181131) false).map Grid.toRows)
private def box27924_11_gram46_left : Option (Grid 12) := box27924_11_gram46_leftRows.map Grid.ofRows
private theorem box27924_11_gram46_left_eq : splitChild? row27924Orientation.signs box27924_11_gram46_run0 0 0 1 7 (-102112764181131) false = box27924_11_gram46_left := by decide +kernel

private def box27924_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram46_run0 0 0 1 7 (-102112764181131) true).map Grid.toRows)
private def box27924_11_gram46_right : Option (Grid 12) := box27924_11_gram46_rightRows.map Grid.ofRows
private theorem box27924_11_gram46_right_eq : splitChild? row27924Orientation.signs box27924_11_gram46_run0 0 0 1 7 (-102112764181131) true = box27924_11_gram46_right := by decide +kernel

private def box27924_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram46_left.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a6a174a79396739273b253a1b276a2a372ba62a742a28142714251ba215321a790a390213063203210a2b6b2a6b1758273b253a06263526052a2815321ba90213032105287a184a08485738273b073907380735073b753847185415341a041403121308193917354714371827132717031))).map Grid.toRows)
private def box27924_11_gram47_run0 : Option (Grid 12) := box27924_11_gram47_run0Rows.map Grid.ofRows
private theorem box27924_11_gram47_run0_eq : (box27924_11_gram46_left.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a6a174a79396739273b253a1b276a2a372ba62a742a28142714251ba215321a790a390213063203210a2b6b2a6b1758273b253a06263526052a2815321ba90213032105287a184a08485738273b073907380735073b753847185415341a041403121308193917354714371827132717031)) = box27924_11_gram47_run0 := by decide +kernel

private def box27924_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram47_run0.bind (run row27924Orientation.signs 28 0x21a9a2b692b6b2a6a174a79396739273b253a1b276a2a372ba62a742a28142714251ba215321a790a390213063203210a2b6b2a6b1758273))).map Grid.toRows)
private def box27924_11_gram47_run32 : Option (Grid 12) := box27924_11_gram47_run32Rows.map Grid.ofRows
private theorem box27924_11_gram47_run32_eq : (box27924_11_gram47_run0.bind (run row27924Orientation.signs 28 0x21a9a2b692b6b2a6a174a79396739273b253a1b276a2a372ba62a742a28142714251ba215321a790a390213063203210a2b6b2a6b1758273)) = box27924_11_gram47_run32 := by decide +kernel

private theorem box27924_11_gram47_run : box27924_11_gram46_left.bind (run row27924Orientation.signs 60 0x21a9a2b692b6b2a6a174a79396739273b253a1b276a2a372ba62a742a28142714251ba215321a790a390213063203210a2b6b2a6b1758273b253a06263526052a2815321ba90213032105287a184a08485738273b073907380735073b753847185415341a041403121308193917354714371827132717031) = box27924_11_gram47_run32 :=
  run_from_eq row27924Orientation.signs 32 28 0x21a9a2b692b6b2a6a174a79396739273b253a1b276a2a372ba62a742a28142714251ba215321a790a390213063203210a2b6b2a6b1758273b253a06263526052a2815321ba90213032105287a184a08485738273b073907380735073b753847185415341a041403121308193917354714371827132717031 box27924_11_gram47_run0_eq (box27924_11_gram47_run32_eq)

def box27924_11_gram47 : Tree 12 := .close 60 0x21a9a2b692b6b2a6a174a79396739273b253a1b276a2a372ba62a742a28142714251ba215321a790a390213063203210a2b6b2a6b1758273b253a06263526052a2815321ba90213032105287a184a08485738273b073907380735073b753847185415341a041403121308193917354714371827132717031
private theorem box27924_11_gram47_checked : box27924_11_gram47.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram47_run (by decide +kernel)

private def box27924_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram46_right.bind (run row27924Orientation.signs 18 0xa574a791ba90b097a184a084b75384715341a04140319173817390738073547143717031))).map Grid.toRows)
private def box27924_11_gram48_run0 : Option (Grid 12) := box27924_11_gram48_run0Rows.map Grid.ofRows
private theorem box27924_11_gram48_run0_eq : (box27924_11_gram46_right.bind (run row27924Orientation.signs 18 0xa574a791ba90b097a184a084b75384715341a04140319173817390738073547143717031)) = box27924_11_gram48_run0 := by decide +kernel

private theorem box27924_11_gram48_run : box27924_11_gram46_right.bind (run row27924Orientation.signs 18 0xa574a791ba90b097a184a084b75384715341a04140319173817390738073547143717031) = box27924_11_gram48_run0 :=
  box27924_11_gram48_run0_eq

private def box27924_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram48_run0 0 0 3 7 (72524927745118) false).map Grid.toRows)
private def box27924_11_gram48_left : Option (Grid 12) := box27924_11_gram48_leftRows.map Grid.ofRows
private theorem box27924_11_gram48_left_eq : splitChild? row27924Orientation.signs box27924_11_gram48_run0 0 0 3 7 (72524927745118) false = box27924_11_gram48_left := by decide +kernel

private def box27924_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram48_run0 0 0 3 7 (72524927745118) true).map Grid.toRows)
private def box27924_11_gram48_right : Option (Grid 12) := box27924_11_gram48_rightRows.map Grid.ofRows
private theorem box27924_11_gram48_right_eq : splitChild? row27924Orientation.signs box27924_11_gram48_run0 0 0 3 7 (72524927745118) true = box27924_11_gram48_right := by decide +kernel

private def box27924_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram48_left.bind (run row27924Orientation.signs 23 0x32b7b397b2a6ba53b753ba62a352a391a2815341b3975287a2b6a584a18497838573b273827391738173b7534371))).map Grid.toRows)
private def box27924_11_gram49_run0 : Option (Grid 12) := box27924_11_gram49_run0Rows.map Grid.ofRows
private theorem box27924_11_gram49_run0_eq : (box27924_11_gram48_left.bind (run row27924Orientation.signs 23 0x32b7b397b2a6ba53b753ba62a352a391a2815341b3975287a2b6a584a18497838573b273827391738173b7534371)) = box27924_11_gram49_run0 := by decide +kernel

private theorem box27924_11_gram49_run : box27924_11_gram48_left.bind (run row27924Orientation.signs 23 0x32b7b397b2a6ba53b753ba62a352a391a2815341b3975287a2b6a584a18497838573b273827391738173b7534371) = box27924_11_gram49_run0 :=
  box27924_11_gram49_run0_eq

def box27924_11_gram49 : Tree 12 := .close 23 0x32b7b397b2a6ba53b753ba62a352a391a2815341b3975287a2b6a584a18497838573b273827391738173b7534371
private theorem box27924_11_gram49_checked : box27924_11_gram49.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram49_run (by decide +kernel)

private def box27924_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram48_right.bind (run row27924Orientation.signs 24 0xa2b6b253ba43a372a791a391a781a28153412130b3975287a2b6b475a18497838573b273827391738173b75343713271))).map Grid.toRows)
private def box27924_11_gram50_run0 : Option (Grid 12) := box27924_11_gram50_run0Rows.map Grid.ofRows
private theorem box27924_11_gram50_run0_eq : (box27924_11_gram48_right.bind (run row27924Orientation.signs 24 0xa2b6b253ba43a372a791a391a781a28153412130b3975287a2b6b475a18497838573b273827391738173b75343713271)) = box27924_11_gram50_run0 := by decide +kernel

private theorem box27924_11_gram50_run : box27924_11_gram48_right.bind (run row27924Orientation.signs 24 0xa2b6b253ba43a372a791a391a781a28153412130b3975287a2b6b475a18497838573b273827391738173b75343713271) = box27924_11_gram50_run0 :=
  box27924_11_gram50_run0_eq

def box27924_11_gram50 : Tree 12 := .close 24 0xa2b6b253ba43a372a791a391a781a28153412130b3975287a2b6b475a18497838573b273827391738173b75343713271
private theorem box27924_11_gram50_checked : box27924_11_gram50.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram50_run (by decide +kernel)

def box27924_11_gram48 : Tree 12 := .split 18 0xa574a791ba90b097a184a084b75384715341a04140319173817390738073547143717031 3 7 (72524927745118) box27924_11_gram49 box27924_11_gram50
private theorem box27924_11_gram48_checked : box27924_11_gram48.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram48_run box27924_11_gram48_left_eq box27924_11_gram48_right_eq box27924_11_gram49_checked box27924_11_gram50_checked

def box27924_11_gram46 : Tree 12 := .split 3 0x435085979783 1 7 (-102112764181131) box27924_11_gram47 box27924_11_gram48
private theorem box27924_11_gram46_checked : box27924_11_gram46.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram46_run box27924_11_gram46_left_eq box27924_11_gram46_right_eq box27924_11_gram47_checked box27924_11_gram48_checked

private def box27924_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram45_right.bind (run row27924Orientation.signs 32 0x91a2a1929132a2813210a2b692b6b2a6a174928382739653b253ba625321ba90a7909650213063203210a08465b3b0739073b753b253a06263526052653281327032a28152714031532143502130632032105097a1849573827391739073605281327032527150212130321097838273217380735043437132717031))).map Grid.toRows)
private def box27924_11_gram51_run0 : Option (Grid 12) := box27924_11_gram51_run0Rows.map Grid.ofRows
private theorem box27924_11_gram51_run0_eq : (box27924_11_gram45_right.bind (run row27924Orientation.signs 32 0x91a2a1929132a2813210a2b692b6b2a6a174928382739653b253ba625321ba90a7909650213063203210a08465b3b0739073b753b253a06263526052653281327032a28152714031532143502130632032105097a1849573827391739073605281327032527150212130321097838273217380735043437132717031)) = box27924_11_gram51_run0 := by decide +kernel

private def box27924_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram51_run0.bind (run row27924Orientation.signs 30 0x91a2a1929132a2813210a2b692b6b2a6a174928382739653b253ba625321ba90a7909650213063203210a08465b3b0739073b753b253a06263526052))).map Grid.toRows)
private def box27924_11_gram51_run32 : Option (Grid 12) := box27924_11_gram51_run32Rows.map Grid.ofRows
private theorem box27924_11_gram51_run32_eq : (box27924_11_gram51_run0.bind (run row27924Orientation.signs 30 0x91a2a1929132a2813210a2b692b6b2a6a174928382739653b253ba625321ba90a7909650213063203210a08465b3b0739073b753b253a06263526052)) = box27924_11_gram51_run32 := by decide +kernel

private theorem box27924_11_gram51_run : box27924_11_gram45_right.bind (run row27924Orientation.signs 62 0x91a2a1929132a2813210a2b692b6b2a6a174928382739653b253ba625321ba90a7909650213063203210a08465b3b0739073b753b253a06263526052653281327032a28152714031532143502130632032105097a1849573827391739073605281327032527150212130321097838273217380735043437132717031) = box27924_11_gram51_run32 :=
  run_from_eq row27924Orientation.signs 32 30 0x91a2a1929132a2813210a2b692b6b2a6a174928382739653b253ba625321ba90a7909650213063203210a08465b3b0739073b753b253a06263526052653281327032a28152714031532143502130632032105097a1849573827391739073605281327032527150212130321097838273217380735043437132717031 box27924_11_gram51_run0_eq (box27924_11_gram51_run32_eq)

def box27924_11_gram51 : Tree 12 := .close 62 0x91a2a1929132a2813210a2b692b6b2a6a174928382739653b253ba625321ba90a7909650213063203210a08465b3b0739073b753b253a06263526052653281327032a28152714031532143502130632032105097a1849573827391739073605281327032527150212130321097838273217380735043437132717031
private theorem box27924_11_gram51_checked : box27924_11_gram51.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram51_run (by decide +kernel)

def box27924_11_gram45 : Tree 12 := .split 16 0x3210915221303210928382735021213032102130321021303210547182713271 3 7 (81930719213122) box27924_11_gram46 box27924_11_gram51
private theorem box27924_11_gram45_checked : box27924_11_gram45.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram45_run box27924_11_gram45_left_eq box27924_11_gram45_right_eq box27924_11_gram46_checked box27924_11_gram51_checked

private def box27924_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram44_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_11_gram52_run0 : Option (Grid 12) := box27924_11_gram52_run0Rows.map Grid.ofRows
private theorem box27924_11_gram52_run0_eq : (box27924_11_gram44_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_11_gram52_run0 := by decide +kernel

private theorem box27924_11_gram52_run : box27924_11_gram44_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_11_gram52_run0 :=
  box27924_11_gram52_run0_eq

private def box27924_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram52_run0 0 0 3 7 (81930719213122) false).map Grid.toRows)
private def box27924_11_gram52_left : Option (Grid 12) := box27924_11_gram52_leftRows.map Grid.ofRows
private theorem box27924_11_gram52_left_eq : splitChild? row27924Orientation.signs box27924_11_gram52_run0 0 0 3 7 (81930719213122) false = box27924_11_gram52_left := by decide +kernel

private def box27924_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram52_run0 0 0 3 7 (81930719213122) true).map Grid.toRows)
private def box27924_11_gram52_right : Option (Grid 12) := box27924_11_gram52_rightRows.map Grid.ofRows
private theorem box27924_11_gram52_right_eq : splitChild? row27924Orientation.signs box27924_11_gram52_run0 0 0 3 7 (81930719213122) true = box27924_11_gram52_right := by decide +kernel

private def box27924_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram52_left.bind (run row27924Orientation.signs 4 0x9287437597835371))).map Grid.toRows)
private def box27924_11_gram53_run0 : Option (Grid 12) := box27924_11_gram53_run0Rows.map Grid.ofRows
private theorem box27924_11_gram53_run0_eq : (box27924_11_gram52_left.bind (run row27924Orientation.signs 4 0x9287437597835371)) = box27924_11_gram53_run0 := by decide +kernel

private theorem box27924_11_gram53_run : box27924_11_gram52_left.bind (run row27924Orientation.signs 4 0x9287437597835371) = box27924_11_gram53_run0 :=
  box27924_11_gram53_run0_eq

private def box27924_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram53_run0 0 0 1 7 (-80222251673693) false).map Grid.toRows)
private def box27924_11_gram53_left : Option (Grid 12) := box27924_11_gram53_leftRows.map Grid.ofRows
private theorem box27924_11_gram53_left_eq : splitChild? row27924Orientation.signs box27924_11_gram53_run0 0 0 1 7 (-80222251673693) false = box27924_11_gram53_left := by decide +kernel

private def box27924_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram53_run0 0 0 1 7 (-80222251673693) true).map Grid.toRows)
private def box27924_11_gram53_right : Option (Grid 12) := box27924_11_gram53_rightRows.map Grid.ofRows
private theorem box27924_11_gram53_right_eq : splitChild? row27924Orientation.signs box27924_11_gram53_run0 0 0 1 7 (-80222251673693) true = box27924_11_gram53_right := by decide +kernel

private def box27924_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram53_left.bind (run row27924Orientation.signs 12 0xa574a174a791a174a791a784a18484719173817354717031))).map Grid.toRows)
private def box27924_11_gram54_run0 : Option (Grid 12) := box27924_11_gram54_run0Rows.map Grid.ofRows
private theorem box27924_11_gram54_run0_eq : (box27924_11_gram53_left.bind (run row27924Orientation.signs 12 0xa574a174a791a174a791a784a18484719173817354717031)) = box27924_11_gram54_run0 := by decide +kernel

private theorem box27924_11_gram54_run : box27924_11_gram53_left.bind (run row27924Orientation.signs 12 0xa574a174a791a174a791a784a18484719173817354717031) = box27924_11_gram54_run0 :=
  box27924_11_gram54_run0_eq

private def box27924_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram54_run0 0 0 3 7 (72524927745118) false).map Grid.toRows)
private def box27924_11_gram54_left : Option (Grid 12) := box27924_11_gram54_leftRows.map Grid.ofRows
private theorem box27924_11_gram54_left_eq : splitChild? row27924Orientation.signs box27924_11_gram54_run0 0 0 3 7 (72524927745118) false = box27924_11_gram54_left := by decide +kernel

private def box27924_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram54_run0 0 0 3 7 (72524927745118) true).map Grid.toRows)
private def box27924_11_gram54_right : Option (Grid 12) := box27924_11_gram54_rightRows.map Grid.ofRows
private theorem box27924_11_gram54_right_eq : splitChild? row27924Orientation.signs box27924_11_gram54_run0 0 0 3 7 (72524927745118) true = box27924_11_gram54_right := by decide +kernel

private def box27924_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram54_left.bind (run row27924Orientation.signs 31 0x21a8a2b6a174b27382732173ba53b753a352a891a791a39153413270b397a2b6a574a1749783b273527391738173ba53b753a791a3915371437170313270))).map Grid.toRows)
private def box27924_11_gram55_run0 : Option (Grid 12) := box27924_11_gram55_run0Rows.map Grid.ofRows
private theorem box27924_11_gram55_run0_eq : (box27924_11_gram54_left.bind (run row27924Orientation.signs 31 0x21a8a2b6a174b27382732173ba53b753a352a891a791a39153413270b397a2b6a574a1749783b273527391738173ba53b753a791a3915371437170313270)) = box27924_11_gram55_run0 := by decide +kernel

private theorem box27924_11_gram55_run : box27924_11_gram54_left.bind (run row27924Orientation.signs 31 0x21a8a2b6a174b27382732173ba53b753a352a891a791a39153413270b397a2b6a574a1749783b273527391738173ba53b753a791a3915371437170313270) = box27924_11_gram55_run0 :=
  box27924_11_gram55_run0_eq

def box27924_11_gram55 : Tree 12 := .close 31 0x21a8a2b6a174b27382732173ba53b753a352a891a791a39153413270b397a2b6a574a1749783b273527391738173ba53b753a791a3915371437170313270
private theorem box27924_11_gram55_checked : box27924_11_gram55.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram55_run (by decide +kernel)

private def box27924_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram54_right.bind (run row27924Orientation.signs 31 0x321021a9a2b692a5a574a1749573b27392739173ba53b753a791a391a281534132702130b397a574a174978382739173b753a79153714371327170313270))).map Grid.toRows)
private def box27924_11_gram56_run0 : Option (Grid 12) := box27924_11_gram56_run0Rows.map Grid.ofRows
private theorem box27924_11_gram56_run0_eq : (box27924_11_gram54_right.bind (run row27924Orientation.signs 31 0x321021a9a2b692a5a574a1749573b27392739173ba53b753a791a391a281534132702130b397a574a174978382739173b753a79153714371327170313270)) = box27924_11_gram56_run0 := by decide +kernel

private theorem box27924_11_gram56_run : box27924_11_gram54_right.bind (run row27924Orientation.signs 31 0x321021a9a2b692a5a574a1749573b27392739173ba53b753a791a391a281534132702130b397a574a174978382739173b753a79153714371327170313270) = box27924_11_gram56_run0 :=
  box27924_11_gram56_run0_eq

def box27924_11_gram56 : Tree 12 := .close 31 0x321021a9a2b692a5a574a1749573b27392739173ba53b753a791a391a281534132702130b397a574a174978382739173b753a79153714371327170313270
private theorem box27924_11_gram56_checked : box27924_11_gram56.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram56_run (by decide +kernel)

def box27924_11_gram54 : Tree 12 := .split 12 0xa574a174a791a174a791a784a18484719173817354717031 3 7 (72524927745118) box27924_11_gram55 box27924_11_gram56
private theorem box27924_11_gram54_checked : box27924_11_gram54.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram54_run box27924_11_gram54_left_eq box27924_11_gram54_right_eq box27924_11_gram55_checked box27924_11_gram56_checked

private def box27924_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram53_right.bind (run row27924Orientation.signs 20 0xa574a174a791a174a791a174a791a174a791a174a791a784a1848471534191738173547143717031))).map Grid.toRows)
private def box27924_11_gram57_run0 : Option (Grid 12) := box27924_11_gram57_run0Rows.map Grid.ofRows
private theorem box27924_11_gram57_run0_eq : (box27924_11_gram53_right.bind (run row27924Orientation.signs 20 0xa574a174a791a174a791a174a791a174a791a174a791a784a1848471534191738173547143717031)) = box27924_11_gram57_run0 := by decide +kernel

private theorem box27924_11_gram57_run : box27924_11_gram53_right.bind (run row27924Orientation.signs 20 0xa574a174a791a174a791a174a791a174a791a174a791a784a1848471534191738173547143717031) = box27924_11_gram57_run0 :=
  box27924_11_gram57_run0_eq

private def box27924_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram57_run0 0 0 3 7 (72524927745118) false).map Grid.toRows)
private def box27924_11_gram57_left : Option (Grid 12) := box27924_11_gram57_leftRows.map Grid.ofRows
private theorem box27924_11_gram57_left_eq : splitChild? row27924Orientation.signs box27924_11_gram57_run0 0 0 3 7 (72524927745118) false = box27924_11_gram57_left := by decide +kernel

private def box27924_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram57_run0 0 0 3 7 (72524927745118) true).map Grid.toRows)
private def box27924_11_gram57_right : Option (Grid 12) := box27924_11_gram57_rightRows.map Grid.ofRows
private theorem box27924_11_gram57_right_eq : splitChild? row27924Orientation.signs box27924_11_gram57_run0 0 0 3 7 (72524927745118) true = box27924_11_gram57_right := by decide +kernel

private def box27924_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram57_left.bind (run row27924Orientation.signs 32 0x32b7b397b2a6a295a574a793957392735273ba53b753ba62a352a391a28153413270b397a2b69783b2738273527391732173ba53b753a352a391437170313270))).map Grid.toRows)
private def box27924_11_gram58_run0 : Option (Grid 12) := box27924_11_gram58_run0Rows.map Grid.ofRows
private theorem box27924_11_gram58_run0_eq : (box27924_11_gram57_left.bind (run row27924Orientation.signs 32 0x32b7b397b2a6a295a574a793957392735273ba53b753ba62a352a391a28153413270b397a2b69783b2738273527391732173ba53b753a352a391437170313270)) = box27924_11_gram58_run0 := by decide +kernel

private theorem box27924_11_gram58_run : box27924_11_gram57_left.bind (run row27924Orientation.signs 32 0x32b7b397b2a6a295a574a793957392735273ba53b753ba62a352a391a28153413270b397a2b69783b2738273527391732173ba53b753a352a391437170313270) = box27924_11_gram58_run0 :=
  box27924_11_gram58_run0_eq

def box27924_11_gram58 : Tree 12 := .close 32 0x32b7b397b2a6a295a574a793957392735273ba53b753ba62a352a391a28153413270b397a2b69783b2738273527391732173ba53b753a352a391437170313270
private theorem box27924_11_gram58_checked : box27924_11_gram58.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram58_run (by decide +kernel)

private def box27924_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram57_right.bind (run row27924Orientation.signs 28 0x21a9a2b692a5a574a1749573b2739273ba53b753a352a791a781a281927153413270a395978395738273917381732173a371437170313270))).map Grid.toRows)
private def box27924_11_gram59_run0 : Option (Grid 12) := box27924_11_gram59_run0Rows.map Grid.ofRows
private theorem box27924_11_gram59_run0_eq : (box27924_11_gram57_right.bind (run row27924Orientation.signs 28 0x21a9a2b692a5a574a1749573b2739273ba53b753a352a791a781a281927153413270a395978395738273917381732173a371437170313270)) = box27924_11_gram59_run0 := by decide +kernel

private theorem box27924_11_gram59_run : box27924_11_gram57_right.bind (run row27924Orientation.signs 28 0x21a9a2b692a5a574a1749573b2739273ba53b753a352a791a781a281927153413270a395978395738273917381732173a371437170313270) = box27924_11_gram59_run0 :=
  box27924_11_gram59_run0_eq

def box27924_11_gram59 : Tree 12 := .close 28 0x21a9a2b692a5a574a1749573b2739273ba53b753a352a791a781a281927153413270a395978395738273917381732173a371437170313270
private theorem box27924_11_gram59_checked : box27924_11_gram59.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram59_run (by decide +kernel)

def box27924_11_gram57 : Tree 12 := .split 20 0xa574a174a791a174a791a174a791a174a791a174a791a784a1848471534191738173547143717031 3 7 (72524927745118) box27924_11_gram58 box27924_11_gram59
private theorem box27924_11_gram57_checked : box27924_11_gram57.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram57_run box27924_11_gram57_left_eq box27924_11_gram57_right_eq box27924_11_gram58_checked box27924_11_gram59_checked

def box27924_11_gram53 : Tree 12 := .split 4 0x9287437597835371 1 7 (-80222251673693) box27924_11_gram54 box27924_11_gram57
private theorem box27924_11_gram53_checked : box27924_11_gram53.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram53_run box27924_11_gram53_left_eq box27924_11_gram53_right_eq box27924_11_gram54_checked box27924_11_gram57_checked

private def box27924_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram52_right.bind (run row27924Orientation.signs 11 0x32104350213032105021213032108597928797833271))).map Grid.toRows)
private def box27924_11_gram60_run0 : Option (Grid 12) := box27924_11_gram60_run0Rows.map Grid.ofRows
private theorem box27924_11_gram60_run0_eq : (box27924_11_gram52_right.bind (run row27924Orientation.signs 11 0x32104350213032105021213032108597928797833271)) = box27924_11_gram60_run0 := by decide +kernel

private theorem box27924_11_gram60_run : box27924_11_gram52_right.bind (run row27924Orientation.signs 11 0x32104350213032105021213032108597928797833271) = box27924_11_gram60_run0 :=
  box27924_11_gram60_run0_eq

private def box27924_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram60_run0 0 0 1 7 (-80222251673693) false).map Grid.toRows)
private def box27924_11_gram60_left : Option (Grid 12) := box27924_11_gram60_leftRows.map Grid.ofRows
private theorem box27924_11_gram60_left_eq : splitChild? row27924Orientation.signs box27924_11_gram60_run0 0 0 1 7 (-80222251673693) false = box27924_11_gram60_left := by decide +kernel

private def box27924_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram60_run0 0 0 1 7 (-80222251673693) true).map Grid.toRows)
private def box27924_11_gram60_right : Option (Grid 12) := box27924_11_gram60_rightRows.map Grid.ofRows
private theorem box27924_11_gram60_right_eq : splitChild? row27924Orientation.signs box27924_11_gram60_run0 0 0 1 7 (-80222251673693) true = box27924_11_gram60_right := by decide +kernel

private def box27924_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram60_left.bind (run row27924Orientation.signs 14 0x321021303210a574a784a184a781847143502130a184817354713271))).map Grid.toRows)
private def box27924_11_gram61_run0 : Option (Grid 12) := box27924_11_gram61_run0Rows.map Grid.ofRows
private theorem box27924_11_gram61_run0_eq : (box27924_11_gram60_left.bind (run row27924Orientation.signs 14 0x321021303210a574a784a184a781847143502130a184817354713271)) = box27924_11_gram61_run0 := by decide +kernel

private theorem box27924_11_gram61_run : box27924_11_gram60_left.bind (run row27924Orientation.signs 14 0x321021303210a574a784a184a781847143502130a184817354713271) = box27924_11_gram61_run0 :=
  box27924_11_gram61_run0_eq

private def box27924_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram61_run0 0 0 3 7 (91336510681126) false).map Grid.toRows)
private def box27924_11_gram61_left : Option (Grid 12) := box27924_11_gram61_leftRows.map Grid.ofRows
private theorem box27924_11_gram61_left_eq : splitChild? row27924Orientation.signs box27924_11_gram61_run0 0 0 3 7 (91336510681126) false = box27924_11_gram61_left := by decide +kernel

private def box27924_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram61_run0 0 0 3 7 (91336510681126) true).map Grid.toRows)
private def box27924_11_gram61_right : Option (Grid 12) := box27924_11_gram61_rightRows.map Grid.ofRows
private theorem box27924_11_gram61_right_eq : splitChild? row27924Orientation.signs box27924_11_gram61_run0 0 0 3 7 (91336510681126) true = box27924_11_gram61_right := by decide +kernel

private def box27924_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram61_left.bind (run row27924Orientation.signs 28 0x321021a9a2b692a5ba84a574a174b8739573b27392739173b753ba43a791a391a2818471b397b475a1849783827391738173b75353714371))).map Grid.toRows)
private def box27924_11_gram62_run0 : Option (Grid 12) := box27924_11_gram62_run0Rows.map Grid.ofRows
private theorem box27924_11_gram62_run0_eq : (box27924_11_gram61_left.bind (run row27924Orientation.signs 28 0x321021a9a2b692a5ba84a574a174b8739573b27392739173b753ba43a791a391a2818471b397b475a1849783827391738173b75353714371)) = box27924_11_gram62_run0 := by decide +kernel

private theorem box27924_11_gram62_run : box27924_11_gram61_left.bind (run row27924Orientation.signs 28 0x321021a9a2b692a5ba84a574a174b8739573b27392739173b753ba43a791a391a2818471b397b475a1849783827391738173b75353714371) = box27924_11_gram62_run0 :=
  box27924_11_gram62_run0_eq

def box27924_11_gram62 : Tree 12 := .close 28 0x321021a9a2b692a5ba84a574a174b8739573b27392739173b753ba43a791a391a2818471b397b475a1849783827391738173b75353714371
private theorem box27924_11_gram62_checked : box27924_11_gram62.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram62_run (by decide +kernel)

private def box27924_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram61_right.bind (run row27924Orientation.signs 20 0xa2b6b273ba43a2812130b397a395b475a184b79381939783957382739173b753a371537143713271))).map Grid.toRows)
private def box27924_11_gram63_run0 : Option (Grid 12) := box27924_11_gram63_run0Rows.map Grid.ofRows
private theorem box27924_11_gram63_run0_eq : (box27924_11_gram61_right.bind (run row27924Orientation.signs 20 0xa2b6b273ba43a2812130b397a395b475a184b79381939783957382739173b753a371537143713271)) = box27924_11_gram63_run0 := by decide +kernel

private theorem box27924_11_gram63_run : box27924_11_gram61_right.bind (run row27924Orientation.signs 20 0xa2b6b273ba43a2812130b397a395b475a184b79381939783957382739173b753a371537143713271) = box27924_11_gram63_run0 :=
  box27924_11_gram63_run0_eq

def box27924_11_gram63 : Tree 12 := .close 20 0xa2b6b273ba43a2812130b397a395b475a184b79381939783957382739173b753a371537143713271
private theorem box27924_11_gram63_checked : box27924_11_gram63.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram63_run (by decide +kernel)

def box27924_11_gram61 : Tree 12 := .split 14 0x321021303210a574a784a184a781847143502130a184817354713271 3 7 (91336510681126) box27924_11_gram62 box27924_11_gram63
private theorem box27924_11_gram61_checked : box27924_11_gram61.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram61_run box27924_11_gram61_left_eq box27924_11_gram61_right_eq box27924_11_gram62_checked box27924_11_gram63_checked

private def box27924_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram60_right.bind (run row27924Orientation.signs 11 0xa574a791a784a1848471a341a1849173817354714371))).map Grid.toRows)
private def box27924_11_gram64_run0 : Option (Grid 12) := box27924_11_gram64_run0Rows.map Grid.ofRows
private theorem box27924_11_gram64_run0_eq : (box27924_11_gram60_right.bind (run row27924Orientation.signs 11 0xa574a791a784a1848471a341a1849173817354714371)) = box27924_11_gram64_run0 := by decide +kernel

private theorem box27924_11_gram64_run : box27924_11_gram60_right.bind (run row27924Orientation.signs 11 0xa574a791a784a1848471a341a1849173817354714371) = box27924_11_gram64_run0 :=
  box27924_11_gram64_run0_eq

private def box27924_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram64_run0 0 0 3 7 (91336510681126) false).map Grid.toRows)
private def box27924_11_gram64_left : Option (Grid 12) := box27924_11_gram64_leftRows.map Grid.ofRows
private theorem box27924_11_gram64_left_eq : splitChild? row27924Orientation.signs box27924_11_gram64_run0 0 0 3 7 (91336510681126) false = box27924_11_gram64_left := by decide +kernel

private def box27924_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram64_run0 0 0 3 7 (91336510681126) true).map Grid.toRows)
private def box27924_11_gram64_right : Option (Grid 12) := box27924_11_gram64_rightRows.map Grid.ofRows
private theorem box27924_11_gram64_right_eq : splitChild? row27924Orientation.signs box27924_11_gram64_run0 0 0 3 7 (91336510681126) true = box27924_11_gram64_right := by decide +kernel

private def box27924_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram64_left.bind (run row27924Orientation.signs 32 0x321021a93297a2b692a5a574a1749573b27392739173b753ba43a352a791a781a28121803270b3975287a395b475a1849783957385738273917381738073b753537143717031))).map Grid.toRows)
private def box27924_11_gram65_run0 : Option (Grid 12) := box27924_11_gram65_run0Rows.map Grid.ofRows
private theorem box27924_11_gram65_run0_eq : (box27924_11_gram64_left.bind (run row27924Orientation.signs 32 0x321021a93297a2b692a5a574a1749573b27392739173b753ba43a352a791a781a28121803270b3975287a395b475a1849783957385738273917381738073b753537143717031)) = box27924_11_gram65_run0 := by decide +kernel

private def box27924_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram65_run0.bind (run row27924Orientation.signs 3 0x321021a93297))).map Grid.toRows)
private def box27924_11_gram65_run32 : Option (Grid 12) := box27924_11_gram65_run32Rows.map Grid.ofRows
private theorem box27924_11_gram65_run32_eq : (box27924_11_gram65_run0.bind (run row27924Orientation.signs 3 0x321021a93297)) = box27924_11_gram65_run32 := by decide +kernel

private theorem box27924_11_gram65_run : box27924_11_gram64_left.bind (run row27924Orientation.signs 35 0x321021a93297a2b692a5a574a1749573b27392739173b753ba43a352a791a781a28121803270b3975287a395b475a1849783957385738273917381738073b753537143717031) = box27924_11_gram65_run32 :=
  run_from_eq row27924Orientation.signs 32 3 0x321021a93297a2b692a5a574a1749573b27392739173b753ba43a352a791a781a28121803270b3975287a395b475a1849783957385738273917381738073b753537143717031 box27924_11_gram65_run0_eq (box27924_11_gram65_run32_eq)

def box27924_11_gram65 : Tree 12 := .close 35 0x321021a93297a2b692a5a574a1749573b27392739173b753ba43a352a791a781a28121803270b3975287a395b475a1849783957385738273917381738073b753537143717031
private theorem box27924_11_gram65_checked : box27924_11_gram65.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram65_run (by decide +kernel)

private def box27924_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram64_right.bind (run row27924Orientation.signs 24 0x52a9a2b6a5749573b2739273b753ba43a791a281b397a395b475a184b79397839573827391738173b753537143713271))).map Grid.toRows)
private def box27924_11_gram66_run0 : Option (Grid 12) := box27924_11_gram66_run0Rows.map Grid.ofRows
private theorem box27924_11_gram66_run0_eq : (box27924_11_gram64_right.bind (run row27924Orientation.signs 24 0x52a9a2b6a5749573b2739273b753ba43a791a281b397a395b475a184b79397839573827391738173b753537143713271)) = box27924_11_gram66_run0 := by decide +kernel

private theorem box27924_11_gram66_run : box27924_11_gram64_right.bind (run row27924Orientation.signs 24 0x52a9a2b6a5749573b2739273b753ba43a791a281b397a395b475a184b79397839573827391738173b753537143713271) = box27924_11_gram66_run0 :=
  box27924_11_gram66_run0_eq

def box27924_11_gram66 : Tree 12 := .close 24 0x52a9a2b6a5749573b2739273b753ba43a791a281b397a395b475a184b79397839573827391738173b753537143713271
private theorem box27924_11_gram66_checked : box27924_11_gram66.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram66_run (by decide +kernel)

def box27924_11_gram64 : Tree 12 := .split 11 0xa574a791a784a1848471a341a1849173817354714371 3 7 (91336510681126) box27924_11_gram65 box27924_11_gram66
private theorem box27924_11_gram64_checked : box27924_11_gram64.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram64_run box27924_11_gram64_left_eq box27924_11_gram64_right_eq box27924_11_gram65_checked box27924_11_gram66_checked

def box27924_11_gram60 : Tree 12 := .split 11 0x32104350213032105021213032108597928797833271 1 7 (-80222251673693) box27924_11_gram61 box27924_11_gram64
private theorem box27924_11_gram60_checked : box27924_11_gram60.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram60_run box27924_11_gram60_left_eq box27924_11_gram60_right_eq box27924_11_gram61_checked box27924_11_gram64_checked

def box27924_11_gram52 : Tree 12 := .split 1 0x5471 3 7 (81930719213122) box27924_11_gram53 box27924_11_gram60
private theorem box27924_11_gram52_checked : box27924_11_gram52.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram52_run box27924_11_gram52_left_eq box27924_11_gram52_right_eq box27924_11_gram53_checked box27924_11_gram60_checked

def box27924_11_gram44 : Tree 12 := .split 0 0x0 1 7 (-91167507927412) box27924_11_gram45 box27924_11_gram52
theorem box27924_11_gram44_checked : box27924_11_gram44.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram44_run box27924_11_gram44_left_eq box27924_11_gram44_right_eq box27924_11_gram45_checked box27924_11_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
