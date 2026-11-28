module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds

/-! # Gram checks for row 12077 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_15_gram77_run : box12077_15_gram25_right.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram25_right :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram25_right

private def box12077_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram25_right 0 0 8 10 (-72610256770087) false).map Grid.toRows)
private def box12077_15_gram77_left : Option (Grid 12) := box12077_15_gram77_leftRows.map Grid.ofRows
private theorem box12077_15_gram77_left_eq : splitChild? row12077Orientation.signs box12077_15_gram25_right 0 0 8 10 (-72610256770087) false = box12077_15_gram77_left := by decide +kernel

private def box12077_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram25_right 0 0 8 10 (-72610256770087) true).map Grid.toRows)
private def box12077_15_gram77_right : Option (Grid 12) := box12077_15_gram77_rightRows.map Grid.ofRows
private theorem box12077_15_gram77_right_eq : splitChild? row12077Orientation.signs box12077_15_gram25_right 0 0 8 10 (-72610256770087) true = box12077_15_gram77_right := by decide +kernel

private def box12077_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram77_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_15_gram78_run0 : Option (Grid 12) := box12077_15_gram78_run0Rows.map Grid.ofRows
private theorem box12077_15_gram78_run0_eq : (box12077_15_gram77_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_15_gram78_run0 := by decide +kernel

private theorem box12077_15_gram78_run : box12077_15_gram77_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_15_gram78_run0 :=
  box12077_15_gram78_run0_eq

private def box12077_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram78_run0 0 0 10 11 (-142265425513501) false).map Grid.toRows)
private def box12077_15_gram78_left : Option (Grid 12) := box12077_15_gram78_leftRows.map Grid.ofRows
private theorem box12077_15_gram78_left_eq : splitChild? row12077Orientation.signs box12077_15_gram78_run0 0 0 10 11 (-142265425513501) false = box12077_15_gram78_left := by decide +kernel

private def box12077_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram78_run0 0 0 10 11 (-142265425513501) true).map Grid.toRows)
private def box12077_15_gram78_right : Option (Grid 12) := box12077_15_gram78_rightRows.map Grid.ofRows
private theorem box12077_15_gram78_right_eq : splitChild? row12077Orientation.signs box12077_15_gram78_run0 0 0 10 11 (-142265425513501) true = box12077_15_gram78_right := by decide +kernel

private theorem box12077_15_gram79_run : box12077_15_gram78_left.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram78_left :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram78_left

private def box12077_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram78_left 0 0 8 10 (-93977199178330) false).map Grid.toRows)
private def box12077_15_gram79_left : Option (Grid 12) := box12077_15_gram79_leftRows.map Grid.ofRows
private theorem box12077_15_gram79_left_eq : splitChild? row12077Orientation.signs box12077_15_gram78_left 0 0 8 10 (-93977199178330) false = box12077_15_gram79_left := by decide +kernel

private def box12077_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram78_left 0 0 8 10 (-93977199178330) true).map Grid.toRows)
private def box12077_15_gram79_right : Option (Grid 12) := box12077_15_gram79_rightRows.map Grid.ofRows
private theorem box12077_15_gram79_right_eq : splitChild? row12077Orientation.signs box12077_15_gram78_left 0 0 8 10 (-93977199178330) true = box12077_15_gram79_right := by decide +kernel

private def box12077_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram79_left.bind (run row12077Orientation.signs 23 0x72a8a28592b682b6b29592b6b286b295829595b8b5a8b586a68565a8658274a682a6a37697ba87baa9b8a6b8a285))).map Grid.toRows)
private def box12077_15_gram80_run0 : Option (Grid 12) := box12077_15_gram80_run0Rows.map Grid.ofRows
private theorem box12077_15_gram80_run0_eq : (box12077_15_gram79_left.bind (run row12077Orientation.signs 23 0x72a8a28592b682b6b29592b6b286b295829595b8b5a8b586a68565a8658274a682a6a37697ba87baa9b8a6b8a285)) = box12077_15_gram80_run0 := by decide +kernel

private theorem box12077_15_gram80_run : box12077_15_gram79_left.bind (run row12077Orientation.signs 23 0x72a8a28592b682b6b29592b6b286b295829595b8b5a8b586a68565a8658274a682a6a37697ba87baa9b8a6b8a285) = box12077_15_gram80_run0 :=
  box12077_15_gram80_run0_eq

private def box12077_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram80_run0 0 0 10 11 (-153504330869491) false).map Grid.toRows)
private def box12077_15_gram80_left : Option (Grid 12) := box12077_15_gram80_leftRows.map Grid.ofRows
private theorem box12077_15_gram80_left_eq : splitChild? row12077Orientation.signs box12077_15_gram80_run0 0 0 10 11 (-153504330869491) false = box12077_15_gram80_left := by decide +kernel

private def box12077_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram80_run0 0 0 10 11 (-153504330869491) true).map Grid.toRows)
private def box12077_15_gram80_right : Option (Grid 12) := box12077_15_gram80_rightRows.map Grid.ofRows
private theorem box12077_15_gram80_right_eq : splitChild? row12077Orientation.signs box12077_15_gram80_run0 0 0 10 11 (-153504330869491) true = box12077_15_gram80_right := by decide +kernel

private def box12077_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram80_left.bind (run row12077Orientation.signs 32 0xb1a9a1b7b1a7b194a194917474837183b461436191ba81ba61b9b1a961a96198b1a7a19461a22130321091ba81bab1a921a9b1a7a19461922130321091ba21a9b1a7a19491bab1a7b194a19491a2213032102197a194719491a22130321021977295a19491a22130321075a863a82197a387a194b173917297ba87ba74ba84b964b9b4a972a9a9b8b3a7))).map Grid.toRows)
private def box12077_15_gram81_run0 : Option (Grid 12) := box12077_15_gram81_run0Rows.map Grid.ofRows
private theorem box12077_15_gram81_run0_eq : (box12077_15_gram80_left.bind (run row12077Orientation.signs 32 0xb1a9a1b7b1a7b194a194917474837183b461436191ba81ba61b9b1a961a96198b1a7a19461a22130321091ba81bab1a921a9b1a7a19461922130321091ba21a9b1a7a19491bab1a7b194a19491a2213032102197a194719491a22130321021977295a19491a22130321075a863a82197a387a194b173917297ba87ba74ba84b964b9b4a972a9a9b8b3a7)) = box12077_15_gram81_run0 := by decide +kernel

private def box12077_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram81_run0.bind (run row12077Orientation.signs 32 0xb1a9a1b7b1a7b194a194917474837183b461436191ba81ba61b9b1a961a96198b1a7a19461a22130321091ba81bab1a921a9b1a7a19461922130321091ba21a9b1a7a19491bab1a7b194))).map Grid.toRows)
private def box12077_15_gram81_run32 : Option (Grid 12) := box12077_15_gram81_run32Rows.map Grid.ofRows
private theorem box12077_15_gram81_run32_eq : (box12077_15_gram81_run0.bind (run row12077Orientation.signs 32 0xb1a9a1b7b1a7b194a194917474837183b461436191ba81ba61b9b1a961a96198b1a7a19461a22130321091ba81bab1a921a9b1a7a19461922130321091ba21a9b1a7a19491bab1a7b194)) = box12077_15_gram81_run32 := by decide +kernel

private def box12077_15_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram81_run32.bind (run row12077Orientation.signs 5 0xb1a9a1b7b1a7b194a194))).map Grid.toRows)
private def box12077_15_gram81_run64 : Option (Grid 12) := box12077_15_gram81_run64Rows.map Grid.ofRows
private theorem box12077_15_gram81_run64_eq : (box12077_15_gram81_run32.bind (run row12077Orientation.signs 5 0xb1a9a1b7b1a7b194a194)) = box12077_15_gram81_run64 := by decide +kernel

private theorem box12077_15_gram81_run : box12077_15_gram80_left.bind (run row12077Orientation.signs 69 0xb1a9a1b7b1a7b194a194917474837183b461436191ba81ba61b9b1a961a96198b1a7a19461a22130321091ba81bab1a921a9b1a7a19461922130321091ba21a9b1a7a19491bab1a7b194a19491a2213032102197a194719491a22130321021977295a19491a22130321075a863a82197a387a194b173917297ba87ba74ba84b964b9b4a972a9a9b8b3a7) = box12077_15_gram81_run64 :=
  run_from_eq row12077Orientation.signs 32 37 0xb1a9a1b7b1a7b194a194917474837183b461436191ba81ba61b9b1a961a96198b1a7a19461a22130321091ba81bab1a921a9b1a7a19461922130321091ba21a9b1a7a19491bab1a7b194a19491a2213032102197a194719491a22130321021977295a19491a22130321075a863a82197a387a194b173917297ba87ba74ba84b964b9b4a972a9a9b8b3a7 box12077_15_gram81_run0_eq (run_from_eq row12077Orientation.signs 32 5 0xb1a9a1b7b1a7b194a194917474837183b461436191ba81ba61b9b1a961a96198b1a7a19461a22130321091ba81bab1a921a9b1a7a19461922130321091ba21a9b1a7a19491bab1a7b194 box12077_15_gram81_run32_eq (box12077_15_gram81_run64_eq))

def box12077_15_gram81 : Tree 12 := .close 69 0xb1a9a1b7b1a7b194a194917474837183b461436191ba81ba61b9b1a961a96198b1a7a19461a22130321091ba81bab1a921a9b1a7a19461922130321091ba21a9b1a7a19491bab1a7b194a19491a2213032102197a194719491a22130321021977295a19491a22130321075a863a82197a387a194b173917297ba87ba74ba84b964b9b4a972a9a9b8b3a7
private theorem box12077_15_gram81_checked : box12077_15_gram81.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram80_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram81_run (by decide +kernel)

private def box12077_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram80_right.bind (run row12077Orientation.signs 29 0x321021a9a9b832a8a1b791a7a38792b682b6b286a9b5a8b5b295a2958295b194a1947194917297ba87ba74bab4a972a9a9b895b8a2b8b5a8a8b5))).map Grid.toRows)
private def box12077_15_gram82_run0 : Option (Grid 12) := box12077_15_gram82_run0Rows.map Grid.ofRows
private theorem box12077_15_gram82_run0_eq : (box12077_15_gram80_right.bind (run row12077Orientation.signs 29 0x321021a9a9b832a8a1b791a7a38792b682b6b286a9b5a8b5b295a2958295b194a1947194917297ba87ba74bab4a972a9a9b895b8a2b8b5a8a8b5)) = box12077_15_gram82_run0 := by decide +kernel

private theorem box12077_15_gram82_run : box12077_15_gram80_right.bind (run row12077Orientation.signs 29 0x321021a9a9b832a8a1b791a7a38792b682b6b286a9b5a8b5b295a2958295b194a1947194917297ba87ba74bab4a972a9a9b895b8a2b8b5a8a8b5) = box12077_15_gram82_run0 :=
  box12077_15_gram82_run0_eq

def box12077_15_gram82 : Tree 12 := .close 29 0x321021a9a9b832a8a1b791a7a38792b682b6b286a9b5a8b5b295a2958295b194a1947194917297ba87ba74bab4a972a9a9b895b8a2b8b5a8a8b5
private theorem box12077_15_gram82_checked : box12077_15_gram82.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram80_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram82_run (by decide +kernel)

def box12077_15_gram80 : Tree 12 := .split 23 0x72a8a28592b682b6b29592b6b286b295829595b8b5a8b586a68565a8658274a682a6a37697ba87baa9b8a6b8a285 10 11 (-153504330869491) box12077_15_gram81 box12077_15_gram82
private theorem box12077_15_gram80_checked : box12077_15_gram80.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram79_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram80_run box12077_15_gram80_left_eq box12077_15_gram80_right_eq box12077_15_gram81_checked box12077_15_gram82_checked

private def box12077_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram79_right.bind (run row12077Orientation.signs 12 0x92b682b6b286b2958295826565b995b8b5a8b5a775a887ba))).map Grid.toRows)
private def box12077_15_gram83_run0 : Option (Grid 12) := box12077_15_gram83_run0Rows.map Grid.ofRows
private theorem box12077_15_gram83_run0_eq : (box12077_15_gram79_right.bind (run row12077Orientation.signs 12 0x92b682b6b286b2958295826565b995b8b5a8b5a775a887ba)) = box12077_15_gram83_run0 := by decide +kernel

private theorem box12077_15_gram83_run : box12077_15_gram79_right.bind (run row12077Orientation.signs 12 0x92b682b6b286b2958295826565b995b8b5a8b5a775a887ba) = box12077_15_gram83_run0 :=
  box12077_15_gram83_run0_eq

private def box12077_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram83_run0 0 0 10 11 (-153504330869491) false).map Grid.toRows)
private def box12077_15_gram83_left : Option (Grid 12) := box12077_15_gram83_leftRows.map Grid.ofRows
private theorem box12077_15_gram83_left_eq : splitChild? row12077Orientation.signs box12077_15_gram83_run0 0 0 10 11 (-153504330869491) false = box12077_15_gram83_left := by decide +kernel

private def box12077_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram83_run0 0 0 10 11 (-153504330869491) true).map Grid.toRows)
private def box12077_15_gram83_right : Option (Grid 12) := box12077_15_gram83_rightRows.map Grid.ofRows
private theorem box12077_15_gram83_right_eq : splitChild? row12077Orientation.signs box12077_15_gram83_run0 0 0 10 11 (-153504330869491) true = box12077_15_gram83_right := by decide +kernel

private def box12077_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram83_left.bind (run row12077Orientation.signs 7 0x63a8a38787ba64b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_15_gram84_run0 : Option (Grid 12) := box12077_15_gram84_run0Rows.map Grid.ofRows
private theorem box12077_15_gram84_run0_eq : (box12077_15_gram83_left.bind (run row12077Orientation.signs 7 0x63a8a38787ba64b9b4a9a9b8a6b8)) = box12077_15_gram84_run0 := by decide +kernel

private theorem box12077_15_gram84_run : box12077_15_gram83_left.bind (run row12077Orientation.signs 7 0x63a8a38787ba64b9b4a9a9b8a6b8) = box12077_15_gram84_run0 :=
  box12077_15_gram84_run0_eq

private def box12077_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram84_run0 0 0 8 10 (-83293727974209) false).map Grid.toRows)
private def box12077_15_gram84_left : Option (Grid 12) := box12077_15_gram84_leftRows.map Grid.ofRows
private theorem box12077_15_gram84_left_eq : splitChild? row12077Orientation.signs box12077_15_gram84_run0 0 0 8 10 (-83293727974209) false = box12077_15_gram84_left := by decide +kernel

private def box12077_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram84_run0 0 0 8 10 (-83293727974209) true).map Grid.toRows)
private def box12077_15_gram84_right : Option (Grid 12) := box12077_15_gram84_rightRows.map Grid.ofRows
private theorem box12077_15_gram84_right_eq : splitChild? row12077Orientation.signs box12077_15_gram84_run0 0 0 8 10 (-83293727974209) true = box12077_15_gram84_right := by decide +kernel

private def box12077_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram84_left.bind (run row12077Orientation.signs 23 0x304140212130321032a82197a38792b682b642b643a6b2957295a28597ba87ba64b9b4a9a9b8a6b8b5a875a863a8))).map Grid.toRows)
private def box12077_15_gram85_run0 : Option (Grid 12) := box12077_15_gram85_run0Rows.map Grid.ofRows
private theorem box12077_15_gram85_run0_eq : (box12077_15_gram84_left.bind (run row12077Orientation.signs 23 0x304140212130321032a82197a38792b682b642b643a6b2957295a28597ba87ba64b9b4a9a9b8a6b8b5a875a863a8)) = box12077_15_gram85_run0 := by decide +kernel

private theorem box12077_15_gram85_run : box12077_15_gram84_left.bind (run row12077Orientation.signs 23 0x304140212130321032a82197a38792b682b642b643a6b2957295a28597ba87ba64b9b4a9a9b8a6b8b5a875a863a8) = box12077_15_gram85_run0 :=
  box12077_15_gram85_run0_eq

def box12077_15_gram85 : Tree 12 := .close 23 0x304140212130321032a82197a38792b682b642b643a6b2957295a28597ba87ba64b9b4a9a9b8a6b8b5a875a863a8
private theorem box12077_15_gram85_checked : box12077_15_gram85.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram85_run (by decide +kernel)

private def box12077_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram84_right.bind (run row12077Orientation.signs 32 0x406360434391934160414031432091ba63a8a1b7b1a7a38742b643a6b1a6a376b295b1a491a4a194617491724031613097ba87ba74ba64b9b4a9a9b8a6b893b876a8b5a8b3a863a872a8a38743a6a685a285))).map Grid.toRows)
private def box12077_15_gram86_run0 : Option (Grid 12) := box12077_15_gram86_run0Rows.map Grid.ofRows
private theorem box12077_15_gram86_run0_eq : (box12077_15_gram84_right.bind (run row12077Orientation.signs 32 0x406360434391934160414031432091ba63a8a1b7b1a7a38742b643a6b1a6a376b295b1a491a4a194617491724031613097ba87ba74ba64b9b4a9a9b8a6b893b876a8b5a8b3a863a872a8a38743a6a685a285)) = box12077_15_gram86_run0 := by decide +kernel

private def box12077_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram86_run0.bind (run row12077Orientation.signs 9 0x406360434391934160414031432091ba63a8))).map Grid.toRows)
private def box12077_15_gram86_run32 : Option (Grid 12) := box12077_15_gram86_run32Rows.map Grid.ofRows
private theorem box12077_15_gram86_run32_eq : (box12077_15_gram86_run0.bind (run row12077Orientation.signs 9 0x406360434391934160414031432091ba63a8)) = box12077_15_gram86_run32 := by decide +kernel

private theorem box12077_15_gram86_run : box12077_15_gram84_right.bind (run row12077Orientation.signs 41 0x406360434391934160414031432091ba63a8a1b7b1a7a38742b643a6b1a6a376b295b1a491a4a194617491724031613097ba87ba74ba64b9b4a9a9b8a6b893b876a8b5a8b3a863a872a8a38743a6a685a285) = box12077_15_gram86_run32 :=
  run_from_eq row12077Orientation.signs 32 9 0x406360434391934160414031432091ba63a8a1b7b1a7a38742b643a6b1a6a376b295b1a491a4a194617491724031613097ba87ba74ba64b9b4a9a9b8a6b893b876a8b5a8b3a863a872a8a38743a6a685a285 box12077_15_gram86_run0_eq (box12077_15_gram86_run32_eq)

def box12077_15_gram86 : Tree 12 := .close 41 0x406360434391934160414031432091ba63a8a1b7b1a7a38742b643a6b1a6a376b295b1a491a4a194617491724031613097ba87ba74ba64b9b4a9a9b8a6b893b876a8b5a8b3a863a872a8a38743a6a685a285
private theorem box12077_15_gram86_checked : box12077_15_gram86.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram86_run (by decide +kernel)

def box12077_15_gram84 : Tree 12 := .split 7 0x63a8a38787ba64b9b4a9a9b8a6b8 8 10 (-83293727974209) box12077_15_gram85 box12077_15_gram86
private theorem box12077_15_gram84_checked : box12077_15_gram84.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram84_run box12077_15_gram84_left_eq box12077_15_gram84_right_eq box12077_15_gram85_checked box12077_15_gram86_checked

private def box12077_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram83_right.bind (run row12077Orientation.signs 30 0x817381bab1a7a194719491bab1a7b194a194917272a97295a285b17375a8b3a792b674a6b286a376b295829597ba87ba74bab4a9a9b8a6b895b8b5a8))).map Grid.toRows)
private def box12077_15_gram87_run0 : Option (Grid 12) := box12077_15_gram87_run0Rows.map Grid.ofRows
private theorem box12077_15_gram87_run0_eq : (box12077_15_gram83_right.bind (run row12077Orientation.signs 30 0x817381bab1a7a194719491bab1a7b194a194917272a97295a285b17375a8b3a792b674a6b286a376b295829597ba87ba74bab4a9a9b8a6b895b8b5a8)) = box12077_15_gram87_run0 := by decide +kernel

private theorem box12077_15_gram87_run : box12077_15_gram83_right.bind (run row12077Orientation.signs 30 0x817381bab1a7a194719491bab1a7b194a194917272a97295a285b17375a8b3a792b674a6b286a376b295829597ba87ba74bab4a9a9b8a6b895b8b5a8) = box12077_15_gram87_run0 :=
  box12077_15_gram87_run0_eq

def box12077_15_gram87 : Tree 12 := .close 30 0x817381bab1a7a194719491bab1a7b194a194917272a97295a285b17375a8b3a792b674a6b286a376b295829597ba87ba74bab4a9a9b8a6b895b8b5a8
private theorem box12077_15_gram87_checked : box12077_15_gram87.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram87_run (by decide +kernel)

def box12077_15_gram83 : Tree 12 := .split 12 0x92b682b6b286b2958295826565b995b8b5a8b5a775a887ba 10 11 (-153504330869491) box12077_15_gram84 box12077_15_gram87
private theorem box12077_15_gram83_checked : box12077_15_gram83.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram79_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram83_run box12077_15_gram83_left_eq box12077_15_gram83_right_eq box12077_15_gram84_checked box12077_15_gram87_checked

def box12077_15_gram79 : Tree 12 := .split 0 0x0 8 10 (-93977199178330) box12077_15_gram80 box12077_15_gram83
private theorem box12077_15_gram79_checked : box12077_15_gram79.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram79_run box12077_15_gram79_left_eq box12077_15_gram79_right_eq box12077_15_gram80_checked box12077_15_gram83_checked

private def box12077_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram78_right.bind (run row12077Orientation.signs 1 0xa6b8))).map Grid.toRows)
private def box12077_15_gram88_run0 : Option (Grid 12) := box12077_15_gram88_run0Rows.map Grid.ofRows
private theorem box12077_15_gram88_run0_eq : (box12077_15_gram78_right.bind (run row12077Orientation.signs 1 0xa6b8)) = box12077_15_gram88_run0 := by decide +kernel

private theorem box12077_15_gram88_run : box12077_15_gram78_right.bind (run row12077Orientation.signs 1 0xa6b8) = box12077_15_gram88_run0 :=
  box12077_15_gram88_run0_eq

private def box12077_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram88_run0 0 0 8 10 (-93977199178330) false).map Grid.toRows)
private def box12077_15_gram88_left : Option (Grid 12) := box12077_15_gram88_leftRows.map Grid.ofRows
private theorem box12077_15_gram88_left_eq : splitChild? row12077Orientation.signs box12077_15_gram88_run0 0 0 8 10 (-93977199178330) false = box12077_15_gram88_left := by decide +kernel

private def box12077_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram88_run0 0 0 8 10 (-93977199178330) true).map Grid.toRows)
private def box12077_15_gram88_right : Option (Grid 12) := box12077_15_gram88_rightRows.map Grid.ofRows
private theorem box12077_15_gram88_right_eq : splitChild? row12077Orientation.signs box12077_15_gram88_run0 0 0 8 10 (-93977199178330) true = box12077_15_gram88_right := by decide +kernel

private def box12077_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram88_left.bind (run row12077Orientation.signs 6 0xa8b6a685658282a6a685a285))).map Grid.toRows)
private def box12077_15_gram89_run0 : Option (Grid 12) := box12077_15_gram89_run0Rows.map Grid.ofRows
private theorem box12077_15_gram89_run0_eq : (box12077_15_gram88_left.bind (run row12077Orientation.signs 6 0xa8b6a685658282a6a685a285)) = box12077_15_gram89_run0 := by decide +kernel

private theorem box12077_15_gram89_run : box12077_15_gram88_left.bind (run row12077Orientation.signs 6 0xa8b6a685658282a6a685a285) = box12077_15_gram89_run0 :=
  box12077_15_gram89_run0_eq

def box12077_15_gram89 : Tree 12 := .close 6 0xa8b6a685658282a6a685a285
private theorem box12077_15_gram89_checked : box12077_15_gram89.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram89_run (by decide +kernel)

private def box12077_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram88_right.bind (run row12077Orientation.signs 32 0x312021b832a8b1a8b1a781a7a38782b6a8b5a2b587a5b295ba85a285b1a4a194b173917297ba87ba75bab4a9a9b8b5a875a872a8b3a792b682b687a6b286a286a8b5b2958295ba8595b876a8b5a8b5a7b586a685658275a882a6a376a28587baa6b8))).map Grid.toRows)
private def box12077_15_gram90_run0 : Option (Grid 12) := box12077_15_gram90_run0Rows.map Grid.ofRows
private theorem box12077_15_gram90_run0_eq : (box12077_15_gram88_right.bind (run row12077Orientation.signs 32 0x312021b832a8b1a8b1a781a7a38782b6a8b5a2b587a5b295ba85a285b1a4a194b173917297ba87ba75bab4a9a9b8b5a875a872a8b3a792b682b687a6b286a286a8b5b2958295ba8595b876a8b5a8b5a7b586a685658275a882a6a376a28587baa6b8)) = box12077_15_gram90_run0 := by decide +kernel

private def box12077_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram90_run0.bind (run row12077Orientation.signs 17 0x312021b832a8b1a8b1a781a7a38782b6a8b5a2b587a5b295ba85a285b1a4a194b173))).map Grid.toRows)
private def box12077_15_gram90_run32 : Option (Grid 12) := box12077_15_gram90_run32Rows.map Grid.ofRows
private theorem box12077_15_gram90_run32_eq : (box12077_15_gram90_run0.bind (run row12077Orientation.signs 17 0x312021b832a8b1a8b1a781a7a38782b6a8b5a2b587a5b295ba85a285b1a4a194b173)) = box12077_15_gram90_run32 := by decide +kernel

private theorem box12077_15_gram90_run : box12077_15_gram88_right.bind (run row12077Orientation.signs 49 0x312021b832a8b1a8b1a781a7a38782b6a8b5a2b587a5b295ba85a285b1a4a194b173917297ba87ba75bab4a9a9b8b5a875a872a8b3a792b682b687a6b286a286a8b5b2958295ba8595b876a8b5a8b5a7b586a685658275a882a6a376a28587baa6b8) = box12077_15_gram90_run32 :=
  run_from_eq row12077Orientation.signs 32 17 0x312021b832a8b1a8b1a781a7a38782b6a8b5a2b587a5b295ba85a285b1a4a194b173917297ba87ba75bab4a9a9b8b5a875a872a8b3a792b682b687a6b286a286a8b5b2958295ba8595b876a8b5a8b5a7b586a685658275a882a6a376a28587baa6b8 box12077_15_gram90_run0_eq (box12077_15_gram90_run32_eq)

def box12077_15_gram90 : Tree 12 := .close 49 0x312021b832a8b1a8b1a781a7a38782b6a8b5a2b587a5b295ba85a285b1a4a194b173917297ba87ba75bab4a9a9b8b5a875a872a8b3a792b682b687a6b286a286a8b5b2958295ba8595b876a8b5a8b5a7b586a685658275a882a6a376a28587baa6b8
private theorem box12077_15_gram90_checked : box12077_15_gram90.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram90_run (by decide +kernel)

def box12077_15_gram88 : Tree 12 := .split 1 0xa6b8 8 10 (-93977199178330) box12077_15_gram89 box12077_15_gram90
private theorem box12077_15_gram88_checked : box12077_15_gram88.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram78_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram88_run box12077_15_gram88_left_eq box12077_15_gram88_right_eq box12077_15_gram89_checked box12077_15_gram90_checked

def box12077_15_gram78 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-142265425513501) box12077_15_gram79 box12077_15_gram88
private theorem box12077_15_gram78_checked : box12077_15_gram78.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram77_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram78_run box12077_15_gram78_left_eq box12077_15_gram78_right_eq box12077_15_gram79_checked box12077_15_gram88_checked

private def box12077_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram77_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_15_gram91_run0 : Option (Grid 12) := box12077_15_gram91_run0Rows.map Grid.ofRows
private theorem box12077_15_gram91_run0_eq : (box12077_15_gram77_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_15_gram91_run0 := by decide +kernel

private theorem box12077_15_gram91_run : box12077_15_gram77_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_15_gram91_run0 :=
  box12077_15_gram91_run0_eq

private def box12077_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram91_run0 0 0 10 11 (-142265425513501) false).map Grid.toRows)
private def box12077_15_gram91_left : Option (Grid 12) := box12077_15_gram91_leftRows.map Grid.ofRows
private theorem box12077_15_gram91_left_eq : splitChild? row12077Orientation.signs box12077_15_gram91_run0 0 0 10 11 (-142265425513501) false = box12077_15_gram91_left := by decide +kernel

private def box12077_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram91_run0 0 0 10 11 (-142265425513501) true).map Grid.toRows)
private def box12077_15_gram91_right : Option (Grid 12) := box12077_15_gram91_rightRows.map Grid.ofRows
private theorem box12077_15_gram91_right_eq : splitChild? row12077Orientation.signs box12077_15_gram91_run0 0 0 10 11 (-142265425513501) true = box12077_15_gram91_right := by decide +kernel

private def box12077_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram91_left.bind (run row12077Orientation.signs 2 0x87baa6b8))).map Grid.toRows)
private def box12077_15_gram92_run0 : Option (Grid 12) := box12077_15_gram92_run0Rows.map Grid.ofRows
private theorem box12077_15_gram92_run0_eq : (box12077_15_gram91_left.bind (run row12077Orientation.signs 2 0x87baa6b8)) = box12077_15_gram92_run0 := by decide +kernel

private theorem box12077_15_gram92_run : box12077_15_gram91_left.bind (run row12077Orientation.signs 2 0x87baa6b8) = box12077_15_gram92_run0 :=
  box12077_15_gram92_run0_eq

private def box12077_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram92_run0 0 0 8 10 (-51243314361845) false).map Grid.toRows)
private def box12077_15_gram92_left : Option (Grid 12) := box12077_15_gram92_leftRows.map Grid.ofRows
private theorem box12077_15_gram92_left_eq : splitChild? row12077Orientation.signs box12077_15_gram92_run0 0 0 8 10 (-51243314361845) false = box12077_15_gram92_left := by decide +kernel

private def box12077_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram92_run0 0 0 8 10 (-51243314361845) true).map Grid.toRows)
private def box12077_15_gram92_right : Option (Grid 12) := box12077_15_gram92_rightRows.map Grid.ofRows
private theorem box12077_15_gram92_right_eq : splitChild? row12077Orientation.signs box12077_15_gram92_run0 0 0 8 10 (-51243314361845) true = box12077_15_gram92_right := by decide +kernel

private def box12077_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram92_left.bind (run row12077Orientation.signs 10 0xb286826565b865b9b5a8b5a776a875a887baa6b8))).map Grid.toRows)
private def box12077_15_gram93_run0 : Option (Grid 12) := box12077_15_gram93_run0Rows.map Grid.ofRows
private theorem box12077_15_gram93_run0_eq : (box12077_15_gram92_left.bind (run row12077Orientation.signs 10 0xb286826565b865b9b5a8b5a776a875a887baa6b8)) = box12077_15_gram93_run0 := by decide +kernel

private theorem box12077_15_gram93_run : box12077_15_gram92_left.bind (run row12077Orientation.signs 10 0xb286826565b865b9b5a8b5a776a875a887baa6b8) = box12077_15_gram93_run0 :=
  box12077_15_gram93_run0_eq

private def box12077_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram93_run0 0 0 10 11 (-153504330869491) false).map Grid.toRows)
private def box12077_15_gram93_left : Option (Grid 12) := box12077_15_gram93_leftRows.map Grid.ofRows
private theorem box12077_15_gram93_left_eq : splitChild? row12077Orientation.signs box12077_15_gram93_run0 0 0 10 11 (-153504330869491) false = box12077_15_gram93_left := by decide +kernel

private def box12077_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram93_run0 0 0 10 11 (-153504330869491) true).map Grid.toRows)
private def box12077_15_gram93_right : Option (Grid 12) := box12077_15_gram93_rightRows.map Grid.ofRows
private theorem box12077_15_gram93_right_eq : splitChild? row12077Orientation.signs box12077_15_gram93_run0 0 0 10 11 (-153504330869491) true = box12077_15_gram93_right := by decide +kernel

private def box12077_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram93_left.bind (run row12077Orientation.signs 28 0x406360414031432063a8a3b743a6617440316130b3a863a8a3b743a676a8b3a863a8a38742b6a3764276729597ba87ba74bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_15_gram94_run0 : Option (Grid 12) := box12077_15_gram94_run0Rows.map Grid.ofRows
private theorem box12077_15_gram94_run0_eq : (box12077_15_gram93_left.bind (run row12077Orientation.signs 28 0x406360414031432063a8a3b743a6617440316130b3a863a8a3b743a676a8b3a863a8a38742b6a3764276729597ba87ba74bab4a9a9b8a6b8)) = box12077_15_gram94_run0 := by decide +kernel

private theorem box12077_15_gram94_run : box12077_15_gram93_left.bind (run row12077Orientation.signs 28 0x406360414031432063a8a3b743a6617440316130b3a863a8a3b743a676a8b3a863a8a38742b6a3764276729597ba87ba74bab4a9a9b8a6b8) = box12077_15_gram94_run0 :=
  box12077_15_gram94_run0_eq

def box12077_15_gram94 : Tree 12 := .close 28 0x406360414031432063a8a3b743a6617440316130b3a863a8a3b743a676a8b3a863a8a38742b6a3764276729597ba87ba74bab4a9a9b8a6b8
private theorem box12077_15_gram94_checked : box12077_15_gram94.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram94_run (by decide +kernel)

private def box12077_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram93_right.bind (run row12077Orientation.signs 22 0x917661b4b1a491a461a4a1949164a1838163a3b76174613074bab3a863a8a387a37697ba87bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_15_gram95_run0 : Option (Grid 12) := box12077_15_gram95_run0Rows.map Grid.ofRows
private theorem box12077_15_gram95_run0_eq : (box12077_15_gram93_right.bind (run row12077Orientation.signs 22 0x917661b4b1a491a461a4a1949164a1838163a3b76174613074bab3a863a8a387a37697ba87bab4a9a9b8a6b8)) = box12077_15_gram95_run0 := by decide +kernel

private theorem box12077_15_gram95_run : box12077_15_gram93_right.bind (run row12077Orientation.signs 22 0x917661b4b1a491a461a4a1949164a1838163a3b76174613074bab3a863a8a387a37697ba87bab4a9a9b8a6b8) = box12077_15_gram95_run0 :=
  box12077_15_gram95_run0_eq

def box12077_15_gram95 : Tree 12 := .close 22 0x917661b4b1a491a461a4a1949164a1838163a3b76174613074bab3a863a8a387a37697ba87bab4a9a9b8a6b8
private theorem box12077_15_gram95_checked : box12077_15_gram95.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram95_run (by decide +kernel)

def box12077_15_gram93 : Tree 12 := .split 10 0xb286826565b865b9b5a8b5a776a875a887baa6b8 10 11 (-153504330869491) box12077_15_gram94 box12077_15_gram95
private theorem box12077_15_gram93_checked : box12077_15_gram93.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram93_run box12077_15_gram93_left_eq box12077_15_gram93_right_eq box12077_15_gram94_checked box12077_15_gram95_checked

private def box12077_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram92_right.bind (run row12077Orientation.signs 32 0xb0969085b0a490a460a4a064a0635062603240313260431063a860a8a3b7a0b743a670644031b3a863a8a3b743a6a376b3a863a8a3b765b9b3a8b5a7a38787a6a37687ba74bab4a9a9b8a6b876a875a8a085))).map Grid.toRows)
private def box12077_15_gram96_run0 : Option (Grid 12) := box12077_15_gram96_run0Rows.map Grid.ofRows
private theorem box12077_15_gram96_run0_eq : (box12077_15_gram92_right.bind (run row12077Orientation.signs 32 0xb0969085b0a490a460a4a064a0635062603240313260431063a860a8a3b7a0b743a670644031b3a863a8a3b743a6a376b3a863a8a3b765b9b3a8b5a7a38787a6a37687ba74bab4a9a9b8a6b876a875a8a085)) = box12077_15_gram96_run0 := by decide +kernel

private def box12077_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram96_run0.bind (run row12077Orientation.signs 9 0xb0969085b0a490a460a4a064a06350626032))).map Grid.toRows)
private def box12077_15_gram96_run32 : Option (Grid 12) := box12077_15_gram96_run32Rows.map Grid.ofRows
private theorem box12077_15_gram96_run32_eq : (box12077_15_gram96_run0.bind (run row12077Orientation.signs 9 0xb0969085b0a490a460a4a064a06350626032)) = box12077_15_gram96_run32 := by decide +kernel

private theorem box12077_15_gram96_run : box12077_15_gram92_right.bind (run row12077Orientation.signs 41 0xb0969085b0a490a460a4a064a0635062603240313260431063a860a8a3b7a0b743a670644031b3a863a8a3b743a6a376b3a863a8a3b765b9b3a8b5a7a38787a6a37687ba74bab4a9a9b8a6b876a875a8a085) = box12077_15_gram96_run32 :=
  run_from_eq row12077Orientation.signs 32 9 0xb0969085b0a490a460a4a064a0635062603240313260431063a860a8a3b7a0b743a670644031b3a863a8a3b743a6a376b3a863a8a3b765b9b3a8b5a7a38787a6a37687ba74bab4a9a9b8a6b876a875a8a085 box12077_15_gram96_run0_eq (box12077_15_gram96_run32_eq)

def box12077_15_gram96 : Tree 12 := .close 41 0xb0969085b0a490a460a4a064a0635062603240313260431063a860a8a3b7a0b743a670644031b3a863a8a3b743a6a376b3a863a8a3b765b9b3a8b5a7a38787a6a37687ba74bab4a9a9b8a6b876a875a8a085
private theorem box12077_15_gram96_checked : box12077_15_gram96.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram92_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram96_run (by decide +kernel)

def box12077_15_gram92 : Tree 12 := .split 2 0x87baa6b8 8 10 (-51243314361845) box12077_15_gram93 box12077_15_gram96
private theorem box12077_15_gram92_checked : box12077_15_gram92.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram92_run box12077_15_gram92_left_eq box12077_15_gram92_right_eq box12077_15_gram93_checked box12077_15_gram96_checked

private def box12077_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram91_right.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba))).map Grid.toRows)
private def box12077_15_gram97_run0 : Option (Grid 12) := box12077_15_gram97_run0Rows.map Grid.ofRows
private theorem box12077_15_gram97_run0_eq : (box12077_15_gram91_right.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba)) = box12077_15_gram97_run0 := by decide +kernel

private theorem box12077_15_gram97_run : box12077_15_gram91_right.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba) = box12077_15_gram97_run0 :=
  box12077_15_gram97_run0_eq

private def box12077_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram97_run0 0 0 8 10 (-51243314361845) false).map Grid.toRows)
private def box12077_15_gram97_left : Option (Grid 12) := box12077_15_gram97_leftRows.map Grid.ofRows
private theorem box12077_15_gram97_left_eq : splitChild? row12077Orientation.signs box12077_15_gram97_run0 0 0 8 10 (-51243314361845) false = box12077_15_gram97_left := by decide +kernel

private def box12077_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram97_run0 0 0 8 10 (-51243314361845) true).map Grid.toRows)
private def box12077_15_gram97_right : Option (Grid 12) := box12077_15_gram97_rightRows.map Grid.ofRows
private theorem box12077_15_gram97_right_eq : splitChild? row12077Orientation.signs box12077_15_gram97_run0 0 0 8 10 (-51243314361845) true = box12077_15_gram97_right := by decide +kernel

private def box12077_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram97_left.bind (run row12077Orientation.signs 32 0x4063603240313260432063a8a3b743a6604360323241403143204210b3a863a8a3b743a640314320b3a863a8a3b743a64031b3a863a8a3b743a6b3a863a8a3b742b6b295b3a8a3b792b6b286b295a685826595b865b8b5a8b3a8b5a7a387a37687bab4a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_15_gram98_run0 : Option (Grid 12) := box12077_15_gram98_run0Rows.map Grid.ofRows
private theorem box12077_15_gram98_run0_eq : (box12077_15_gram97_left.bind (run row12077Orientation.signs 32 0x4063603240313260432063a8a3b743a6604360323241403143204210b3a863a8a3b743a640314320b3a863a8a3b743a64031b3a863a8a3b743a6b3a863a8a3b742b6b295b3a8a3b792b6b286b295a685826595b865b8b5a8b3a8b5a7a387a37687bab4a9a9b8a6b875a8)) = box12077_15_gram98_run0 := by decide +kernel

private def box12077_15_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram98_run0.bind (run row12077Orientation.signs 21 0x4063603240313260432063a8a3b743a6604360323241403143204210b3a863a8a3b743a640314320b3a8))).map Grid.toRows)
private def box12077_15_gram98_run32 : Option (Grid 12) := box12077_15_gram98_run32Rows.map Grid.ofRows
private theorem box12077_15_gram98_run32_eq : (box12077_15_gram98_run0.bind (run row12077Orientation.signs 21 0x4063603240313260432063a8a3b743a6604360323241403143204210b3a863a8a3b743a640314320b3a8)) = box12077_15_gram98_run32 := by decide +kernel

private theorem box12077_15_gram98_run : box12077_15_gram97_left.bind (run row12077Orientation.signs 53 0x4063603240313260432063a8a3b743a6604360323241403143204210b3a863a8a3b743a640314320b3a863a8a3b743a64031b3a863a8a3b743a6b3a863a8a3b742b6b295b3a8a3b792b6b286b295a685826595b865b8b5a8b3a8b5a7a387a37687bab4a9a9b8a6b875a8) = box12077_15_gram98_run32 :=
  run_from_eq row12077Orientation.signs 32 21 0x4063603240313260432063a8a3b743a6604360323241403143204210b3a863a8a3b743a640314320b3a863a8a3b743a64031b3a863a8a3b743a6b3a863a8a3b742b6b295b3a8a3b792b6b286b295a685826595b865b8b5a8b3a8b5a7a387a37687bab4a9a9b8a6b875a8 box12077_15_gram98_run0_eq (box12077_15_gram98_run32_eq)

def box12077_15_gram98 : Tree 12 := .close 53 0x4063603240313260432063a8a3b743a6604360323241403143204210b3a863a8a3b743a640314320b3a863a8a3b743a64031b3a863a8a3b743a6b3a863a8a3b742b6b295b3a8a3b792b6b286b295a685826595b865b8b5a8b3a8b5a7a387a37687bab4a9a9b8a6b875a8
private theorem box12077_15_gram98_checked : box12077_15_gram98.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram98_run (by decide +kernel)

private def box12077_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram97_right.bind (run row12077Orientation.signs 32 0x63a163416431613063a861a86198a3b781a743a6a194913260323260213093b8b3a863a8a3b760323260b3a863a860a8a3b7a0836032b3a8a38787a6a376329591a487baa9b8a6b876a853a8a085))).map Grid.toRows)
private def box12077_15_gram99_run0 : Option (Grid 12) := box12077_15_gram99_run0Rows.map Grid.ofRows
private theorem box12077_15_gram99_run0_eq : (box12077_15_gram97_right.bind (run row12077Orientation.signs 32 0x63a163416431613063a861a86198a3b781a743a6a194913260323260213093b8b3a863a8a3b760323260b3a863a860a8a3b7a0836032b3a8a38787a6a376329591a487baa9b8a6b876a853a8a085)) = box12077_15_gram99_run0 := by decide +kernel

private def box12077_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram99_run0.bind (run row12077Orientation.signs 7 0x63a163416431613063a861a86198))).map Grid.toRows)
private def box12077_15_gram99_run32 : Option (Grid 12) := box12077_15_gram99_run32Rows.map Grid.ofRows
private theorem box12077_15_gram99_run32_eq : (box12077_15_gram99_run0.bind (run row12077Orientation.signs 7 0x63a163416431613063a861a86198)) = box12077_15_gram99_run32 := by decide +kernel

private theorem box12077_15_gram99_run : box12077_15_gram97_right.bind (run row12077Orientation.signs 39 0x63a163416431613063a861a86198a3b781a743a6a194913260323260213093b8b3a863a8a3b760323260b3a863a860a8a3b7a0836032b3a8a38787a6a376329591a487baa9b8a6b876a853a8a085) = box12077_15_gram99_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0x63a163416431613063a861a86198a3b781a743a6a194913260323260213093b8b3a863a8a3b760323260b3a863a860a8a3b7a0836032b3a8a38787a6a376329591a487baa9b8a6b876a853a8a085 box12077_15_gram99_run0_eq (box12077_15_gram99_run32_eq)

def box12077_15_gram99 : Tree 12 := .close 39 0x63a163416431613063a861a86198a3b781a743a6a194913260323260213093b8b3a863a8a3b760323260b3a863a860a8a3b7a0836032b3a8a38787a6a376329591a487baa9b8a6b876a853a8a085
private theorem box12077_15_gram99_checked : box12077_15_gram99.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram99_run (by decide +kernel)

def box12077_15_gram97 : Tree 12 := .split 4 0x65b9b5a775a887ba 8 10 (-51243314361845) box12077_15_gram98 box12077_15_gram99
private theorem box12077_15_gram97_checked : box12077_15_gram97.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram97_run box12077_15_gram97_left_eq box12077_15_gram97_right_eq box12077_15_gram98_checked box12077_15_gram99_checked

def box12077_15_gram91 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-142265425513501) box12077_15_gram92 box12077_15_gram97
private theorem box12077_15_gram91_checked : box12077_15_gram91.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram91_run box12077_15_gram91_left_eq box12077_15_gram91_right_eq box12077_15_gram92_checked box12077_15_gram97_checked

def box12077_15_gram77 : Tree 12 := .split 0 0x0 8 10 (-72610256770087) box12077_15_gram78 box12077_15_gram91
theorem box12077_15_gram77_checked : box12077_15_gram77.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram77_run box12077_15_gram77_left_eq box12077_15_gram77_right_eq box12077_15_gram78_checked box12077_15_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
