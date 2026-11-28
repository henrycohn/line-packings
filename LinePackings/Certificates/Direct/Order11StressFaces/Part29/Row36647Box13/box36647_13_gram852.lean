module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram851_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_13_gram852_run0 : Option (Grid 11) := box36647_13_gram852_run0Rows.map Grid.ofRows
private theorem box36647_13_gram852_run0_eq : (box36647_13_gram851_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram852_run0 := by decide +kernel

private theorem box36647_13_gram852_run : box36647_13_gram851_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram852_run0 :=
  box36647_13_gram852_run0_eq

private def box36647_13_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram852_run0 0 0 4 5 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram852_left : Option (Grid 11) := box36647_13_gram852_leftRows.map Grid.ofRows
private theorem box36647_13_gram852_left_eq : splitChild? row36647Orientation.signs box36647_13_gram852_run0 0 0 4 5 (138346814106349) false = box36647_13_gram852_left := by decide +kernel

private def box36647_13_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram852_run0 0 0 4 5 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram852_right : Option (Grid 11) := box36647_13_gram852_rightRows.map Grid.ofRows
private theorem box36647_13_gram852_right_eq : splitChild? row36647Orientation.signs box36647_13_gram852_run0 0 0 4 5 (138346814106349) true = box36647_13_gram852_right := by decide +kernel

private def box36647_13_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram852_left.bind (run row36647Orientation.signs 8 0x4051615221a66152618481a921a66184915495648654))).map Grid.toRows)
private def box36647_13_gram853_run0 : Option (Grid 11) := box36647_13_gram853_run0Rows.map Grid.ofRows
private theorem box36647_13_gram853_run0_eq : (box36647_13_gram852_left.bind (run row36647Orientation.signs 8 0x4051615221a66152618481a921a66184915495648654)) = box36647_13_gram853_run0 := by decide +kernel

private def box36647_13_gram853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram853_run0.bind (run row36647Orientation.signs 3 0x4051615221a6))).map Grid.toRows)
private def box36647_13_gram853_run8 : Option (Grid 11) := box36647_13_gram853_run8Rows.map Grid.ofRows
private theorem box36647_13_gram853_run8_eq : (box36647_13_gram853_run0.bind (run row36647Orientation.signs 3 0x4051615221a6)) = box36647_13_gram853_run8 := by decide +kernel

private theorem box36647_13_gram853_run : box36647_13_gram852_left.bind (run row36647Orientation.signs 11 0x4051615221a66152618481a921a66184915495648654) = box36647_13_gram853_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x4051615221a66152618481a921a66184915495648654 box36647_13_gram853_run0_eq (box36647_13_gram853_run8_eq)

private def box36647_13_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram853_run8 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram853_left : Option (Grid 11) := box36647_13_gram853_leftRows.map Grid.ofRows
private theorem box36647_13_gram853_left_eq : splitChild? row36647Orientation.signs box36647_13_gram853_run8 0 0 4 6 (-187858038704700) false = box36647_13_gram853_left := by decide +kernel

private def box36647_13_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram853_run8 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram853_right : Option (Grid 11) := box36647_13_gram853_rightRows.map Grid.ofRows
private theorem box36647_13_gram853_right_eq : splitChild? row36647Orientation.signs box36647_13_gram853_run8 0 0 4 6 (-187858038704700) true = box36647_13_gram853_right := by decide +kernel

private def box36647_13_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram853_left.bind (run row36647Orientation.signs 8 0x95a6a96161849154904181a995a6a96482546152a0525042425121a6a4966184986495648654))).map Grid.toRows)
private def box36647_13_gram854_run0 : Option (Grid 11) := box36647_13_gram854_run0Rows.map Grid.ofRows
private theorem box36647_13_gram854_run0_eq : (box36647_13_gram853_left.bind (run row36647Orientation.signs 8 0x95a6a96161849154904181a995a6a96482546152a0525042425121a6a4966184986495648654)) = box36647_13_gram854_run0 := by decide +kernel

private def box36647_13_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram854_run0.bind (run row36647Orientation.signs 8 0x95a6a96161849154904181a995a6a96482546152a052))).map Grid.toRows)
private def box36647_13_gram854_run8 : Option (Grid 11) := box36647_13_gram854_run8Rows.map Grid.ofRows
private theorem box36647_13_gram854_run8_eq : (box36647_13_gram854_run0.bind (run row36647Orientation.signs 8 0x95a6a96161849154904181a995a6a96482546152a052)) = box36647_13_gram854_run8 := by decide +kernel

private def box36647_13_gram854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram854_run8.bind (run row36647Orientation.signs 3 0x95a6a9616184))).map Grid.toRows)
private def box36647_13_gram854_run16 : Option (Grid 11) := box36647_13_gram854_run16Rows.map Grid.ofRows
private theorem box36647_13_gram854_run16_eq : (box36647_13_gram854_run8.bind (run row36647Orientation.signs 3 0x95a6a9616184)) = box36647_13_gram854_run16 := by decide +kernel

private theorem box36647_13_gram854_run : box36647_13_gram853_left.bind (run row36647Orientation.signs 19 0x95a6a96161849154904181a995a6a96482546152a0525042425121a6a4966184986495648654) = box36647_13_gram854_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x95a6a96161849154904181a995a6a96482546152a0525042425121a6a4966184986495648654 box36647_13_gram854_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x95a6a96161849154904181a995a6a96482546152a052 box36647_13_gram854_run8_eq (box36647_13_gram854_run16_eq))

private def box36647_13_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram854_run16 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram854_left : Option (Grid 11) := box36647_13_gram854_leftRows.map Grid.ofRows
private theorem box36647_13_gram854_left_eq : splitChild? row36647Orientation.signs box36647_13_gram854_run16 0 0 5 6 (64079977208826) false = box36647_13_gram854_left := by decide +kernel

private def box36647_13_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram854_run16 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram854_right : Option (Grid 11) := box36647_13_gram854_rightRows.map Grid.ofRows
private theorem box36647_13_gram854_right_eq : splitChild? row36647Orientation.signs box36647_13_gram854_run16 0 0 5 6 (64079977208826) true = box36647_13_gram854_right := by decide +kernel

private def box36647_13_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram854_left.bind (run row36647Orientation.signs 7 0x92a67694a9617465a26521656154))).map Grid.toRows)
private def box36647_13_gram855_run0 : Option (Grid 11) := box36647_13_gram855_run0Rows.map Grid.ofRows
private theorem box36647_13_gram855_run0_eq : (box36647_13_gram854_left.bind (run row36647Orientation.signs 7 0x92a67694a9617465a26521656154)) = box36647_13_gram855_run0 := by decide +kernel

private theorem box36647_13_gram855_run : box36647_13_gram854_left.bind (run row36647Orientation.signs 7 0x92a67694a9617465a26521656154) = box36647_13_gram855_run0 :=
  box36647_13_gram855_run0_eq

private def box36647_13_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram855_run0 0 0 4 5 (132157911031555) false).map Grid.toRows)
private def box36647_13_gram855_left : Option (Grid 11) := box36647_13_gram855_leftRows.map Grid.ofRows
private theorem box36647_13_gram855_left_eq : splitChild? row36647Orientation.signs box36647_13_gram855_run0 0 0 4 5 (132157911031555) false = box36647_13_gram855_left := by decide +kernel

private def box36647_13_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram855_run0 0 0 4 5 (132157911031555) true).map Grid.toRows)
private def box36647_13_gram855_right : Option (Grid 11) := box36647_13_gram855_rightRows.map Grid.ofRows
private theorem box36647_13_gram855_right_eq : splitChild? row36647Orientation.signs box36647_13_gram855_run0 0 0 4 5 (132157911031555) true = box36647_13_gram855_right := by decide +kernel

private def box36647_13_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram855_left.bind (run row36647Orientation.signs 8 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4915474925042a9614051502131207495a4654265216595648254915461544251))).map Grid.toRows)
private def box36647_13_gram856_run0 : Option (Grid 11) := box36647_13_gram856_run0Rows.map Grid.ofRows
private theorem box36647_13_gram856_run0_eq : (box36647_13_gram855_left.bind (run row36647Orientation.signs 8 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4915474925042a9614051502131207495a4654265216595648254915461544251)) = box36647_13_gram856_run0 := by decide +kernel

private def box36647_13_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram856_run0.bind (run row36647Orientation.signs 8 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4915474925042a9614051502131207495))).map Grid.toRows)
private def box36647_13_gram856_run8 : Option (Grid 11) := box36647_13_gram856_run8Rows.map Grid.ofRows
private theorem box36647_13_gram856_run8_eq : (box36647_13_gram856_run0.bind (run row36647Orientation.signs 8 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4915474925042a9614051502131207495)) = box36647_13_gram856_run8 := by decide +kernel

private def box36647_13_gram856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram856_run8.bind (run row36647Orientation.signs 8 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4))).map Grid.toRows)
private def box36647_13_gram856_run16 : Option (Grid 11) := box36647_13_gram856_run16Rows.map Grid.ofRows
private theorem box36647_13_gram856_run16_eq : (box36647_13_gram856_run8.bind (run row36647Orientation.signs 8 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4)) = box36647_13_gram856_run16 := by decide +kernel

private def box36647_13_gram856_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram856_run16.bind (run row36647Orientation.signs 8 0x87428732824072403240431082a940a892a698647083807374928742a042))).map Grid.toRows)
private def box36647_13_gram856_run24 : Option (Grid 11) := box36647_13_gram856_run24Rows.map Grid.ofRows
private theorem box36647_13_gram856_run24_eq : (box36647_13_gram856_run16.bind (run row36647Orientation.signs 8 0x87428732824072403240431082a940a892a698647083807374928742a042)) = box36647_13_gram856_run24 := by decide +kernel

private def box36647_13_gram856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram856_run24.bind (run row36647Orientation.signs 7 0x87428732824072403240431082a9))).map Grid.toRows)
private def box36647_13_gram856_run32 : Option (Grid 11) := box36647_13_gram856_run32Rows.map Grid.ofRows
private theorem box36647_13_gram856_run32_eq : (box36647_13_gram856_run24.bind (run row36647Orientation.signs 7 0x87428732824072403240431082a9)) = box36647_13_gram856_run32 := by decide +kernel

private theorem box36647_13_gram856_run : box36647_13_gram855_left.bind (run row36647Orientation.signs 39 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4915474925042a9614051502131207495a4654265216595648254915461544251) = box36647_13_gram856_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4915474925042a9614051502131207495a4654265216595648254915461544251 box36647_13_gram856_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4915474925042a9614051502131207495 box36647_13_gram856_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4 box36647_13_gram856_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x87428732824072403240431082a940a892a698647083807374928742a042 box36647_13_gram856_run24_eq (box36647_13_gram856_run32_eq))))

def box36647_13_gram856 : Tree 11 := .close 39 0x87428732824072403240431082a940a892a698647083807374928742a04280427042a961405186a982a992a692a4915474925042a9614051502131207495a4654265216595648254915461544251
private theorem box36647_13_gram856_checked : box36647_13_gram856.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram855_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram856_run (by decide +kernel)

private def box36647_13_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram855_right.bind (run row36647Orientation.signs 8 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a961405192a6749686a492a4915450427691a961a4654265956482549154715461544251))).map Grid.toRows)
private def box36647_13_gram857_run0 : Option (Grid 11) := box36647_13_gram857_run0Rows.map Grid.ofRows
private theorem box36647_13_gram857_run0_eq : (box36647_13_gram855_right.bind (run row36647Orientation.signs 8 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a961405192a6749686a492a4915450427691a961a4654265956482549154715461544251)) = box36647_13_gram857_run0 := by decide +kernel

private def box36647_13_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram857_run0.bind (run row36647Orientation.signs 8 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a961405192a6749686a492a4915450427691a961))).map Grid.toRows)
private def box36647_13_gram857_run8 : Option (Grid 11) := box36647_13_gram857_run8Rows.map Grid.ofRows
private theorem box36647_13_gram857_run8_eq : (box36647_13_gram857_run0.bind (run row36647Orientation.signs 8 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a961405192a6749686a492a4915450427691a961)) = box36647_13_gram857_run8 := by decide +kernel

private def box36647_13_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram857_run8.bind (run row36647Orientation.signs 8 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a9614051))).map Grid.toRows)
private def box36647_13_gram857_run16 : Option (Grid 11) := box36647_13_gram857_run16Rows.map Grid.ofRows
private theorem box36647_13_gram857_run16_eq : (box36647_13_gram857_run8.bind (run row36647Orientation.signs 8 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a9614051)) = box36647_13_gram857_run16 := by decide +kernel

private def box36647_13_gram857_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram857_run16.bind (run row36647Orientation.signs 8 0x87323240431082a940a8986480738742a0427042))).map Grid.toRows)
private def box36647_13_gram857_run24 : Option (Grid 11) := box36647_13_gram857_run24Rows.map Grid.ofRows
private theorem box36647_13_gram857_run24_eq : (box36647_13_gram857_run16.bind (run row36647Orientation.signs 8 0x87323240431082a940a8986480738742a0427042)) = box36647_13_gram857_run24 := by decide +kernel

private def box36647_13_gram857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram857_run24.bind (run row36647Orientation.signs 2 0x87323240))).map Grid.toRows)
private def box36647_13_gram857_run32 : Option (Grid 11) := box36647_13_gram857_run32Rows.map Grid.ofRows
private theorem box36647_13_gram857_run32_eq : (box36647_13_gram857_run24.bind (run row36647Orientation.signs 2 0x87323240)) = box36647_13_gram857_run32 := by decide +kernel

private theorem box36647_13_gram857_run : box36647_13_gram855_right.bind (run row36647Orientation.signs 34 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a961405192a6749686a492a4915450427691a961a4654265956482549154715461544251) = box36647_13_gram857_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a961405192a6749686a492a4915450427691a961a4654265956482549154715461544251 box36647_13_gram857_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a961405192a6749686a492a4915450427691a961 box36647_13_gram857_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a9614051 box36647_13_gram857_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x87323240431082a940a8986480738742a0427042 box36647_13_gram857_run24_eq (box36647_13_gram857_run32_eq))))

def box36647_13_gram857 : Tree 11 := .close 34 0x87323240431082a940a8986480738742a04270424051312082a992a674925042a961405192a6749686a492a4915450427691a961a4654265956482549154715461544251
private theorem box36647_13_gram857_checked : box36647_13_gram857.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram855_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram857_run (by decide +kernel)

def box36647_13_gram855 : Tree 11 := .split 7 0x92a67694a9617465a26521656154 4 5 (132157911031555) box36647_13_gram856 box36647_13_gram857
private theorem box36647_13_gram855_checked : box36647_13_gram855.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram854_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram855_run box36647_13_gram855_left_eq box36647_13_gram855_right_eq box36647_13_gram856_checked box36647_13_gram857_checked

private def box36647_13_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram854_right.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691a961405195a674967694a96491547154504242a6a4657465a265956486546152))).map Grid.toRows)
private def box36647_13_gram858_run0 : Option (Grid 11) := box36647_13_gram858_run0Rows.map Grid.ofRows
private theorem box36647_13_gram858_run0_eq : (box36647_13_gram854_right.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691a961405195a674967694a96491547154504242a6a4657465a265956486546152)) = box36647_13_gram858_run0 := by decide +kernel

private def box36647_13_gram858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram858_run0.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691a961405195a674967694a96491547154))).map Grid.toRows)
private def box36647_13_gram858_run8 : Option (Grid 11) := box36647_13_gram858_run8Rows.map Grid.ofRows
private theorem box36647_13_gram858_run8_eq : (box36647_13_gram858_run0.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691a961405195a674967694a96491547154)) = box36647_13_gram858_run8 := by decide +kernel

private def box36647_13_gram858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram858_run8.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691))).map Grid.toRows)
private def box36647_13_gram858_run16 : Option (Grid 11) := box36647_13_gram858_run16Rows.map Grid.ofRows
private theorem box36647_13_gram858_run16_eq : (box36647_13_gram858_run8.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691)) = box36647_13_gram858_run16 := by decide +kernel

private def box36647_13_gram858_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram858_run16.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691))).map Grid.toRows)
private def box36647_13_gram858_run24 : Option (Grid 11) := box36647_13_gram858_run24Rows.map Grid.ofRows
private theorem box36647_13_gram858_run24_eq : (box36647_13_gram858_run16.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691)) = box36647_13_gram858_run24 := by decide +kernel

private def box36647_13_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram858_run24.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a88073438243728742704232707496216570838742804270427691))).map Grid.toRows)
private def box36647_13_gram858_run32 : Option (Grid 11) := box36647_13_gram858_run32Rows.map Grid.ofRows
private theorem box36647_13_gram858_run32_eq : (box36647_13_gram858_run24.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a88073438243728742704232707496216570838742804270427691)) = box36647_13_gram858_run32 := by decide +kernel

private def box36647_13_gram858_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram858_run32.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a880734382437287427042))).map Grid.toRows)
private def box36647_13_gram858_run40 : Option (Grid 11) := box36647_13_gram858_run40Rows.map Grid.ofRows
private theorem box36647_13_gram858_run40_eq : (box36647_13_gram858_run32.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a880734382437287427042)) = box36647_13_gram858_run40 := by decide +kernel

private def box36647_13_gram858_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram858_run40.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a38463847482438293726372437287328240))).map Grid.toRows)
private def box36647_13_gram858_run48 : Option (Grid 11) := box36647_13_gram858_run48Rows.map Grid.ofRows
private theorem box36647_13_gram858_run48_eq : (box36647_13_gram858_run40.bind (run row36647Orientation.signs 8 0x321032a6317663a476946394a38463847482438293726372437287328240)) = box36647_13_gram858_run48 := by decide +kernel

private def box36647_13_gram858_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram858_run48.bind (run row36647Orientation.signs 7 0x321032a6317663a476946394a384))).map Grid.toRows)
private def box36647_13_gram858_run56 : Option (Grid 11) := box36647_13_gram858_run56Rows.map Grid.ofRows
private theorem box36647_13_gram858_run56_eq : (box36647_13_gram858_run48.bind (run row36647Orientation.signs 7 0x321032a6317663a476946394a384)) = box36647_13_gram858_run56 := by decide +kernel

private theorem box36647_13_gram858_run : box36647_13_gram854_right.bind (run row36647Orientation.signs 63 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691a961405195a674967694a96491547154504242a6a4657465a265956486546152) = box36647_13_gram858_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691a961405195a674967694a96491547154504242a6a4657465a265956486546152 box36647_13_gram858_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691a961405195a674967694a96491547154 box36647_13_gram858_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691 box36647_13_gram858_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691 box36647_13_gram858_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a88073438243728742704232707496216570838742804270427691 box36647_13_gram858_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a880734382437287427042 box36647_13_gram858_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x321032a6317663a476946394a38463847482438293726372437287328240 box36647_13_gram858_run48_eq (box36647_13_gram858_run56_eq)))))))

def box36647_13_gram858 : Tree 11 := .close 63 0x321032a6317663a476946394a384638474824382937263724372873282403240312040a8807343824372874270423270749621657083874280427042769182a67154749292a672a5a765a7917691a96180a9749690a491547154a0427691a961405195a674967694a96491547154504242a6a4657465a265956486546152
private theorem box36647_13_gram858_checked : box36647_13_gram858.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram854_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram858_run (by decide +kernel)

def box36647_13_gram854 : Tree 11 := .split 19 0x95a6a96161849154904181a995a6a96482546152a0525042425121a6a4966184986495648654 5 6 (64079977208826) box36647_13_gram855 box36647_13_gram858
private theorem box36647_13_gram854_checked : box36647_13_gram854.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram853_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram854_run box36647_13_gram854_left_eq box36647_13_gram854_right_eq box36647_13_gram855_checked box36647_13_gram858_checked

private def box36647_13_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram853_right.bind (run row36647Orientation.signs 8 0xa9618254915461546152425142a621a6618498649564))).map Grid.toRows)
private def box36647_13_gram859_run0 : Option (Grid 11) := box36647_13_gram859_run0Rows.map Grid.ofRows
private theorem box36647_13_gram859_run0_eq : (box36647_13_gram853_right.bind (run row36647Orientation.signs 8 0xa9618254915461546152425142a621a6618498649564)) = box36647_13_gram859_run0 := by decide +kernel

private def box36647_13_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram859_run0.bind (run row36647Orientation.signs 3 0xa96182549154))).map Grid.toRows)
private def box36647_13_gram859_run8 : Option (Grid 11) := box36647_13_gram859_run8Rows.map Grid.ofRows
private theorem box36647_13_gram859_run8_eq : (box36647_13_gram859_run0.bind (run row36647Orientation.signs 3 0xa96182549154)) = box36647_13_gram859_run8 := by decide +kernel

private theorem box36647_13_gram859_run : box36647_13_gram853_right.bind (run row36647Orientation.signs 11 0xa9618254915461546152425142a621a6618498649564) = box36647_13_gram859_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa9618254915461546152425142a621a6618498649564 box36647_13_gram859_run0_eq (box36647_13_gram859_run8_eq)

private def box36647_13_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram859_run8 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram859_left : Option (Grid 11) := box36647_13_gram859_leftRows.map Grid.ofRows
private theorem box36647_13_gram859_left_eq : splitChild? row36647Orientation.signs box36647_13_gram859_run8 0 0 5 6 (64079977208826) false = box36647_13_gram859_left := by decide +kernel

private def box36647_13_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram859_run8 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram859_right : Option (Grid 11) := box36647_13_gram859_rightRows.map Grid.ofRows
private theorem box36647_13_gram859_right_eq : splitChild? row36647Orientation.signs box36647_13_gram859_run8 0 0 5 6 (64079977208826) true = box36647_13_gram859_right := by decide +kernel

private def box36647_13_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram859_left.bind (run row36647Orientation.signs 8 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a062605250427691a961765140515021312092a674957195a465a26542652165956461546152))).map Grid.toRows)
private def box36647_13_gram860_run0 : Option (Grid 11) := box36647_13_gram860_run0Rows.map Grid.ofRows
private theorem box36647_13_gram860_run0_eq : (box36647_13_gram859_left.bind (run row36647Orientation.signs 8 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a062605250427691a961765140515021312092a674957195a465a26542652165956461546152)) = box36647_13_gram860_run0 := by decide +kernel

private def box36647_13_gram860_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram860_run0.bind (run row36647Orientation.signs 8 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a062605250427691a961765140515021312092a67495))).map Grid.toRows)
private def box36647_13_gram860_run8 : Option (Grid 11) := box36647_13_gram860_run8Rows.map Grid.ofRows
private theorem box36647_13_gram860_run8_eq : (box36647_13_gram860_run0.bind (run row36647Orientation.signs 8 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a062605250427691a961765140515021312092a67495)) = box36647_13_gram860_run8 := by decide +kernel

private def box36647_13_gram860_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram860_run8.bind (run row36647Orientation.signs 8 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a06260525042))).map Grid.toRows)
private def box36647_13_gram860_run16 : Option (Grid 11) := box36647_13_gram860_run16Rows.map Grid.ofRows
private theorem box36647_13_gram860_run16_eq : (box36647_13_gram860_run8.bind (run row36647Orientation.signs 8 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a06260525042)) = box36647_13_gram860_run16 := by decide +kernel

private def box36647_13_gram860_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram860_run16.bind (run row36647Orientation.signs 8 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a9))).map Grid.toRows)
private def box36647_13_gram860_run24 : Option (Grid 11) := box36647_13_gram860_run24Rows.map Grid.ofRows
private theorem box36647_13_gram860_run24_eq : (box36647_13_gram860_run16.bind (run row36647Orientation.signs 8 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a9)) = box36647_13_gram860_run24 := by decide +kernel

private def box36647_13_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram860_run24.bind (run row36647Orientation.signs 8 0x8732327121707240324031204310321040a83176716570838073))).map Grid.toRows)
private def box36647_13_gram860_run32 : Option (Grid 11) := box36647_13_gram860_run32Rows.map Grid.ofRows
private theorem box36647_13_gram860_run32_eq : (box36647_13_gram860_run24.bind (run row36647Orientation.signs 8 0x8732327121707240324031204310321040a83176716570838073)) = box36647_13_gram860_run32 := by decide +kernel

private def box36647_13_gram860_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram860_run32.bind (run row36647Orientation.signs 5 0x87323271217072403240))).map Grid.toRows)
private def box36647_13_gram860_run40 : Option (Grid 11) := box36647_13_gram860_run40Rows.map Grid.ofRows
private theorem box36647_13_gram860_run40_eq : (box36647_13_gram860_run32.bind (run row36647Orientation.signs 5 0x87323271217072403240)) = box36647_13_gram860_run40 := by decide +kernel

private theorem box36647_13_gram860_run : box36647_13_gram859_left.bind (run row36647Orientation.signs 45 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a062605250427691a961765140515021312092a674957195a465a26542652165956461546152) = box36647_13_gram860_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a062605250427691a961765140515021312092a674957195a465a26542652165956461546152 box36647_13_gram860_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a062605250427691a961765140515021312092a67495 box36647_13_gram860_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a06260525042 box36647_13_gram860_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a9 box36647_13_gram860_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x8732327121707240324031204310321040a83176716570838073 box36647_13_gram860_run32_eq (box36647_13_gram860_run40_eq)))))

def box36647_13_gram860 : Tree 11 := .close 45 0x8732327121707240324031204310321040a831767165708380738742a0428042704276914051632082a992a67165915474926372a062605250427691a961765140515021312092a674957195a465a26542652165956461546152
private theorem box36647_13_gram860_checked : box36647_13_gram860.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram859_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram860_run (by decide +kernel)

private def box36647_13_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram859_right.bind (run row36647Orientation.signs 8 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165a7917691a961719576949154745140515021a265426571652165956461546152))).map Grid.toRows)
private def box36647_13_gram861_run0 : Option (Grid 11) := box36647_13_gram861_run0Rows.map Grid.ofRows
private theorem box36647_13_gram861_run0_eq : (box36647_13_gram859_right.bind (run row36647Orientation.signs 8 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165a7917691a961719576949154745140515021a265426571652165956461546152)) = box36647_13_gram861_run0 := by decide +kernel

private def box36647_13_gram861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram861_run0.bind (run row36647Orientation.signs 8 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165a7917691a96171957694915474514051))).map Grid.toRows)
private def box36647_13_gram861_run8 : Option (Grid 11) := box36647_13_gram861_run8Rows.map Grid.ofRows
private theorem box36647_13_gram861_run8_eq : (box36647_13_gram861_run0.bind (run row36647Orientation.signs 8 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165a7917691a96171957694915474514051)) = box36647_13_gram861_run8 := by decide +kernel

private def box36647_13_gram861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram861_run8.bind (run row36647Orientation.signs 8 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165))).map Grid.toRows)
private def box36647_13_gram861_run16 : Option (Grid 11) := box36647_13_gram861_run16Rows.map Grid.ofRows
private theorem box36647_13_gram861_run16_eq : (box36647_13_gram861_run8.bind (run row36647Orientation.signs 8 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165)) = box36647_13_gram861_run16 := by decide +kernel

private def box36647_13_gram861_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram861_run16.bind (run row36647Orientation.signs 8 0x6542425121707120716570838742804270427691405182a97165))).map Grid.toRows)
private def box36647_13_gram861_run24 : Option (Grid 11) := box36647_13_gram861_run24Rows.map Grid.ofRows
private theorem box36647_13_gram861_run24_eq : (box36647_13_gram861_run16.bind (run row36647Orientation.signs 8 0x6542425121707120716570838742804270427691405182a97165)) = box36647_13_gram861_run24 := by decide +kernel

private def box36647_13_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram861_run24.bind (run row36647Orientation.signs 5 0x65424251217071207165))).map Grid.toRows)
private def box36647_13_gram861_run32 : Option (Grid 11) := box36647_13_gram861_run32Rows.map Grid.ofRows
private theorem box36647_13_gram861_run32_eq : (box36647_13_gram861_run24.bind (run row36647Orientation.signs 5 0x65424251217071207165)) = box36647_13_gram861_run32 := by decide +kernel

private theorem box36647_13_gram861_run : box36647_13_gram859_right.bind (run row36647Orientation.signs 37 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165a7917691a961719576949154745140515021a265426571652165956461546152) = box36647_13_gram861_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165a7917691a961719576949154745140515021a265426571652165956461546152 box36647_13_gram861_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165a7917691a96171957694915474514051 box36647_13_gram861_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165 box36647_13_gram861_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x6542425121707120716570838742804270427691405182a97165 box36647_13_gram861_run24_eq (box36647_13_gram861_run32_eq))))

def box36647_13_gram861 : Tree 11 := .close 37 0x6542425121707120716570838742804270427691405182a9716574925042769192a6749672a5a7657165a7917691a961719576949154745140515021a265426571652165956461546152
private theorem box36647_13_gram861_checked : box36647_13_gram861.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram859_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram861_run (by decide +kernel)

def box36647_13_gram859 : Tree 11 := .split 11 0xa9618254915461546152425142a621a6618498649564 5 6 (64079977208826) box36647_13_gram860 box36647_13_gram861
private theorem box36647_13_gram859_checked : box36647_13_gram859.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram853_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram859_run box36647_13_gram859_left_eq box36647_13_gram859_right_eq box36647_13_gram860_checked box36647_13_gram861_checked

def box36647_13_gram853 : Tree 11 := .split 11 0x4051615221a66152618481a921a66184915495648654 4 6 (-187858038704700) box36647_13_gram854 box36647_13_gram859
private theorem box36647_13_gram853_checked : box36647_13_gram853.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram852_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram853_run box36647_13_gram853_left_eq box36647_13_gram853_right_eq box36647_13_gram854_checked box36647_13_gram859_checked

private def box36647_13_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram852_right.bind (run row36647Orientation.signs 8 0x6184915481a995a6a961615221a661846152a05281a921a691a46184a9649564865481547154a45174515041))).map Grid.toRows)
private def box36647_13_gram862_run0 : Option (Grid 11) := box36647_13_gram862_run0Rows.map Grid.ofRows
private theorem box36647_13_gram862_run0_eq : (box36647_13_gram852_right.bind (run row36647Orientation.signs 8 0x6184915481a995a6a961615221a661846152a05281a921a691a46184a9649564865481547154a45174515041)) = box36647_13_gram862_run0 := by decide +kernel

private def box36647_13_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram862_run0.bind (run row36647Orientation.signs 8 0x6184915481a995a6a961615221a661846152a05281a921a691a46184))).map Grid.toRows)
private def box36647_13_gram862_run8 : Option (Grid 11) := box36647_13_gram862_run8Rows.map Grid.ofRows
private theorem box36647_13_gram862_run8_eq : (box36647_13_gram862_run0.bind (run row36647Orientation.signs 8 0x6184915481a995a6a961615221a661846152a05281a921a691a46184)) = box36647_13_gram862_run8 := by decide +kernel

private def box36647_13_gram862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram862_run8.bind (run row36647Orientation.signs 6 0x6184915481a995a6a9616152))).map Grid.toRows)
private def box36647_13_gram862_run16 : Option (Grid 11) := box36647_13_gram862_run16Rows.map Grid.ofRows
private theorem box36647_13_gram862_run16_eq : (box36647_13_gram862_run8.bind (run row36647Orientation.signs 6 0x6184915481a995a6a9616152)) = box36647_13_gram862_run16 := by decide +kernel

private theorem box36647_13_gram862_run : box36647_13_gram852_right.bind (run row36647Orientation.signs 22 0x6184915481a995a6a961615221a661846152a05281a921a691a46184a9649564865481547154a45174515041) = box36647_13_gram862_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x6184915481a995a6a961615221a661846152a05281a921a691a46184a9649564865481547154a45174515041 box36647_13_gram862_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x6184915481a995a6a961615221a661846152a05281a921a691a46184 box36647_13_gram862_run8_eq (box36647_13_gram862_run16_eq))

private def box36647_13_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram862_run16 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram862_left : Option (Grid 11) := box36647_13_gram862_leftRows.map Grid.ofRows
private theorem box36647_13_gram862_left_eq : splitChild? row36647Orientation.signs box36647_13_gram862_run16 0 0 4 6 (-187858038704700) false = box36647_13_gram862_left := by decide +kernel

private def box36647_13_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram862_run16 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram862_right : Option (Grid 11) := box36647_13_gram862_rightRows.map Grid.ofRows
private theorem box36647_13_gram862_right_eq : splitChild? row36647Orientation.signs box36647_13_gram862_run16 0 0 4 6 (-187858038704700) true = box36647_13_gram862_right := by decide +kernel

private def box36647_13_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram862_left.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a96482549154715450427691425195a642a6a496a465746521657694618495648654a961))).map Grid.toRows)
private def box36647_13_gram863_run0 : Option (Grid 11) := box36647_13_gram863_run0Rows.map Grid.ofRows
private theorem box36647_13_gram863_run0_eq : (box36647_13_gram862_left.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a96482549154715450427691425195a642a6a496a465746521657694618495648654a961)) = box36647_13_gram863_run0 := by decide +kernel

private def box36647_13_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run0.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a96482549154715450427691425195a642a6a496))).map Grid.toRows)
private def box36647_13_gram863_run8 : Option (Grid 11) := box36647_13_gram863_run8Rows.map Grid.ofRows
private theorem box36647_13_gram863_run8_eq : (box36647_13_gram863_run0.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a96482549154715450427691425195a642a6a496)) = box36647_13_gram863_run8 := by decide +kernel

private def box36647_13_gram863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run8.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a9648254))).map Grid.toRows)
private def box36647_13_gram863_run16 : Option (Grid 11) := box36647_13_gram863_run16Rows.map Grid.ofRows
private theorem box36647_13_gram863_run16_eq : (box36647_13_gram863_run8.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a9648254)) = box36647_13_gram863_run16 := by decide +kernel

private def box36647_13_gram863_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run16.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a9617496))).map Grid.toRows)
private def box36647_13_gram863_run24 : Option (Grid 11) := box36647_13_gram863_run24Rows.map Grid.ofRows
private theorem box36647_13_gram863_run24_eq : (box36647_13_gram863_run16.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a9617496)) = box36647_13_gram863_run24 := by decide +kernel

private def box36647_13_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run24.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475))).map Grid.toRows)
private def box36647_13_gram863_run32 : Option (Grid 11) := box36647_13_gram863_run32Rows.map Grid.ofRows
private theorem box36647_13_gram863_run32_eq : (box36647_13_gram863_run24.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475)) = box36647_13_gram863_run32 := by decide +kernel

private def box36647_13_gram863_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run32.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4))).map Grid.toRows)
private def box36647_13_gram863_run40 : Option (Grid 11) := box36647_13_gram863_run40Rows.map Grid.ofRows
private theorem box36647_13_gram863_run40_eq : (box36647_13_gram863_run32.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4)) = box36647_13_gram863_run40 := by decide +kernel

private def box36647_13_gram863_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run40.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342))).map Grid.toRows)
private def box36647_13_gram863_run48 : Option (Grid 11) := box36647_13_gram863_run48Rows.map Grid.ofRows
private theorem box36647_13_gram863_run48_eq : (box36647_13_gram863_run40.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342)) = box36647_13_gram863_run48 := by decide +kernel

private def box36647_13_gram863_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run48.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240))).map Grid.toRows)
private def box36647_13_gram863_run56 : Option (Grid 11) := box36647_13_gram863_run56Rows.map Grid.ofRows
private theorem box36647_13_gram863_run56_eq : (box36647_13_gram863_run48.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240)) = box36647_13_gram863_run56 := by decide +kernel

private def box36647_13_gram863_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run56.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a3428732))).map Grid.toRows)
private def box36647_13_gram863_run64 : Option (Grid 11) := box36647_13_gram863_run64Rows.map Grid.ofRows
private theorem box36647_13_gram863_run64_eq : (box36647_13_gram863_run56.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a3428732)) = box36647_13_gram863_run64 := by decide +kernel

private def box36647_13_gram863_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run64.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a475))).map Grid.toRows)
private def box36647_13_gram863_run72 : Option (Grid 11) := box36647_13_gram863_run72Rows.map Grid.ofRows
private theorem box36647_13_gram863_run72_eq : (box36647_13_gram863_run64.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a475)) = box36647_13_gram863_run72 := by decide +kernel

private def box36647_13_gram863_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run72.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a342))).map Grid.toRows)
private def box36647_13_gram863_run80 : Option (Grid 11) := box36647_13_gram863_run80Rows.map Grid.ofRows
private theorem box36647_13_gram863_run80_eq : (box36647_13_gram863_run72.bind (run row36647Orientation.signs 8 0x32767685728586a463a47694a384824343824372a342)) = box36647_13_gram863_run80 := by decide +kernel

private def box36647_13_gram863_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram863_run80.bind (run row36647Orientation.signs 3 0x327676857285))).map Grid.toRows)
private def box36647_13_gram863_run88 : Option (Grid 11) := box36647_13_gram863_run88Rows.map Grid.ofRows
private theorem box36647_13_gram863_run88_eq : (box36647_13_gram863_run80.bind (run row36647Orientation.signs 3 0x327676857285)) = box36647_13_gram863_run88 := by decide +kernel

private theorem box36647_13_gram863_run : box36647_13_gram862_left.bind (run row36647Orientation.signs 91 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a96482549154715450427691425195a642a6a496a465746521657694618495648654a961) = box36647_13_gram863_run88 :=
  run_from_eq row36647Orientation.signs 8 83 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a96482549154715450427691425195a642a6a496a465746521657694618495648654a961 box36647_13_gram863_run0_eq (run_from_eq row36647Orientation.signs 8 75 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a96482549154715450427691425195a642a6a496 box36647_13_gram863_run8_eq (run_from_eq row36647Orientation.signs 8 67 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a9648254 box36647_13_gram863_run16_eq (run_from_eq row36647Orientation.signs 8 59 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a9617496 box36647_13_gram863_run24_eq (run_from_eq row36647Orientation.signs 8 51 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475 box36647_13_gram863_run32_eq (run_from_eq row36647Orientation.signs 8 43 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4 box36647_13_gram863_run40_eq (run_from_eq row36647Orientation.signs 8 35 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342 box36647_13_gram863_run48_eq (run_from_eq row36647Orientation.signs 8 27 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240 box36647_13_gram863_run56_eq (run_from_eq row36647Orientation.signs 8 19 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a3428732 box36647_13_gram863_run64_eq (run_from_eq row36647Orientation.signs 8 11 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a475 box36647_13_gram863_run72_eq (run_from_eq row36647Orientation.signs 8 3 0x32767685728586a463a47694a384824343824372a342 box36647_13_gram863_run80_eq (box36647_13_gram863_run88_eq)))))))))))

def box36647_13_gram863 : Tree 11 := .close 91 0x32767685728586a463a47694a384824343824372a34287327432321043a8319742a67496a47593a4a3847154748243824372a342873276913240749671544382769142513240312043a87496a3852165618471545342769140518541327082a6749686a481a4a964915471545042769142a67496a475a76595a471547042a7917691a96174969154715476914051749695a4a96482549154715450427691425195a642a6a496a465746521657694618495648654a961
private theorem box36647_13_gram863_checked : box36647_13_gram863.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram862_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram863_run (by decide +kernel)

private def box36647_13_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram862_right.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474969154a7917691a961854181a995a691547154a961405195a67496915450427691a961425142a621657694618498649564))).map Grid.toRows)
private def box36647_13_gram864_run0 : Option (Grid 11) := box36647_13_gram864_run0Rows.map Grid.ofRows
private theorem box36647_13_gram864_run0_eq : (box36647_13_gram862_right.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474969154a7917691a961854181a995a691547154a961405195a67496915450427691a961425142a621657694618498649564)) = box36647_13_gram864_run0 := by decide +kernel

private def box36647_13_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram864_run0.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474969154a7917691a961854181a995a691547154a961405195a67496915450427691))).map Grid.toRows)
private def box36647_13_gram864_run8 : Option (Grid 11) := box36647_13_gram864_run8Rows.map Grid.ofRows
private theorem box36647_13_gram864_run8_eq : (box36647_13_gram864_run0.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474969154a7917691a961854181a995a691547154a961405195a67496915450427691)) = box36647_13_gram864_run8 := by decide +kernel

private def box36647_13_gram864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram864_run8.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474969154a7917691a961854181a995a69154))).map Grid.toRows)
private def box36647_13_gram864_run16 : Option (Grid 11) := box36647_13_gram864_run16Rows.map Grid.ofRows
private theorem box36647_13_gram864_run16_eq : (box36647_13_gram864_run8.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474969154a7917691a961854181a995a69154)) = box36647_13_gram864_run16 := by decide +kernel

private def box36647_13_gram864_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram864_run16.bind (run row36647Orientation.signs 8 0x71547496769171547496769171547496))).map Grid.toRows)
private def box36647_13_gram864_run24 : Option (Grid 11) := box36647_13_gram864_run24Rows.map Grid.ofRows
private theorem box36647_13_gram864_run24_eq : (box36647_13_gram864_run16.bind (run row36647Orientation.signs 8 0x71547496769171547496769171547496)) = box36647_13_gram864_run24 := by decide +kernel

private theorem box36647_13_gram864_run : box36647_13_gram862_right.bind (run row36647Orientation.signs 32 0x715474967691715474967691715474969154a7917691a961854181a995a691547154a961405195a67496915450427691a961425142a621657694618498649564) = box36647_13_gram864_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x715474967691715474967691715474969154a7917691a961854181a995a691547154a961405195a67496915450427691a961425142a621657694618498649564 box36647_13_gram864_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x715474967691715474967691715474969154a7917691a961854181a995a691547154a961405195a67496915450427691 box36647_13_gram864_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x715474967691715474967691715474969154a7917691a961854181a995a69154 box36647_13_gram864_run16_eq (box36647_13_gram864_run24_eq)))

private def box36647_13_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram864_run24 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram864_left : Option (Grid 11) := box36647_13_gram864_leftRows.map Grid.ofRows
private theorem box36647_13_gram864_left_eq : splitChild? row36647Orientation.signs box36647_13_gram864_run24 0 0 5 6 (64079977208826) false = box36647_13_gram864_left := by decide +kernel

private def box36647_13_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram864_run24 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram864_right : Option (Grid 11) := box36647_13_gram864_rightRows.map Grid.ofRows
private theorem box36647_13_gram864_right_eq : splitChild? row36647Orientation.signs box36647_13_gram864_run24 0 0 5 6 (64079977208826) true = box36647_13_gram864_right := by decide +kernel

private def box36647_13_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram864_left.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a765876571657492637250427691a96142513270312092a6a465a2654265716521656154615270427691))).map Grid.toRows)
private def box36647_13_gram865_run0 : Option (Grid 11) := box36647_13_gram865_run0Rows.map Grid.ofRows
private theorem box36647_13_gram865_run0_eq : (box36647_13_gram864_left.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a765876571657492637250427691a96142513270312092a6a465a2654265716521656154615270427691)) = box36647_13_gram865_run0 := by decide +kernel

private def box36647_13_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram865_run0.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a765876571657492637250427691a96142513270312092a6a465))).map Grid.toRows)
private def box36647_13_gram865_run8 : Option (Grid 11) := box36647_13_gram865_run8Rows.map Grid.ofRows
private theorem box36647_13_gram865_run8_eq : (box36647_13_gram865_run0.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a765876571657492637250427691a96142513270312092a6a465)) = box36647_13_gram865_run8 := by decide +kernel

private def box36647_13_gram865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram865_run8.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a7658765716574926372))).map Grid.toRows)
private def box36647_13_gram865_run16 : Option (Grid 11) := box36647_13_gram865_run16Rows.map Grid.ofRows
private theorem box36647_13_gram865_run16_eq : (box36647_13_gram865_run8.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a7658765716574926372)) = box36647_13_gram865_run16 := by decide +kernel

private def box36647_13_gram865_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram865_run16.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a9))).map Grid.toRows)
private def box36647_13_gram865_run24 : Option (Grid 11) := box36647_13_gram865_run24Rows.map Grid.ofRows
private theorem box36647_13_gram865_run24_eq : (box36647_13_gram865_run16.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a9)) = box36647_13_gram865_run24 := by decide +kernel

private def box36647_13_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram865_run24.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172))).map Grid.toRows)
private def box36647_13_gram865_run32 : Option (Grid 11) := box36647_13_gram865_run32Rows.map Grid.ofRows
private theorem box36647_13_gram865_run32_eq : (box36647_13_gram865_run24.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172)) = box36647_13_gram865_run32 := by decide +kernel

private def box36647_13_gram865_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram865_run32.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120))).map Grid.toRows)
private def box36647_13_gram865_run40 : Option (Grid 11) := box36647_13_gram865_run40Rows.map Grid.ofRows
private theorem box36647_13_gram865_run40_eq : (box36647_13_gram865_run32.bind (run row36647Orientation.signs 8 0x81738743814374824382437231728732824032403120)) = box36647_13_gram865_run40 := by decide +kernel

private def box36647_13_gram865_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram865_run40.bind (run row36647Orientation.signs 3 0x817387438143))).map Grid.toRows)
private def box36647_13_gram865_run48 : Option (Grid 11) := box36647_13_gram865_run48Rows.map Grid.ofRows
private theorem box36647_13_gram865_run48_eq : (box36647_13_gram865_run40.bind (run row36647Orientation.signs 3 0x817387438143)) = box36647_13_gram865_run48 := by decide +kernel

private theorem box36647_13_gram865_run : box36647_13_gram864_left.bind (run row36647Orientation.signs 51 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a765876571657492637250427691a96142513270312092a6a465a2654265716521656154615270427691) = box36647_13_gram865_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a765876571657492637250427691a96142513270312092a6a465a2654265716521656154615270427691 box36647_13_gram865_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a765876571657492637250427691a96142513270312092a6a465 box36647_13_gram865_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a7658765716574926372 box36647_13_gram865_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a9 box36647_13_gram865_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172 box36647_13_gram865_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x81738743814374824382437231728732824032403120 box36647_13_gram865_run40_eq (box36647_13_gram865_run48_eq))))))

def box36647_13_gram865 : Tree 11 := .close 51 0x81738743814374824382437231728732824032403120321040a87165a0848073749243823172a0427042769140514310321082a981a992a6317672a5a765876571657492637250427691a96142513270312092a6a465a2654265716521656154615270427691
private theorem box36647_13_gram865_checked : box36647_13_gram865.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram864_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram865_run (by decide +kernel)

private def box36647_13_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram864_right.bind (run row36647Orientation.signs 8 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154749243725042425192a682a642a672a5a765a4657465a2652165956486546152))).map Grid.toRows)
private def box36647_13_gram866_run0 : Option (Grid 11) := box36647_13_gram866_run0Rows.map Grid.ofRows
private theorem box36647_13_gram866_run0_eq : (box36647_13_gram864_right.bind (run row36647Orientation.signs 8 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154749243725042425192a682a642a672a5a765a4657465a2652165956486546152)) = box36647_13_gram866_run0 := by decide +kernel

private def box36647_13_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram866_run0.bind (run row36647Orientation.signs 8 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154749243725042425192a682a642a672a5))).map Grid.toRows)
private def box36647_13_gram866_run8 : Option (Grid 11) := box36647_13_gram866_run8Rows.map Grid.ofRows
private theorem box36647_13_gram866_run8_eq : (box36647_13_gram866_run0.bind (run row36647Orientation.signs 8 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154749243725042425192a682a642a672a5)) = box36647_13_gram866_run8 := by decide +kernel

private def box36647_13_gram866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram866_run8.bind (run row36647Orientation.signs 8 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154))).map Grid.toRows)
private def box36647_13_gram866_run16 : Option (Grid 11) := box36647_13_gram866_run16Rows.map Grid.ofRows
private theorem box36647_13_gram866_run16_eq : (box36647_13_gram866_run8.bind (run row36647Orientation.signs 8 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154)) = box36647_13_gram866_run16 := by decide +kernel

private def box36647_13_gram866_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram866_run16.bind (run row36647Orientation.signs 8 0x97437482938243829372437287328240324040a87496807343828742a042))).map Grid.toRows)
private def box36647_13_gram866_run24 : Option (Grid 11) := box36647_13_gram866_run24Rows.map Grid.ofRows
private theorem box36647_13_gram866_run24_eq : (box36647_13_gram866_run16.bind (run row36647Orientation.signs 8 0x97437482938243829372437287328240324040a87496807343828742a042)) = box36647_13_gram866_run24 := by decide +kernel

private def box36647_13_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram866_run24.bind (run row36647Orientation.signs 7 0x9743748293824382937243728732))).map Grid.toRows)
private def box36647_13_gram866_run32 : Option (Grid 11) := box36647_13_gram866_run32Rows.map Grid.ofRows
private theorem box36647_13_gram866_run32_eq : (box36647_13_gram866_run24.bind (run row36647Orientation.signs 7 0x9743748293824382937243728732)) = box36647_13_gram866_run32 := by decide +kernel

private theorem box36647_13_gram866_run : box36647_13_gram864_right.bind (run row36647Orientation.signs 39 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154749243725042425192a682a642a672a5a765a4657465a2652165956486546152) = box36647_13_gram866_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154749243725042425192a682a642a672a5a765a4657465a2652165956486546152 box36647_13_gram866_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154749243725042425192a682a642a672a5 box36647_13_gram866_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154 box36647_13_gram866_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x97437482938243829372437287328240324040a87496807343828742a042 box36647_13_gram866_run24_eq (box36647_13_gram866_run32_eq))))

def box36647_13_gram866 : Tree 11 := .close 39 0x97437482938243829372437287328240324040a87496807343828742a04280427042769140513240825491547154749243725042425192a682a642a672a5a765a4657465a2652165956486546152
private theorem box36647_13_gram866_checked : box36647_13_gram866.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram864_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram866_run (by decide +kernel)

def box36647_13_gram864 : Tree 11 := .split 32 0x715474967691715474967691715474969154a7917691a961854181a995a691547154a961405195a67496915450427691a961425142a621657694618498649564 5 6 (64079977208826) box36647_13_gram865 box36647_13_gram866
private theorem box36647_13_gram864_checked : box36647_13_gram864.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram862_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram864_run box36647_13_gram864_left_eq box36647_13_gram864_right_eq box36647_13_gram865_checked box36647_13_gram866_checked

def box36647_13_gram862 : Tree 11 := .split 22 0x6184915481a995a6a961615221a661846152a05281a921a691a46184a9649564865481547154a45174515041 4 6 (-187858038704700) box36647_13_gram863 box36647_13_gram864
private theorem box36647_13_gram862_checked : box36647_13_gram862.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram852_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram862_run box36647_13_gram862_left_eq box36647_13_gram862_right_eq box36647_13_gram863_checked box36647_13_gram864_checked

def box36647_13_gram852 : Tree 11 := .split 1 0xa265 4 5 (138346814106349) box36647_13_gram853 box36647_13_gram862
theorem box36647_13_gram852_checked : box36647_13_gram852.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram851_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram852_run box36647_13_gram852_left_eq box36647_13_gram852_right_eq box36647_13_gram853_checked box36647_13_gram862_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
