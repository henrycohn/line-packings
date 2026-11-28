module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram908_right.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_6_gram964_run0 : Option (Grid 12) := box27686_6_gram964_run0Rows.map Grid.ofRows
private theorem box27686_6_gram964_run0_eq : (box27686_6_gram908_right.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_6_gram964_run0 := by decide +kernel

private theorem box27686_6_gram964_run : box27686_6_gram908_right.bind (run row27686Orientation.signs 1 0x61a5) = box27686_6_gram964_run0 :=
  box27686_6_gram964_run0_eq

private def box27686_6_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram964_run0 0 0 1 7 (-88958429556213) false).map Grid.toRows)
private def box27686_6_gram964_left : Option (Grid 12) := box27686_6_gram964_leftRows.map Grid.ofRows
private theorem box27686_6_gram964_left_eq : splitChild? row27686Orientation.signs box27686_6_gram964_run0 0 0 1 7 (-88958429556213) false = box27686_6_gram964_left := by decide +kernel

private def box27686_6_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram964_run0 0 0 1 7 (-88958429556213) true).map Grid.toRows)
private def box27686_6_gram964_right : Option (Grid 12) := box27686_6_gram964_rightRows.map Grid.ofRows
private theorem box27686_6_gram964_right_eq : splitChild? row27686Orientation.signs box27686_6_gram964_run0 0 0 1 7 (-88958429556213) true = box27686_6_gram964_right := by decide +kernel

private def box27686_6_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram964_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531))).map Grid.toRows)
private def box27686_6_gram965_run0 : Option (Grid 12) := box27686_6_gram965_run0Rows.map Grid.ofRows
private theorem box27686_6_gram965_run0_eq : (box27686_6_gram964_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531)) = box27686_6_gram965_run0 := by decide +kernel

private theorem box27686_6_gram965_run : box27686_6_gram964_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531) = box27686_6_gram965_run0 :=
  box27686_6_gram965_run0_eq

def box27686_6_gram965 : Tree 12 := .close 5 0x71a5a175719491737531
private theorem box27686_6_gram965_checked : box27686_6_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram964_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram965_run (by decide +kernel)

private theorem box27686_6_gram966_run : box27686_6_gram964_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram964_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram964_right

private def box27686_6_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram964_right 0 0 3 7 (156774944456248) false).map Grid.toRows)
private def box27686_6_gram966_left : Option (Grid 12) := box27686_6_gram966_leftRows.map Grid.ofRows
private theorem box27686_6_gram966_left_eq : splitChild? row27686Orientation.signs box27686_6_gram964_right 0 0 3 7 (156774944456248) false = box27686_6_gram966_left := by decide +kernel

private def box27686_6_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram964_right 0 0 3 7 (156774944456248) true).map Grid.toRows)
private def box27686_6_gram966_right : Option (Grid 12) := box27686_6_gram966_rightRows.map Grid.ofRows
private theorem box27686_6_gram966_right_eq : splitChild? row27686Orientation.signs box27686_6_gram964_right 0 0 3 7 (156774944456248) true = box27686_6_gram966_right := by decide +kernel

private theorem box27686_6_gram967_run : box27686_6_gram966_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram966_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram966_left

private def box27686_6_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram966_left 0 0 1 10 (158017747898744) false).map Grid.toRows)
private def box27686_6_gram967_left : Option (Grid 12) := box27686_6_gram967_leftRows.map Grid.ofRows
private theorem box27686_6_gram967_left_eq : splitChild? row27686Orientation.signs box27686_6_gram966_left 0 0 1 10 (158017747898744) false = box27686_6_gram967_left := by decide +kernel

private def box27686_6_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram966_left 0 0 1 10 (158017747898744) true).map Grid.toRows)
private def box27686_6_gram967_right : Option (Grid 12) := box27686_6_gram967_rightRows.map Grid.ofRows
private theorem box27686_6_gram967_right_eq : splitChild? row27686Orientation.signs box27686_6_gram966_left 0 0 1 10 (158017747898744) true = box27686_6_gram967_right := by decide +kernel

private theorem box27686_6_gram968_run : box27686_6_gram967_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram967_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram967_left

private def box27686_6_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram967_left 0 0 1 7 (-52893347356428) false).map Grid.toRows)
private def box27686_6_gram968_left : Option (Grid 12) := box27686_6_gram968_leftRows.map Grid.ofRows
private theorem box27686_6_gram968_left_eq : splitChild? row27686Orientation.signs box27686_6_gram967_left 0 0 1 7 (-52893347356428) false = box27686_6_gram968_left := by decide +kernel

private def box27686_6_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram967_left 0 0 1 7 (-52893347356428) true).map Grid.toRows)
private def box27686_6_gram968_right : Option (Grid 12) := box27686_6_gram968_rightRows.map Grid.ofRows
private theorem box27686_6_gram968_right_eq : splitChild? row27686Orientation.signs box27686_6_gram967_left 0 0 1 7 (-52893347356428) true = box27686_6_gram968_right := by decide +kernel

private def box27686_6_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram968_left.bind (run row27686Orientation.signs 23 0xa372a2713210a273a372602121303210a273a37221303210a273a3519230213032105471213075a1a47132717531))).map Grid.toRows)
private def box27686_6_gram969_run0 : Option (Grid 12) := box27686_6_gram969_run0Rows.map Grid.ofRows
private theorem box27686_6_gram969_run0_eq : (box27686_6_gram968_left.bind (run row27686Orientation.signs 23 0xa372a2713210a273a372602121303210a273a37221303210a273a3519230213032105471213075a1a47132717531)) = box27686_6_gram969_run0 := by decide +kernel

private theorem box27686_6_gram969_run : box27686_6_gram968_left.bind (run row27686Orientation.signs 23 0xa372a2713210a273a372602121303210a273a37221303210a273a3519230213032105471213075a1a47132717531) = box27686_6_gram969_run0 :=
  box27686_6_gram969_run0_eq

private def box27686_6_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram969_run0 0 0 3 7 (132621962277983) false).map Grid.toRows)
private def box27686_6_gram969_left : Option (Grid 12) := box27686_6_gram969_leftRows.map Grid.ofRows
private theorem box27686_6_gram969_left_eq : splitChild? row27686Orientation.signs box27686_6_gram969_run0 0 0 3 7 (132621962277983) false = box27686_6_gram969_left := by decide +kernel

private def box27686_6_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram969_run0 0 0 3 7 (132621962277983) true).map Grid.toRows)
private def box27686_6_gram969_right : Option (Grid 12) := box27686_6_gram969_rightRows.map Grid.ofRows
private theorem box27686_6_gram969_right_eq : splitChild? row27686Orientation.signs box27686_6_gram969_run0 0 0 3 7 (132621962277983) true = box27686_6_gram969_right := by decide +kernel

private def box27686_6_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram969_left.bind (run row27686Orientation.signs 32 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a451543143a7a451a3515341543143a7a451a3515341543143a7a451543143a750737031))).map Grid.toRows)
private def box27686_6_gram970_run0 : Option (Grid 12) := box27686_6_gram970_run0Rows.map Grid.ofRows
private theorem box27686_6_gram970_run0_eq : (box27686_6_gram969_left.bind (run row27686Orientation.signs 32 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a451543143a7a451a3515341543143a7a451a3515341543143a7a451543143a750737031)) = box27686_6_gram970_run0 := by decide +kernel

private def box27686_6_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram970_run0.bind (run row27686Orientation.signs 7 0x43a7a451a3515341543143a7a451))).map Grid.toRows)
private def box27686_6_gram970_run32 : Option (Grid 12) := box27686_6_gram970_run32Rows.map Grid.ofRows
private theorem box27686_6_gram970_run32_eq : (box27686_6_gram970_run0.bind (run row27686Orientation.signs 7 0x43a7a451a3515341543143a7a451)) = box27686_6_gram970_run32 := by decide +kernel

private theorem box27686_6_gram970_run : box27686_6_gram969_left.bind (run row27686Orientation.signs 39 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a451543143a7a451a3515341543143a7a451a3515341543143a7a451543143a750737031) = box27686_6_gram970_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a451543143a7a451a3515341543143a7a451a3515341543143a7a451543143a750737031 box27686_6_gram970_run0_eq (box27686_6_gram970_run32_eq)

private def box27686_6_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram970_run32 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram970_left : Option (Grid 12) := box27686_6_gram970_leftRows.map Grid.ofRows
private theorem box27686_6_gram970_left_eq : splitChild? row27686Orientation.signs box27686_6_gram970_run32 0 0 1 10 (134486167441727) false = box27686_6_gram970_left := by decide +kernel

private def box27686_6_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram970_run32 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram970_right : Option (Grid 12) := box27686_6_gram970_rightRows.map Grid.ofRows
private theorem box27686_6_gram970_right_eq : splitChild? row27686Orientation.signs box27686_6_gram970_run32 0 0 1 10 (134486167441727) true = box27686_6_gram970_right := by decide +kernel

private def box27686_6_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram970_left.bind (run row27686Orientation.signs 15 0x43a742a1a451543143a7a451543143a7a3514351a941534154a1a4719541))).map Grid.toRows)
private def box27686_6_gram971_run0 : Option (Grid 12) := box27686_6_gram971_run0Rows.map Grid.ofRows
private theorem box27686_6_gram971_run0_eq : (box27686_6_gram970_left.bind (run row27686Orientation.signs 15 0x43a742a1a451543143a7a451543143a7a3514351a941534154a1a4719541)) = box27686_6_gram971_run0 := by decide +kernel

private theorem box27686_6_gram971_run : box27686_6_gram970_left.bind (run row27686Orientation.signs 15 0x43a742a1a451543143a7a451543143a7a3514351a941534154a1a4719541) = box27686_6_gram971_run0 :=
  box27686_6_gram971_run0_eq

private def box27686_6_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram971_run0 0 0 1 7 (-70925888456321) false).map Grid.toRows)
private def box27686_6_gram971_left : Option (Grid 12) := box27686_6_gram971_leftRows.map Grid.ofRows
private theorem box27686_6_gram971_left_eq : splitChild? row27686Orientation.signs box27686_6_gram971_run0 0 0 1 7 (-70925888456321) false = box27686_6_gram971_left := by decide +kernel

private def box27686_6_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram971_run0 0 0 1 7 (-70925888456321) true).map Grid.toRows)
private def box27686_6_gram971_right : Option (Grid 12) := box27686_6_gram971_rightRows.map Grid.ofRows
private theorem box27686_6_gram971_right_eq : splitChild? row27686Orientation.signs box27686_6_gram971_run0 0 0 1 7 (-70925888456321) true = box27686_6_gram971_right := by decide +kernel

private def box27686_6_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram971_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_6_gram972_run0 : Option (Grid 12) := box27686_6_gram972_run0Rows.map Grid.ofRows
private theorem box27686_6_gram972_run0_eq : (box27686_6_gram971_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_6_gram972_run0 := by decide +kernel

private theorem box27686_6_gram972_run : box27686_6_gram971_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_6_gram972_run0 :=
  box27686_6_gram972_run0_eq

def box27686_6_gram972 : Tree 12 := .close 2 0xa7517531
private theorem box27686_6_gram972_checked : box27686_6_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram971_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram972_run (by decide +kernel)

private def box27686_6_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram971_right.bind (run row27686Orientation.signs 32 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a47154715371a35173514351a05170515031403184a0a49043a7a375a17587a3a983804375a1a47154715371a451a3514351a05154315031403184a043a7a375a1758493a07375a1a47154715371a4514351a0515431403198a0a940a375a175a07380736472a37275a154a1a471a37163714371a2714271a451a051543170314031))).map Grid.toRows)
private def box27686_6_gram973_run0 : Option (Grid 12) := box27686_6_gram973_run0Rows.map Grid.ofRows
private theorem box27686_6_gram973_run0_eq : (box27686_6_gram971_right.bind (run row27686Orientation.signs 32 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a47154715371a35173514351a05170515031403184a0a49043a7a375a17587a3a983804375a1a47154715371a451a3514351a05154315031403184a043a7a375a1758493a07375a1a47154715371a4514351a0515431403198a0a940a375a175a07380736472a37275a154a1a471a37163714371a2714271a451a051543170314031)) = box27686_6_gram973_run0 := by decide +kernel

private def box27686_6_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram973_run0.bind (run row27686Orientation.signs 32 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a47154715371a35173514351a05170515031403184a0a49043a7a375a17587a3a983804375a1a47154715371a451a3514351a05154315031403184a043a7a375a175))).map Grid.toRows)
private def box27686_6_gram973_run32 : Option (Grid 12) := box27686_6_gram973_run32Rows.map Grid.ofRows
private theorem box27686_6_gram973_run32_eq : (box27686_6_gram973_run0.bind (run row27686Orientation.signs 32 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a47154715371a35173514351a05170515031403184a0a49043a7a375a17587a3a983804375a1a47154715371a451a3514351a05154315031403184a043a7a375a175)) = box27686_6_gram973_run32 := by decide +kernel

private def box27686_6_gram973_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram973_run32.bind (run row27686Orientation.signs 32 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a471))).map Grid.toRows)
private def box27686_6_gram973_run64 : Option (Grid 12) := box27686_6_gram973_run64Rows.map Grid.ofRows
private theorem box27686_6_gram973_run64_eq : (box27686_6_gram973_run32.bind (run row27686Orientation.signs 32 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a471)) = box27686_6_gram973_run64 := by decide +kernel

private def box27686_6_gram973_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram973_run64.bind (run row27686Orientation.signs 32 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a4809840))).map Grid.toRows)
private def box27686_6_gram973_run96 : Option (Grid 12) := box27686_6_gram973_run96Rows.map Grid.ofRows
private theorem box27686_6_gram973_run96_eq : (box27686_6_gram973_run64.bind (run row27686Orientation.signs 32 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a4809840)) = box27686_6_gram973_run96 := by decide +kernel

private def box27686_6_gram973_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram973_run96.bind (run row27686Orientation.signs 32 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a0518741543150314031))).map Grid.toRows)
private def box27686_6_gram973_run128 : Option (Grid 12) := box27686_6_gram973_run128Rows.map Grid.ofRows
private theorem box27686_6_gram973_run128_eq : (box27686_6_gram973_run96.bind (run row27686Orientation.signs 32 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a0518741543150314031)) = box27686_6_gram973_run128 := by decide +kernel

private def box27686_6_gram973_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram973_run128.bind (run row27686Orientation.signs 17 0x846264718261762184a082a0648061508620762086b960a996b842a7a68581938543))).map Grid.toRows)
private def box27686_6_gram973_run160 : Option (Grid 12) := box27686_6_gram973_run160Rows.map Grid.ofRows
private theorem box27686_6_gram973_run160_eq : (box27686_6_gram973_run128.bind (run row27686Orientation.signs 17 0x846264718261762184a082a0648061508620762086b960a996b842a7a68581938543)) = box27686_6_gram973_run160 := by decide +kernel

private theorem box27686_6_gram973_run : box27686_6_gram971_right.bind (run row27686Orientation.signs 177 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a47154715371a35173514351a05170515031403184a0a49043a7a375a17587a3a983804375a1a47154715371a451a3514351a05154315031403184a043a7a375a1758493a07375a1a47154715371a4514351a0515431403198a0a940a375a175a07380736472a37275a154a1a471a37163714371a2714271a451a051543170314031) = box27686_6_gram973_run160 :=
  run_from_eq row27686Orientation.signs 32 145 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a47154715371a35173514351a05170515031403184a0a49043a7a375a17587a3a983804375a1a47154715371a451a3514351a05154315031403184a043a7a375a1758493a07375a1a47154715371a4514351a0515431403198a0a940a375a175a07380736472a37275a154a1a471a37163714371a2714271a451a051543170314031 box27686_6_gram973_run0_eq (run_from_eq row27686Orientation.signs 32 113 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a47154715371a35173514351a05170515031403184a0a49043a7a375a17587a3a983804375a1a47154715371a451a3514351a05154315031403184a043a7a375a175 box27686_6_gram973_run32_eq (run_from_eq row27686Orientation.signs 32 81 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a471 box27686_6_gram973_run64_eq (run_from_eq row27686Orientation.signs 32 49 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a4809840 box27686_6_gram973_run96_eq (run_from_eq row27686Orientation.signs 32 17 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a0518741543150314031 box27686_6_gram973_run128_eq (box27686_6_gram973_run160_eq)))))

def box27686_6_gram973 : Tree 12 := .close 177 0x846264718261762184a082a0648061508620762086b960a996b842a7a6858193854391438043967286427642403184a092a082a08490a980a480a9409840862086b985a743a782a742a76084645380435471537173514351a051874154315031403184a082a08490a48098408620632086b943a782a780439672607275a1a47154715371a3514351a0517051874192315031403184a092a082a08490a980a480984043a7a175975376539143804375a1a47154715371a271a35173514351a0515031403184a0a490849098409540632043a7a1758493a9838073607287a175a1a47154715371a35173514351a05170515031403184a0a49043a7a375a17587a3a983804375a1a47154715371a451a3514351a05154315031403184a043a7a375a1758493a07375a1a47154715371a4514351a0515431403198a0a940a375a175a07380736472a37275a154a1a471a37163714371a2714271a451a051543170314031
private theorem box27686_6_gram973_checked : box27686_6_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram971_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram973_run (by decide +kernel)

def box27686_6_gram971 : Tree 12 := .split 15 0x43a742a1a451543143a7a451543143a7a3514351a941534154a1a4719541 1 7 (-70925888456321) box27686_6_gram972 box27686_6_gram973
private theorem box27686_6_gram971_checked : box27686_6_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram970_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram971_run box27686_6_gram971_left_eq box27686_6_gram971_right_eq box27686_6_gram972_checked box27686_6_gram973_checked

private def box27686_6_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram970_right.bind (run row27686Orientation.signs 9 0x41a771a5a475a17575a154a1a471a4515431))).map Grid.toRows)
private def box27686_6_gram974_run0 : Option (Grid 12) := box27686_6_gram974_run0Rows.map Grid.ofRows
private theorem box27686_6_gram974_run0_eq : (box27686_6_gram970_right.bind (run row27686Orientation.signs 9 0x41a771a5a475a17575a154a1a471a4515431)) = box27686_6_gram974_run0 := by decide +kernel

private theorem box27686_6_gram974_run : box27686_6_gram970_right.bind (run row27686Orientation.signs 9 0x41a771a5a475a17575a154a1a471a4515431) = box27686_6_gram974_run0 :=
  box27686_6_gram974_run0_eq

def box27686_6_gram974 : Tree 12 := .close 9 0x41a771a5a475a17575a154a1a471a4515431
private theorem box27686_6_gram974_checked : box27686_6_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram970_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram974_run (by decide +kernel)

def box27686_6_gram970 : Tree 12 := .split 39 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a451543143a7a451a3515341543143a7a451a3515341543143a7a451543143a750737031 1 10 (134486167441727) box27686_6_gram971 box27686_6_gram974
private theorem box27686_6_gram970_checked : box27686_6_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram969_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram970_run box27686_6_gram970_left_eq box27686_6_gram970_right_eq box27686_6_gram971_checked box27686_6_gram974_checked

private def box27686_6_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram969_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_6_gram975_run0 : Option (Grid 12) := box27686_6_gram975_run0Rows.map Grid.ofRows
private theorem box27686_6_gram975_run0_eq : (box27686_6_gram969_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_6_gram975_run0 := by decide +kernel

private theorem box27686_6_gram975_run : box27686_6_gram969_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_6_gram975_run0 :=
  box27686_6_gram975_run0_eq

def box27686_6_gram975 : Tree 12 := .close 2 0xa1757531
private theorem box27686_6_gram975_checked : box27686_6_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram969_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram975_run (by decide +kernel)

def box27686_6_gram969 : Tree 12 := .split 23 0xa372a2713210a273a372602121303210a273a37221303210a273a3519230213032105471213075a1a47132717531 3 7 (132621962277983) box27686_6_gram970 box27686_6_gram975
private theorem box27686_6_gram969_checked : box27686_6_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram968_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram969_run box27686_6_gram969_left_eq box27686_6_gram969_right_eq box27686_6_gram970_checked box27686_6_gram975_checked

private theorem box27686_6_gram976_run : box27686_6_gram968_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram968_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram968_right

private def box27686_6_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram968_right 0 0 3 7 (132621962277983) false).map Grid.toRows)
private def box27686_6_gram976_left : Option (Grid 12) := box27686_6_gram976_leftRows.map Grid.ofRows
private theorem box27686_6_gram976_left_eq : splitChild? row27686Orientation.signs box27686_6_gram968_right 0 0 3 7 (132621962277983) false = box27686_6_gram976_left := by decide +kernel

private def box27686_6_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram968_right 0 0 3 7 (132621962277983) true).map Grid.toRows)
private def box27686_6_gram976_right : Option (Grid 12) := box27686_6_gram976_rightRows.map Grid.ofRows
private theorem box27686_6_gram976_right_eq : splitChild? row27686Orientation.signs box27686_6_gram968_right 0 0 3 7 (132621962277983) true = box27686_6_gram976_right := by decide +kernel

private theorem box27686_6_gram977_run : box27686_6_gram976_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram976_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram976_left

private def box27686_6_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram976_left 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram977_left : Option (Grid 12) := box27686_6_gram977_leftRows.map Grid.ofRows
private theorem box27686_6_gram977_left_eq : splitChild? row27686Orientation.signs box27686_6_gram976_left 0 0 1 10 (134486167441727) false = box27686_6_gram977_left := by decide +kernel

private def box27686_6_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram976_left 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram977_right : Option (Grid 12) := box27686_6_gram977_rightRows.map Grid.ofRows
private theorem box27686_6_gram977_right_eq : splitChild? row27686Orientation.signs box27686_6_gram976_left 0 0 1 10 (134486167441727) true = box27686_6_gram977_right := by decide +kernel

private theorem box27686_6_gram978_run : box27686_6_gram977_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram977_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram977_left

private def box27686_6_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram977_left 0 0 1 7 (-34860806256535) false).map Grid.toRows)
private def box27686_6_gram978_left : Option (Grid 12) := box27686_6_gram978_leftRows.map Grid.ofRows
private theorem box27686_6_gram978_left_eq : splitChild? row27686Orientation.signs box27686_6_gram977_left 0 0 1 7 (-34860806256535) false = box27686_6_gram978_left := by decide +kernel

private def box27686_6_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram977_left 0 0 1 7 (-34860806256535) true).map Grid.toRows)
private def box27686_6_gram978_right : Option (Grid 12) := box27686_6_gram978_rightRows.map Grid.ofRows
private theorem box27686_6_gram978_right_eq : splitChild? row27686Orientation.signs box27686_6_gram977_left 0 0 1 7 (-34860806256535) true = box27686_6_gram978_right := by decide +kernel

private def box27686_6_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram978_left.bind (run row27686Orientation.signs 9 0x327092307051a273507375a1a471a3717031))).map Grid.toRows)
private def box27686_6_gram979_run0 : Option (Grid 12) := box27686_6_gram979_run0Rows.map Grid.ofRows
private theorem box27686_6_gram979_run0_eq : (box27686_6_gram978_left.bind (run row27686Orientation.signs 9 0x327092307051a273507375a1a471a3717031)) = box27686_6_gram979_run0 := by decide +kernel

private theorem box27686_6_gram979_run : box27686_6_gram978_left.bind (run row27686Orientation.signs 9 0x327092307051a273507375a1a471a3717031) = box27686_6_gram979_run0 :=
  box27686_6_gram979_run0_eq

private def box27686_6_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram979_run0 0 0 3 7 (120545471188851) false).map Grid.toRows)
private def box27686_6_gram979_left : Option (Grid 12) := box27686_6_gram979_leftRows.map Grid.ofRows
private theorem box27686_6_gram979_left_eq : splitChild? row27686Orientation.signs box27686_6_gram979_run0 0 0 3 7 (120545471188851) false = box27686_6_gram979_left := by decide +kernel

private def box27686_6_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram979_run0 0 0 3 7 (120545471188851) true).map Grid.toRows)
private def box27686_6_gram979_right : Option (Grid 12) := box27686_6_gram979_rightRows.map Grid.ofRows
private theorem box27686_6_gram979_right_eq : splitChild? row27686Orientation.signs box27686_6_gram979_run0 0 0 3 7 (120545471188851) true = box27686_6_gram979_right := by decide +kernel

private def box27686_6_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram979_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270))).map Grid.toRows)
private def box27686_6_gram980_run0 : Option (Grid 12) := box27686_6_gram980_run0Rows.map Grid.ofRows
private theorem box27686_6_gram980_run0_eq : (box27686_6_gram979_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270)) = box27686_6_gram980_run0 := by decide +kernel

private theorem box27686_6_gram980_run : box27686_6_gram979_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270) = box27686_6_gram980_run0 :=
  box27686_6_gram980_run0_eq

private def box27686_6_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram980_run0 0 0 1 10 (122720377213218) false).map Grid.toRows)
private def box27686_6_gram980_left : Option (Grid 12) := box27686_6_gram980_leftRows.map Grid.ofRows
private theorem box27686_6_gram980_left_eq : splitChild? row27686Orientation.signs box27686_6_gram980_run0 0 0 1 10 (122720377213218) false = box27686_6_gram980_left := by decide +kernel

private def box27686_6_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram980_run0 0 0 1 10 (122720377213218) true).map Grid.toRows)
private def box27686_6_gram980_right : Option (Grid 12) := box27686_6_gram980_rightRows.map Grid.ofRows
private theorem box27686_6_gram980_right_eq : splitChild? row27686Orientation.signs box27686_6_gram980_run0 0 0 1 10 (122720377213218) true = box27686_6_gram980_right := by decide +kernel

private def box27686_6_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram980_left.bind (run row27686Orientation.signs 32 0x98407692967292a097537692a271602184a092a08490a980a94095402130a051954150313270978391435471537170514031983084a743a7807387a175a1a471a371a271))).map Grid.toRows)
private def box27686_6_gram981_run0 : Option (Grid 12) := box27686_6_gram981_run0Rows.map Grid.ofRows
private theorem box27686_6_gram981_run0_eq : (box27686_6_gram980_left.bind (run row27686Orientation.signs 32 0x98407692967292a097537692a271602184a092a08490a980a94095402130a051954150313270978391435471537170514031983084a743a7807387a175a1a471a371a271)) = box27686_6_gram981_run0 := by decide +kernel

private def box27686_6_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram981_run0.bind (run row27686Orientation.signs 2 0x98407692))).map Grid.toRows)
private def box27686_6_gram981_run32 : Option (Grid 12) := box27686_6_gram981_run32Rows.map Grid.ofRows
private theorem box27686_6_gram981_run32_eq : (box27686_6_gram981_run0.bind (run row27686Orientation.signs 2 0x98407692)) = box27686_6_gram981_run32 := by decide +kernel

private theorem box27686_6_gram981_run : box27686_6_gram980_left.bind (run row27686Orientation.signs 34 0x98407692967292a097537692a271602184a092a08490a980a94095402130a051954150313270978391435471537170514031983084a743a7807387a175a1a471a371a271) = box27686_6_gram981_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98407692967292a097537692a271602184a092a08490a980a94095402130a051954150313270978391435471537170514031983084a743a7807387a175a1a471a371a271 box27686_6_gram981_run0_eq (box27686_6_gram981_run32_eq)

private def box27686_6_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram981_run32 0 0 1 7 (-43877076806482) false).map Grid.toRows)
private def box27686_6_gram981_left : Option (Grid 12) := box27686_6_gram981_leftRows.map Grid.ofRows
private theorem box27686_6_gram981_left_eq : splitChild? row27686Orientation.signs box27686_6_gram981_run32 0 0 1 7 (-43877076806482) false = box27686_6_gram981_left := by decide +kernel

private def box27686_6_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram981_run32 0 0 1 7 (-43877076806482) true).map Grid.toRows)
private def box27686_6_gram981_right : Option (Grid 12) := box27686_6_gram981_rightRows.map Grid.ofRows
private theorem box27686_6_gram981_right_eq : splitChild? row27686Orientation.signs box27686_6_gram981_run32 0 0 1 7 (-43877076806482) true = box27686_6_gram981_right := by decide +kernel

private def box27686_6_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram981_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a685a0848673857398438543804376929672635287a152a1547153715271a05170519731543192315031403184a092a08490a9803270a9402130632086b943a732a7917481939783a0738073914376929672607287a175a1a471a371637153714371a271705197417031))).map Grid.toRows)
private def box27686_6_gram982_run0 : Option (Grid 12) := box27686_6_gram982_run0Rows.map Grid.ofRows
private theorem box27686_6_gram982_run0_eq : (box27686_6_gram981_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a685a0848673857398438543804376929672635287a152a1547153715271a05170519731543192315031403184a092a08490a9803270a9402130632086b943a732a7917481939783a0738073914376929672607287a175a1a471a371637153714371a271705197417031)) = box27686_6_gram982_run0 := by decide +kernel

private def box27686_6_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram982_run0.bind (run row27686Orientation.signs 26 0x7680762086b960a996b8a685a0848673857398438543804376929672635287a152a1547153715271a05170519731543192315031))).map Grid.toRows)
private def box27686_6_gram982_run32 : Option (Grid 12) := box27686_6_gram982_run32Rows.map Grid.ofRows
private theorem box27686_6_gram982_run32_eq : (box27686_6_gram982_run0.bind (run row27686Orientation.signs 26 0x7680762086b960a996b8a685a0848673857398438543804376929672635287a152a1547153715271a05170519731543192315031)) = box27686_6_gram982_run32 := by decide +kernel

private theorem box27686_6_gram982_run : box27686_6_gram981_left.bind (run row27686Orientation.signs 58 0x7680762086b960a996b8a685a0848673857398438543804376929672635287a152a1547153715271a05170519731543192315031403184a092a08490a9803270a9402130632086b943a732a7917481939783a0738073914376929672607287a175a1a471a371637153714371a271705197417031) = box27686_6_gram982_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x7680762086b960a996b8a685a0848673857398438543804376929672635287a152a1547153715271a05170519731543192315031403184a092a08490a9803270a9402130632086b943a732a7917481939783a0738073914376929672607287a175a1a471a371637153714371a271705197417031 box27686_6_gram982_run0_eq (box27686_6_gram982_run32_eq)

def box27686_6_gram982 : Tree 12 := .close 58 0x7680762086b960a996b8a685a0848673857398438543804376929672635287a152a1547153715271a05170519731543192315031403184a092a08490a9803270a9402130632086b943a732a7917481939783a0738073914376929672607287a175a1a471a371637153714371a271705197417031
private theorem box27686_6_gram982_checked : box27686_6_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram981_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram982_run (by decide +kernel)

private def box27686_6_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram981_right.bind (run row27686Orientation.signs 22 0x2186617582a386738273a3726352a27152717621213063206120321032a721a7607275a1a3716371a2717031))).map Grid.toRows)
private def box27686_6_gram983_run0 : Option (Grid 12) := box27686_6_gram983_run0Rows.map Grid.ofRows
private theorem box27686_6_gram983_run0_eq : (box27686_6_gram981_right.bind (run row27686Orientation.signs 22 0x2186617582a386738273a3726352a27152717621213063206120321032a721a7607275a1a3716371a2717031)) = box27686_6_gram983_run0 := by decide +kernel

private theorem box27686_6_gram983_run : box27686_6_gram981_right.bind (run row27686Orientation.signs 22 0x2186617582a386738273a3726352a27152717621213063206120321032a721a7607275a1a3716371a2717031) = box27686_6_gram983_run0 :=
  box27686_6_gram983_run0_eq

def box27686_6_gram983 : Tree 12 := .close 22 0x2186617582a386738273a3726352a27152717621213063206120321032a721a7607275a1a3716371a2717031
private theorem box27686_6_gram983_checked : box27686_6_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram981_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram983_run (by decide +kernel)

def box27686_6_gram981 : Tree 12 := .split 34 0x98407692967292a097537692a271602184a092a08490a980a94095402130a051954150313270978391435471537170514031983084a743a7807387a175a1a471a371a271 1 7 (-43877076806482) box27686_6_gram982 box27686_6_gram983
private theorem box27686_6_gram981_checked : box27686_6_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram980_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram981_run box27686_6_gram981_left_eq box27686_6_gram981_right_eq box27686_6_gram982_checked box27686_6_gram983_checked

private def box27686_6_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram980_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_6_gram984_run0 : Option (Grid 12) := box27686_6_gram984_run0Rows.map Grid.ofRows
private theorem box27686_6_gram984_run0_eq : (box27686_6_gram980_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271)) = box27686_6_gram984_run0 := by decide +kernel

private theorem box27686_6_gram984_run : box27686_6_gram980_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271) = box27686_6_gram984_run0 :=
  box27686_6_gram984_run0_eq

def box27686_6_gram984 : Tree 12 := .close 11 0x10a3a372321021a7a2712130321032a721a7a371a271
private theorem box27686_6_gram984_checked : box27686_6_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram980_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram984_run (by decide +kernel)

def box27686_6_gram980 : Tree 12 := .split 5 0x213032a7a37170313270 1 10 (122720377213218) box27686_6_gram981 box27686_6_gram984
private theorem box27686_6_gram980_checked : box27686_6_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram979_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram980_run box27686_6_gram980_left_eq box27686_6_gram980_right_eq box27686_6_gram981_checked box27686_6_gram984_checked

private def box27686_6_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram979_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539571954154318621762198a082a0a9402130321043a761a5a983a07380739753914387a2a37282a1a271a62182a0984021306320321043a7a3726152a2715271a051405195415431523150318230213084a743a732a780735471a3715371873175317031))).map Grid.toRows)
private def box27686_6_gram985_run0 : Option (Grid 12) := box27686_6_gram985_run0Rows.map Grid.ofRows
private theorem box27686_6_gram985_run0_eq : (box27686_6_gram979_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539571954154318621762198a082a0a9402130321043a761a5a983a07380739753914387a2a37282a1a271a62182a0984021306320321043a7a3726152a2715271a051405195415431523150318230213084a743a732a780735471a3715371873175317031)) = box27686_6_gram985_run0 := by decide +kernel

private def box27686_6_gram985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram985_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69675637597539571954154318621762198a082a0a9402130321043a761a5a983a07380739753914387a2))).map Grid.toRows)
private def box27686_6_gram985_run32 : Option (Grid 12) := box27686_6_gram985_run32Rows.map Grid.ofRows
private theorem box27686_6_gram985_run32_eq : (box27686_6_gram985_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69675637597539571954154318621762198a082a0a9402130321043a761a5a983a07380739753914387a2)) = box27686_6_gram985_run32 := by decide +kernel

private theorem box27686_6_gram985_run : box27686_6_gram979_right.bind (run row27686Orientation.signs 57 0x63b996b8b39898b69675637597539571954154318621762198a082a0a9402130321043a761a5a983a07380739753914387a2a37282a1a271a62182a0984021306320321043a7a3726152a2715271a051405195415431523150318230213084a743a732a780735471a3715371873175317031) = box27686_6_gram985_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b996b8b39898b69675637597539571954154318621762198a082a0a9402130321043a761a5a983a07380739753914387a2a37282a1a271a62182a0984021306320321043a7a3726152a2715271a051405195415431523150318230213084a743a732a780735471a3715371873175317031 box27686_6_gram985_run0_eq (box27686_6_gram985_run32_eq)

def box27686_6_gram985 : Tree 12 := .close 57 0x63b996b8b39898b69675637597539571954154318621762198a082a0a9402130321043a761a5a983a07380739753914387a2a37282a1a271a62182a0984021306320321043a7a3726152a2715271a051405195415431523150318230213084a743a732a780735471a3715371873175317031
private theorem box27686_6_gram985_checked : box27686_6_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram979_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram985_run (by decide +kernel)

def box27686_6_gram979 : Tree 12 := .split 9 0x327092307051a273507375a1a471a3717031 3 7 (120545471188851) box27686_6_gram980 box27686_6_gram985
private theorem box27686_6_gram979_checked : box27686_6_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram978_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram979_run box27686_6_gram979_left_eq box27686_6_gram979_right_eq box27686_6_gram980_checked box27686_6_gram985_checked

private def box27686_6_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram978_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_6_gram986_run0 : Option (Grid 12) := box27686_6_gram986_run0Rows.map Grid.ofRows
private theorem box27686_6_gram986_run0_eq : (box27686_6_gram978_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_6_gram986_run0 := by decide +kernel

private theorem box27686_6_gram986_run : box27686_6_gram978_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_6_gram986_run0 :=
  box27686_6_gram986_run0_eq

def box27686_6_gram986 : Tree 12 := .close 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_6_gram986_checked : box27686_6_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram978_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram986_run (by decide +kernel)

def box27686_6_gram978 : Tree 12 := .split 0 0x0 1 7 (-34860806256535) box27686_6_gram979 box27686_6_gram986
private theorem box27686_6_gram978_checked : box27686_6_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram977_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram978_run box27686_6_gram978_left_eq box27686_6_gram978_right_eq box27686_6_gram979_checked box27686_6_gram986_checked

private def box27686_6_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram977_right.bind (run row27686Orientation.signs 32 0x43a72130321032a7a372a35153412130321043a732a7a372a271a3515341213043a732a7a372a271a3515341321043a7a372213032104351213032a7a27354a1a471a351))).map Grid.toRows)
private def box27686_6_gram987_run0 : Option (Grid 12) := box27686_6_gram987_run0Rows.map Grid.ofRows
private theorem box27686_6_gram987_run0_eq : (box27686_6_gram977_right.bind (run row27686Orientation.signs 32 0x43a72130321032a7a372a35153412130321043a732a7a372a271a3515341213043a732a7a372a271a3515341321043a7a372213032104351213032a7a27354a1a471a351)) = box27686_6_gram987_run0 := by decide +kernel

private def box27686_6_gram987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram987_run0.bind (run row27686Orientation.signs 2 0x43a72130))).map Grid.toRows)
private def box27686_6_gram987_run32 : Option (Grid 12) := box27686_6_gram987_run32Rows.map Grid.ofRows
private theorem box27686_6_gram987_run32_eq : (box27686_6_gram987_run0.bind (run row27686Orientation.signs 2 0x43a72130)) = box27686_6_gram987_run32 := by decide +kernel

private theorem box27686_6_gram987_run : box27686_6_gram977_right.bind (run row27686Orientation.signs 34 0x43a72130321032a7a372a35153412130321043a732a7a372a271a3515341213043a732a7a372a271a3515341321043a7a372213032104351213032a7a27354a1a471a351) = box27686_6_gram987_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x43a72130321032a7a372a35153412130321043a732a7a372a271a3515341213043a732a7a372a271a3515341321043a7a372213032104351213032a7a27354a1a471a351 box27686_6_gram987_run0_eq (box27686_6_gram987_run32_eq)

private def box27686_6_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram987_run32 0 0 1 7 (-34860806256535) false).map Grid.toRows)
private def box27686_6_gram987_left : Option (Grid 12) := box27686_6_gram987_leftRows.map Grid.ofRows
private theorem box27686_6_gram987_left_eq : splitChild? row27686Orientation.signs box27686_6_gram987_run32 0 0 1 7 (-34860806256535) false = box27686_6_gram987_left := by decide +kernel

private def box27686_6_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram987_run32 0 0 1 7 (-34860806256535) true).map Grid.toRows)
private def box27686_6_gram987_right : Option (Grid 12) := box27686_6_gram987_rightRows.map Grid.ofRows
private theorem box27686_6_gram987_right_eq : splitChild? row27686Orientation.signs box27686_6_gram987_run32 0 0 1 7 (-34860806256535) true = box27686_6_gram987_right := by decide +kernel

private def box27686_6_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram987_left.bind (run row27686Orientation.signs 16 0x72414231432142302130321042a732a721a7a471a3714371a271403121303210))).map Grid.toRows)
private def box27686_6_gram988_run0 : Option (Grid 12) := box27686_6_gram988_run0Rows.map Grid.ofRows
private theorem box27686_6_gram988_run0_eq : (box27686_6_gram987_left.bind (run row27686Orientation.signs 16 0x72414231432142302130321042a732a721a7a471a3714371a271403121303210)) = box27686_6_gram988_run0 := by decide +kernel

private theorem box27686_6_gram988_run : box27686_6_gram987_left.bind (run row27686Orientation.signs 16 0x72414231432142302130321042a732a721a7a471a3714371a271403121303210) = box27686_6_gram988_run0 :=
  box27686_6_gram988_run0_eq

def box27686_6_gram988 : Tree 12 := .close 16 0x72414231432142302130321042a732a721a7a471a3714371a271403121303210
private theorem box27686_6_gram988_checked : box27686_6_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram987_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram988_run (by decide +kernel)

private def box27686_6_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram987_right.bind (run row27686Orientation.signs 4 0x321032a721a7a371))).map Grid.toRows)
private def box27686_6_gram989_run0 : Option (Grid 12) := box27686_6_gram989_run0Rows.map Grid.ofRows
private theorem box27686_6_gram989_run0_eq : (box27686_6_gram987_right.bind (run row27686Orientation.signs 4 0x321032a721a7a371)) = box27686_6_gram989_run0 := by decide +kernel

private theorem box27686_6_gram989_run : box27686_6_gram987_right.bind (run row27686Orientation.signs 4 0x321032a721a7a371) = box27686_6_gram989_run0 :=
  box27686_6_gram989_run0_eq

def box27686_6_gram989 : Tree 12 := .close 4 0x321032a721a7a371
private theorem box27686_6_gram989_checked : box27686_6_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram987_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram989_run (by decide +kernel)

def box27686_6_gram987 : Tree 12 := .split 34 0x43a72130321032a7a372a35153412130321043a732a7a372a271a3515341213043a732a7a372a271a3515341321043a7a372213032104351213032a7a27354a1a471a351 1 7 (-34860806256535) box27686_6_gram988 box27686_6_gram989
private theorem box27686_6_gram987_checked : box27686_6_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram977_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram987_run box27686_6_gram987_left_eq box27686_6_gram987_right_eq box27686_6_gram988_checked box27686_6_gram989_checked

def box27686_6_gram977 : Tree 12 := .split 0 0x0 1 10 (134486167441727) box27686_6_gram978 box27686_6_gram987
private theorem box27686_6_gram977_checked : box27686_6_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram976_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram977_run box27686_6_gram977_left_eq box27686_6_gram977_right_eq box27686_6_gram978_checked box27686_6_gram987_checked

private def box27686_6_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram976_right.bind (run row27686Orientation.signs 32 0x32a75043a271a3212130321043a732a7a2718271a451a3212130321032a7a3212130321032a7a2715431a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a271a3212130321032a7a372a271a32121303210a27121303210a27321303210213032a78273a3718731))).map Grid.toRows)
private def box27686_6_gram990_run0 : Option (Grid 12) := box27686_6_gram990_run0Rows.map Grid.ofRows
private theorem box27686_6_gram990_run0_eq : (box27686_6_gram976_right.bind (run row27686Orientation.signs 32 0x32a75043a271a3212130321043a732a7a2718271a451a3212130321032a7a3212130321032a7a2715431a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a271a3212130321032a7a372a271a32121303210a27121303210a27321303210213032a78273a3718731)) = box27686_6_gram990_run0 := by decide +kernel

private def box27686_6_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram990_run0.bind (run row27686Orientation.signs 25 0x32a75043a271a3212130321043a732a7a2718271a451a3212130321032a7a3212130321032a7a2715431a3212130321032a7))).map Grid.toRows)
private def box27686_6_gram990_run32 : Option (Grid 12) := box27686_6_gram990_run32Rows.map Grid.ofRows
private theorem box27686_6_gram990_run32_eq : (box27686_6_gram990_run0.bind (run row27686Orientation.signs 25 0x32a75043a271a3212130321043a732a7a2718271a451a3212130321032a7a3212130321032a7a2715431a3212130321032a7)) = box27686_6_gram990_run32 := by decide +kernel

private theorem box27686_6_gram990_run : box27686_6_gram976_right.bind (run row27686Orientation.signs 57 0x32a75043a271a3212130321043a732a7a2718271a451a3212130321032a7a3212130321032a7a2715431a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a271a3212130321032a7a372a271a32121303210a27121303210a27321303210213032a78273a3718731) = box27686_6_gram990_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x32a75043a271a3212130321043a732a7a2718271a451a3212130321032a7a3212130321032a7a2715431a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a271a3212130321032a7a372a271a32121303210a27121303210a27321303210213032a78273a3718731 box27686_6_gram990_run0_eq (box27686_6_gram990_run32_eq)

private def box27686_6_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram990_run32 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram990_left : Option (Grid 12) := box27686_6_gram990_leftRows.map Grid.ofRows
private theorem box27686_6_gram990_left_eq : splitChild? row27686Orientation.signs box27686_6_gram990_run32 0 0 1 10 (134486167441727) false = box27686_6_gram990_left := by decide +kernel

private def box27686_6_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram990_run32 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram990_right : Option (Grid 12) := box27686_6_gram990_rightRows.map Grid.ofRows
private theorem box27686_6_gram990_right_eq : splitChild? row27686Orientation.signs box27686_6_gram990_run32 0 0 1 10 (134486167441727) true = box27686_6_gram990_right := by decide +kernel

private def box27686_6_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram990_left.bind (run row27686Orientation.signs 32 0x96b898b69675975395415431862176215321432198a0a940823042302130321042a732a761a582a38073914370a2a372a032a271a4517051405154315031a621a3215321a0212130321043a732a787a3a372615275a154a152a1a271a051a9415231a32121303210))).map Grid.toRows)
private def box27686_6_gram991_run0 : Option (Grid 12) := box27686_6_gram991_run0Rows.map Grid.ofRows
private theorem box27686_6_gram991_run0_eq : (box27686_6_gram990_left.bind (run row27686Orientation.signs 32 0x96b898b69675975395415431862176215321432198a0a940823042302130321042a732a761a582a38073914370a2a372a032a271a4517051405154315031a621a3215321a0212130321043a732a787a3a372615275a154a152a1a271a051a9415231a32121303210)) = box27686_6_gram991_run0 := by decide +kernel

private def box27686_6_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram991_run0.bind (run row27686Orientation.signs 20 0x96b898b69675975395415431862176215321432198a0a940823042302130321042a732a761a582a3))).map Grid.toRows)
private def box27686_6_gram991_run32 : Option (Grid 12) := box27686_6_gram991_run32Rows.map Grid.ofRows
private theorem box27686_6_gram991_run32_eq : (box27686_6_gram991_run0.bind (run row27686Orientation.signs 20 0x96b898b69675975395415431862176215321432198a0a940823042302130321042a732a761a582a3)) = box27686_6_gram991_run32 := by decide +kernel

private theorem box27686_6_gram991_run : box27686_6_gram990_left.bind (run row27686Orientation.signs 52 0x96b898b69675975395415431862176215321432198a0a940823042302130321042a732a761a582a38073914370a2a372a032a271a4517051405154315031a621a3215321a0212130321043a732a787a3a372615275a154a152a1a271a051a9415231a32121303210) = box27686_6_gram991_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b69675975395415431862176215321432198a0a940823042302130321042a732a761a582a38073914370a2a372a032a271a4517051405154315031a621a3215321a0212130321043a732a787a3a372615275a154a152a1a271a051a9415231a32121303210 box27686_6_gram991_run0_eq (box27686_6_gram991_run32_eq)

def box27686_6_gram991 : Tree 12 := .close 52 0x96b898b69675975395415431862176215321432198a0a940823042302130321042a732a761a582a38073914370a2a372a032a271a4517051405154315031a621a3215321a0212130321043a732a787a3a372615275a154a152a1a271a051a9415231a32121303210
private theorem box27686_6_gram991_checked : box27686_6_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram990_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram991_run (by decide +kernel)

private def box27686_6_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram990_right.bind (run row27686Orientation.signs 7 0x321032a721a7a271a32121303210))).map Grid.toRows)
private def box27686_6_gram992_run0 : Option (Grid 12) := box27686_6_gram992_run0Rows.map Grid.ofRows
private theorem box27686_6_gram992_run0_eq : (box27686_6_gram990_right.bind (run row27686Orientation.signs 7 0x321032a721a7a271a32121303210)) = box27686_6_gram992_run0 := by decide +kernel

private theorem box27686_6_gram992_run : box27686_6_gram990_right.bind (run row27686Orientation.signs 7 0x321032a721a7a271a32121303210) = box27686_6_gram992_run0 :=
  box27686_6_gram992_run0_eq

def box27686_6_gram992 : Tree 12 := .close 7 0x321032a721a7a271a32121303210
private theorem box27686_6_gram992_checked : box27686_6_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram990_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram992_run (by decide +kernel)

def box27686_6_gram990 : Tree 12 := .split 57 0x32a75043a271a3212130321043a732a7a2718271a451a3212130321032a7a3212130321032a7a2715431a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a271a3212130321032a7a372a271a32121303210a27121303210a27321303210213032a78273a3718731 1 10 (134486167441727) box27686_6_gram991 box27686_6_gram992
private theorem box27686_6_gram990_checked : box27686_6_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram976_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram990_run box27686_6_gram990_left_eq box27686_6_gram990_right_eq box27686_6_gram991_checked box27686_6_gram992_checked

def box27686_6_gram976 : Tree 12 := .split 0 0x0 3 7 (132621962277983) box27686_6_gram977 box27686_6_gram990
private theorem box27686_6_gram976_checked : box27686_6_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram968_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram976_run box27686_6_gram976_left_eq box27686_6_gram976_right_eq box27686_6_gram977_checked box27686_6_gram990_checked

def box27686_6_gram968 : Tree 12 := .split 0 0x0 1 7 (-52893347356428) box27686_6_gram969 box27686_6_gram976
private theorem box27686_6_gram968_checked : box27686_6_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram967_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram968_run box27686_6_gram968_left_eq box27686_6_gram968_right_eq box27686_6_gram969_checked box27686_6_gram976_checked

private def box27686_6_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram967_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_6_gram993_run0 : Option (Grid 12) := box27686_6_gram993_run0Rows.map Grid.ofRows
private theorem box27686_6_gram993_run0_eq : (box27686_6_gram967_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_6_gram993_run0 := by decide +kernel

private theorem box27686_6_gram993_run : box27686_6_gram967_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_6_gram993_run0 :=
  box27686_6_gram993_run0_eq

def box27686_6_gram993 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_6_gram993_checked : box27686_6_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram967_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram993_run (by decide +kernel)

def box27686_6_gram967 : Tree 12 := .split 0 0x0 1 10 (158017747898744) box27686_6_gram968 box27686_6_gram993
private theorem box27686_6_gram967_checked : box27686_6_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram966_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram967_run box27686_6_gram967_left_eq box27686_6_gram967_right_eq box27686_6_gram968_checked box27686_6_gram993_checked

private def box27686_6_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram966_right.bind (run row27686Orientation.signs 4 0x731071a570937531))).map Grid.toRows)
private def box27686_6_gram994_run0 : Option (Grid 12) := box27686_6_gram994_run0Rows.map Grid.ofRows
private theorem box27686_6_gram994_run0_eq : (box27686_6_gram966_right.bind (run row27686Orientation.signs 4 0x731071a570937531)) = box27686_6_gram994_run0 := by decide +kernel

private theorem box27686_6_gram994_run : box27686_6_gram966_right.bind (run row27686Orientation.signs 4 0x731071a570937531) = box27686_6_gram994_run0 :=
  box27686_6_gram994_run0_eq

def box27686_6_gram994 : Tree 12 := .close 4 0x731071a570937531
private theorem box27686_6_gram994_checked : box27686_6_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram966_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram994_run (by decide +kernel)

def box27686_6_gram966 : Tree 12 := .split 0 0x0 3 7 (156774944456248) box27686_6_gram967 box27686_6_gram994
private theorem box27686_6_gram966_checked : box27686_6_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram964_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram966_run box27686_6_gram966_left_eq box27686_6_gram966_right_eq box27686_6_gram967_checked box27686_6_gram994_checked

def box27686_6_gram964 : Tree 12 := .split 1 0x61a5 1 7 (-88958429556213) box27686_6_gram965 box27686_6_gram966
theorem box27686_6_gram964_checked : box27686_6_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram908_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram964_run box27686_6_gram964_left_eq box27686_6_gram964_right_eq box27686_6_gram965_checked box27686_6_gram966_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
