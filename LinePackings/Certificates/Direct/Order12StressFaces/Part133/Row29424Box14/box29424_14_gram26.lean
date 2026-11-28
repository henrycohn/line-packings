module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.Bounds

/-! # Gram checks for row 29424 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram25_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_14_gram26_run0 : Option (Grid 12) := box29424_14_gram26_run0Rows.map Grid.ofRows
private theorem box29424_14_gram26_run0_eq : (box29424_14_gram25_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_14_gram26_run0 := by decide +kernel

private theorem box29424_14_gram26_run : box29424_14_gram25_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_14_gram26_run0 :=
  box29424_14_gram26_run0_eq

private def box29424_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram26_run0 0 0 2 4 (-134879941671468) false).map Grid.toRows)
private def box29424_14_gram26_left : Option (Grid 12) := box29424_14_gram26_leftRows.map Grid.ofRows
private theorem box29424_14_gram26_left_eq : splitChild? row29424Orientation.signs box29424_14_gram26_run0 0 0 2 4 (-134879941671468) false = box29424_14_gram26_left := by decide +kernel

private def box29424_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram26_run0 0 0 2 4 (-134879941671468) true).map Grid.toRows)
private def box29424_14_gram26_right : Option (Grid 12) := box29424_14_gram26_rightRows.map Grid.ofRows
private theorem box29424_14_gram26_right_eq : splitChild? row29424Orientation.signs box29424_14_gram26_run0 0 0 2 4 (-134879941671468) true = box29424_14_gram26_right := by decide +kernel

private def box29424_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram26_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_14_gram27_run0 : Option (Grid 12) := box29424_14_gram27_run0Rows.map Grid.ofRows
private theorem box29424_14_gram27_run0_eq : (box29424_14_gram26_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_14_gram27_run0 := by decide +kernel

private theorem box29424_14_gram27_run : box29424_14_gram26_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_14_gram27_run0 :=
  box29424_14_gram27_run0_eq

def box29424_14_gram27 : Tree 12 := .close 1 0x4120
private theorem box29424_14_gram27_checked : box29424_14_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram27_run (by decide +kernel)

private def box29424_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram26_right.bind (run row29424Orientation.signs 4 0x8472876484727642))).map Grid.toRows)
private def box29424_14_gram28_run0 : Option (Grid 12) := box29424_14_gram28_run0Rows.map Grid.ofRows
private theorem box29424_14_gram28_run0_eq : (box29424_14_gram26_right.bind (run row29424Orientation.signs 4 0x8472876484727642)) = box29424_14_gram28_run0 := by decide +kernel

private theorem box29424_14_gram28_run : box29424_14_gram26_right.bind (run row29424Orientation.signs 4 0x8472876484727642) = box29424_14_gram28_run0 :=
  box29424_14_gram28_run0_eq

private def box29424_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram28_run0 0 0 0 8 (151148878295691) false).map Grid.toRows)
private def box29424_14_gram28_left : Option (Grid 12) := box29424_14_gram28_leftRows.map Grid.ofRows
private theorem box29424_14_gram28_left_eq : splitChild? row29424Orientation.signs box29424_14_gram28_run0 0 0 0 8 (151148878295691) false = box29424_14_gram28_left := by decide +kernel

private def box29424_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram28_run0 0 0 0 8 (151148878295691) true).map Grid.toRows)
private def box29424_14_gram28_right : Option (Grid 12) := box29424_14_gram28_rightRows.map Grid.ofRows
private theorem box29424_14_gram28_right_eq : splitChild? row29424Orientation.signs box29424_14_gram28_run0 0 0 0 8 (151148878295691) true = box29424_14_gram28_right := by decide +kernel

private def box29424_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram28_left.bind (run row29424Orientation.signs 10 0x3270217470828740734071407082874081308420))).map Grid.toRows)
private def box29424_14_gram29_run0 : Option (Grid 12) := box29424_14_gram29_run0Rows.map Grid.ofRows
private theorem box29424_14_gram29_run0_eq : (box29424_14_gram28_left.bind (run row29424Orientation.signs 10 0x3270217470828740734071407082874081308420)) = box29424_14_gram29_run0 := by decide +kernel

private theorem box29424_14_gram29_run : box29424_14_gram28_left.bind (run row29424Orientation.signs 10 0x3270217470828740734071407082874081308420) = box29424_14_gram29_run0 :=
  box29424_14_gram29_run0_eq

private def box29424_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram29_run0 0 0 2 4 (-118916056492828) false).map Grid.toRows)
private def box29424_14_gram29_left : Option (Grid 12) := box29424_14_gram29_leftRows.map Grid.ofRows
private theorem box29424_14_gram29_left_eq : splitChild? row29424Orientation.signs box29424_14_gram29_run0 0 0 2 4 (-118916056492828) false = box29424_14_gram29_left := by decide +kernel

private def box29424_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram29_run0 0 0 2 4 (-118916056492828) true).map Grid.toRows)
private def box29424_14_gram29_right : Option (Grid 12) := box29424_14_gram29_rightRows.map Grid.ofRows
private theorem box29424_14_gram29_right_eq : splitChild? row29424Orientation.signs box29424_14_gram29_run0 0 0 2 4 (-118916056492828) true = box29424_14_gram29_right := by decide +kernel

private def box29424_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram29_left.bind (run row29424Orientation.signs 7 0x8764768286727642862181408420))).map Grid.toRows)
private def box29424_14_gram30_run0 : Option (Grid 12) := box29424_14_gram30_run0Rows.map Grid.ofRows
private theorem box29424_14_gram30_run0_eq : (box29424_14_gram29_left.bind (run row29424Orientation.signs 7 0x8764768286727642862181408420)) = box29424_14_gram30_run0 := by decide +kernel

private theorem box29424_14_gram30_run : box29424_14_gram29_left.bind (run row29424Orientation.signs 7 0x8764768286727642862181408420) = box29424_14_gram30_run0 :=
  box29424_14_gram30_run0_eq

def box29424_14_gram30 : Tree 12 := .close 7 0x8764768286727642862181408420
private theorem box29424_14_gram30_checked : box29424_14_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram30_run (by decide +kernel)

private def box29424_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram29_right.bind (run row29424Orientation.signs 23 0xa186a682a0729732913290329281976152619621978081407140a287a68461747082867284728742764232402140))).map Grid.toRows)
private def box29424_14_gram31_run0 : Option (Grid 12) := box29424_14_gram31_run0Rows.map Grid.ofRows
private theorem box29424_14_gram31_run0_eq : (box29424_14_gram29_right.bind (run row29424Orientation.signs 23 0xa186a682a0729732913290329281976152619621978081407140a287a68461747082867284728742764232402140)) = box29424_14_gram31_run0 := by decide +kernel

private theorem box29424_14_gram31_run : box29424_14_gram29_right.bind (run row29424Orientation.signs 23 0xa186a682a0729732913290329281976152619621978081407140a287a68461747082867284728742764232402140) = box29424_14_gram31_run0 :=
  box29424_14_gram31_run0_eq

private def box29424_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram31_run0 0 0 0 8 (141452121054555) false).map Grid.toRows)
private def box29424_14_gram31_left : Option (Grid 12) := box29424_14_gram31_leftRows.map Grid.ofRows
private theorem box29424_14_gram31_left_eq : splitChild? row29424Orientation.signs box29424_14_gram31_run0 0 0 0 8 (141452121054555) false = box29424_14_gram31_left := by decide +kernel

private def box29424_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram31_run0 0 0 0 8 (141452121054555) true).map Grid.toRows)
private def box29424_14_gram31_right : Option (Grid 12) := box29424_14_gram31_rightRows.map Grid.ofRows
private theorem box29424_14_gram31_right_eq : splitChild? row29424Orientation.signs box29424_14_gram31_run0 0 0 0 8 (141452121054555) true = box29424_14_gram31_right := by decide +kernel

private def box29424_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram31_left.bind (run row29424Orientation.signs 32 0x50a4a470541050a4a084a4705410a09850a4a08490439132968192819421a470a08491329281a470a084a4707140a0986174904370829132928154719421a9707140a398a0988764908370828742973291329281a9719780834081408420))).map Grid.toRows)
private def box29424_14_gram32_run0 : Option (Grid 12) := box29424_14_gram32_run0Rows.map Grid.ofRows
private theorem box29424_14_gram32_run0_eq : (box29424_14_gram31_left.bind (run row29424Orientation.signs 32 0x50a4a470541050a4a084a4705410a09850a4a08490439132968192819421a470a08491329281a470a084a4707140a0986174904370829132928154719421a9707140a398a0988764908370828742973291329281a9719780834081408420)) = box29424_14_gram32_run0 := by decide +kernel

private def box29424_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram32_run0.bind (run row29424Orientation.signs 15 0x50a4a470541050a4a084a4705410a09850a4a08490439132968192819421))).map Grid.toRows)
private def box29424_14_gram32_run32 : Option (Grid 12) := box29424_14_gram32_run32Rows.map Grid.ofRows
private theorem box29424_14_gram32_run32_eq : (box29424_14_gram32_run0.bind (run row29424Orientation.signs 15 0x50a4a470541050a4a084a4705410a09850a4a08490439132968192819421)) = box29424_14_gram32_run32 := by decide +kernel

private theorem box29424_14_gram32_run : box29424_14_gram31_left.bind (run row29424Orientation.signs 47 0x50a4a470541050a4a084a4705410a09850a4a08490439132968192819421a470a08491329281a470a084a4707140a0986174904370829132928154719421a9707140a398a0988764908370828742973291329281a9719780834081408420) = box29424_14_gram32_run32 :=
  run_from_eq row29424Orientation.signs 32 15 0x50a4a470541050a4a084a4705410a09850a4a08490439132968192819421a470a08491329281a470a084a4707140a0986174904370829132928154719421a9707140a398a0988764908370828742973291329281a9719780834081408420 box29424_14_gram32_run0_eq (box29424_14_gram32_run32_eq)

private def box29424_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram32_run32 0 0 2 4 (-110934113903508) false).map Grid.toRows)
private def box29424_14_gram32_left : Option (Grid 12) := box29424_14_gram32_leftRows.map Grid.ofRows
private theorem box29424_14_gram32_left_eq : splitChild? row29424Orientation.signs box29424_14_gram32_run32 0 0 2 4 (-110934113903508) false = box29424_14_gram32_left := by decide +kernel

private def box29424_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram32_run32 0 0 2 4 (-110934113903508) true).map Grid.toRows)
private def box29424_14_gram32_right : Option (Grid 12) := box29424_14_gram32_rightRows.map Grid.ofRows
private theorem box29424_14_gram32_right_eq : splitChild? row29424Orientation.signs box29424_14_gram32_run32 0 0 2 4 (-110934113903508) true = box29424_14_gram32_right := by decide +kernel

private def box29424_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram32_left.bind (run row29424Orientation.signs 26 0x61b565a3a37073406340a687a087b196617487647082608296728672847287427642604297329132968192813240814021408420))).map Grid.toRows)
private def box29424_14_gram33_run0 : Option (Grid 12) := box29424_14_gram33_run0Rows.map Grid.ofRows
private theorem box29424_14_gram33_run0_eq : (box29424_14_gram32_left.bind (run row29424Orientation.signs 26 0x61b565a3a37073406340a687a087b196617487647082608296728672847287427642604297329132968192813240814021408420)) = box29424_14_gram33_run0 := by decide +kernel

private theorem box29424_14_gram33_run : box29424_14_gram32_left.bind (run row29424Orientation.signs 26 0x61b565a3a37073406340a687a087b196617487647082608296728672847287427642604297329132968192813240814021408420) = box29424_14_gram33_run0 :=
  box29424_14_gram33_run0_eq

def box29424_14_gram33 : Tree 12 := .close 26 0x61b565a3a37073406340a687a087b196617487647082608296728672847287427642604297329132968192813240814021408420
private theorem box29424_14_gram33_checked : box29424_14_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram33_run (by decide +kernel)

private def box29424_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram32_right.bind (run row29424Orientation.signs 32 0xa185a16585a4657485b375b365b375a3a653b39265b192b1b891b2919281b861b361b26154216321a670a470a3708540a098b196b1a552a450a4a0846174ba73b763904391329681928196218621942154216321a470a37083407340814071408320a098a287b396a18652a4a684a284a08461749043708286728472b76287427642604291329281523160319621862194216321324021405410))).map Grid.toRows)
private def box29424_14_gram34_run0 : Option (Grid 12) := box29424_14_gram34_run0Rows.map Grid.ofRows
private theorem box29424_14_gram34_run0_eq : (box29424_14_gram32_right.bind (run row29424Orientation.signs 32 0xa185a16585a4657485b375b365b375a3a653b39265b192b1b891b2919281b861b361b26154216321a670a470a3708540a098b196b1a552a450a4a0846174ba73b763904391329681928196218621942154216321a470a37083407340814071408320a098a287b396a18652a4a684a284a08461749043708286728472b76287427642604291329281523160319621862194216321324021405410)) = box29424_14_gram34_run0 := by decide +kernel

private def box29424_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram34_run0.bind (run row29424Orientation.signs 32 0xa185a16585a4657485b375b365b375a3a653b39265b192b1b891b2919281b861b361b26154216321a670a470a3708540a098b196b1a552a450a4a0846174ba73b763904391329681928196218621942154216321a470a3708340))).map Grid.toRows)
private def box29424_14_gram34_run32 : Option (Grid 12) := box29424_14_gram34_run32Rows.map Grid.ofRows
private theorem box29424_14_gram34_run32_eq : (box29424_14_gram34_run0.bind (run row29424Orientation.signs 32 0xa185a16585a4657485b375b365b375a3a653b39265b192b1b891b2919281b861b361b26154216321a670a470a3708540a098b196b1a552a450a4a0846174ba73b763904391329681928196218621942154216321a470a3708340)) = box29424_14_gram34_run32 := by decide +kernel

private def box29424_14_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram34_run32.bind (run row29424Orientation.signs 13 0xa185a16585a4657485b375b365b375a3a653b39265b192b1b891))).map Grid.toRows)
private def box29424_14_gram34_run64 : Option (Grid 12) := box29424_14_gram34_run64Rows.map Grid.ofRows
private theorem box29424_14_gram34_run64_eq : (box29424_14_gram34_run32.bind (run row29424Orientation.signs 13 0xa185a16585a4657485b375b365b375a3a653b39265b192b1b891)) = box29424_14_gram34_run64 := by decide +kernel

private theorem box29424_14_gram34_run : box29424_14_gram32_right.bind (run row29424Orientation.signs 77 0xa185a16585a4657485b375b365b375a3a653b39265b192b1b891b2919281b861b361b26154216321a670a470a3708540a098b196b1a552a450a4a0846174ba73b763904391329681928196218621942154216321a470a37083407340814071408320a098a287b396a18652a4a684a284a08461749043708286728472b76287427642604291329281523160319621862194216321324021405410) = box29424_14_gram34_run64 :=
  run_from_eq row29424Orientation.signs 32 45 0xa185a16585a4657485b375b365b375a3a653b39265b192b1b891b2919281b861b361b26154216321a670a470a3708540a098b196b1a552a450a4a0846174ba73b763904391329681928196218621942154216321a470a37083407340814071408320a098a287b396a18652a4a684a284a08461749043708286728472b76287427642604291329281523160319621862194216321324021405410 box29424_14_gram34_run0_eq (run_from_eq row29424Orientation.signs 32 13 0xa185a16585a4657485b375b365b375a3a653b39265b192b1b891b2919281b861b361b26154216321a670a470a3708540a098b196b1a552a450a4a0846174ba73b763904391329681928196218621942154216321a470a3708340 box29424_14_gram34_run32_eq (box29424_14_gram34_run64_eq))

def box29424_14_gram34 : Tree 12 := .close 77 0xa185a16585a4657485b375b365b375a3a653b39265b192b1b891b2919281b861b361b26154216321a670a470a3708540a098b196b1a552a450a4a0846174ba73b763904391329681928196218621942154216321a470a37083407340814071408320a098a287b396a18652a4a684a284a08461749043708286728472b76287427642604291329281523160319621862194216321324021405410
private theorem box29424_14_gram34_checked : box29424_14_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram34_run (by decide +kernel)

def box29424_14_gram32 : Tree 12 := .split 47 0x50a4a470541050a4a084a4705410a09850a4a08490439132968192819421a470a08491329281a470a084a4707140a0986174904370829132928154719421a9707140a398a0988764908370828742973291329281a9719780834081408420 2 4 (-110934113903508) box29424_14_gram33 box29424_14_gram34
private theorem box29424_14_gram32_checked : box29424_14_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram32_run box29424_14_gram32_left_eq box29424_14_gram32_right_eq box29424_14_gram33_checked box29424_14_gram34_checked

private def box29424_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram31_right.bind (run row29424Orientation.signs 18 0xa470a084a470a098a970a398a098904394219780a970a098904370829481978083408140))).map Grid.toRows)
private def box29424_14_gram35_run0 : Option (Grid 12) := box29424_14_gram35_run0Rows.map Grid.ofRows
private theorem box29424_14_gram35_run0_eq : (box29424_14_gram31_right.bind (run row29424Orientation.signs 18 0xa470a084a470a098a970a398a098904394219780a970a098904370829481978083408140)) = box29424_14_gram35_run0 := by decide +kernel

private theorem box29424_14_gram35_run : box29424_14_gram31_right.bind (run row29424Orientation.signs 18 0xa470a084a470a098a970a398a098904394219780a970a098904370829481978083408140) = box29424_14_gram35_run0 :=
  box29424_14_gram35_run0_eq

private def box29424_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram35_run0 0 0 2 4 (-110934113903508) false).map Grid.toRows)
private def box29424_14_gram35_left : Option (Grid 12) := box29424_14_gram35_leftRows.map Grid.ofRows
private theorem box29424_14_gram35_left_eq : splitChild? row29424Orientation.signs box29424_14_gram35_run0 0 0 2 4 (-110934113903508) false = box29424_14_gram35_left := by decide +kernel

private def box29424_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram35_run0 0 0 2 4 (-110934113903508) true).map Grid.toRows)
private def box29424_14_gram35_right : Option (Grid 12) := box29424_14_gram35_rightRows.map Grid.ofRows
private theorem box29424_14_gram35_right_eq : splitChild? row29424Orientation.signs box29424_14_gram35_run0 0 0 2 4 (-110934113903508) true = box29424_14_gram35_right := by decide +kernel

private def box29424_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram35_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba639132968192816321a670a370734063408140a098b396a186a684a08461746074708296728672847271628742764260429732913290329681928163213240814021408420))).map Grid.toRows)
private def box29424_14_gram36_run0 : Option (Grid 12) := box29424_14_gram36_run0Rows.map Grid.ofRows
private theorem box29424_14_gram36_run0_eq : (box29424_14_gram35_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba639132968192816321a670a370734063408140a098b396a186a684a08461746074708296728672847271628742764260429732913290329681928163213240814021408420)) = box29424_14_gram36_run0 := by decide +kernel

private def box29424_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram36_run0.bind (run row29424Orientation.signs 5 0x91b6b1a5ba6391329681))).map Grid.toRows)
private def box29424_14_gram36_run32 : Option (Grid 12) := box29424_14_gram36_run32Rows.map Grid.ofRows
private theorem box29424_14_gram36_run32_eq : (box29424_14_gram36_run0.bind (run row29424Orientation.signs 5 0x91b6b1a5ba6391329681)) = box29424_14_gram36_run32 := by decide +kernel

private theorem box29424_14_gram36_run : box29424_14_gram35_left.bind (run row29424Orientation.signs 37 0x91b6b1a5ba639132968192816321a670a370734063408140a098b396a186a684a08461746074708296728672847271628742764260429732913290329681928163213240814021408420) = box29424_14_gram36_run32 :=
  run_from_eq row29424Orientation.signs 32 5 0x91b6b1a5ba639132968192816321a670a370734063408140a098b396a186a684a08461746074708296728672847271628742764260429732913290329681928163213240814021408420 box29424_14_gram36_run0_eq (box29424_14_gram36_run32_eq)

def box29424_14_gram36 : Tree 12 := .close 37 0x91b6b1a5ba639132968192816321a670a370734063408140a098b396a186a684a08461746074708296728672847271628742764260429732913290329681928163213240814021408420
private theorem box29424_14_gram36_checked : box29424_14_gram36.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram36_run (by decide +kernel)

private def box29424_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram35_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763b39291329281b261a398b196a186b1a5ba73b76396816321a970a670a37073408320a098b396a186a084a6746174904370828672b7628742764260429732913290329681928186219421632160213240814021408420))).map Grid.toRows)
private def box29424_14_gram37_run0 : Option (Grid 12) := box29424_14_gram37_run0Rows.map Grid.ofRows
private theorem box29424_14_gram37_run0_eq : (box29424_14_gram35_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763b39291329281b261a398b196a186b1a5ba73b76396816321a970a670a37073408320a098b396a186a084a6746174904370828672b7628742764260429732913290329681928186219421632160213240814021408420)) = box29424_14_gram37_run0 := by decide +kernel

private def box29424_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram37_run0.bind (run row29424Orientation.signs 15 0x91b6b1a5ba73b763b39291329281b261a398b196a186b1a5ba73b7639681))).map Grid.toRows)
private def box29424_14_gram37_run32 : Option (Grid 12) := box29424_14_gram37_run32Rows.map Grid.ofRows
private theorem box29424_14_gram37_run32_eq : (box29424_14_gram37_run0.bind (run row29424Orientation.signs 15 0x91b6b1a5ba73b763b39291329281b261a398b196a186b1a5ba73b7639681)) = box29424_14_gram37_run32 := by decide +kernel

private theorem box29424_14_gram37_run : box29424_14_gram35_right.bind (run row29424Orientation.signs 47 0x91b6b1a5ba73b763b39291329281b261a398b196a186b1a5ba73b76396816321a970a670a37073408320a098b396a186a084a6746174904370828672b7628742764260429732913290329681928186219421632160213240814021408420) = box29424_14_gram37_run32 :=
  run_from_eq row29424Orientation.signs 32 15 0x91b6b1a5ba73b763b39291329281b261a398b196a186b1a5ba73b76396816321a970a670a37073408320a098b396a186a084a6746174904370828672b7628742764260429732913290329681928186219421632160213240814021408420 box29424_14_gram37_run0_eq (box29424_14_gram37_run32_eq)

def box29424_14_gram37 : Tree 12 := .close 47 0x91b6b1a5ba73b763b39291329281b261a398b196a186b1a5ba73b76396816321a970a670a37073408320a098b396a186a084a6746174904370828672b7628742764260429732913290329681928186219421632160213240814021408420
private theorem box29424_14_gram37_checked : box29424_14_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram37_run (by decide +kernel)

def box29424_14_gram35 : Tree 12 := .split 18 0xa470a084a470a098a970a398a098904394219780a970a098904370829481978083408140 2 4 (-110934113903508) box29424_14_gram36 box29424_14_gram37
private theorem box29424_14_gram35_checked : box29424_14_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram35_run box29424_14_gram35_left_eq box29424_14_gram35_right_eq box29424_14_gram36_checked box29424_14_gram37_checked

def box29424_14_gram31 : Tree 12 := .split 23 0xa186a682a0729732913290329281976152619621978081407140a287a68461747082867284728742764232402140 0 8 (141452121054555) box29424_14_gram32 box29424_14_gram35
private theorem box29424_14_gram31_checked : box29424_14_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram31_run box29424_14_gram31_left_eq box29424_14_gram31_right_eq box29424_14_gram32_checked box29424_14_gram35_checked

def box29424_14_gram29 : Tree 12 := .split 10 0x3270217470828740734071407082874081308420 2 4 (-118916056492828) box29424_14_gram30 box29424_14_gram31
private theorem box29424_14_gram29_checked : box29424_14_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram29_run box29424_14_gram29_left_eq box29424_14_gram29_right_eq box29424_14_gram30_checked box29424_14_gram31_checked

private def box29424_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram28_right.bind (run row29424Orientation.signs 6 0x217473407140708287408130))).map Grid.toRows)
private def box29424_14_gram38_run0 : Option (Grid 12) := box29424_14_gram38_run0Rows.map Grid.ofRows
private theorem box29424_14_gram38_run0_eq : (box29424_14_gram28_right.bind (run row29424Orientation.signs 6 0x217473407140708287408130)) = box29424_14_gram38_run0 := by decide +kernel

private theorem box29424_14_gram38_run : box29424_14_gram28_right.bind (run row29424Orientation.signs 6 0x217473407140708287408130) = box29424_14_gram38_run0 :=
  box29424_14_gram38_run0_eq

private def box29424_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram38_run0 0 0 2 4 (-118916056492828) false).map Grid.toRows)
private def box29424_14_gram38_left : Option (Grid 12) := box29424_14_gram38_leftRows.map Grid.ofRows
private theorem box29424_14_gram38_left_eq : splitChild? row29424Orientation.signs box29424_14_gram38_run0 0 0 2 4 (-118916056492828) false = box29424_14_gram38_left := by decide +kernel

private def box29424_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram38_run0 0 0 2 4 (-118916056492828) true).map Grid.toRows)
private def box29424_14_gram38_right : Option (Grid 12) := box29424_14_gram38_rightRows.map Grid.ofRows
private theorem box29424_14_gram38_right_eq : splitChild? row29424Orientation.signs box29424_14_gram38_run0 0 0 2 4 (-118916056492828) true = box29424_14_gram38_right := by decide +kernel

private def box29424_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram38_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba8461749132b8919281b861a198b496a1b5b1a5ba73ba63b76396819421a970a470a37097a8a398a198a098b396b196b7627162a9329732913290329681928186216321a670a370327073406340a098a087a386a68490439782a682a07260727062913290329481928132708340814083206310a287617421748764867284726072716287427642604232408420))).map Grid.toRows)
private def box29424_14_gram39_run0 : Option (Grid 12) := box29424_14_gram39_run0Rows.map Grid.ofRows
private theorem box29424_14_gram39_run0_eq : (box29424_14_gram38_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba8461749132b8919281b861a198b496a1b5b1a5ba73ba63b76396819421a970a470a37097a8a398a198a098b396b196b7627162a9329732913290329681928186216321a670a370327073406340a098a087a386a68490439782a682a07260727062913290329481928132708340814083206310a287617421748764867284726072716287427642604232408420)) = box29424_14_gram39_run0 := by decide +kernel

private def box29424_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram39_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba8461749132b8919281b861a198b496a1b5b1a5ba73ba63b76396819421a970a470a37097a8a398a198a098b396b196b7627162a9329732913290329681928186216321a670a370327073406340))).map Grid.toRows)
private def box29424_14_gram39_run32 : Option (Grid 12) := box29424_14_gram39_run32Rows.map Grid.ofRows
private theorem box29424_14_gram39_run32_eq : (box29424_14_gram39_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba8461749132b8919281b861a198b496a1b5b1a5ba73ba63b76396819421a970a470a37097a8a398a198a098b396b196b7627162a9329732913290329681928186216321a670a370327073406340)) = box29424_14_gram39_run32 := by decide +kernel

private def box29424_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram39_run32.bind (run row29424Orientation.signs 9 0x91b6b1a5ba8461749132b8919281b861a198))).map Grid.toRows)
private def box29424_14_gram39_run64 : Option (Grid 12) := box29424_14_gram39_run64Rows.map Grid.ofRows
private theorem box29424_14_gram39_run64_eq : (box29424_14_gram39_run32.bind (run row29424Orientation.signs 9 0x91b6b1a5ba8461749132b8919281b861a198)) = box29424_14_gram39_run64 := by decide +kernel

private theorem box29424_14_gram39_run : box29424_14_gram38_left.bind (run row29424Orientation.signs 73 0x91b6b1a5ba8461749132b8919281b861a198b496a1b5b1a5ba73ba63b76396819421a970a470a37097a8a398a198a098b396b196b7627162a9329732913290329681928186216321a670a370327073406340a098a087a386a68490439782a682a07260727062913290329481928132708340814083206310a287617421748764867284726072716287427642604232408420) = box29424_14_gram39_run64 :=
  run_from_eq row29424Orientation.signs 32 41 0x91b6b1a5ba8461749132b8919281b861a198b496a1b5b1a5ba73ba63b76396819421a970a470a37097a8a398a198a098b396b196b7627162a9329732913290329681928186216321a670a370327073406340a098a087a386a68490439782a682a07260727062913290329481928132708340814083206310a287617421748764867284726072716287427642604232408420 box29424_14_gram39_run0_eq (run_from_eq row29424Orientation.signs 32 9 0x91b6b1a5ba8461749132b8919281b861a198b496a1b5b1a5ba73ba63b76396819421a970a470a37097a8a398a198a098b396b196b7627162a9329732913290329681928186216321a670a370327073406340 box29424_14_gram39_run32_eq (box29424_14_gram39_run64_eq))

def box29424_14_gram39 : Tree 12 := .close 73 0x91b6b1a5ba8461749132b8919281b861a198b496a1b5b1a5ba73ba63b76396819421a970a470a37097a8a398a198a098b396b196b7627162a9329732913290329681928186216321a670a370327073406340a098a087a386a68490439782a682a07260727062913290329481928132708340814083206310a287617421748764867284726072716287427642604232408420
private theorem box29424_14_gram39_checked : box29424_14_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram39_run (by decide +kernel)

private def box29424_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram38_right.bind (run row29424Orientation.signs 11 0x97613240617497828472874276429681324181402140))).map Grid.toRows)
private def box29424_14_gram40_run0 : Option (Grid 12) := box29424_14_gram40_run0Rows.map Grid.ofRows
private theorem box29424_14_gram40_run0_eq : (box29424_14_gram38_right.bind (run row29424Orientation.signs 11 0x97613240617497828472874276429681324181402140)) = box29424_14_gram40_run0 := by decide +kernel

private theorem box29424_14_gram40_run : box29424_14_gram38_right.bind (run row29424Orientation.signs 11 0x97613240617497828472874276429681324181402140) = box29424_14_gram40_run0 :=
  box29424_14_gram40_run0_eq

private def box29424_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram40_run0 0 0 0 8 (160845635536827) false).map Grid.toRows)
private def box29424_14_gram40_left : Option (Grid 12) := box29424_14_gram40_leftRows.map Grid.ofRows
private theorem box29424_14_gram40_left_eq : splitChild? row29424Orientation.signs box29424_14_gram40_run0 0 0 0 8 (160845635536827) false = box29424_14_gram40_left := by decide +kernel

private def box29424_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram40_run0 0 0 0 8 (160845635536827) true).map Grid.toRows)
private def box29424_14_gram40_right : Option (Grid 12) := box29424_14_gram40_rightRows.map Grid.ofRows
private theorem box29424_14_gram40_right_eq : splitChild? row29424Orientation.signs box29424_14_gram40_run0 0 0 0 8 (160845635536827) true = box29424_14_gram40_right := by decide +kernel

private def box29424_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram40_left.bind (run row29424Orientation.signs 32 0xa470a084a470a084a470a084a970a470a098a0849043973292819421a47091329281a09891329281a4715261a970a0986174a0729732913290329281734071408130a28770828742913292818340814084208320))).map Grid.toRows)
private def box29424_14_gram41_run0 : Option (Grid 12) := box29424_14_gram41_run0Rows.map Grid.ofRows
private theorem box29424_14_gram41_run0_eq : (box29424_14_gram40_left.bind (run row29424Orientation.signs 32 0xa470a084a470a084a470a084a970a470a098a0849043973292819421a47091329281a09891329281a4715261a970a0986174a0729732913290329281734071408130a28770828742913292818340814084208320)) = box29424_14_gram41_run0 := by decide +kernel

private def box29424_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram41_run0.bind (run row29424Orientation.signs 10 0xa470a084a470a084a470a084a970a470a098a084))).map Grid.toRows)
private def box29424_14_gram41_run32 : Option (Grid 12) := box29424_14_gram41_run32Rows.map Grid.ofRows
private theorem box29424_14_gram41_run32_eq : (box29424_14_gram41_run0.bind (run row29424Orientation.signs 10 0xa470a084a470a084a470a084a970a470a098a084)) = box29424_14_gram41_run32 := by decide +kernel

private theorem box29424_14_gram41_run : box29424_14_gram40_left.bind (run row29424Orientation.signs 42 0xa470a084a470a084a470a084a970a470a098a0849043973292819421a47091329281a09891329281a4715261a970a0986174a0729732913290329281734071408130a28770828742913292818340814084208320) = box29424_14_gram41_run32 :=
  run_from_eq row29424Orientation.signs 32 10 0xa470a084a470a084a470a084a970a470a098a0849043973292819421a47091329281a09891329281a4715261a970a0986174a0729732913290329281734071408130a28770828742913292818340814084208320 box29424_14_gram41_run0_eq (box29424_14_gram41_run32_eq)

private def box29424_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram41_run32 0 0 2 4 (-110934113903508) false).map Grid.toRows)
private def box29424_14_gram41_left : Option (Grid 12) := box29424_14_gram41_leftRows.map Grid.ofRows
private theorem box29424_14_gram41_left_eq : splitChild? row29424Orientation.signs box29424_14_gram41_run32 0 0 2 4 (-110934113903508) false = box29424_14_gram41_left := by decide +kernel

private def box29424_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram41_run32 0 0 2 4 (-110934113903508) true).map Grid.toRows)
private def box29424_14_gram41_right : Option (Grid 12) := box29424_14_gram41_rightRows.map Grid.ofRows
private theorem box29424_14_gram41_right_eq : splitChild? row29424Orientation.signs box29424_14_gram41_run32 0 0 2 4 (-110934113903508) true = box29424_14_gram41_right := by decide +kernel

private def box29424_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram41_left.bind (run row29424Orientation.signs 32 0x71b5b7a5b1a5ba8475b3b7a375a3b763b392b8919281b861b261ba51a470a370a398a198a098b496b196a1b5b1a56174ba639043967271629732913290329681928194216321a970a670a370834081408320a398a098b396b196a186a684a084a67461746074904396728672847271627642604297329132968186219421632183403240814021408420))).map Grid.toRows)
private def box29424_14_gram42_run0 : Option (Grid 12) := box29424_14_gram42_run0Rows.map Grid.ofRows
private theorem box29424_14_gram42_run0_eq : (box29424_14_gram41_left.bind (run row29424Orientation.signs 32 0x71b5b7a5b1a5ba8475b3b7a375a3b763b392b8919281b861b261ba51a470a370a398a198a098b496b196a1b5b1a56174ba639043967271629732913290329681928194216321a970a670a370834081408320a398a098b396b196a186a684a084a67461746074904396728672847271627642604297329132968186219421632183403240814021408420)) = box29424_14_gram42_run0 := by decide +kernel

private def box29424_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram42_run0.bind (run row29424Orientation.signs 32 0x71b5b7a5b1a5ba8475b3b7a375a3b763b392b8919281b861b261ba51a470a370a398a198a098b496b196a1b5b1a56174ba639043967271629732913290329681928194216321a970a670))).map Grid.toRows)
private def box29424_14_gram42_run32 : Option (Grid 12) := box29424_14_gram42_run32Rows.map Grid.ofRows
private theorem box29424_14_gram42_run32_eq : (box29424_14_gram42_run0.bind (run row29424Orientation.signs 32 0x71b5b7a5b1a5ba8475b3b7a375a3b763b392b8919281b861b261ba51a470a370a398a198a098b496b196a1b5b1a56174ba639043967271629732913290329681928194216321a970a670)) = box29424_14_gram42_run32 := by decide +kernel

private def box29424_14_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram42_run32.bind (run row29424Orientation.signs 5 0x71b5b7a5b1a5ba8475b3))).map Grid.toRows)
private def box29424_14_gram42_run64 : Option (Grid 12) := box29424_14_gram42_run64Rows.map Grid.ofRows
private theorem box29424_14_gram42_run64_eq : (box29424_14_gram42_run32.bind (run row29424Orientation.signs 5 0x71b5b7a5b1a5ba8475b3)) = box29424_14_gram42_run64 := by decide +kernel

private theorem box29424_14_gram42_run : box29424_14_gram41_left.bind (run row29424Orientation.signs 69 0x71b5b7a5b1a5ba8475b3b7a375a3b763b392b8919281b861b261ba51a470a370a398a198a098b496b196a1b5b1a56174ba639043967271629732913290329681928194216321a970a670a370834081408320a398a098b396b196a186a684a084a67461746074904396728672847271627642604297329132968186219421632183403240814021408420) = box29424_14_gram42_run64 :=
  run_from_eq row29424Orientation.signs 32 37 0x71b5b7a5b1a5ba8475b3b7a375a3b763b392b8919281b861b261ba51a470a370a398a198a098b496b196a1b5b1a56174ba639043967271629732913290329681928194216321a970a670a370834081408320a398a098b396b196a186a684a084a67461746074904396728672847271627642604297329132968186219421632183403240814021408420 box29424_14_gram42_run0_eq (run_from_eq row29424Orientation.signs 32 5 0x71b5b7a5b1a5ba8475b3b7a375a3b763b392b8919281b861b261ba51a470a370a398a198a098b496b196a1b5b1a56174ba639043967271629732913290329681928194216321a970a670 box29424_14_gram42_run32_eq (box29424_14_gram42_run64_eq))

def box29424_14_gram42 : Tree 12 := .close 69 0x71b5b7a5b1a5ba8475b3b7a375a3b763b392b8919281b861b261ba51a470a370a398a198a098b496b196a1b5b1a56174ba639043967271629732913290329681928194216321a970a670a370834081408320a398a098b396b196a186a684a084a67461746074904396728672847271627642604297329132968186219421632183403240814021408420
private theorem box29424_14_gram42_checked : box29424_14_gram42.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram42_run (by decide +kernel)

private def box29424_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram41_right.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba53b392b192b7629132b2919281b361a361b261ba51a6516321a67065b9a398a198a098b196a1b5b1a5a0846174ba73b763904391329681928196218621952194216321a970a470a370734071408320a398a098b396b196a186a684a084a674617490437062764260429732913290329681928152316031962186219421632183403240814021408420))).map Grid.toRows)
private def box29424_14_gram43_run0 : Option (Grid 12) := box29424_14_gram43_run0Rows.map Grid.ofRows
private theorem box29424_14_gram43_run0_eq : (box29424_14_gram41_right.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba53b392b192b7629132b2919281b361a361b261ba51a6516321a67065b9a398a198a098b196a1b5b1a5a0846174ba73b763904391329681928196218621952194216321a970a470a370734071408320a398a098b396b196a186a684a084a674617490437062764260429732913290329681928152316031962186219421632183403240814021408420)) = box29424_14_gram43_run0 := by decide +kernel

private def box29424_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram43_run0.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba53b392b192b7629132b2919281b361a361b261ba51a6516321a67065b9a398a198a098b196a1b5b1a5a0846174ba73b763904391329681928196218621952194216321a970a470a370))).map Grid.toRows)
private def box29424_14_gram43_run32 : Option (Grid 12) := box29424_14_gram43_run32Rows.map Grid.ofRows
private theorem box29424_14_gram43_run32_eq : (box29424_14_gram43_run0.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba53b392b192b7629132b2919281b361a361b261ba51a6516321a67065b9a398a198a098b196a1b5b1a5a0846174ba73b763904391329681928196218621952194216321a970a470a370)) = box29424_14_gram43_run32 := by decide +kernel

private def box29424_14_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram43_run32.bind (run row29424Orientation.signs 9 0xb17575b3b7a375a3ba53b392b192b7629132))).map Grid.toRows)
private def box29424_14_gram43_run64 : Option (Grid 12) := box29424_14_gram43_run64Rows.map Grid.ofRows
private theorem box29424_14_gram43_run64_eq : (box29424_14_gram43_run32.bind (run row29424Orientation.signs 9 0xb17575b3b7a375a3ba53b392b192b7629132)) = box29424_14_gram43_run64 := by decide +kernel

private theorem box29424_14_gram43_run : box29424_14_gram41_right.bind (run row29424Orientation.signs 73 0xb17575b3b7a375a3ba53b392b192b7629132b2919281b361a361b261ba51a6516321a67065b9a398a198a098b196a1b5b1a5a0846174ba73b763904391329681928196218621952194216321a970a470a370734071408320a398a098b396b196a186a684a084a674617490437062764260429732913290329681928152316031962186219421632183403240814021408420) = box29424_14_gram43_run64 :=
  run_from_eq row29424Orientation.signs 32 41 0xb17575b3b7a375a3ba53b392b192b7629132b2919281b361a361b261ba51a6516321a67065b9a398a198a098b196a1b5b1a5a0846174ba73b763904391329681928196218621952194216321a970a470a370734071408320a398a098b396b196a186a684a084a674617490437062764260429732913290329681928152316031962186219421632183403240814021408420 box29424_14_gram43_run0_eq (run_from_eq row29424Orientation.signs 32 9 0xb17575b3b7a375a3ba53b392b192b7629132b2919281b361a361b261ba51a6516321a67065b9a398a198a098b196a1b5b1a5a0846174ba73b763904391329681928196218621952194216321a970a470a370 box29424_14_gram43_run32_eq (box29424_14_gram43_run64_eq))

def box29424_14_gram43 : Tree 12 := .close 73 0xb17575b3b7a375a3ba53b392b192b7629132b2919281b361a361b261ba51a6516321a67065b9a398a198a098b196a1b5b1a5a0846174ba73b763904391329681928196218621952194216321a970a470a370734071408320a398a098b396b196a186a684a084a674617490437062764260429732913290329681928152316031962186219421632183403240814021408420
private theorem box29424_14_gram43_checked : box29424_14_gram43.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram43_run (by decide +kernel)

def box29424_14_gram41 : Tree 12 := .split 42 0xa470a084a470a084a470a084a970a470a098a0849043973292819421a47091329281a09891329281a4715261a970a0986174a0729732913290329281734071408130a28770828742913292818340814084208320 2 4 (-110934113903508) box29424_14_gram42 box29424_14_gram43
private theorem box29424_14_gram41_checked : box29424_14_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram41_run box29424_14_gram41_left_eq box29424_14_gram41_right_eq box29424_14_gram42_checked box29424_14_gram43_checked

private def box29424_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram40_right.bind (run row29424Orientation.signs 9 0x91329281a287874291329281813084208320))).map Grid.toRows)
private def box29424_14_gram44_run0 : Option (Grid 12) := box29424_14_gram44_run0Rows.map Grid.ofRows
private theorem box29424_14_gram44_run0_eq : (box29424_14_gram40_right.bind (run row29424Orientation.signs 9 0x91329281a287874291329281813084208320)) = box29424_14_gram44_run0 := by decide +kernel

private theorem box29424_14_gram44_run : box29424_14_gram40_right.bind (run row29424Orientation.signs 9 0x91329281a287874291329281813084208320) = box29424_14_gram44_run0 :=
  box29424_14_gram44_run0_eq

private def box29424_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram44_run0 0 0 2 4 (-110934113903508) false).map Grid.toRows)
private def box29424_14_gram44_left : Option (Grid 12) := box29424_14_gram44_leftRows.map Grid.ofRows
private theorem box29424_14_gram44_left_eq : splitChild? row29424Orientation.signs box29424_14_gram44_run0 0 0 2 4 (-110934113903508) false = box29424_14_gram44_left := by decide +kernel

private def box29424_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram44_run0 0 0 2 4 (-110934113903508) true).map Grid.toRows)
private def box29424_14_gram44_right : Option (Grid 12) := box29424_14_gram44_rightRows.map Grid.ofRows
private theorem box29424_14_gram44_right_eq : splitChild? row29424Orientation.signs box29424_14_gram44_run0 0 0 2 4 (-110934113903508) true = box29424_14_gram44_right := by decide +kernel

private def box29424_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram44_left.bind (run row29424Orientation.signs 32 0xba62a6b1a2b1b2a1a681a281ba61b261ba51a670a198b196a1b5b1a5a084ba73b76396816321a970a470a370a398a198a098a087b396b196617490439672a07271629732913296819281a97194216321734071408320a2876174a6827082867271628742764260429732913292813240814021408420))).map Grid.toRows)
private def box29424_14_gram45_run0 : Option (Grid 12) := box29424_14_gram45_run0Rows.map Grid.ofRows
private theorem box29424_14_gram45_run0_eq : (box29424_14_gram44_left.bind (run row29424Orientation.signs 32 0xba62a6b1a2b1b2a1a681a281ba61b261ba51a670a198b196a1b5b1a5a084ba73b76396816321a970a470a370a398a198a098a087b396b196617490439672a07271629732913296819281a97194216321734071408320a2876174a6827082867271628742764260429732913292813240814021408420)) = box29424_14_gram45_run0 := by decide +kernel

private def box29424_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram45_run0.bind (run row29424Orientation.signs 27 0xba62a6b1a2b1b2a1a681a281ba61b261ba51a670a198b196a1b5b1a5a084ba73b76396816321a970a470a370a398a198a098a087b396))).map Grid.toRows)
private def box29424_14_gram45_run32 : Option (Grid 12) := box29424_14_gram45_run32Rows.map Grid.ofRows
private theorem box29424_14_gram45_run32_eq : (box29424_14_gram45_run0.bind (run row29424Orientation.signs 27 0xba62a6b1a2b1b2a1a681a281ba61b261ba51a670a198b196a1b5b1a5a084ba73b76396816321a970a470a370a398a198a098a087b396)) = box29424_14_gram45_run32 := by decide +kernel

private theorem box29424_14_gram45_run : box29424_14_gram44_left.bind (run row29424Orientation.signs 59 0xba62a6b1a2b1b2a1a681a281ba61b261ba51a670a198b196a1b5b1a5a084ba73b76396816321a970a470a370a398a198a098a087b396b196617490439672a07271629732913296819281a97194216321734071408320a2876174a6827082867271628742764260429732913292813240814021408420) = box29424_14_gram45_run32 :=
  run_from_eq row29424Orientation.signs 32 27 0xba62a6b1a2b1b2a1a681a281ba61b261ba51a670a198b196a1b5b1a5a084ba73b76396816321a970a470a370a398a198a098a087b396b196617490439672a07271629732913296819281a97194216321734071408320a2876174a6827082867271628742764260429732913292813240814021408420 box29424_14_gram45_run0_eq (box29424_14_gram45_run32_eq)

def box29424_14_gram45 : Tree 12 := .close 59 0xba62a6b1a2b1b2a1a681a281ba61b261ba51a670a198b196a1b5b1a5a084ba73b76396816321a970a470a370a398a198a098a087b396b196617490439672a07271629732913296819281a97194216321734071408320a2876174a6827082867271628742764260429732913292813240814021408420
private theorem box29424_14_gram45_checked : box29424_14_gram45.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram45_run (by decide +kernel)

private def box29424_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram44_right.bind (run row29424Orientation.signs 32 0xba81ba61b861ba51a651a67065b961b9a19891b6b196a1b5b1a5a084ba73b763b891962195216321a970a470a370a398a198a098b397b196b16552846174b76390439732913265b19681928152619621862194216321a970734071408320a098b396b196b16561749043a682a072706276426042973291329032968165819281b861603196218621942163213240814021408420))).map Grid.toRows)
private def box29424_14_gram46_run0 : Option (Grid 12) := box29424_14_gram46_run0Rows.map Grid.ofRows
private theorem box29424_14_gram46_run0_eq : (box29424_14_gram44_right.bind (run row29424Orientation.signs 32 0xba81ba61b861ba51a651a67065b961b9a19891b6b196a1b5b1a5a084ba73b763b891962195216321a970a470a370a398a198a098b397b196b16552846174b76390439732913265b19681928152619621862194216321a970734071408320a098b396b196b16561749043a682a072706276426042973291329032968165819281b861603196218621942163213240814021408420)) = box29424_14_gram46_run0 := by decide +kernel

private def box29424_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram46_run0.bind (run row29424Orientation.signs 32 0xba81ba61b861ba51a651a67065b961b9a19891b6b196a1b5b1a5a084ba73b763b891962195216321a970a470a370a398a198a098b397b196b16552846174b76390439732913265b1968192815261962186219421))).map Grid.toRows)
private def box29424_14_gram46_run32 : Option (Grid 12) := box29424_14_gram46_run32Rows.map Grid.ofRows
private theorem box29424_14_gram46_run32_eq : (box29424_14_gram46_run0.bind (run row29424Orientation.signs 32 0xba81ba61b861ba51a651a67065b961b9a19891b6b196a1b5b1a5a084ba73b763b891962195216321a970a470a370a398a198a098b397b196b16552846174b76390439732913265b1968192815261962186219421)) = box29424_14_gram46_run32 := by decide +kernel

private def box29424_14_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram46_run32.bind (run row29424Orientation.signs 10 0xba81ba61b861ba51a651a67065b961b9a19891b6))).map Grid.toRows)
private def box29424_14_gram46_run64 : Option (Grid 12) := box29424_14_gram46_run64Rows.map Grid.ofRows
private theorem box29424_14_gram46_run64_eq : (box29424_14_gram46_run32.bind (run row29424Orientation.signs 10 0xba81ba61b861ba51a651a67065b961b9a19891b6)) = box29424_14_gram46_run64 := by decide +kernel

private theorem box29424_14_gram46_run : box29424_14_gram44_right.bind (run row29424Orientation.signs 74 0xba81ba61b861ba51a651a67065b961b9a19891b6b196a1b5b1a5a084ba73b763b891962195216321a970a470a370a398a198a098b397b196b16552846174b76390439732913265b19681928152619621862194216321a970734071408320a098b396b196b16561749043a682a072706276426042973291329032968165819281b861603196218621942163213240814021408420) = box29424_14_gram46_run64 :=
  run_from_eq row29424Orientation.signs 32 42 0xba81ba61b861ba51a651a67065b961b9a19891b6b196a1b5b1a5a084ba73b763b891962195216321a970a470a370a398a198a098b397b196b16552846174b76390439732913265b19681928152619621862194216321a970734071408320a098b396b196b16561749043a682a072706276426042973291329032968165819281b861603196218621942163213240814021408420 box29424_14_gram46_run0_eq (run_from_eq row29424Orientation.signs 32 10 0xba81ba61b861ba51a651a67065b961b9a19891b6b196a1b5b1a5a084ba73b763b891962195216321a970a470a370a398a198a098b397b196b16552846174b76390439732913265b1968192815261962186219421 box29424_14_gram46_run32_eq (box29424_14_gram46_run64_eq))

def box29424_14_gram46 : Tree 12 := .close 74 0xba81ba61b861ba51a651a67065b961b9a19891b6b196a1b5b1a5a084ba73b763b891962195216321a970a470a370a398a198a098b397b196b16552846174b76390439732913265b19681928152619621862194216321a970734071408320a098b396b196b16561749043a682a072706276426042973291329032968165819281b861603196218621942163213240814021408420
private theorem box29424_14_gram46_checked : box29424_14_gram46.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram46_run (by decide +kernel)

def box29424_14_gram44 : Tree 12 := .split 9 0x91329281a287874291329281813084208320 2 4 (-110934113903508) box29424_14_gram45 box29424_14_gram46
private theorem box29424_14_gram44_checked : box29424_14_gram44.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram44_run box29424_14_gram44_left_eq box29424_14_gram44_right_eq box29424_14_gram45_checked box29424_14_gram46_checked

def box29424_14_gram40 : Tree 12 := .split 11 0x97613240617497828472874276429681324181402140 0 8 (160845635536827) box29424_14_gram41 box29424_14_gram44
private theorem box29424_14_gram40_checked : box29424_14_gram40.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram40_run box29424_14_gram40_left_eq box29424_14_gram40_right_eq box29424_14_gram41_checked box29424_14_gram44_checked

def box29424_14_gram38 : Tree 12 := .split 6 0x217473407140708287408130 2 4 (-118916056492828) box29424_14_gram39 box29424_14_gram40
private theorem box29424_14_gram38_checked : box29424_14_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram38_run box29424_14_gram38_left_eq box29424_14_gram38_right_eq box29424_14_gram39_checked box29424_14_gram40_checked

def box29424_14_gram28 : Tree 12 := .split 4 0x8472876484727642 0 8 (151148878295691) box29424_14_gram29 box29424_14_gram38
private theorem box29424_14_gram28_checked : box29424_14_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram28_run box29424_14_gram28_left_eq box29424_14_gram28_right_eq box29424_14_gram29_checked box29424_14_gram38_checked

def box29424_14_gram26 : Tree 12 := .split 1 0x8420 2 4 (-134879941671468) box29424_14_gram27 box29424_14_gram28
theorem box29424_14_gram26_checked : box29424_14_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram26_run box29424_14_gram26_left_eq box29424_14_gram26_right_eq box29424_14_gram27_checked box29424_14_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
