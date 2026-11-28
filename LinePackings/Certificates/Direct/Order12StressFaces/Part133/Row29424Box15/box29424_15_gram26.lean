module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

/-! # Gram checks for row 29424 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram25_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_15_gram26_run0 : Option (Grid 12) := box29424_15_gram26_run0Rows.map Grid.ofRows
private theorem box29424_15_gram26_run0_eq : (box29424_15_gram25_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_15_gram26_run0 := by decide +kernel

private theorem box29424_15_gram26_run : box29424_15_gram25_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_15_gram26_run0 :=
  box29424_15_gram26_run0_eq

private def box29424_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram26_run0 0 0 2 4 (-134346991464426) false).map Grid.toRows)
private def box29424_15_gram26_left : Option (Grid 12) := box29424_15_gram26_leftRows.map Grid.ofRows
private theorem box29424_15_gram26_left_eq : splitChild? row29424Orientation.signs box29424_15_gram26_run0 0 0 2 4 (-134346991464426) false = box29424_15_gram26_left := by decide +kernel

private def box29424_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram26_run0 0 0 2 4 (-134346991464426) true).map Grid.toRows)
private def box29424_15_gram26_right : Option (Grid 12) := box29424_15_gram26_rightRows.map Grid.ofRows
private theorem box29424_15_gram26_right_eq : splitChild? row29424Orientation.signs box29424_15_gram26_run0 0 0 2 4 (-134346991464426) true = box29424_15_gram26_right := by decide +kernel

private def box29424_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram26_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_15_gram27_run0 : Option (Grid 12) := box29424_15_gram27_run0Rows.map Grid.ofRows
private theorem box29424_15_gram27_run0_eq : (box29424_15_gram26_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_15_gram27_run0 := by decide +kernel

private theorem box29424_15_gram27_run : box29424_15_gram26_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_15_gram27_run0 :=
  box29424_15_gram27_run0_eq

def box29424_15_gram27 : Tree 12 := .close 1 0x4120
private theorem box29424_15_gram27_checked : box29424_15_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram27_run (by decide +kernel)

private def box29424_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram26_right.bind (run row29424Orientation.signs 4 0x8472876484727642))).map Grid.toRows)
private def box29424_15_gram28_run0 : Option (Grid 12) := box29424_15_gram28_run0Rows.map Grid.ofRows
private theorem box29424_15_gram28_run0_eq : (box29424_15_gram26_right.bind (run row29424Orientation.signs 4 0x8472876484727642)) = box29424_15_gram28_run0 := by decide +kernel

private theorem box29424_15_gram28_run : box29424_15_gram26_right.bind (run row29424Orientation.signs 4 0x8472876484727642) = box29424_15_gram28_run0 :=
  box29424_15_gram28_run0_eq

private def box29424_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram28_run0 0 0 0 8 (152335176935183) false).map Grid.toRows)
private def box29424_15_gram28_left : Option (Grid 12) := box29424_15_gram28_leftRows.map Grid.ofRows
private theorem box29424_15_gram28_left_eq : splitChild? row29424Orientation.signs box29424_15_gram28_run0 0 0 0 8 (152335176935183) false = box29424_15_gram28_left := by decide +kernel

private def box29424_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram28_run0 0 0 0 8 (152335176935183) true).map Grid.toRows)
private def box29424_15_gram28_right : Option (Grid 12) := box29424_15_gram28_rightRows.map Grid.ofRows
private theorem box29424_15_gram28_right_eq : splitChild? row29424Orientation.signs box29424_15_gram28_run0 0 0 0 8 (152335176935183) true = box29424_15_gram28_right := by decide +kernel

private def box29424_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram28_left.bind (run row29424Orientation.signs 12 0xa0723270a287217470828740734071407082874081308420))).map Grid.toRows)
private def box29424_15_gram29_run0 : Option (Grid 12) := box29424_15_gram29_run0Rows.map Grid.ofRows
private theorem box29424_15_gram29_run0_eq : (box29424_15_gram28_left.bind (run row29424Orientation.signs 12 0xa0723270a287217470828740734071407082874081308420)) = box29424_15_gram29_run0 := by decide +kernel

private theorem box29424_15_gram29_run : box29424_15_gram28_left.bind (run row29424Orientation.signs 12 0xa0723270a287217470828740734071407082874081308420) = box29424_15_gram29_run0 :=
  box29424_15_gram29_run0_eq

private def box29424_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram29_run0 0 0 2 4 (-118367406072426) false).map Grid.toRows)
private def box29424_15_gram29_left : Option (Grid 12) := box29424_15_gram29_leftRows.map Grid.ofRows
private theorem box29424_15_gram29_left_eq : splitChild? row29424Orientation.signs box29424_15_gram29_run0 0 0 2 4 (-118367406072426) false = box29424_15_gram29_left := by decide +kernel

private def box29424_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram29_run0 0 0 2 4 (-118367406072426) true).map Grid.toRows)
private def box29424_15_gram29_right : Option (Grid 12) := box29424_15_gram29_rightRows.map Grid.ofRows
private theorem box29424_15_gram29_right_eq : splitChild? row29424Orientation.signs box29424_15_gram29_run0 0 0 2 4 (-118367406072426) true = box29424_15_gram29_right := by decide +kernel

private def box29424_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram29_left.bind (run row29424Orientation.signs 7 0x8764768286727642862181408420))).map Grid.toRows)
private def box29424_15_gram30_run0 : Option (Grid 12) := box29424_15_gram30_run0Rows.map Grid.ofRows
private theorem box29424_15_gram30_run0_eq : (box29424_15_gram29_left.bind (run row29424Orientation.signs 7 0x8764768286727642862181408420)) = box29424_15_gram30_run0 := by decide +kernel

private theorem box29424_15_gram30_run : box29424_15_gram29_left.bind (run row29424Orientation.signs 7 0x8764768286727642862181408420) = box29424_15_gram30_run0 :=
  box29424_15_gram30_run0_eq

def box29424_15_gram30 : Tree 12 := .close 7 0x8764768286727642862181408420
private theorem box29424_15_gram30_checked : box29424_15_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram30_run (by decide +kernel)

private def box29424_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram29_right.bind (run row29424Orientation.signs 13 0xa38291329281526183408140a287867284728742764232402140))).map Grid.toRows)
private def box29424_15_gram31_run0 : Option (Grid 12) := box29424_15_gram31_run0Rows.map Grid.ofRows
private theorem box29424_15_gram31_run0_eq : (box29424_15_gram29_right.bind (run row29424Orientation.signs 13 0xa38291329281526183408140a287867284728742764232402140)) = box29424_15_gram31_run0 := by decide +kernel

private theorem box29424_15_gram31_run : box29424_15_gram29_right.bind (run row29424Orientation.signs 13 0xa38291329281526183408140a287867284728742764232402140) = box29424_15_gram31_run0 :=
  box29424_15_gram31_run0_eq

private def box29424_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram31_run0 0 0 0 8 (142774563482807) false).map Grid.toRows)
private def box29424_15_gram31_left : Option (Grid 12) := box29424_15_gram31_leftRows.map Grid.ofRows
private theorem box29424_15_gram31_left_eq : splitChild? row29424Orientation.signs box29424_15_gram31_run0 0 0 0 8 (142774563482807) false = box29424_15_gram31_left := by decide +kernel

private def box29424_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram31_run0 0 0 0 8 (142774563482807) true).map Grid.toRows)
private def box29424_15_gram31_right : Option (Grid 12) := box29424_15_gram31_rightRows.map Grid.ofRows
private theorem box29424_15_gram31_right_eq : splitChild? row29424Orientation.signs box29424_15_gram31_run0 0 0 0 8 (142774563482807) true = box29424_15_gram31_right := by decide +kernel

private def box29424_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram31_left.bind (run row29424Orientation.signs 29 0x9681a470a098a0849043913292819421a470a098a9706174904397329132928154719421978073407140a0989083708287429732834081408420))).map Grid.toRows)
private def box29424_15_gram32_run0 : Option (Grid 12) := box29424_15_gram32_run0Rows.map Grid.ofRows
private theorem box29424_15_gram32_run0_eq : (box29424_15_gram31_left.bind (run row29424Orientation.signs 29 0x9681a470a098a0849043913292819421a470a098a9706174904397329132928154719421978073407140a0989083708287429732834081408420)) = box29424_15_gram32_run0 := by decide +kernel

private theorem box29424_15_gram32_run : box29424_15_gram31_left.bind (run row29424Orientation.signs 29 0x9681a470a098a0849043913292819421a470a098a9706174904397329132928154719421978073407140a0989083708287429732834081408420) = box29424_15_gram32_run0 :=
  box29424_15_gram32_run0_eq

private def box29424_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram32_run0 0 0 2 4 (-110698273945648) false).map Grid.toRows)
private def box29424_15_gram32_left : Option (Grid 12) := box29424_15_gram32_leftRows.map Grid.ofRows
private theorem box29424_15_gram32_left_eq : splitChild? row29424Orientation.signs box29424_15_gram32_run0 0 0 2 4 (-110698273945648) false = box29424_15_gram32_left := by decide +kernel

private def box29424_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram32_run0 0 0 2 4 (-110698273945648) true).map Grid.toRows)
private def box29424_15_gram32_right : Option (Grid 12) := box29424_15_gram32_rightRows.map Grid.ofRows
private theorem box29424_15_gram32_right_eq : splitChild? row29424Orientation.signs box29424_15_gram32_run0 0 0 2 4 (-110698273945648) true = box29424_15_gram32_right := by decide +kernel

private def box29424_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram32_left.bind (run row29424Orientation.signs 30 0x61b565a3a682a672a3728621a3706310a287a087b1966174876470826082967286728472716287427642604297329132968192813240814021408420))).map Grid.toRows)
private def box29424_15_gram33_run0 : Option (Grid 12) := box29424_15_gram33_run0Rows.map Grid.ofRows
private theorem box29424_15_gram33_run0_eq : (box29424_15_gram32_left.bind (run row29424Orientation.signs 30 0x61b565a3a682a672a3728621a3706310a287a087b1966174876470826082967286728472716287427642604297329132968192813240814021408420)) = box29424_15_gram33_run0 := by decide +kernel

private theorem box29424_15_gram33_run : box29424_15_gram32_left.bind (run row29424Orientation.signs 30 0x61b565a3a682a672a3728621a3706310a287a087b1966174876470826082967286728472716287427642604297329132968192813240814021408420) = box29424_15_gram33_run0 :=
  box29424_15_gram33_run0_eq

def box29424_15_gram33 : Tree 12 := .close 30 0x61b565a3a682a672a3728621a3706310a287a087b1966174876470826082967286728472716287427642604297329132968192813240814021408420
private theorem box29424_15_gram33_checked : box29424_15_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram33_run (by decide +kernel)

private def box29424_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram32_right.bind (run row29424Orientation.signs 32 0x81b585a4b1929132b891b2919281b861b26185215421a470a098b196b1a5a084617452a3ba73b763904391329681928194216321a470a370734081407140a098a287b396a186a684a084a67461749043708286728472b76287427642913292815231962186219421632132402140))).map Grid.toRows)
private def box29424_15_gram34_run0 : Option (Grid 12) := box29424_15_gram34_run0Rows.map Grid.ofRows
private theorem box29424_15_gram34_run0_eq : (box29424_15_gram32_right.bind (run row29424Orientation.signs 32 0x81b585a4b1929132b891b2919281b861b26185215421a470a098b196b1a5a084617452a3ba73b763904391329681928194216321a470a370734081407140a098a287b396a186a684a084a67461749043708286728472b76287427642913292815231962186219421632132402140)) = box29424_15_gram34_run0 := by decide +kernel

private def box29424_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram34_run0.bind (run row29424Orientation.signs 23 0x81b585a4b1929132b891b2919281b861b26185215421a470a098b196b1a5a084617452a3ba73b763904391329681))).map Grid.toRows)
private def box29424_15_gram34_run32 : Option (Grid 12) := box29424_15_gram34_run32Rows.map Grid.ofRows
private theorem box29424_15_gram34_run32_eq : (box29424_15_gram34_run0.bind (run row29424Orientation.signs 23 0x81b585a4b1929132b891b2919281b861b26185215421a470a098b196b1a5a084617452a3ba73b763904391329681)) = box29424_15_gram34_run32 := by decide +kernel

private theorem box29424_15_gram34_run : box29424_15_gram32_right.bind (run row29424Orientation.signs 55 0x81b585a4b1929132b891b2919281b861b26185215421a470a098b196b1a5a084617452a3ba73b763904391329681928194216321a470a370734081407140a098a287b396a186a684a084a67461749043708286728472b76287427642913292815231962186219421632132402140) = box29424_15_gram34_run32 :=
  run_from_eq row29424Orientation.signs 32 23 0x81b585a4b1929132b891b2919281b861b26185215421a470a098b196b1a5a084617452a3ba73b763904391329681928194216321a470a370734081407140a098a287b396a186a684a084a67461749043708286728472b76287427642913292815231962186219421632132402140 box29424_15_gram34_run0_eq (box29424_15_gram34_run32_eq)

def box29424_15_gram34 : Tree 12 := .close 55 0x81b585a4b1929132b891b2919281b861b26185215421a470a098b196b1a5a084617452a3ba73b763904391329681928194216321a470a370734081407140a098a287b396a186a684a084a67461749043708286728472b76287427642913292815231962186219421632132402140
private theorem box29424_15_gram34_checked : box29424_15_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram34_run (by decide +kernel)

def box29424_15_gram32 : Tree 12 := .split 29 0x9681a470a098a0849043913292819421a470a098a9706174904397329132928154719421978073407140a0989083708287429732834081408420 2 4 (-110698273945648) box29424_15_gram33 box29424_15_gram34
private theorem box29424_15_gram32_checked : box29424_15_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram32_run box29424_15_gram32_left_eq box29424_15_gram32_right_eq box29424_15_gram33_checked box29424_15_gram34_checked

private def box29424_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram31_right.bind (run row29424Orientation.signs 32 0xa470a084a470a098a084a470a0849043913292819421a470a08491329281a470a098a970a09861749043973291329481928194219780734071407082913292818140))).map Grid.toRows)
private def box29424_15_gram35_run0 : Option (Grid 12) := box29424_15_gram35_run0Rows.map Grid.ofRows
private theorem box29424_15_gram35_run0_eq : (box29424_15_gram31_right.bind (run row29424Orientation.signs 32 0xa470a084a470a098a084a470a0849043913292819421a470a08491329281a470a098a970a09861749043973291329481928194219780734071407082913292818140)) = box29424_15_gram35_run0 := by decide +kernel

private def box29424_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram35_run0.bind (run row29424Orientation.signs 1 0xa470))).map Grid.toRows)
private def box29424_15_gram35_run32 : Option (Grid 12) := box29424_15_gram35_run32Rows.map Grid.ofRows
private theorem box29424_15_gram35_run32_eq : (box29424_15_gram35_run0.bind (run row29424Orientation.signs 1 0xa470)) = box29424_15_gram35_run32 := by decide +kernel

private theorem box29424_15_gram35_run : box29424_15_gram31_right.bind (run row29424Orientation.signs 33 0xa470a084a470a098a084a470a0849043913292819421a470a08491329281a470a098a970a09861749043973291329481928194219780734071407082913292818140) = box29424_15_gram35_run32 :=
  run_from_eq row29424Orientation.signs 32 1 0xa470a084a470a098a084a470a0849043913292819421a470a08491329281a470a098a970a09861749043973291329481928194219780734071407082913292818140 box29424_15_gram35_run0_eq (box29424_15_gram35_run32_eq)

private def box29424_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram35_run32 0 0 2 4 (-110698273945648) false).map Grid.toRows)
private def box29424_15_gram35_left : Option (Grid 12) := box29424_15_gram35_leftRows.map Grid.ofRows
private theorem box29424_15_gram35_left_eq : splitChild? row29424Orientation.signs box29424_15_gram35_run32 0 0 2 4 (-110698273945648) false = box29424_15_gram35_left := by decide +kernel

private def box29424_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram35_run32 0 0 2 4 (-110698273945648) true).map Grid.toRows)
private def box29424_15_gram35_right : Option (Grid 12) := box29424_15_gram35_rightRows.map Grid.ofRows
private theorem box29424_15_gram35_right_eq : splitChild? row29424Orientation.signs box29424_15_gram35_run32 0 0 2 4 (-110698273945648) true = box29424_15_gram35_right := by decide +kernel

private def box29424_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram35_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba6371629132968192816321a670a37073406340a098b396a186a684a084a674617460747082967286728472716287427642604297329132903296819281862163213240814021408420))).map Grid.toRows)
private def box29424_15_gram36_run0 : Option (Grid 12) := box29424_15_gram36_run0Rows.map Grid.ofRows
private theorem box29424_15_gram36_run0_eq : (box29424_15_gram35_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba6371629132968192816321a670a37073406340a098b396a186a684a084a674617460747082967286728472716287427642604297329132903296819281862163213240814021408420)) = box29424_15_gram36_run0 := by decide +kernel

private def box29424_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram36_run0.bind (run row29424Orientation.signs 8 0x91b6b1a56174ba637162913296819281))).map Grid.toRows)
private def box29424_15_gram36_run32 : Option (Grid 12) := box29424_15_gram36_run32Rows.map Grid.ofRows
private theorem box29424_15_gram36_run32_eq : (box29424_15_gram36_run0.bind (run row29424Orientation.signs 8 0x91b6b1a56174ba637162913296819281)) = box29424_15_gram36_run32 := by decide +kernel

private theorem box29424_15_gram36_run : box29424_15_gram35_left.bind (run row29424Orientation.signs 40 0x91b6b1a56174ba6371629132968192816321a670a37073406340a098b396a186a684a084a674617460747082967286728472716287427642604297329132903296819281862163213240814021408420) = box29424_15_gram36_run32 :=
  run_from_eq row29424Orientation.signs 32 8 0x91b6b1a56174ba6371629132968192816321a670a37073406340a098b396a186a684a084a674617460747082967286728472716287427642604297329132903296819281862163213240814021408420 box29424_15_gram36_run0_eq (box29424_15_gram36_run32_eq)

def box29424_15_gram36 : Tree 12 := .close 40 0x91b6b1a56174ba6371629132968192816321a670a37073406340a098b396a186a684a084a674617460747082967286728472716287427642604297329132903296819281862163213240814021408420
private theorem box29424_15_gram36_checked : box29424_15_gram36.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram36_run (by decide +kernel)

private def box29424_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram35_right.bind (run row29424Orientation.signs 32 0x109391b2b1929082913292b1b2919281b26191b6b196b1a5ba73b763b39291329281b26196216321a370a398a098b196a186b1a56174ba73b7639043913296819281862194216321a970a670a370734071408320a098b396a186a084a6746174904370828672b7628742764260429732913290329681928186219421632160213240814021408420))).map Grid.toRows)
private def box29424_15_gram37_run0 : Option (Grid 12) := box29424_15_gram37_run0Rows.map Grid.ofRows
private theorem box29424_15_gram37_run0_eq : (box29424_15_gram35_right.bind (run row29424Orientation.signs 32 0x109391b2b1929082913292b1b2919281b26191b6b196b1a5ba73b763b39291329281b26196216321a370a398a098b196a186b1a56174ba73b7639043913296819281862194216321a970a670a370734071408320a098b396a186a084a6746174904370828672b7628742764260429732913290329681928186219421632160213240814021408420)) = box29424_15_gram37_run0 := by decide +kernel

private def box29424_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram37_run0.bind (run row29424Orientation.signs 32 0x109391b2b1929082913292b1b2919281b26191b6b196b1a5ba73b763b39291329281b26196216321a370a398a098b196a186b1a56174ba73b7639043913296819281862194216321))).map Grid.toRows)
private def box29424_15_gram37_run32 : Option (Grid 12) := box29424_15_gram37_run32Rows.map Grid.ofRows
private theorem box29424_15_gram37_run32_eq : (box29424_15_gram37_run0.bind (run row29424Orientation.signs 32 0x109391b2b1929082913292b1b2919281b26191b6b196b1a5ba73b763b39291329281b26196216321a370a398a098b196a186b1a56174ba73b7639043913296819281862194216321)) = box29424_15_gram37_run32 := by decide +kernel

private def box29424_15_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram37_run32.bind (run row29424Orientation.signs 4 0x109391b2b1929082))).map Grid.toRows)
private def box29424_15_gram37_run64 : Option (Grid 12) := box29424_15_gram37_run64Rows.map Grid.ofRows
private theorem box29424_15_gram37_run64_eq : (box29424_15_gram37_run32.bind (run row29424Orientation.signs 4 0x109391b2b1929082)) = box29424_15_gram37_run64 := by decide +kernel

private theorem box29424_15_gram37_run : box29424_15_gram35_right.bind (run row29424Orientation.signs 68 0x109391b2b1929082913292b1b2919281b26191b6b196b1a5ba73b763b39291329281b26196216321a370a398a098b196a186b1a56174ba73b7639043913296819281862194216321a970a670a370734071408320a098b396a186a084a6746174904370828672b7628742764260429732913290329681928186219421632160213240814021408420) = box29424_15_gram37_run64 :=
  run_from_eq row29424Orientation.signs 32 36 0x109391b2b1929082913292b1b2919281b26191b6b196b1a5ba73b763b39291329281b26196216321a370a398a098b196a186b1a56174ba73b7639043913296819281862194216321a970a670a370734071408320a098b396a186a084a6746174904370828672b7628742764260429732913290329681928186219421632160213240814021408420 box29424_15_gram37_run0_eq (run_from_eq row29424Orientation.signs 32 4 0x109391b2b1929082913292b1b2919281b26191b6b196b1a5ba73b763b39291329281b26196216321a370a398a098b196a186b1a56174ba73b7639043913296819281862194216321 box29424_15_gram37_run32_eq (box29424_15_gram37_run64_eq))

def box29424_15_gram37 : Tree 12 := .close 68 0x109391b2b1929082913292b1b2919281b26191b6b196b1a5ba73b763b39291329281b26196216321a370a398a098b196a186b1a56174ba73b7639043913296819281862194216321a970a670a370734071408320a098b396a186a084a6746174904370828672b7628742764260429732913290329681928186219421632160213240814021408420
private theorem box29424_15_gram37_checked : box29424_15_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram37_run (by decide +kernel)

def box29424_15_gram35 : Tree 12 := .split 33 0xa470a084a470a098a084a470a0849043913292819421a470a08491329281a470a098a970a09861749043973291329481928194219780734071407082913292818140 2 4 (-110698273945648) box29424_15_gram36 box29424_15_gram37
private theorem box29424_15_gram35_checked : box29424_15_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram35_run box29424_15_gram35_left_eq box29424_15_gram35_right_eq box29424_15_gram36_checked box29424_15_gram37_checked

def box29424_15_gram31 : Tree 12 := .split 13 0xa38291329281526183408140a287867284728742764232402140 0 8 (142774563482807) box29424_15_gram32 box29424_15_gram35
private theorem box29424_15_gram31_checked : box29424_15_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram31_run box29424_15_gram31_left_eq box29424_15_gram31_right_eq box29424_15_gram32_checked box29424_15_gram35_checked

def box29424_15_gram29 : Tree 12 := .split 12 0xa0723270a287217470828740734071407082874081308420 2 4 (-118367406072426) box29424_15_gram30 box29424_15_gram31
private theorem box29424_15_gram29_checked : box29424_15_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram29_run box29424_15_gram29_left_eq box29424_15_gram29_right_eq box29424_15_gram30_checked box29424_15_gram31_checked

private def box29424_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram28_right.bind (run row29424Orientation.signs 6 0x217473407140708287408130))).map Grid.toRows)
private def box29424_15_gram38_run0 : Option (Grid 12) := box29424_15_gram38_run0Rows.map Grid.ofRows
private theorem box29424_15_gram38_run0_eq : (box29424_15_gram28_right.bind (run row29424Orientation.signs 6 0x217473407140708287408130)) = box29424_15_gram38_run0 := by decide +kernel

private theorem box29424_15_gram38_run : box29424_15_gram28_right.bind (run row29424Orientation.signs 6 0x217473407140708287408130) = box29424_15_gram38_run0 :=
  box29424_15_gram38_run0_eq

private def box29424_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram38_run0 0 0 2 4 (-118688066641648) false).map Grid.toRows)
private def box29424_15_gram38_left : Option (Grid 12) := box29424_15_gram38_leftRows.map Grid.ofRows
private theorem box29424_15_gram38_left_eq : splitChild? row29424Orientation.signs box29424_15_gram38_run0 0 0 2 4 (-118688066641648) false = box29424_15_gram38_left := by decide +kernel

private def box29424_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram38_run0 0 0 2 4 (-118688066641648) true).map Grid.toRows)
private def box29424_15_gram38_right : Option (Grid 12) := box29424_15_gram38_rightRows.map Grid.ofRows
private theorem box29424_15_gram38_right_eq : splitChild? row29424Orientation.signs box29424_15_gram38_run0 0 0 2 4 (-118688066641648) true = box29424_15_gram38_right := by decide +kernel

private def box29424_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram38_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b861a198b496a1b5b1a561742174ba639132968192819421a970a470a3703270714097a8a398a198a098b396b196a6847062a9329732913290329681928186216321a470a370327073406340814097a8a098a0879043a382a672a0726072706280429132903294819281834081408320a28761742174876486728472607287427642604232408420))).map Grid.toRows)
private def box29424_15_gram39_run0 : Option (Grid 12) := box29424_15_gram39_run0Rows.map Grid.ofRows
private theorem box29424_15_gram39_run0_eq : (box29424_15_gram38_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b861a198b496a1b5b1a561742174ba639132968192819421a970a470a3703270714097a8a398a198a098b396b196a6847062a9329732913290329681928186216321a470a370327073406340814097a8a098a0879043a382a672a0726072706280429132903294819281834081408320a28761742174876486728472607287427642604232408420)) = box29424_15_gram39_run0 := by decide +kernel

private def box29424_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram39_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b861a198b496a1b5b1a561742174ba639132968192819421a970a470a3703270714097a8a398a198a098b396b196a6847062a9329732913290329681928186216321a470a3703270))).map Grid.toRows)
private def box29424_15_gram39_run32 : Option (Grid 12) := box29424_15_gram39_run32Rows.map Grid.ofRows
private theorem box29424_15_gram39_run32_eq : (box29424_15_gram39_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b861a198b496a1b5b1a561742174ba639132968192819421a970a470a3703270714097a8a398a198a098b396b196a6847062a9329732913290329681928186216321a470a3703270)) = box29424_15_gram39_run32 := by decide +kernel

private def box29424_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram39_run32.bind (run row29424Orientation.signs 11 0x91b6b1a5ba849132b89196819281b861a198b496a1b5))).map Grid.toRows)
private def box29424_15_gram39_run64 : Option (Grid 12) := box29424_15_gram39_run64Rows.map Grid.ofRows
private theorem box29424_15_gram39_run64_eq : (box29424_15_gram39_run32.bind (run row29424Orientation.signs 11 0x91b6b1a5ba849132b89196819281b861a198b496a1b5)) = box29424_15_gram39_run64 := by decide +kernel

private theorem box29424_15_gram39_run : box29424_15_gram38_left.bind (run row29424Orientation.signs 75 0x91b6b1a5ba849132b89196819281b861a198b496a1b5b1a561742174ba639132968192819421a970a470a3703270714097a8a398a198a098b396b196a6847062a9329732913290329681928186216321a470a370327073406340814097a8a098a0879043a382a672a0726072706280429132903294819281834081408320a28761742174876486728472607287427642604232408420) = box29424_15_gram39_run64 :=
  run_from_eq row29424Orientation.signs 32 43 0x91b6b1a5ba849132b89196819281b861a198b496a1b5b1a561742174ba639132968192819421a970a470a3703270714097a8a398a198a098b396b196a6847062a9329732913290329681928186216321a470a370327073406340814097a8a098a0879043a382a672a0726072706280429132903294819281834081408320a28761742174876486728472607287427642604232408420 box29424_15_gram39_run0_eq (run_from_eq row29424Orientation.signs 32 11 0x91b6b1a5ba849132b89196819281b861a198b496a1b5b1a561742174ba639132968192819421a970a470a3703270714097a8a398a198a098b396b196a6847062a9329732913290329681928186216321a470a3703270 box29424_15_gram39_run32_eq (box29424_15_gram39_run64_eq))

def box29424_15_gram39 : Tree 12 := .close 75 0x91b6b1a5ba849132b89196819281b861a198b496a1b5b1a561742174ba639132968192819421a970a470a3703270714097a8a398a198a098b396b196a6847062a9329732913290329681928186216321a470a370327073406340814097a8a098a0879043a382a672a0726072706280429132903294819281834081408320a28761742174876486728472607287427642604232408420
private theorem box29424_15_gram39_checked : box29424_15_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram39_run (by decide +kernel)

private def box29424_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram38_right.bind (run row29424Orientation.signs 12 0x913292818672847276429132928132419421814021408420))).map Grid.toRows)
private def box29424_15_gram40_run0 : Option (Grid 12) := box29424_15_gram40_run0Rows.map Grid.ofRows
private theorem box29424_15_gram40_run0_eq : (box29424_15_gram38_right.bind (run row29424Orientation.signs 12 0x913292818672847276429132928132419421814021408420)) = box29424_15_gram40_run0 := by decide +kernel

private theorem box29424_15_gram40_run : box29424_15_gram38_right.bind (run row29424Orientation.signs 12 0x913292818672847276429132928132419421814021408420) = box29424_15_gram40_run0 :=
  box29424_15_gram40_run0_eq

private def box29424_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram40_run0 0 0 0 8 (161895790387559) false).map Grid.toRows)
private def box29424_15_gram40_left : Option (Grid 12) := box29424_15_gram40_leftRows.map Grid.ofRows
private theorem box29424_15_gram40_left_eq : splitChild? row29424Orientation.signs box29424_15_gram40_run0 0 0 0 8 (161895790387559) false = box29424_15_gram40_left := by decide +kernel

private def box29424_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram40_run0 0 0 0 8 (161895790387559) true).map Grid.toRows)
private def box29424_15_gram40_right : Option (Grid 12) := box29424_15_gram40_rightRows.map Grid.ofRows
private theorem box29424_15_gram40_right_eq : splitChild? row29424Orientation.signs box29424_15_gram40_run0 0 0 0 8 (161895790387559) true = box29424_15_gram40_right := by decide +kernel

private def box29424_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram40_left.bind (run row29424Orientation.signs 29 0x91329281a470a098913290329281a471a1866174a672a07291327340324071408130a287a6849764708287429681928132808340814084208320))).map Grid.toRows)
private def box29424_15_gram41_run0 : Option (Grid 12) := box29424_15_gram41_run0Rows.map Grid.ofRows
private theorem box29424_15_gram41_run0_eq : (box29424_15_gram40_left.bind (run row29424Orientation.signs 29 0x91329281a470a098913290329281a471a1866174a672a07291327340324071408130a287a6849764708287429681928132808340814084208320)) = box29424_15_gram41_run0 := by decide +kernel

private theorem box29424_15_gram41_run : box29424_15_gram40_left.bind (run row29424Orientation.signs 29 0x91329281a470a098913290329281a471a1866174a672a07291327340324071408130a287a6849764708287429681928132808340814084208320) = box29424_15_gram41_run0 :=
  box29424_15_gram41_run0_eq

private def box29424_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram41_run0 0 0 2 4 (-110858604230259) false).map Grid.toRows)
private def box29424_15_gram41_left : Option (Grid 12) := box29424_15_gram41_leftRows.map Grid.ofRows
private theorem box29424_15_gram41_left_eq : splitChild? row29424Orientation.signs box29424_15_gram41_run0 0 0 2 4 (-110858604230259) false = box29424_15_gram41_left := by decide +kernel

private def box29424_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram41_run0 0 0 2 4 (-110858604230259) true).map Grid.toRows)
private def box29424_15_gram41_right : Option (Grid 12) := box29424_15_gram41_rightRows.map Grid.ofRows
private theorem box29424_15_gram41_right_eq : splitChild? row29424Orientation.signs box29424_15_gram41_run0 0 0 2 4 (-110858604230259) true = box29424_15_gram41_right := by decide +kernel

private def box29424_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram41_left.bind (run row29424Orientation.signs 29 0x91b6b1a56174ba73b763b762a370a398a198a098b39696816321a97081408320a098967286728472764297329132903292813240814021408420))).map Grid.toRows)
private def box29424_15_gram42_run0 : Option (Grid 12) := box29424_15_gram42_run0Rows.map Grid.ofRows
private theorem box29424_15_gram42_run0_eq : (box29424_15_gram41_left.bind (run row29424Orientation.signs 29 0x91b6b1a56174ba73b763b762a370a398a198a098b39696816321a97081408320a098967286728472764297329132903292813240814021408420)) = box29424_15_gram42_run0 := by decide +kernel

private theorem box29424_15_gram42_run : box29424_15_gram41_left.bind (run row29424Orientation.signs 29 0x91b6b1a56174ba73b763b762a370a398a198a098b39696816321a97081408320a098967286728472764297329132903292813240814021408420) = box29424_15_gram42_run0 :=
  box29424_15_gram42_run0_eq

def box29424_15_gram42 : Tree 12 := .close 29 0x91b6b1a56174ba73b763b762a370a398a198a098b39696816321a97081408320a098967286728472764297329132903292813240814021408420
private theorem box29424_15_gram42_checked : box29424_15_gram42.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram42_run (by decide +kernel)

private def box29424_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram41_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b7639621a370a398a198b396a186913296819281962186216321a970a6708320a098a084a6746174904376426042973291329032928194213240814021408420))).map Grid.toRows)
private def box29424_15_gram43_run0 : Option (Grid 12) := box29424_15_gram43_run0Rows.map Grid.ofRows
private theorem box29424_15_gram43_run0_eq : (box29424_15_gram41_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b7639621a370a398a198b396a186913296819281962186216321a970a6708320a098a084a6746174904376426042973291329032928194213240814021408420)) = box29424_15_gram43_run0 := by decide +kernel

private def box29424_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram43_run0.bind (run row29424Orientation.signs 3 0x91b6b1a5ba73))).map Grid.toRows)
private def box29424_15_gram43_run32 : Option (Grid 12) := box29424_15_gram43_run32Rows.map Grid.ofRows
private theorem box29424_15_gram43_run32_eq : (box29424_15_gram43_run0.bind (run row29424Orientation.signs 3 0x91b6b1a5ba73)) = box29424_15_gram43_run32 := by decide +kernel

private theorem box29424_15_gram43_run : box29424_15_gram41_right.bind (run row29424Orientation.signs 35 0x91b6b1a5ba73b7639621a370a398a198b396a186913296819281962186216321a970a6708320a098a084a6746174904376426042973291329032928194213240814021408420) = box29424_15_gram43_run32 :=
  run_from_eq row29424Orientation.signs 32 3 0x91b6b1a5ba73b7639621a370a398a198b396a186913296819281962186216321a970a6708320a098a084a6746174904376426042973291329032928194213240814021408420 box29424_15_gram43_run0_eq (box29424_15_gram43_run32_eq)

def box29424_15_gram43 : Tree 12 := .close 35 0x91b6b1a5ba73b7639621a370a398a198b396a186913296819281962186216321a970a6708320a098a084a6746174904376426042973291329032928194213240814021408420
private theorem box29424_15_gram43_checked : box29424_15_gram43.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram43_run (by decide +kernel)

def box29424_15_gram41 : Tree 12 := .split 29 0x91329281a470a098913290329281a471a1866174a672a07291327340324071408130a287a6849764708287429681928132808340814084208320 2 4 (-110858604230259) box29424_15_gram42 box29424_15_gram43
private theorem box29424_15_gram41_checked : box29424_15_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram41_run box29424_15_gram41_left_eq box29424_15_gram41_right_eq box29424_15_gram42_checked box29424_15_gram43_checked

private def box29424_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram40_right.bind (run row29424Orientation.signs 6 0xa28797648742968181408420))).map Grid.toRows)
private def box29424_15_gram44_run0 : Option (Grid 12) := box29424_15_gram44_run0Rows.map Grid.ofRows
private theorem box29424_15_gram44_run0_eq : (box29424_15_gram40_right.bind (run row29424Orientation.signs 6 0xa28797648742968181408420)) = box29424_15_gram44_run0 := by decide +kernel

private theorem box29424_15_gram44_run : box29424_15_gram40_right.bind (run row29424Orientation.signs 6 0xa28797648742968181408420) = box29424_15_gram44_run0 :=
  box29424_15_gram44_run0_eq

private def box29424_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram44_run0 0 0 2 4 (-110858604230259) false).map Grid.toRows)
private def box29424_15_gram44_left : Option (Grid 12) := box29424_15_gram44_leftRows.map Grid.ofRows
private theorem box29424_15_gram44_left_eq : splitChild? row29424Orientation.signs box29424_15_gram44_run0 0 0 2 4 (-110858604230259) false = box29424_15_gram44_left := by decide +kernel

private def box29424_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram44_run0 0 0 2 4 (-110858604230259) true).map Grid.toRows)
private def box29424_15_gram44_right : Option (Grid 12) := box29424_15_gram44_rightRows.map Grid.ofRows
private theorem box29424_15_gram44_right_eq : splitChild? row29424Orientation.signs box29424_15_gram44_run0 0 0 2 4 (-110858604230259) true = box29424_15_gram44_right := by decide +kernel

private def box29424_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram44_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b763a370a398a198a098b39690439672b762968194216321a970a0727162973291329032928181408320a098a287617486728472874276429132903292813240814021408420))).map Grid.toRows)
private def box29424_15_gram45_run0 : Option (Grid 12) := box29424_15_gram45_run0Rows.map Grid.ofRows
private theorem box29424_15_gram45_run0_eq : (box29424_15_gram44_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b763a370a398a198a098b39690439672b762968194216321a970a0727162973291329032928181408320a098a287617486728472874276429132903292813240814021408420)) = box29424_15_gram45_run0 := by decide +kernel

private def box29424_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram45_run0.bind (run row29424Orientation.signs 7 0x91b6b1a56174ba73b763a370a398))).map Grid.toRows)
private def box29424_15_gram45_run32 : Option (Grid 12) := box29424_15_gram45_run32Rows.map Grid.ofRows
private theorem box29424_15_gram45_run32_eq : (box29424_15_gram45_run0.bind (run row29424Orientation.signs 7 0x91b6b1a56174ba73b763a370a398)) = box29424_15_gram45_run32 := by decide +kernel

private theorem box29424_15_gram45_run : box29424_15_gram44_left.bind (run row29424Orientation.signs 39 0x91b6b1a56174ba73b763a370a398a198a098b39690439672b762968194216321a970a0727162973291329032928181408320a098a287617486728472874276429132903292813240814021408420) = box29424_15_gram45_run32 :=
  run_from_eq row29424Orientation.signs 32 7 0x91b6b1a56174ba73b763a370a398a198a098b39690439672b762968194216321a970a0727162973291329032928181408320a098a287617486728472874276429132903292813240814021408420 box29424_15_gram45_run0_eq (box29424_15_gram45_run32_eq)

def box29424_15_gram45 : Tree 12 := .close 39 0x91b6b1a56174ba73b763a370a398a198a098b39690439672b762968194216321a970a0727162973291329032928181408320a098a287617486728472874276429132903292813240814021408420
private theorem box29424_15_gram45_checked : box29424_15_gram45.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram45_run (by decide +kernel)

private def box29424_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram44_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b753b392b19275a1b2919281a361b261ba51a398a198a1b5b1a575b3ba73b7636321a970a670a370a398a198a098a087b396b19661749043a082a67291329032968192819621862194216321a970734071408320a098a2846174a0727062874276426042973291329032928160213240814021408420))).map Grid.toRows)
private def box29424_15_gram46_run0 : Option (Grid 12) := box29424_15_gram46_run0Rows.map Grid.ofRows
private theorem box29424_15_gram46_run0_eq : (box29424_15_gram44_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b753b392b19275a1b2919281a361b261ba51a398a198a1b5b1a575b3ba73b7636321a970a670a370a398a198a098a087b396b19661749043a082a67291329032968192819621862194216321a970734071408320a098a2846174a0727062874276426042973291329032928160213240814021408420)) = box29424_15_gram46_run0 := by decide +kernel

private def box29424_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram46_run0.bind (run row29424Orientation.signs 29 0xb1a5ba73b753b392b19275a1b2919281a361b261ba51a398a198a1b5b1a575b3ba73b7636321a970a670a370a398a198a098a087b396b1966174))).map Grid.toRows)
private def box29424_15_gram46_run32 : Option (Grid 12) := box29424_15_gram46_run32Rows.map Grid.ofRows
private theorem box29424_15_gram46_run32_eq : (box29424_15_gram46_run0.bind (run row29424Orientation.signs 29 0xb1a5ba73b753b392b19275a1b2919281a361b261ba51a398a198a1b5b1a575b3ba73b7636321a970a670a370a398a198a098a087b396b1966174)) = box29424_15_gram46_run32 := by decide +kernel

private theorem box29424_15_gram46_run : box29424_15_gram44_right.bind (run row29424Orientation.signs 61 0xb1a5ba73b753b392b19275a1b2919281a361b261ba51a398a198a1b5b1a575b3ba73b7636321a970a670a370a398a198a098a087b396b19661749043a082a67291329032968192819621862194216321a970734071408320a098a2846174a0727062874276426042973291329032928160213240814021408420) = box29424_15_gram46_run32 :=
  run_from_eq row29424Orientation.signs 32 29 0xb1a5ba73b753b392b19275a1b2919281a361b261ba51a398a198a1b5b1a575b3ba73b7636321a970a670a370a398a198a098a087b396b19661749043a082a67291329032968192819621862194216321a970734071408320a098a2846174a0727062874276426042973291329032928160213240814021408420 box29424_15_gram46_run0_eq (box29424_15_gram46_run32_eq)

def box29424_15_gram46 : Tree 12 := .close 61 0xb1a5ba73b753b392b19275a1b2919281a361b261ba51a398a198a1b5b1a575b3ba73b7636321a970a670a370a398a198a098a087b396b19661749043a082a67291329032968192819621862194216321a970734071408320a098a2846174a0727062874276426042973291329032928160213240814021408420
private theorem box29424_15_gram46_checked : box29424_15_gram46.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram46_run (by decide +kernel)

def box29424_15_gram44 : Tree 12 := .split 6 0xa28797648742968181408420 2 4 (-110858604230259) box29424_15_gram45 box29424_15_gram46
private theorem box29424_15_gram44_checked : box29424_15_gram44.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram44_run box29424_15_gram44_left_eq box29424_15_gram44_right_eq box29424_15_gram45_checked box29424_15_gram46_checked

def box29424_15_gram40 : Tree 12 := .split 12 0x913292818672847276429132928132419421814021408420 0 8 (161895790387559) box29424_15_gram41 box29424_15_gram44
private theorem box29424_15_gram40_checked : box29424_15_gram40.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram40_run box29424_15_gram40_left_eq box29424_15_gram40_right_eq box29424_15_gram41_checked box29424_15_gram44_checked

def box29424_15_gram38 : Tree 12 := .split 6 0x217473407140708287408130 2 4 (-118688066641648) box29424_15_gram39 box29424_15_gram40
private theorem box29424_15_gram38_checked : box29424_15_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram38_run box29424_15_gram38_left_eq box29424_15_gram38_right_eq box29424_15_gram39_checked box29424_15_gram40_checked

def box29424_15_gram28 : Tree 12 := .split 4 0x8472876484727642 0 8 (152335176935183) box29424_15_gram29 box29424_15_gram38
private theorem box29424_15_gram28_checked : box29424_15_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram28_run box29424_15_gram28_left_eq box29424_15_gram28_right_eq box29424_15_gram29_checked box29424_15_gram38_checked

def box29424_15_gram26 : Tree 12 := .split 1 0x8420 2 4 (-134346991464426) box29424_15_gram27 box29424_15_gram28
theorem box29424_15_gram26_checked : box29424_15_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram26_run box29424_15_gram26_left_eq box29424_15_gram26_right_eq box29424_15_gram27_checked box29424_15_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
