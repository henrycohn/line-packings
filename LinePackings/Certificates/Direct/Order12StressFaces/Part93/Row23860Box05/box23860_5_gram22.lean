module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box05.Bounds

/-! # Gram checks for row 23860 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram0_right.bind (run row23860Orientation.signs 21 0x738521537532321073857532502121303210738521532130321021537532213032107385215321303210))).map Grid.toRows)
private def box23860_5_gram22_run0 : Option (Grid 12) := box23860_5_gram22_run0Rows.map Grid.ofRows
private theorem box23860_5_gram22_run0_eq : (box23860_5_gram0_right.bind (run row23860Orientation.signs 21 0x738521537532321073857532502121303210738521532130321021537532213032107385215321303210)) = box23860_5_gram22_run0 := by decide +kernel

private theorem box23860_5_gram22_run : box23860_5_gram0_right.bind (run row23860Orientation.signs 21 0x738521537532321073857532502121303210738521532130321021537532213032107385215321303210) = box23860_5_gram22_run0 :=
  box23860_5_gram22_run0_eq

private def box23860_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram22_run0 0 0 1 11 (157744806918971) false).map Grid.toRows)
private def box23860_5_gram22_left : Option (Grid 12) := box23860_5_gram22_leftRows.map Grid.ofRows
private theorem box23860_5_gram22_left_eq : splitChild? row23860Orientation.signs box23860_5_gram22_run0 0 0 1 11 (157744806918971) false = box23860_5_gram22_left := by decide +kernel

private def box23860_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram22_run0 0 0 1 11 (157744806918971) true).map Grid.toRows)
private def box23860_5_gram22_right : Option (Grid 12) := box23860_5_gram22_rightRows.map Grid.ofRows
private theorem box23860_5_gram22_right_eq : splitChild? row23860Orientation.signs box23860_5_gram22_run0 0 0 1 11 (157744806918971) true = box23860_5_gram22_right := by decide +kernel

private def box23860_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram22_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_5_gram23_run0 : Option (Grid 12) := box23860_5_gram23_run0Rows.map Grid.ofRows
private theorem box23860_5_gram23_run0_eq : (box23860_5_gram22_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_5_gram23_run0 := by decide +kernel

private theorem box23860_5_gram23_run : box23860_5_gram22_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_5_gram23_run0 :=
  box23860_5_gram23_run0_eq

private def box23860_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram23_run0 0 0 0 5 (163571857994420) false).map Grid.toRows)
private def box23860_5_gram23_left : Option (Grid 12) := box23860_5_gram23_leftRows.map Grid.ofRows
private theorem box23860_5_gram23_left_eq : splitChild? row23860Orientation.signs box23860_5_gram23_run0 0 0 0 5 (163571857994420) false = box23860_5_gram23_left := by decide +kernel

private def box23860_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram23_run0 0 0 0 5 (163571857994420) true).map Grid.toRows)
private def box23860_5_gram23_right : Option (Grid 12) := box23860_5_gram23_rightRows.map Grid.ofRows
private theorem box23860_5_gram23_right_eq : splitChild? row23860Orientation.signs box23860_5_gram23_run0 0 0 0 5 (163571857994420) true = box23860_5_gram23_right := by decide +kernel

private def box23860_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram23_left.bind (run row23860Orientation.signs 32 0x7420421074a994a797a497537453705395627532703240519231432150219460546092604260916021509540654061409530213053104310321061b5738560527532405150215460215065405310))).map Grid.toRows)
private def box23860_5_gram24_run0 : Option (Grid 12) := box23860_5_gram24_run0Rows.map Grid.ofRows
private theorem box23860_5_gram24_run0_eq : (box23860_5_gram23_left.bind (run row23860Orientation.signs 32 0x7420421074a994a797a497537453705395627532703240519231432150219460546092604260916021509540654061409530213053104310321061b5738560527532405150215460215065405310)) = box23860_5_gram24_run0 := by decide +kernel

private def box23860_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram24_run0.bind (run row23860Orientation.signs 7 0x7420421074a994a797a497537453))).map Grid.toRows)
private def box23860_5_gram24_run32 : Option (Grid 12) := box23860_5_gram24_run32Rows.map Grid.ofRows
private theorem box23860_5_gram24_run32_eq : (box23860_5_gram24_run0.bind (run row23860Orientation.signs 7 0x7420421074a994a797a497537453)) = box23860_5_gram24_run32 := by decide +kernel

private theorem box23860_5_gram24_run : box23860_5_gram23_left.bind (run row23860Orientation.signs 39 0x7420421074a994a797a497537453705395627532703240519231432150219460546092604260916021509540654061409530213053104310321061b5738560527532405150215460215065405310) = box23860_5_gram24_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x7420421074a994a797a497537453705395627532703240519231432150219460546092604260916021509540654061409530213053104310321061b5738560527532405150215460215065405310 box23860_5_gram24_run0_eq (box23860_5_gram24_run32_eq)

def box23860_5_gram24 : Tree 12 := .close 39 0x7420421074a994a797a497537453705395627532703240519231432150219460546092604260916021509540654061409530213053104310321061b5738560527532405150215460215065405310
private theorem box23860_5_gram24_checked : box23860_5_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram24_run (by decide +kernel)

private def box23860_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram23_right.bind (run row23860Orientation.signs 2 0x70325310))).map Grid.toRows)
private def box23860_5_gram25_run0 : Option (Grid 12) := box23860_5_gram25_run0Rows.map Grid.ofRows
private theorem box23860_5_gram25_run0_eq : (box23860_5_gram23_right.bind (run row23860Orientation.signs 2 0x70325310)) = box23860_5_gram25_run0 := by decide +kernel

private theorem box23860_5_gram25_run : box23860_5_gram23_right.bind (run row23860Orientation.signs 2 0x70325310) = box23860_5_gram25_run0 :=
  box23860_5_gram25_run0_eq

private def box23860_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram25_run0 0 0 1 11 (134169114948800) false).map Grid.toRows)
private def box23860_5_gram25_left : Option (Grid 12) := box23860_5_gram25_leftRows.map Grid.ofRows
private theorem box23860_5_gram25_left_eq : splitChild? row23860Orientation.signs box23860_5_gram25_run0 0 0 1 11 (134169114948800) false = box23860_5_gram25_left := by decide +kernel

private def box23860_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram25_run0 0 0 1 11 (134169114948800) true).map Grid.toRows)
private def box23860_5_gram25_right : Option (Grid 12) := box23860_5_gram25_rightRows.map Grid.ofRows
private theorem box23860_5_gram25_right_eq : splitChild? row23860Orientation.signs box23860_5_gram25_run0 0 0 1 11 (134169114948800) true = box23860_5_gram25_right := by decide +kernel

private def box23860_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram25_left.bind (run row23860Orientation.signs 5 0x61b542514051654054b1))).map Grid.toRows)
private def box23860_5_gram26_run0 : Option (Grid 12) := box23860_5_gram26_run0Rows.map Grid.ofRows
private theorem box23860_5_gram26_run0_eq : (box23860_5_gram25_left.bind (run row23860Orientation.signs 5 0x61b542514051654054b1)) = box23860_5_gram26_run0 := by decide +kernel

private theorem box23860_5_gram26_run : box23860_5_gram25_left.bind (run row23860Orientation.signs 5 0x61b542514051654054b1) = box23860_5_gram26_run0 :=
  box23860_5_gram26_run0_eq

private def box23860_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram26_run0 0 0 0 5 (184234024426866) false).map Grid.toRows)
private def box23860_5_gram26_left : Option (Grid 12) := box23860_5_gram26_leftRows.map Grid.ofRows
private theorem box23860_5_gram26_left_eq : splitChild? row23860Orientation.signs box23860_5_gram26_run0 0 0 0 5 (184234024426866) false = box23860_5_gram26_left := by decide +kernel

private def box23860_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram26_run0 0 0 0 5 (184234024426866) true).map Grid.toRows)
private def box23860_5_gram26_right : Option (Grid 12) := box23860_5_gram26_rightRows.map Grid.ofRows
private theorem box23860_5_gram26_right_eq : splitChild? row23860Orientation.signs box23860_5_gram26_run0 0 0 0 5 (184234024426866) true = box23860_5_gram26_right := by decide +kernel

private def box23860_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram26_left.bind (run row23860Orientation.signs 32 0x94a797a4975374a994a7738597a497539562753292b09460954074207385b253705395627532b26164b0b960946042604250321073856052b351b251b0514051215065405310))).map Grid.toRows)
private def box23860_5_gram27_run0 : Option (Grid 12) := box23860_5_gram27_run0Rows.map Grid.ofRows
private theorem box23860_5_gram27_run0_eq : (box23860_5_gram26_left.bind (run row23860Orientation.signs 32 0x94a797a4975374a994a7738597a497539562753292b09460954074207385b253705395627532b26164b0b960946042604250321073856052b351b251b0514051215065405310)) = box23860_5_gram27_run0 := by decide +kernel

private def box23860_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram27_run0.bind (run row23860Orientation.signs 3 0x94a797a49753))).map Grid.toRows)
private def box23860_5_gram27_run32 : Option (Grid 12) := box23860_5_gram27_run32Rows.map Grid.ofRows
private theorem box23860_5_gram27_run32_eq : (box23860_5_gram27_run0.bind (run row23860Orientation.signs 3 0x94a797a49753)) = box23860_5_gram27_run32 := by decide +kernel

private theorem box23860_5_gram27_run : box23860_5_gram26_left.bind (run row23860Orientation.signs 35 0x94a797a4975374a994a7738597a497539562753292b09460954074207385b253705395627532b26164b0b960946042604250321073856052b351b251b0514051215065405310) = box23860_5_gram27_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x94a797a4975374a994a7738597a497539562753292b09460954074207385b253705395627532b26164b0b960946042604250321073856052b351b251b0514051215065405310 box23860_5_gram27_run0_eq (box23860_5_gram27_run32_eq)

def box23860_5_gram27 : Tree 12 := .close 35 0x94a797a4975374a994a7738597a497539562753292b09460954074207385b253705395627532b26164b0b960946042604250321073856052b351b251b0514051215065405310
private theorem box23860_5_gram27_checked : box23860_5_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram27_run (by decide +kernel)

private def box23860_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram26_right.bind (run row23860Orientation.signs 16 0x321073852153753232107385215375323210215394b03210b051215095305310))).map Grid.toRows)
private def box23860_5_gram28_run0 : Option (Grid 12) := box23860_5_gram28_run0Rows.map Grid.ofRows
private theorem box23860_5_gram28_run0_eq : (box23860_5_gram26_right.bind (run row23860Orientation.signs 16 0x321073852153753232107385215375323210215394b03210b051215095305310)) = box23860_5_gram28_run0 := by decide +kernel

private theorem box23860_5_gram28_run : box23860_5_gram26_right.bind (run row23860Orientation.signs 16 0x321073852153753232107385215375323210215394b03210b051215095305310) = box23860_5_gram28_run0 :=
  box23860_5_gram28_run0_eq

private def box23860_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram28_run0 0 0 1 11 (122381268963715) false).map Grid.toRows)
private def box23860_5_gram28_left : Option (Grid 12) := box23860_5_gram28_leftRows.map Grid.ofRows
private theorem box23860_5_gram28_left_eq : splitChild? row23860Orientation.signs box23860_5_gram28_run0 0 0 1 11 (122381268963715) false = box23860_5_gram28_left := by decide +kernel

private def box23860_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram28_run0 0 0 1 11 (122381268963715) true).map Grid.toRows)
private def box23860_5_gram28_right : Option (Grid 12) := box23860_5_gram28_rightRows.map Grid.ofRows
private theorem box23860_5_gram28_right_eq : splitChild? row23860Orientation.signs box23860_5_gram28_run0 0 0 1 11 (122381268963715) true = box23860_5_gram28_right := by decide +kernel

private def box23860_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram28_left.bind (run row23860Orientation.signs 23 0xa573a543a532a3b9ba40a0727053a543a24342a7a394a24394b0a394745342534351405194b0b96054b1b351b051))).map Grid.toRows)
private def box23860_5_gram29_run0 : Option (Grid 12) := box23860_5_gram29_run0Rows.map Grid.ofRows
private theorem box23860_5_gram29_run0_eq : (box23860_5_gram28_left.bind (run row23860Orientation.signs 23 0xa573a543a532a3b9ba40a0727053a543a24342a7a394a24394b0a394745342534351405194b0b96054b1b351b051)) = box23860_5_gram29_run0 := by decide +kernel

private theorem box23860_5_gram29_run : box23860_5_gram28_left.bind (run row23860Orientation.signs 23 0xa573a543a532a3b9ba40a0727053a543a24342a7a394a24394b0a394745342534351405194b0b96054b1b351b051) = box23860_5_gram29_run0 :=
  box23860_5_gram29_run0_eq

def box23860_5_gram29 : Tree 12 := .close 23 0xa573a543a532a3b9ba40a0727053a543a24342a7a394a24394b0a394745342534351405194b0b96054b1b351b051
private theorem box23860_5_gram29_checked : box23860_5_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram29_run (by decide +kernel)

private def box23860_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram28_right.bind (run row23860Orientation.signs 32 0x74a994a797a4975374539562753294b092b0321074a994a721b5738597a497537453215395627532b2614351405194b092b0b9609540321061b521b57385b253753254b1b261b351b251b051))).map Grid.toRows)
private def box23860_5_gram30_run0 : Option (Grid 12) := box23860_5_gram30_run0Rows.map Grid.ofRows
private theorem box23860_5_gram30_run0_eq : (box23860_5_gram28_right.bind (run row23860Orientation.signs 32 0x74a994a797a4975374539562753294b092b0321074a994a721b5738597a497537453215395627532b2614351405194b092b0b9609540321061b521b57385b253753254b1b261b351b251b051)) = box23860_5_gram30_run0 := by decide +kernel

private def box23860_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram30_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975374539562))).map Grid.toRows)
private def box23860_5_gram30_run32 : Option (Grid 12) := box23860_5_gram30_run32Rows.map Grid.ofRows
private theorem box23860_5_gram30_run32_eq : (box23860_5_gram30_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975374539562)) = box23860_5_gram30_run32 := by decide +kernel

private theorem box23860_5_gram30_run : box23860_5_gram28_right.bind (run row23860Orientation.signs 38 0x74a994a797a4975374539562753294b092b0321074a994a721b5738597a497537453215395627532b2614351405194b092b0b9609540321061b521b57385b253753254b1b261b351b251b051) = box23860_5_gram30_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x74a994a797a4975374539562753294b092b0321074a994a721b5738597a497537453215395627532b2614351405194b092b0b9609540321061b521b57385b253753254b1b261b351b251b051 box23860_5_gram30_run0_eq (box23860_5_gram30_run32_eq)

def box23860_5_gram30 : Tree 12 := .close 38 0x74a994a797a4975374539562753294b092b0321074a994a721b5738597a497537453215395627532b2614351405194b092b0b9609540321061b521b57385b253753254b1b261b351b251b051
private theorem box23860_5_gram30_checked : box23860_5_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box23860_5_gram30_run (by decide +kernel)

def box23860_5_gram28 : Tree 12 := .split 16 0x321073852153753232107385215375323210215394b03210b051215095305310 1 11 (122381268963715) box23860_5_gram29 box23860_5_gram30
private theorem box23860_5_gram28_checked : box23860_5_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box23860_5_gram28_run box23860_5_gram28_left_eq box23860_5_gram28_right_eq box23860_5_gram29_checked box23860_5_gram30_checked

def box23860_5_gram26 : Tree 12 := .split 5 0x61b542514051654054b1 0 5 (184234024426866) box23860_5_gram27 box23860_5_gram28
private theorem box23860_5_gram26_checked : box23860_5_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box23860_5_gram26_run box23860_5_gram26_left_eq box23860_5_gram26_right_eq box23860_5_gram27_checked box23860_5_gram28_checked

private def box23860_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram25_right.bind (run row23860Orientation.signs 32 0x61b521b57385215365b295626052b261321061b5b253215365b2b3527532b32194b064b021b57385b253b261b321321061b521b5b253215365b2b261b061b321321061b521b5b253215365b26052b261b321321061b521b5b253215365b27532b261b321321061b521b57385b253215365b2b261b321321021b5b2532153b261b321321061b521b52153b2616540321061b521b565b2b26143514251405143b061b5b25365b2753254b1b351b251b051))).map Grid.toRows)
private def box23860_5_gram31_run0 : Option (Grid 12) := box23860_5_gram31_run0Rows.map Grid.ofRows
private theorem box23860_5_gram31_run0_eq : (box23860_5_gram25_right.bind (run row23860Orientation.signs 32 0x61b521b57385215365b295626052b261321061b5b253215365b2b3527532b32194b064b021b57385b253b261b321321061b521b5b253215365b2b261b061b321321061b521b5b253215365b26052b261b321321061b521b5b253215365b27532b261b321321061b521b57385b253215365b2b261b321321021b5b2532153b261b321321061b521b52153b2616540321061b521b565b2b26143514251405143b061b5b25365b2753254b1b351b251b051)) = box23860_5_gram31_run0 := by decide +kernel

private def box23860_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram31_run0.bind (run row23860Orientation.signs 32 0x61b521b57385215365b295626052b261321061b5b253215365b2b3527532b32194b064b021b57385b253b261b321321061b521b5b253215365b2b261b061b321321061b521b5b253215365b26052b261b321321061b521b5b253215365b27532b261b321321061b521b57385b2532153))).map Grid.toRows)
private def box23860_5_gram31_run32 : Option (Grid 12) := box23860_5_gram31_run32Rows.map Grid.ofRows
private theorem box23860_5_gram31_run32_eq : (box23860_5_gram31_run0.bind (run row23860Orientation.signs 32 0x61b521b57385215365b295626052b261321061b5b253215365b2b3527532b32194b064b021b57385b253b261b321321061b521b5b253215365b2b261b061b321321061b521b5b253215365b26052b261b321321061b521b5b253215365b27532b261b321321061b521b57385b2532153)) = box23860_5_gram31_run32 := by decide +kernel

private def box23860_5_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram31_run32.bind (run row23860Orientation.signs 24 0x61b521b57385215365b295626052b261321061b5b253215365b2b3527532b32194b064b021b57385b253b261b3213210))).map Grid.toRows)
private def box23860_5_gram31_run64 : Option (Grid 12) := box23860_5_gram31_run64Rows.map Grid.ofRows
private theorem box23860_5_gram31_run64_eq : (box23860_5_gram31_run32.bind (run row23860Orientation.signs 24 0x61b521b57385215365b295626052b261321061b5b253215365b2b3527532b32194b064b021b57385b253b261b3213210)) = box23860_5_gram31_run64 := by decide +kernel

private theorem box23860_5_gram31_run : box23860_5_gram25_right.bind (run row23860Orientation.signs 88 0x61b521b57385215365b295626052b261321061b5b253215365b2b3527532b32194b064b021b57385b253b261b321321061b521b5b253215365b2b261b061b321321061b521b5b253215365b26052b261b321321061b521b5b253215365b27532b261b321321061b521b57385b253215365b2b261b321321021b5b2532153b261b321321061b521b52153b2616540321061b521b565b2b26143514251405143b061b5b25365b2753254b1b351b251b051) = box23860_5_gram31_run64 :=
  run_from_eq row23860Orientation.signs 32 56 0x61b521b57385215365b295626052b261321061b5b253215365b2b3527532b32194b064b021b57385b253b261b321321061b521b5b253215365b2b261b061b321321061b521b5b253215365b26052b261b321321061b521b5b253215365b27532b261b321321061b521b57385b253215365b2b261b321321021b5b2532153b261b321321061b521b52153b2616540321061b521b565b2b26143514251405143b061b5b25365b2753254b1b351b251b051 box23860_5_gram31_run0_eq (run_from_eq row23860Orientation.signs 32 24 0x61b521b57385215365b295626052b261321061b5b253215365b2b3527532b32194b064b021b57385b253b261b321321061b521b5b253215365b2b261b061b321321061b521b5b253215365b26052b261b321321061b521b5b253215365b27532b261b321321061b521b57385b2532153 box23860_5_gram31_run32_eq (box23860_5_gram31_run64_eq))

private def box23860_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram31_run64 0 0 0 5 (184234024426866) false).map Grid.toRows)
private def box23860_5_gram31_left : Option (Grid 12) := box23860_5_gram31_leftRows.map Grid.ofRows
private theorem box23860_5_gram31_left_eq : splitChild? row23860Orientation.signs box23860_5_gram31_run64 0 0 0 5 (184234024426866) false = box23860_5_gram31_left := by decide +kernel

private def box23860_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram31_run64 0 0 0 5 (184234024426866) true).map Grid.toRows)
private def box23860_5_gram31_right : Option (Grid 12) := box23860_5_gram31_rightRows.map Grid.ofRows
private theorem box23860_5_gram31_right_eq : splitChild? row23860Orientation.signs box23860_5_gram31_run64 0 0 0 5 (184234024426866) true = box23860_5_gram31_right := by decide +kernel

private def box23860_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram31_left.bind (run row23860Orientation.signs 22 0xb052b261b061602161b021b0b160612021b5b253b3526052b261b061b351b251b05161b02150654053103210))).map Grid.toRows)
private def box23860_5_gram32_run0 : Option (Grid 12) := box23860_5_gram32_run0Rows.map Grid.ofRows
private theorem box23860_5_gram32_run0_eq : (box23860_5_gram31_left.bind (run row23860Orientation.signs 22 0xb052b261b061602161b021b0b160612021b5b253b3526052b261b061b351b251b05161b02150654053103210)) = box23860_5_gram32_run0 := by decide +kernel

private theorem box23860_5_gram32_run : box23860_5_gram31_left.bind (run row23860Orientation.signs 22 0xb052b261b061602161b021b0b160612021b5b253b3526052b261b061b351b251b05161b02150654053103210) = box23860_5_gram32_run0 :=
  box23860_5_gram32_run0_eq

def box23860_5_gram32 : Tree 12 := .close 22 0xb052b261b061602161b021b0b160612021b5b253b3526052b261b061b351b251b05161b02150654053103210
private theorem box23860_5_gram32_checked : box23860_5_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram32_run (by decide +kernel)

private def box23860_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram31_right.bind (run row23860Orientation.signs 32 0x74a994a797a497537453753243214260321074a994a7957621b5738597a49753745365b2956260527532b2617621432192b0321074a976b861b521b5738571b497a497537453b253215365b29562b352b7327532713286b1b261432194b092b0b9604260b720321021b5738571b47453b253215360527532b261b351b051405143214260954053103210))).map Grid.toRows)
private def box23860_5_gram33_run0 : Option (Grid 12) := box23860_5_gram33_run0Rows.map Grid.ofRows
private theorem box23860_5_gram33_run0_eq : (box23860_5_gram31_right.bind (run row23860Orientation.signs 32 0x74a994a797a497537453753243214260321074a994a7957621b5738597a49753745365b2956260527532b2617621432192b0321074a976b861b521b5738571b497a497537453b253215365b29562b352b7327532713286b1b261432194b092b0b9604260b720321021b5738571b47453b253215360527532b261b351b051405143214260954053103210)) = box23860_5_gram33_run0 := by decide +kernel

private def box23860_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram33_run0.bind (run row23860Orientation.signs 32 0x74a994a797a497537453753243214260321074a994a7957621b5738597a49753745365b2956260527532b2617621432192b0321074a976b861b521b5738571b497a497537453b2532153))).map Grid.toRows)
private def box23860_5_gram33_run32 : Option (Grid 12) := box23860_5_gram33_run32Rows.map Grid.ofRows
private theorem box23860_5_gram33_run32_eq : (box23860_5_gram33_run0.bind (run row23860Orientation.signs 32 0x74a994a797a497537453753243214260321074a994a7957621b5738597a49753745365b2956260527532b2617621432192b0321074a976b861b521b5738571b497a497537453b2532153)) = box23860_5_gram33_run32 := by decide +kernel

private def box23860_5_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram33_run32.bind (run row23860Orientation.signs 5 0x74a994a797a497537453))).map Grid.toRows)
private def box23860_5_gram33_run64 : Option (Grid 12) := box23860_5_gram33_run64Rows.map Grid.ofRows
private theorem box23860_5_gram33_run64_eq : (box23860_5_gram33_run32.bind (run row23860Orientation.signs 5 0x74a994a797a497537453)) = box23860_5_gram33_run64 := by decide +kernel

private theorem box23860_5_gram33_run : box23860_5_gram31_right.bind (run row23860Orientation.signs 69 0x74a994a797a497537453753243214260321074a994a7957621b5738597a49753745365b2956260527532b2617621432192b0321074a976b861b521b5738571b497a497537453b253215365b29562b352b7327532713286b1b261432194b092b0b9604260b720321021b5738571b47453b253215360527532b261b351b051405143214260954053103210) = box23860_5_gram33_run64 :=
  run_from_eq row23860Orientation.signs 32 37 0x74a994a797a497537453753243214260321074a994a7957621b5738597a49753745365b2956260527532b2617621432192b0321074a976b861b521b5738571b497a497537453b253215365b29562b352b7327532713286b1b261432194b092b0b9604260b720321021b5738571b47453b253215360527532b261b351b051405143214260954053103210 box23860_5_gram33_run0_eq (run_from_eq row23860Orientation.signs 32 5 0x74a994a797a497537453753243214260321074a994a7957621b5738597a49753745365b2956260527532b2617621432192b0321074a976b861b521b5738571b497a497537453b2532153 box23860_5_gram33_run32_eq (box23860_5_gram33_run64_eq))

def box23860_5_gram33 : Tree 12 := .close 69 0x74a994a797a497537453753243214260321074a994a7957621b5738597a49753745365b2956260527532b2617621432192b0321074a976b861b521b5738571b497a497537453b253215365b29562b352b7327532713286b1b261432194b092b0b9604260b720321021b5738571b47453b253215360527532b261b351b051405143214260954053103210
private theorem box23860_5_gram33_checked : box23860_5_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box23860_5_gram33_run (by decide +kernel)

def box23860_5_gram31 : Tree 12 := .split 88 0x61b521b57385215365b295626052b261321061b5b253215365b2b3527532b32194b064b021b57385b253b261b321321061b521b5b253215365b2b261b061b321321061b521b5b253215365b26052b261b321321061b521b5b253215365b27532b261b321321061b521b57385b253215365b2b261b321321021b5b2532153b261b321321061b521b52153b2616540321061b521b565b2b26143514251405143b061b5b25365b2753254b1b351b251b051 0 5 (184234024426866) box23860_5_gram32 box23860_5_gram33
private theorem box23860_5_gram31_checked : box23860_5_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box23860_5_gram31_run box23860_5_gram31_left_eq box23860_5_gram31_right_eq box23860_5_gram32_checked box23860_5_gram33_checked

def box23860_5_gram25 : Tree 12 := .split 2 0x70325310 1 11 (134169114948800) box23860_5_gram26 box23860_5_gram31
private theorem box23860_5_gram25_checked : box23860_5_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box23860_5_gram25_run box23860_5_gram25_left_eq box23860_5_gram25_right_eq box23860_5_gram26_checked box23860_5_gram31_checked

def box23860_5_gram23 : Tree 12 := .split 1 0x54b1 0 5 (163571857994420) box23860_5_gram24 box23860_5_gram25
private theorem box23860_5_gram23_checked : box23860_5_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box23860_5_gram23_run box23860_5_gram23_left_eq box23860_5_gram23_right_eq box23860_5_gram24_checked box23860_5_gram25_checked

private def box23860_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram22_right.bind (run row23860Orientation.signs 24 0xb21021b5b265b25365b2b062b321b120321021b5b265b25365b2b32121b0b120321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_5_gram34_run0 : Option (Grid 12) := box23860_5_gram34_run0Rows.map Grid.ofRows
private theorem box23860_5_gram34_run0_eq : (box23860_5_gram22_right.bind (run row23860Orientation.signs 24 0xb21021b5b265b25365b2b062b321b120321021b5b265b25365b2b32121b0b120321021b5b26565b2b062b253b351b051)) = box23860_5_gram34_run0 := by decide +kernel

private theorem box23860_5_gram34_run : box23860_5_gram22_right.bind (run row23860Orientation.signs 24 0xb21021b5b265b25365b2b062b321b120321021b5b265b25365b2b32121b0b120321021b5b26565b2b062b253b351b051) = box23860_5_gram34_run0 :=
  box23860_5_gram34_run0_eq

def box23860_5_gram34 : Tree 12 := .close 24 0xb21021b5b265b25365b2b062b321b120321021b5b265b25365b2b32121b0b120321021b5b26565b2b062b253b351b051
private theorem box23860_5_gram34_checked : box23860_5_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box23860_5_gram34_run (by decide +kernel)

def box23860_5_gram22 : Tree 12 := .split 21 0x738521537532321073857532502121303210738521532130321021537532213032107385215321303210 1 11 (157744806918971) box23860_5_gram23 box23860_5_gram34
theorem box23860_5_gram22_checked : box23860_5_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_5_gram22_run box23860_5_gram22_left_eq box23860_5_gram22_right_eq box23860_5_gram23_checked box23860_5_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
