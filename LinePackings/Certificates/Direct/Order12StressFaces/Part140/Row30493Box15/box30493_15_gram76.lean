module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box15.Bounds

/-! # Gram checks for row 30493 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_15_gram76_run : box30493_15_gram68_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram68_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram68_right

private def box30493_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram68_right 0 0 2 3 (88326794510341) false).map Grid.toRows)
private def box30493_15_gram76_left : Option (Grid 12) := box30493_15_gram76_leftRows.map Grid.ofRows
private theorem box30493_15_gram76_left_eq : splitChild? row30493Orientation.signs box30493_15_gram68_right 0 0 2 3 (88326794510341) false = box30493_15_gram76_left := by decide +kernel

private def box30493_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram68_right 0 0 2 3 (88326794510341) true).map Grid.toRows)
private def box30493_15_gram76_right : Option (Grid 12) := box30493_15_gram76_rightRows.map Grid.ofRows
private theorem box30493_15_gram76_right_eq : splitChild? row30493Orientation.signs box30493_15_gram68_right 0 0 2 3 (88326794510341) true = box30493_15_gram76_right := by decide +kernel

private def box30493_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram76_left.bind (run row30493Orientation.signs 24 0xa1b3b860b560b160b075a083b560a3b8b375b075b860b560b175b0758073875386536352605275327032503240313120))).map Grid.toRows)
private def box30493_15_gram77_run0 : Option (Grid 12) := box30493_15_gram77_run0Rows.map Grid.ofRows
private theorem box30493_15_gram77_run0_eq : (box30493_15_gram76_left.bind (run row30493Orientation.signs 24 0xa1b3b860b560b160b075a083b560a3b8b375b075b860b560b175b0758073875386536352605275327032503240313120)) = box30493_15_gram77_run0 := by decide +kernel

private theorem box30493_15_gram77_run : box30493_15_gram76_left.bind (run row30493Orientation.signs 24 0xa1b3b860b560b160b075a083b560a3b8b375b075b860b560b175b0758073875386536352605275327032503240313120) = box30493_15_gram77_run0 :=
  box30493_15_gram77_run0_eq

private def box30493_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram77_run0 0 0 3 5 (-100119530428540) false).map Grid.toRows)
private def box30493_15_gram77_left : Option (Grid 12) := box30493_15_gram77_leftRows.map Grid.ofRows
private theorem box30493_15_gram77_left_eq : splitChild? row30493Orientation.signs box30493_15_gram77_run0 0 0 3 5 (-100119530428540) false = box30493_15_gram77_left := by decide +kernel

private def box30493_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram77_run0 0 0 3 5 (-100119530428540) true).map Grid.toRows)
private def box30493_15_gram77_right : Option (Grid 12) := box30493_15_gram77_rightRows.map Grid.ofRows
private theorem box30493_15_gram77_right_eq : splitChild? row30493Orientation.signs box30493_15_gram77_run0 0 0 3 5 (-100119530428540) true = box30493_15_gram77_right := by decide +kernel

private def box30493_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram77_left.bind (run row30493Orientation.signs 32 0xa0b8a041a6b0b8a0b860b560b075a1b3a382a041b560a286b075a1b3a6b0a280b560b160a3b8a0b85497a286b375b175b075b860b5603120b07580738753865382537153215363526052953275325032a041))).map Grid.toRows)
private def box30493_15_gram78_run0 : Option (Grid 12) := box30493_15_gram78_run0Rows.map Grid.ofRows
private theorem box30493_15_gram78_run0_eq : (box30493_15_gram77_left.bind (run row30493Orientation.signs 32 0xa0b8a041a6b0b8a0b860b560b075a1b3a382a041b560a286b075a1b3a6b0a280b560b160a3b8a0b85497a286b375b175b075b860b5603120b07580738753865382537153215363526052953275325032a041)) = box30493_15_gram78_run0 := by decide +kernel

private def box30493_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram78_run0.bind (run row30493Orientation.signs 9 0xa0b8a041a6b0b8a0b860b560b075a1b3a382))).map Grid.toRows)
private def box30493_15_gram78_run32 : Option (Grid 12) := box30493_15_gram78_run32Rows.map Grid.ofRows
private theorem box30493_15_gram78_run32_eq : (box30493_15_gram78_run0.bind (run row30493Orientation.signs 9 0xa0b8a041a6b0b8a0b860b560b075a1b3a382)) = box30493_15_gram78_run32 := by decide +kernel

private theorem box30493_15_gram78_run : box30493_15_gram77_left.bind (run row30493Orientation.signs 41 0xa0b8a041a6b0b8a0b860b560b075a1b3a382a041b560a286b075a1b3a6b0a280b560b160a3b8a0b85497a286b375b175b075b860b5603120b07580738753865382537153215363526052953275325032a041) = box30493_15_gram78_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0xa0b8a041a6b0b8a0b860b560b075a1b3a382a041b560a286b075a1b3a6b0a280b560b160a3b8a0b85497a286b375b175b075b860b5603120b07580738753865382537153215363526052953275325032a041 box30493_15_gram78_run0_eq (box30493_15_gram78_run32_eq)

private def box30493_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram78_run32 0 0 2 3 (86078701335082) false).map Grid.toRows)
private def box30493_15_gram78_left : Option (Grid 12) := box30493_15_gram78_leftRows.map Grid.ofRows
private theorem box30493_15_gram78_left_eq : splitChild? row30493Orientation.signs box30493_15_gram78_run32 0 0 2 3 (86078701335082) false = box30493_15_gram78_left := by decide +kernel

private def box30493_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram78_run32 0 0 2 3 (86078701335082) true).map Grid.toRows)
private def box30493_15_gram78_right : Option (Grid 12) := box30493_15_gram78_rightRows.map Grid.ofRows
private theorem box30493_15_gram78_right_eq : splitChild? row30493Orientation.signs box30493_15_gram78_run32 0 0 2 3 (86078701335082) true = box30493_15_gram78_right := by decide +kernel

private def box30493_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram78_left.bind (run row30493Orientation.signs 32 0x81949184817398a284a28492918231823152a94291327132a28142812180816071203120861084ba81baa286928698539832a6b0b860b160a1608160b45061502150a086b0758073956387538653825363526052753270325032a041a6b0a160))).map Grid.toRows)
private def box30493_15_gram79_run0 : Option (Grid 12) := box30493_15_gram79_run0Rows.map Grid.ofRows
private theorem box30493_15_gram79_run0_eq : (box30493_15_gram78_left.bind (run row30493Orientation.signs 32 0x81949184817398a284a28492918231823152a94291327132a28142812180816071203120861084ba81baa286928698539832a6b0b860b160a1608160b45061502150a086b0758073956387538653825363526052753270325032a041a6b0a160)) = box30493_15_gram79_run0 := by decide +kernel

private def box30493_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram79_run0.bind (run row30493Orientation.signs 16 0x81949184817398a284a28492918231823152a94291327132a281428121808160))).map Grid.toRows)
private def box30493_15_gram79_run32 : Option (Grid 12) := box30493_15_gram79_run32Rows.map Grid.ofRows
private theorem box30493_15_gram79_run32_eq : (box30493_15_gram79_run0.bind (run row30493Orientation.signs 16 0x81949184817398a284a28492918231823152a94291327132a281428121808160)) = box30493_15_gram79_run32 := by decide +kernel

private theorem box30493_15_gram79_run : box30493_15_gram78_left.bind (run row30493Orientation.signs 48 0x81949184817398a284a28492918231823152a94291327132a28142812180816071203120861084ba81baa286928698539832a6b0b860b160a1608160b45061502150a086b0758073956387538653825363526052753270325032a041a6b0a160) = box30493_15_gram79_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0x81949184817398a284a28492918231823152a94291327132a28142812180816071203120861084ba81baa286928698539832a6b0b860b160a1608160b45061502150a086b0758073956387538653825363526052753270325032a041a6b0a160 box30493_15_gram79_run0_eq (box30493_15_gram79_run32_eq)

def box30493_15_gram79 : Tree 12 := .close 48 0x81949184817398a284a28492918231823152a94291327132a28142812180816071203120861084ba81baa286928698539832a6b0b860b160a1608160b45061502150a086b0758073956387538653825363526052753270325032a041a6b0a160
private theorem box30493_15_gram79_checked : box30493_15_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram78_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram79_run (by decide +kernel)

private def box30493_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram78_right.bind (run row30493Orientation.signs 13 0x821081bab860b1608160b0758653815363526052753270325032))).map Grid.toRows)
private def box30493_15_gram80_run0 : Option (Grid 12) := box30493_15_gram80_run0Rows.map Grid.ofRows
private theorem box30493_15_gram80_run0_eq : (box30493_15_gram78_right.bind (run row30493Orientation.signs 13 0x821081bab860b1608160b0758653815363526052753270325032)) = box30493_15_gram80_run0 := by decide +kernel

private theorem box30493_15_gram80_run : box30493_15_gram78_right.bind (run row30493Orientation.signs 13 0x821081bab860b1608160b0758653815363526052753270325032) = box30493_15_gram80_run0 :=
  box30493_15_gram80_run0_eq

def box30493_15_gram80 : Tree 12 := .close 13 0x821081bab860b1608160b0758653815363526052753270325032
private theorem box30493_15_gram80_checked : box30493_15_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram80_run (by decide +kernel)

def box30493_15_gram78 : Tree 12 := .split 41 0xa0b8a041a6b0b8a0b860b560b075a1b3a382a041b560a286b075a1b3a6b0a280b560b160a3b8a0b85497a286b375b175b075b860b5603120b07580738753865382537153215363526052953275325032a041 2 3 (86078701335082) box30493_15_gram79 box30493_15_gram80
private theorem box30493_15_gram78_checked : box30493_15_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram77_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram78_run box30493_15_gram78_left_eq box30493_15_gram78_right_eq box30493_15_gram79_checked box30493_15_gram80_checked

private def box30493_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram77_right.bind (run row30493Orientation.signs 32 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0a280b860b560b160a0b8a286b375b075a1b3a382a041a6b0b860b560b160a160a0b8a286b375b075a041a6b0a280b860b560a0b8b075a1b3a041b860b560b160a16071203120a3b8a0b8b375b0759832a6b0b860b5602150a0b8b175b07580738753865382536352605275325032a041))).map Grid.toRows)
private def box30493_15_gram81_run0 : Option (Grid 12) := box30493_15_gram81_run0Rows.map Grid.ofRows
private theorem box30493_15_gram81_run0_eq : (box30493_15_gram77_right.bind (run row30493Orientation.signs 32 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0a280b860b560b160a0b8a286b375b075a1b3a382a041a6b0b860b560b160a160a0b8a286b375b075a041a6b0a280b860b560a0b8b075a1b3a041b860b560b160a16071203120a3b8a0b8b375b0759832a6b0b860b5602150a0b8b175b07580738753865382536352605275325032a041)) = box30493_15_gram81_run0 := by decide +kernel

private def box30493_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram81_run0.bind (run row30493Orientation.signs 32 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0a280b860b560b160a0b8a286b375b075a1b3a382a041a6b0b860b560b160a160a0b8a286b375b075a041a6b0a280b860))).map Grid.toRows)
private def box30493_15_gram81_run32 : Option (Grid 12) := box30493_15_gram81_run32Rows.map Grid.ofRows
private theorem box30493_15_gram81_run32_eq : (box30493_15_gram81_run0.bind (run row30493Orientation.signs 32 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0a280b860b560b160a0b8a286b375b075a1b3a382a041a6b0b860b560b160a160a0b8a286b375b075a041a6b0a280b860)) = box30493_15_gram81_run32 := by decide +kernel

private def box30493_15_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram81_run32.bind (run row30493Orientation.signs 32 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8))).map Grid.toRows)
private def box30493_15_gram81_run64 : Option (Grid 12) := box30493_15_gram81_run64Rows.map Grid.ofRows
private theorem box30493_15_gram81_run64_eq : (box30493_15_gram81_run32.bind (run row30493Orientation.signs 32 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8)) = box30493_15_gram81_run64 := by decide +kernel

private def box30493_15_gram81_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram81_run64.bind (run row30493Orientation.signs 27 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075))).map Grid.toRows)
private def box30493_15_gram81_run96 : Option (Grid 12) := box30493_15_gram81_run96Rows.map Grid.ofRows
private theorem box30493_15_gram81_run96_eq : (box30493_15_gram81_run64.bind (run row30493Orientation.signs 27 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075)) = box30493_15_gram81_run96 := by decide +kernel

private theorem box30493_15_gram81_run : box30493_15_gram77_right.bind (run row30493Orientation.signs 123 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0a280b860b560b160a0b8a286b375b075a1b3a382a041a6b0b860b560b160a160a0b8a286b375b075a041a6b0a280b860b560a0b8b075a1b3a041b860b560b160a16071203120a3b8a0b8b375b0759832a6b0b860b5602150a0b8b175b07580738753865382536352605275325032a041) = box30493_15_gram81_run96 :=
  run_from_eq row30493Orientation.signs 32 91 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0a280b860b560b160a0b8a286b375b075a1b3a382a041a6b0b860b560b160a160a0b8a286b375b075a041a6b0a280b860b560a0b8b075a1b3a041b860b560b160a16071203120a3b8a0b8b375b0759832a6b0b860b5602150a0b8b175b07580738753865382536352605275325032a041 box30493_15_gram81_run0_eq (run_from_eq row30493Orientation.signs 32 59 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0a280b860b560b160a0b8a286b375b075a1b3a382a041a6b0b860b560b160a160a0b8a286b375b075a041a6b0a280b860 box30493_15_gram81_run32_eq (run_from_eq row30493Orientation.signs 32 27 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8 box30493_15_gram81_run64_eq (box30493_15_gram81_run96_eq)))

private def box30493_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram81_run96 0 0 2 3 (86078701335082) false).map Grid.toRows)
private def box30493_15_gram81_left : Option (Grid 12) := box30493_15_gram81_leftRows.map Grid.ofRows
private theorem box30493_15_gram81_left_eq : splitChild? row30493Orientation.signs box30493_15_gram81_run96 0 0 2 3 (86078701335082) false = box30493_15_gram81_left := by decide +kernel

private def box30493_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram81_run96 0 0 2 3 (86078701335082) true).map Grid.toRows)
private def box30493_15_gram81_right : Option (Grid 12) := box30493_15_gram81_rightRows.map Grid.ofRows
private theorem box30493_15_gram81_right_eq : splitChild? row30493Orientation.signs box30493_15_gram81_run96 0 0 2 3 (86078701335082) true = box30493_15_gram81_right := by decide +kernel

private def box30493_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram81_left.bind (run row30493Orientation.signs 32 0x518081baa185b175a194a5b3a9829832a280b860b560816071506150a28692869175b0759783807398639563875386538253635260529532753270325032a041a6b0))).map Grid.toRows)
private def box30493_15_gram82_run0 : Option (Grid 12) := box30493_15_gram82_run0Rows.map Grid.ofRows
private theorem box30493_15_gram82_run0_eq : (box30493_15_gram81_left.bind (run row30493Orientation.signs 32 0x518081baa185b175a194a5b3a9829832a280b860b560816071506150a28692869175b0759783807398639563875386538253635260529532753270325032a041a6b0)) = box30493_15_gram82_run0 := by decide +kernel

private def box30493_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram82_run0.bind (run row30493Orientation.signs 1 0x5180))).map Grid.toRows)
private def box30493_15_gram82_run32 : Option (Grid 12) := box30493_15_gram82_run32Rows.map Grid.ofRows
private theorem box30493_15_gram82_run32_eq : (box30493_15_gram82_run0.bind (run row30493Orientation.signs 1 0x5180)) = box30493_15_gram82_run32 := by decide +kernel

private theorem box30493_15_gram82_run : box30493_15_gram81_left.bind (run row30493Orientation.signs 33 0x518081baa185b175a194a5b3a9829832a280b860b560816071506150a28692869175b0759783807398639563875386538253635260529532753270325032a041a6b0) = box30493_15_gram82_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x518081baa185b175a194a5b3a9829832a280b860b560816071506150a28692869175b0759783807398639563875386538253635260529532753270325032a041a6b0 box30493_15_gram82_run0_eq (box30493_15_gram82_run32_eq)

def box30493_15_gram82 : Tree 12 := .close 33 0x518081baa185b175a194a5b3a9829832a280b860b560816071506150a28692869175b0759783807398639563875386538253635260529532753270325032a041a6b0
private theorem box30493_15_gram82_checked : box30493_15_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram82_run (by decide +kernel)

private def box30493_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram81_right.bind (run row30493Orientation.signs 20 0x821081baa185b175a5b3b860b56081607150b0758073875386538253215363526052753270325032))).map Grid.toRows)
private def box30493_15_gram83_run0 : Option (Grid 12) := box30493_15_gram83_run0Rows.map Grid.ofRows
private theorem box30493_15_gram83_run0_eq : (box30493_15_gram81_right.bind (run row30493Orientation.signs 20 0x821081baa185b175a5b3b860b56081607150b0758073875386538253215363526052753270325032)) = box30493_15_gram83_run0 := by decide +kernel

private theorem box30493_15_gram83_run : box30493_15_gram81_right.bind (run row30493Orientation.signs 20 0x821081baa185b175a5b3b860b56081607150b0758073875386538253215363526052753270325032) = box30493_15_gram83_run0 :=
  box30493_15_gram83_run0_eq

def box30493_15_gram83 : Tree 12 := .close 20 0x821081baa185b175a5b3b860b56081607150b0758073875386538253215363526052753270325032
private theorem box30493_15_gram83_checked : box30493_15_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram83_run (by decide +kernel)

def box30493_15_gram81 : Tree 12 := .split 123 0xa0b8a1b3b1a3a382a041b8a0a280a286a1b3b1a3a382a041a6b0a280a0b8a286a1b3b1a3a382a041a6b0b8a0a280a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a0b8a286a1b3b1a3a382a041a6b0b8a0a280b860b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0b8a0a280b560b160a0b8a286b375b075a1b3b1a3a382a041a6b0a280b860b560b160a0b8a286b375b075a1b3a382a041a6b0b860b560b160a160a0b8a286b375b075a041a6b0a280b860b560a0b8b075a1b3a041b860b560b160a16071203120a3b8a0b8b375b0759832a6b0b860b5602150a0b8b175b07580738753865382536352605275325032a041 2 3 (86078701335082) box30493_15_gram82 box30493_15_gram83
private theorem box30493_15_gram81_checked : box30493_15_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram81_run box30493_15_gram81_left_eq box30493_15_gram81_right_eq box30493_15_gram82_checked box30493_15_gram83_checked

def box30493_15_gram77 : Tree 12 := .split 24 0xa1b3b860b560b160b075a083b560a3b8b375b075b860b560b175b0758073875386536352605275327032503240313120 3 5 (-100119530428540) box30493_15_gram78 box30493_15_gram81
private theorem box30493_15_gram77_checked : box30493_15_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram77_run box30493_15_gram77_left_eq box30493_15_gram77_right_eq box30493_15_gram78_checked box30493_15_gram81_checked

private def box30493_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram76_right.bind (run row30493Orientation.signs 32 0xa0b8a041a6b0b8a0b860a160a0b8b075a041a6b0b8a0b560a160a0b8b075a041a6b0b8a0b860b560a160a0b8a041a6b0b8a0a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0b860b560a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0a680b860a0b8a085a5b3a1b3a083b853a041b560b160a3b8a5b7b375b075a1b3b860b560b160a3b8b375b0754031b860b560816086503120b175b0758073875321536052753270325032))).map Grid.toRows)
private def box30493_15_gram84_run0 : Option (Grid 12) := box30493_15_gram84_run0Rows.map Grid.ofRows
private theorem box30493_15_gram84_run0_eq : (box30493_15_gram76_right.bind (run row30493Orientation.signs 32 0xa0b8a041a6b0b8a0b860a160a0b8b075a041a6b0b8a0b560a160a0b8b075a041a6b0b8a0b860b560a160a0b8a041a6b0b8a0a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0b860b560a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0a680b860a0b8a085a5b3a1b3a083b853a041b560b160a3b8a5b7b375b075a1b3b860b560b160a3b8b375b0754031b860b560816086503120b175b0758073875321536052753270325032)) = box30493_15_gram84_run0 := by decide +kernel

private def box30493_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram84_run0.bind (run row30493Orientation.signs 32 0xa0b8a041a6b0b8a0b860a160a0b8b075a041a6b0b8a0b560a160a0b8b075a041a6b0b8a0b860b560a160a0b8a041a6b0b8a0a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0b860b560a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0a680b860a0b8a085a5b3))).map Grid.toRows)
private def box30493_15_gram84_run32 : Option (Grid 12) := box30493_15_gram84_run32Rows.map Grid.ofRows
private theorem box30493_15_gram84_run32_eq : (box30493_15_gram84_run0.bind (run row30493Orientation.signs 32 0xa0b8a041a6b0b8a0b860a160a0b8b075a041a6b0b8a0b560a160a0b8b075a041a6b0b8a0b860b560a160a0b8a041a6b0b8a0a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0b860b560a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0a680b860a0b8a085a5b3)) = box30493_15_gram84_run32 := by decide +kernel

private def box30493_15_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram84_run32.bind (run row30493Orientation.signs 22 0xa0b8a041a6b0b8a0b860a160a0b8b075a041a6b0b8a0b560a160a0b8b075a041a6b0b8a0b860b560a160a0b8))).map Grid.toRows)
private def box30493_15_gram84_run64 : Option (Grid 12) := box30493_15_gram84_run64Rows.map Grid.ofRows
private theorem box30493_15_gram84_run64_eq : (box30493_15_gram84_run32.bind (run row30493Orientation.signs 22 0xa0b8a041a6b0b8a0b860a160a0b8b075a041a6b0b8a0b560a160a0b8b075a041a6b0b8a0b860b560a160a0b8)) = box30493_15_gram84_run64 := by decide +kernel

private theorem box30493_15_gram84_run : box30493_15_gram76_right.bind (run row30493Orientation.signs 86 0xa0b8a041a6b0b8a0b860a160a0b8b075a041a6b0b8a0b560a160a0b8b075a041a6b0b8a0b860b560a160a0b8a041a6b0b8a0a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0b860b560a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0a680b860a0b8a085a5b3a1b3a083b853a041b560b160a3b8a5b7b375b075a1b3b860b560b160a3b8b375b0754031b860b560816086503120b175b0758073875321536052753270325032) = box30493_15_gram84_run64 :=
  run_from_eq row30493Orientation.signs 32 54 0xa0b8a041a6b0b8a0b860a160a0b8b075a041a6b0b8a0b560a160a0b8b075a041a6b0b8a0b860b560a160a0b8a041a6b0b8a0a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0b860b560a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0a680b860a0b8a085a5b3a1b3a083b853a041b560b160a3b8a5b7b375b075a1b3b860b560b160a3b8b375b0754031b860b560816086503120b175b0758073875321536052753270325032 box30493_15_gram84_run0_eq (run_from_eq row30493Orientation.signs 32 22 0xa0b8a041a6b0b8a0b860a160a0b8b075a041a6b0b8a0b560a160a0b8b075a041a6b0b8a0b860b560a160a0b8a041a6b0b8a0a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0b860b560a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0a680b860a0b8a085a5b3 box30493_15_gram84_run32_eq (box30493_15_gram84_run64_eq))

private def box30493_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram84_run64 0 0 3 5 (-100119530428540) false).map Grid.toRows)
private def box30493_15_gram84_left : Option (Grid 12) := box30493_15_gram84_leftRows.map Grid.ofRows
private theorem box30493_15_gram84_left_eq : splitChild? row30493Orientation.signs box30493_15_gram84_run64 0 0 3 5 (-100119530428540) false = box30493_15_gram84_left := by decide +kernel

private def box30493_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram84_run64 0 0 3 5 (-100119530428540) true).map Grid.toRows)
private def box30493_15_gram84_right : Option (Grid 12) := box30493_15_gram84_rightRows.map Grid.ofRows
private theorem box30493_15_gram84_right_eq : splitChild? row30493Orientation.signs box30493_15_gram84_run64 0 0 3 5 (-100119530428540) true = box30493_15_gram84_right := by decide +kernel

private def box30493_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram84_left.bind (run row30493Orientation.signs 31 0x50818061618081bab860b160b0a8b075815360727632a061a6b0b860b560a1603120a086b075807387538653615321536352605275325032a041a6b0a160))).map Grid.toRows)
private def box30493_15_gram85_run0 : Option (Grid 12) := box30493_15_gram85_run0Rows.map Grid.ofRows
private theorem box30493_15_gram85_run0_eq : (box30493_15_gram84_left.bind (run row30493Orientation.signs 31 0x50818061618081bab860b160b0a8b075815360727632a061a6b0b860b560a1603120a086b075807387538653615321536352605275325032a041a6b0a160)) = box30493_15_gram85_run0 := by decide +kernel

private theorem box30493_15_gram85_run : box30493_15_gram84_left.bind (run row30493Orientation.signs 31 0x50818061618081bab860b160b0a8b075815360727632a061a6b0b860b560a1603120a086b075807387538653615321536352605275325032a041a6b0a160) = box30493_15_gram85_run0 :=
  box30493_15_gram85_run0_eq

def box30493_15_gram85 : Tree 12 := .close 31 0x50818061618081bab860b160b0a8b075815360727632a061a6b0b860b560a1603120a086b075807387538653615321536352605275325032a041a6b0a160
private theorem box30493_15_gram85_checked : box30493_15_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram85_run (by decide +kernel)

private def box30493_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram84_right.bind (run row30493Orientation.signs 32 0x205350818160861081ba618586b0b8a0b860b16081bab0a8b075a061a6b0b860b560b160a160b0a8a086b075a061a6b0b860b560a086b075807387538653815361536352605275325032a041a6b0a160))).map Grid.toRows)
private def box30493_15_gram86_run0 : Option (Grid 12) := box30493_15_gram86_run0Rows.map Grid.ofRows
private theorem box30493_15_gram86_run0_eq : (box30493_15_gram84_right.bind (run row30493Orientation.signs 32 0x205350818160861081ba618586b0b8a0b860b16081bab0a8b075a061a6b0b860b560b160a160b0a8a086b075a061a6b0b860b560a086b075807387538653815361536352605275325032a041a6b0a160)) = box30493_15_gram86_run0 := by decide +kernel

private def box30493_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram86_run0.bind (run row30493Orientation.signs 8 0x205350818160861081ba618586b0b8a0))).map Grid.toRows)
private def box30493_15_gram86_run32 : Option (Grid 12) := box30493_15_gram86_run32Rows.map Grid.ofRows
private theorem box30493_15_gram86_run32_eq : (box30493_15_gram86_run0.bind (run row30493Orientation.signs 8 0x205350818160861081ba618586b0b8a0)) = box30493_15_gram86_run32 := by decide +kernel

private theorem box30493_15_gram86_run : box30493_15_gram84_right.bind (run row30493Orientation.signs 40 0x205350818160861081ba618586b0b8a0b860b16081bab0a8b075a061a6b0b860b560b160a160b0a8a086b075a061a6b0b860b560a086b075807387538653815361536352605275325032a041a6b0a160) = box30493_15_gram86_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x205350818160861081ba618586b0b8a0b860b16081bab0a8b075a061a6b0b860b560b160a160b0a8a086b075a061a6b0b860b560a086b075807387538653815361536352605275325032a041a6b0a160 box30493_15_gram86_run0_eq (box30493_15_gram86_run32_eq)

def box30493_15_gram86 : Tree 12 := .close 40 0x205350818160861081ba618586b0b8a0b860b16081bab0a8b075a061a6b0b860b560b160a160b0a8a086b075a061a6b0b860b560a086b075807387538653815361536352605275325032a041a6b0a160
private theorem box30493_15_gram86_checked : box30493_15_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram86_run (by decide +kernel)

def box30493_15_gram84 : Tree 12 := .split 86 0xa0b8a041a6b0b8a0b860a160a0b8b075a041a6b0b8a0b560a160a0b8b075a041a6b0b8a0b860b560a160a0b8a041a6b0b8a0a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0b860b560a160a0b8b075a041a6b0b8a0a160a0b8a041a6b0b8a0a680b860a0b8a085a5b3a1b3a083b853a041b560b160a3b8a5b7b375b075a1b3b860b560b160a3b8b375b0754031b860b560816086503120b175b0758073875321536052753270325032 3 5 (-100119530428540) box30493_15_gram85 box30493_15_gram86
private theorem box30493_15_gram84_checked : box30493_15_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram76_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram84_run box30493_15_gram84_left_eq box30493_15_gram84_right_eq box30493_15_gram85_checked box30493_15_gram86_checked

def box30493_15_gram76 : Tree 12 := .split 0 0x0 2 3 (88326794510341) box30493_15_gram77 box30493_15_gram84
theorem box30493_15_gram76_checked : box30493_15_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram76_run box30493_15_gram76_left_eq box30493_15_gram76_right_eq box30493_15_gram77_checked box30493_15_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
