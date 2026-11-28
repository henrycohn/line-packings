module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_13_gram187_run : box12133_13_gram163_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram163_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram163_right

private def box12133_13_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram163_right 0 0 1 8 (186800457873884) false).map Grid.toRows)
private def box12133_13_gram187_left : Option (Grid 12) := box12133_13_gram187_leftRows.map Grid.ofRows
private theorem box12133_13_gram187_left_eq : splitChild? row12133Orientation.signs box12133_13_gram163_right 0 0 1 8 (186800457873884) false = box12133_13_gram187_left := by decide +kernel

private def box12133_13_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram163_right 0 0 1 8 (186800457873884) true).map Grid.toRows)
private def box12133_13_gram187_right : Option (Grid 12) := box12133_13_gram187_rightRows.map Grid.ofRows
private theorem box12133_13_gram187_right_eq : splitChild? row12133Orientation.signs box12133_13_gram163_right 0 0 1 8 (186800457873884) true = box12133_13_gram187_right := by decide +kernel

private def box12133_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram187_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031))).map Grid.toRows)
private def box12133_13_gram188_run0 : Option (Grid 12) := box12133_13_gram188_run0Rows.map Grid.ofRows
private theorem box12133_13_gram188_run0_eq : (box12133_13_gram187_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031)) = box12133_13_gram188_run0 := by decide +kernel

private theorem box12133_13_gram188_run : box12133_13_gram187_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031) = box12133_13_gram188_run0 :=
  box12133_13_gram188_run0_eq

private def box12133_13_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram188_run0 0 0 4 8 (85906717444540) false).map Grid.toRows)
private def box12133_13_gram188_left : Option (Grid 12) := box12133_13_gram188_leftRows.map Grid.ofRows
private theorem box12133_13_gram188_left_eq : splitChild? row12133Orientation.signs box12133_13_gram188_run0 0 0 4 8 (85906717444540) false = box12133_13_gram188_left := by decide +kernel

private def box12133_13_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram188_run0 0 0 4 8 (85906717444540) true).map Grid.toRows)
private def box12133_13_gram188_right : Option (Grid 12) := box12133_13_gram188_rightRows.map Grid.ofRows
private theorem box12133_13_gram188_right_eq : splitChild? row12133Orientation.signs box12133_13_gram188_run0 0 0 4 8 (85906717444540) true = box12133_13_gram188_right := by decide +kernel

private def box12133_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram188_left.bind (run row12133Orientation.signs 32 0x321032b421a442b343b1a25142512130321021bab1a451a454a1b2a1ba51a25154b851a45183b5a1ba51531054b85398509851a49384908443b1b5a1ba519031403154b851a4b384518343b1b5a1ba4154b85398ba8551a4b3849384b184518343b1b58054b8b4985398b198ba84b3849384b1849184b08443814081a841))).map Grid.toRows)
private def box12133_13_gram189_run0 : Option (Grid 12) := box12133_13_gram189_run0Rows.map Grid.ofRows
private theorem box12133_13_gram189_run0_eq : (box12133_13_gram188_left.bind (run row12133Orientation.signs 32 0x321032b421a442b343b1a25142512130321021bab1a451a454a1b2a1ba51a25154b851a45183b5a1ba51531054b85398509851a49384908443b1b5a1ba519031403154b851a4b384518343b1b5a1ba4154b85398ba8551a4b3849384b184518343b1b58054b8b4985398b198ba84b3849384b1849184b08443814081a841)) = box12133_13_gram189_run0 := by decide +kernel

private def box12133_13_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram189_run0.bind (run row12133Orientation.signs 31 0x321032b421a442b343b1a25142512130321021bab1a451a454a1b2a1ba51a25154b851a45183b5a1ba51531054b85398509851a49384908443b1b5a1ba51))).map Grid.toRows)
private def box12133_13_gram189_run32 : Option (Grid 12) := box12133_13_gram189_run32Rows.map Grid.ofRows
private theorem box12133_13_gram189_run32_eq : (box12133_13_gram189_run0.bind (run row12133Orientation.signs 31 0x321032b421a442b343b1a25142512130321021bab1a451a454a1b2a1ba51a25154b851a45183b5a1ba51531054b85398509851a49384908443b1b5a1ba51)) = box12133_13_gram189_run32 := by decide +kernel

private theorem box12133_13_gram189_run : box12133_13_gram188_left.bind (run row12133Orientation.signs 63 0x321032b421a442b343b1a25142512130321021bab1a451a454a1b2a1ba51a25154b851a45183b5a1ba51531054b85398509851a49384908443b1b5a1ba519031403154b851a4b384518343b1b5a1ba4154b85398ba8551a4b3849384b184518343b1b58054b8b4985398b198ba84b3849384b1849184b08443814081a841) = box12133_13_gram189_run32 :=
  run_from_eq row12133Orientation.signs 32 31 0x321032b421a442b343b1a25142512130321021bab1a451a454a1b2a1ba51a25154b851a45183b5a1ba51531054b85398509851a49384908443b1b5a1ba519031403154b851a4b384518343b1b5a1ba4154b85398ba8551a4b3849384b184518343b1b58054b8b4985398b198ba84b3849384b1849184b08443814081a841 box12133_13_gram189_run0_eq (box12133_13_gram189_run32_eq)

def box12133_13_gram189 : Tree 12 := .close 63 0x321032b421a442b343b1a25142512130321021bab1a451a454a1b2a1ba51a25154b851a45183b5a1ba51531054b85398509851a49384908443b1b5a1ba519031403154b851a4b384518343b1b5a1ba4154b85398ba8551a4b3849384b184518343b1b58054b8b4985398b198ba84b3849384b1849184b08443814081a841
private theorem box12133_13_gram189_checked : box12133_13_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram188_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram189_run (by decide +kernel)

private def box12133_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram188_right.bind (run row12133Orientation.signs 32 0x54b851a45183b5a1531054b851a4b5a1ba5154b851a45183b5a1531054b851a4b5a1ba5154b8539851a49384518343b1b5a1ba5154b8539851a4b5a1ba5154b851a4b5a154b851a4b3849384518343b1b5a154b85398a6b7b7a6ba85a8b451a4b3849384518343b1b5a154b85398ba85b3849384518343b1b5a15380509890845183ba419031b4985398b198ba85ba84b3849384918443814081a841))).map Grid.toRows)
private def box12133_13_gram190_run0 : Option (Grid 12) := box12133_13_gram190_run0Rows.map Grid.ofRows
private theorem box12133_13_gram190_run0_eq : (box12133_13_gram188_right.bind (run row12133Orientation.signs 32 0x54b851a45183b5a1531054b851a4b5a1ba5154b851a45183b5a1531054b851a4b5a1ba5154b8539851a49384518343b1b5a1ba5154b8539851a4b5a1ba5154b851a4b5a154b851a4b3849384518343b1b5a154b85398a6b7b7a6ba85a8b451a4b3849384518343b1b5a154b85398ba85b3849384518343b1b5a15380509890845183ba419031b4985398b198ba85ba84b3849384918443814081a841)) = box12133_13_gram190_run0 := by decide +kernel

private def box12133_13_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram190_run0.bind (run row12133Orientation.signs 32 0x54b851a45183b5a1531054b851a4b5a1ba5154b851a45183b5a1531054b851a4b5a1ba5154b8539851a49384518343b1b5a1ba5154b8539851a4b5a1ba5154b851a4b5a154b851a4b3849384518343b1b5a154b85398a6b7b7a6ba85))).map Grid.toRows)
private def box12133_13_gram190_run32 : Option (Grid 12) := box12133_13_gram190_run32Rows.map Grid.ofRows
private theorem box12133_13_gram190_run32_eq : (box12133_13_gram190_run0.bind (run row12133Orientation.signs 32 0x54b851a45183b5a1531054b851a4b5a1ba5154b851a45183b5a1531054b851a4b5a1ba5154b8539851a49384518343b1b5a1ba5154b8539851a4b5a1ba5154b851a4b5a154b851a4b3849384518343b1b5a154b85398a6b7b7a6ba85)) = box12133_13_gram190_run32 := by decide +kernel

private def box12133_13_gram190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram190_run32.bind (run row12133Orientation.signs 14 0x54b851a45183b5a1531054b851a4b5a1ba5154b851a45183b5a15310))).map Grid.toRows)
private def box12133_13_gram190_run64 : Option (Grid 12) := box12133_13_gram190_run64Rows.map Grid.ofRows
private theorem box12133_13_gram190_run64_eq : (box12133_13_gram190_run32.bind (run row12133Orientation.signs 14 0x54b851a45183b5a1531054b851a4b5a1ba5154b851a45183b5a15310)) = box12133_13_gram190_run64 := by decide +kernel

private theorem box12133_13_gram190_run : box12133_13_gram188_right.bind (run row12133Orientation.signs 78 0x54b851a45183b5a1531054b851a4b5a1ba5154b851a45183b5a1531054b851a4b5a1ba5154b8539851a49384518343b1b5a1ba5154b8539851a4b5a1ba5154b851a4b5a154b851a4b3849384518343b1b5a154b85398a6b7b7a6ba85a8b451a4b3849384518343b1b5a154b85398ba85b3849384518343b1b5a15380509890845183ba419031b4985398b198ba85ba84b3849384918443814081a841) = box12133_13_gram190_run64 :=
  run_from_eq row12133Orientation.signs 32 46 0x54b851a45183b5a1531054b851a4b5a1ba5154b851a45183b5a1531054b851a4b5a1ba5154b8539851a49384518343b1b5a1ba5154b8539851a4b5a1ba5154b851a4b5a154b851a4b3849384518343b1b5a154b85398a6b7b7a6ba85a8b451a4b3849384518343b1b5a154b85398ba85b3849384518343b1b5a15380509890845183ba419031b4985398b198ba85ba84b3849384918443814081a841 box12133_13_gram190_run0_eq (run_from_eq row12133Orientation.signs 32 14 0x54b851a45183b5a1531054b851a4b5a1ba5154b851a45183b5a1531054b851a4b5a1ba5154b8539851a49384518343b1b5a1ba5154b8539851a4b5a1ba5154b851a4b5a154b851a4b3849384518343b1b5a154b85398a6b7b7a6ba85 box12133_13_gram190_run32_eq (box12133_13_gram190_run64_eq))

private def box12133_13_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram190_run64 0 0 1 10 (61671859677311) false).map Grid.toRows)
private def box12133_13_gram190_left : Option (Grid 12) := box12133_13_gram190_leftRows.map Grid.ofRows
private theorem box12133_13_gram190_left_eq : splitChild? row12133Orientation.signs box12133_13_gram190_run64 0 0 1 10 (61671859677311) false = box12133_13_gram190_left := by decide +kernel

private def box12133_13_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram190_run64 0 0 1 10 (61671859677311) true).map Grid.toRows)
private def box12133_13_gram190_right : Option (Grid 12) := box12133_13_gram190_rightRows.map Grid.ofRows
private theorem box12133_13_gram190_right_eq : splitChild? row12133Orientation.signs box12133_13_gram190_run64 0 0 1 10 (61671859677311) true = box12133_13_gram190_right := by decide +kernel

private def box12133_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram190_left.bind (run row12133Orientation.signs 28 0xb2a1a251ba41ba212130321021a5b1a451a4a2b1ba51a2512130321054b821b772b6b7a6b1a451a45183b7a1b5a1b2a1ba51a251ba415310))).map Grid.toRows)
private def box12133_13_gram191_run0 : Option (Grid 12) := box12133_13_gram191_run0Rows.map Grid.ofRows
private theorem box12133_13_gram191_run0_eq : (box12133_13_gram190_left.bind (run row12133Orientation.signs 28 0xb2a1a251ba41ba212130321021a5b1a451a4a2b1ba51a2512130321054b821b772b6b7a6b1a451a45183b7a1b5a1b2a1ba51a251ba415310)) = box12133_13_gram191_run0 := by decide +kernel

private theorem box12133_13_gram191_run : box12133_13_gram190_left.bind (run row12133Orientation.signs 28 0xb2a1a251ba41ba212130321021a5b1a451a4a2b1ba51a2512130321054b821b772b6b7a6b1a451a45183b7a1b5a1b2a1ba51a251ba415310) = box12133_13_gram191_run0 :=
  box12133_13_gram191_run0_eq

def box12133_13_gram191 : Tree 12 := .close 28 0xb2a1a251ba41ba212130321021a5b1a451a4a2b1ba51a2512130321054b821b772b6b7a6b1a451a45183b7a1b5a1b2a1ba51a251ba415310
private theorem box12133_13_gram191_checked : box12133_13_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram190_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram191_run (by decide +kernel)

private def box12133_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram190_right.bind (run row12133Orientation.signs 10 0xa2b1a2512130321021b5b1a451a4b5a1b2a1ba41))).map Grid.toRows)
private def box12133_13_gram192_run0 : Option (Grid 12) := box12133_13_gram192_run0Rows.map Grid.ofRows
private theorem box12133_13_gram192_run0_eq : (box12133_13_gram190_right.bind (run row12133Orientation.signs 10 0xa2b1a2512130321021b5b1a451a4b5a1b2a1ba41)) = box12133_13_gram192_run0 := by decide +kernel

private theorem box12133_13_gram192_run : box12133_13_gram190_right.bind (run row12133Orientation.signs 10 0xa2b1a2512130321021b5b1a451a4b5a1b2a1ba41) = box12133_13_gram192_run0 :=
  box12133_13_gram192_run0_eq

def box12133_13_gram192 : Tree 12 := .close 10 0xa2b1a2512130321021b5b1a451a4b5a1b2a1ba41
private theorem box12133_13_gram192_checked : box12133_13_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram190_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram192_run (by decide +kernel)

def box12133_13_gram190 : Tree 12 := .split 78 0x54b851a45183b5a1531054b851a4b5a1ba5154b851a45183b5a1531054b851a4b5a1ba5154b8539851a49384518343b1b5a1ba5154b8539851a4b5a1ba5154b851a4b5a154b851a4b3849384518343b1b5a154b85398a6b7b7a6ba85a8b451a4b3849384518343b1b5a154b85398ba85b3849384518343b1b5a15380509890845183ba419031b4985398b198ba85ba84b3849384918443814081a841 1 10 (61671859677311) box12133_13_gram191 box12133_13_gram192
private theorem box12133_13_gram190_checked : box12133_13_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram188_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram190_run box12133_13_gram190_left_eq box12133_13_gram190_right_eq box12133_13_gram191_checked box12133_13_gram192_checked

def box12133_13_gram188 : Tree 12 := .split 5 0xb580b084403143818031 4 8 (85906717444540) box12133_13_gram189 box12133_13_gram190
private theorem box12133_13_gram188_checked : box12133_13_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram187_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram188_run box12133_13_gram188_left_eq box12133_13_gram188_right_eq box12133_13_gram189_checked box12133_13_gram190_checked

private def box12133_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram187_right.bind (run row12133Orientation.signs 12 0x4031b580b08443b190414031b198b3849184408343818031))).map Grid.toRows)
private def box12133_13_gram193_run0 : Option (Grid 12) := box12133_13_gram193_run0Rows.map Grid.ofRows
private theorem box12133_13_gram193_run0_eq : (box12133_13_gram187_right.bind (run row12133Orientation.signs 12 0x4031b580b08443b190414031b198b3849184408343818031)) = box12133_13_gram193_run0 := by decide +kernel

private theorem box12133_13_gram193_run : box12133_13_gram187_right.bind (run row12133Orientation.signs 12 0x4031b580b08443b190414031b198b3849184408343818031) = box12133_13_gram193_run0 :=
  box12133_13_gram193_run0_eq

private def box12133_13_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram193_run0 0 0 4 8 (85906717444540) false).map Grid.toRows)
private def box12133_13_gram193_left : Option (Grid 12) := box12133_13_gram193_leftRows.map Grid.ofRows
private theorem box12133_13_gram193_left_eq : splitChild? row12133Orientation.signs box12133_13_gram193_run0 0 0 4 8 (85906717444540) false = box12133_13_gram193_left := by decide +kernel

private def box12133_13_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram193_run0 0 0 4 8 (85906717444540) true).map Grid.toRows)
private def box12133_13_gram193_right : Option (Grid 12) := box12133_13_gram193_rightRows.map Grid.ofRows
private theorem box12133_13_gram193_right_eq : splitChild? row12133Orientation.signs box12133_13_gram193_run0 0 0 4 8 (85906717444540) true = box12133_13_gram193_right := by decide +kernel

private def box12133_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram193_left.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4ba84a84154b8b498b1985198b1848143))).map Grid.toRows)
private def box12133_13_gram194_run0 : Option (Grid 12) := box12133_13_gram194_run0Rows.map Grid.ofRows
private theorem box12133_13_gram194_run0_eq : (box12133_13_gram193_left.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4ba84a84154b8b498b1985198b1848143)) = box12133_13_gram194_run0 := by decide +kernel

private theorem box12133_13_gram194_run : box12133_13_gram193_left.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4ba84a84154b8b498b1985198b1848143) = box12133_13_gram194_run0 :=
  box12133_13_gram194_run0_eq

def box12133_13_gram194 : Tree 12 := .close 15 0x108551a454b8b5a1ba41ba8551a4ba84a84154b8b498b1985198b1848143
private theorem box12133_13_gram194_checked : box12133_13_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram193_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram194_run (by decide +kernel)

private def box12133_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram193_right.bind (run row12133Orientation.signs 32 0xb198b1a59185a1b481b4b1a451a45183ba51ba41531054b85398a1b4b1a451a49384518343b1b5a1ba51ba41531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba41538054b85098ba85a8b4b1a451a4b38490845183b580538054b853985098ba85a8b49384b04343b1ba414031b580ba85ba84b384b184b04343b1b580b498b198b3849184b0849084a841))).map Grid.toRows)
private def box12133_13_gram195_run0 : Option (Grid 12) := box12133_13_gram195_run0Rows.map Grid.ofRows
private theorem box12133_13_gram195_run0_eq : (box12133_13_gram193_right.bind (run row12133Orientation.signs 32 0xb198b1a59185a1b481b4b1a451a45183ba51ba41531054b85398a1b4b1a451a49384518343b1b5a1ba51ba41531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba41538054b85098ba85a8b4b1a451a4b38490845183b580538054b853985098ba85a8b49384b04343b1ba414031b580ba85ba84b384b184b04343b1b580b498b198b3849184b0849084a841)) = box12133_13_gram195_run0 := by decide +kernel

private def box12133_13_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram195_run0.bind (run row12133Orientation.signs 32 0xb198b1a59185a1b481b4b1a451a45183ba51ba41531054b85398a1b4b1a451a49384518343b1b5a1ba51ba41531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba41538054b85098ba85a8b4))).map Grid.toRows)
private def box12133_13_gram195_run32 : Option (Grid 12) := box12133_13_gram195_run32Rows.map Grid.ofRows
private theorem box12133_13_gram195_run32_eq : (box12133_13_gram195_run0.bind (run row12133Orientation.signs 32 0xb198b1a59185a1b481b4b1a451a45183ba51ba41531054b85398a1b4b1a451a49384518343b1b5a1ba51ba41531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba41538054b85098ba85a8b4)) = box12133_13_gram195_run32 := by decide +kernel

private def box12133_13_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram195_run32.bind (run row12133Orientation.signs 17 0xb198b1a59185a1b481b4b1a451a45183ba51ba41531054b85398a1b4b1a451a49384))).map Grid.toRows)
private def box12133_13_gram195_run64 : Option (Grid 12) := box12133_13_gram195_run64Rows.map Grid.ofRows
private theorem box12133_13_gram195_run64_eq : (box12133_13_gram195_run32.bind (run row12133Orientation.signs 17 0xb198b1a59185a1b481b4b1a451a45183ba51ba41531054b85398a1b4b1a451a49384)) = box12133_13_gram195_run64 := by decide +kernel

private theorem box12133_13_gram195_run : box12133_13_gram193_right.bind (run row12133Orientation.signs 81 0xb198b1a59185a1b481b4b1a451a45183ba51ba41531054b85398a1b4b1a451a49384518343b1b5a1ba51ba41531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba41538054b85098ba85a8b4b1a451a4b38490845183b580538054b853985098ba85a8b49384b04343b1ba414031b580ba85ba84b384b184b04343b1b580b498b198b3849184b0849084a841) = box12133_13_gram195_run64 :=
  run_from_eq row12133Orientation.signs 32 49 0xb198b1a59185a1b481b4b1a451a45183ba51ba41531054b85398a1b4b1a451a49384518343b1b5a1ba51ba41531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba41538054b85098ba85a8b4b1a451a4b38490845183b580538054b853985098ba85a8b49384b04343b1ba414031b580ba85ba84b384b184b04343b1b580b498b198b3849184b0849084a841 box12133_13_gram195_run0_eq (run_from_eq row12133Orientation.signs 32 17 0xb198b1a59185a1b481b4b1a451a45183ba51ba41531054b85398a1b4b1a451a49384518343b1b5a1ba51ba41531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba41538054b85098ba85a8b4 box12133_13_gram195_run32_eq (box12133_13_gram195_run64_eq))

def box12133_13_gram195 : Tree 12 := .close 81 0xb198b1a59185a1b481b4b1a451a45183ba51ba41531054b85398a1b4b1a451a49384518343b1b5a1ba51ba41531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba41538054b85098ba85a8b4b1a451a4b38490845183b580538054b853985098ba85a8b49384b04343b1ba414031b580ba85ba84b384b184b04343b1b580b498b198b3849184b0849084a841
private theorem box12133_13_gram195_checked : box12133_13_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram193_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram195_run (by decide +kernel)

def box12133_13_gram193 : Tree 12 := .split 12 0x4031b580b08443b190414031b198b3849184408343818031 4 8 (85906717444540) box12133_13_gram194 box12133_13_gram195
private theorem box12133_13_gram193_checked : box12133_13_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram187_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram193_run box12133_13_gram193_left_eq box12133_13_gram193_right_eq box12133_13_gram194_checked box12133_13_gram195_checked

def box12133_13_gram187 : Tree 12 := .split 0 0x0 1 8 (186800457873884) box12133_13_gram188 box12133_13_gram193
theorem box12133_13_gram187_checked : box12133_13_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram163_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram187_run box12133_13_gram187_left_eq box12133_13_gram187_right_eq box12133_13_gram188_checked box12133_13_gram193_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
