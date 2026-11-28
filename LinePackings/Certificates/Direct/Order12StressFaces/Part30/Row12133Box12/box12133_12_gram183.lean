module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_12_gram183_run : box12133_12_gram159_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram159_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram159_right

private def box12133_12_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram159_right 0 0 1 8 (186348308375781) false).map Grid.toRows)
private def box12133_12_gram183_left : Option (Grid 12) := box12133_12_gram183_leftRows.map Grid.ofRows
private theorem box12133_12_gram183_left_eq : splitChild? row12133Orientation.signs box12133_12_gram159_right 0 0 1 8 (186348308375781) false = box12133_12_gram183_left := by decide +kernel

private def box12133_12_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram159_right 0 0 1 8 (186348308375781) true).map Grid.toRows)
private def box12133_12_gram183_right : Option (Grid 12) := box12133_12_gram183_rightRows.map Grid.ofRows
private theorem box12133_12_gram183_right_eq : splitChild? row12133Orientation.signs box12133_12_gram159_right 0 0 1 8 (186348308375781) true = box12133_12_gram183_right := by decide +kernel

private def box12133_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram183_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031))).map Grid.toRows)
private def box12133_12_gram184_run0 : Option (Grid 12) := box12133_12_gram184_run0Rows.map Grid.ofRows
private theorem box12133_12_gram184_run0_eq : (box12133_12_gram183_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031)) = box12133_12_gram184_run0 := by decide +kernel

private theorem box12133_12_gram184_run : box12133_12_gram183_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031) = box12133_12_gram184_run0 :=
  box12133_12_gram184_run0_eq

private def box12133_12_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram184_run0 0 0 4 8 (85097288836062) false).map Grid.toRows)
private def box12133_12_gram184_left : Option (Grid 12) := box12133_12_gram184_leftRows.map Grid.ofRows
private theorem box12133_12_gram184_left_eq : splitChild? row12133Orientation.signs box12133_12_gram184_run0 0 0 4 8 (85097288836062) false = box12133_12_gram184_left := by decide +kernel

private def box12133_12_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram184_run0 0 0 4 8 (85097288836062) true).map Grid.toRows)
private def box12133_12_gram184_right : Option (Grid 12) := box12133_12_gram184_rightRows.map Grid.ofRows
private theorem box12133_12_gram184_right_eq : splitChild? row12133Orientation.signs box12133_12_gram184_run0 0 0 4 8 (85097288836062) true = box12133_12_gram184_right := by decide +kernel

private def box12133_12_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram184_left.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b2a1ba51a251ba41b1a451a4b384ba5154b851a45183b5a154b85398ba8551a4938443b1b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba849384b08443814081a841))).map Grid.toRows)
private def box12133_12_gram185_run0 : Option (Grid 12) := box12133_12_gram185_run0Rows.map Grid.ofRows
private theorem box12133_12_gram185_run0_eq : (box12133_12_gram184_left.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b2a1ba51a251ba41b1a451a4b384ba5154b851a45183b5a154b85398ba8551a4938443b1b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba849384b08443814081a841)) = box12133_12_gram185_run0 := by decide +kernel

private def box12133_12_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram185_run0.bind (run row12133Orientation.signs 10 0xb3212130321021bab1a4b2a1ba51a251ba41b1a4))).map Grid.toRows)
private def box12133_12_gram185_run32 : Option (Grid 12) := box12133_12_gram185_run32Rows.map Grid.ofRows
private theorem box12133_12_gram185_run32_eq : (box12133_12_gram185_run0.bind (run row12133Orientation.signs 10 0xb3212130321021bab1a4b2a1ba51a251ba41b1a4)) = box12133_12_gram185_run32 := by decide +kernel

private theorem box12133_12_gram185_run : box12133_12_gram184_left.bind (run row12133Orientation.signs 42 0xb3212130321021bab1a4b2a1ba51a251ba41b1a451a4b384ba5154b851a45183b5a154b85398ba8551a4938443b1b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba849384b08443814081a841) = box12133_12_gram185_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0xb3212130321021bab1a4b2a1ba51a251ba41b1a451a4b384ba5154b851a45183b5a154b85398ba8551a4938443b1b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba849384b08443814081a841 box12133_12_gram185_run0_eq (box12133_12_gram185_run32_eq)

def box12133_12_gram185 : Tree 12 := .close 42 0xb3212130321021bab1a4b2a1ba51a251ba41b1a451a4b384ba5154b851a45183b5a154b85398ba8551a4938443b1b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba849384b08443814081a841
private theorem box12133_12_gram185_checked : box12133_12_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram184_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram185_run (by decide +kernel)

private def box12133_12_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram184_right.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b851a45183b5a1ba51531054b8539851a49384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398a6b7ba85b384938443b1b5a15098ba85b3849084518343b1ba419031b580b4985398b198ba84b38493849184b08443814081a841))).map Grid.toRows)
private def box12133_12_gram186_run0 : Option (Grid 12) := box12133_12_gram186_run0Rows.map Grid.ofRows
private theorem box12133_12_gram186_run0_eq : (box12133_12_gram184_right.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b851a45183b5a1ba51531054b8539851a49384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398a6b7ba85b384938443b1b5a15098ba85b3849084518343b1ba419031b580b4985398b198ba84b38493849184b08443814081a841)) = box12133_12_gram186_run0 := by decide +kernel

private def box12133_12_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram186_run0.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b851a45183b5a1ba51531054b8539851a49384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398ba85a8b451a4b384))).map Grid.toRows)
private def box12133_12_gram186_run32 : Option (Grid 12) := box12133_12_gram186_run32Rows.map Grid.ofRows
private theorem box12133_12_gram186_run32_eq : (box12133_12_gram186_run0.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b851a45183b5a1ba51531054b8539851a49384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398ba85a8b451a4b384)) = box12133_12_gram186_run32 := by decide +kernel

private def box12133_12_gram186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram186_run32.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1))).map Grid.toRows)
private def box12133_12_gram186_run64 : Option (Grid 12) := box12133_12_gram186_run64Rows.map Grid.ofRows
private theorem box12133_12_gram186_run64_eq : (box12133_12_gram186_run32.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1)) = box12133_12_gram186_run64 := by decide +kernel

private def box12133_12_gram186_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram186_run64.bind (run row12133Orientation.signs 9 0xb3212130321021bab1a4b38443b1a2b1b2a1))).map Grid.toRows)
private def box12133_12_gram186_run96 : Option (Grid 12) := box12133_12_gram186_run96Rows.map Grid.ofRows
private theorem box12133_12_gram186_run96_eq : (box12133_12_gram186_run64.bind (run row12133Orientation.signs 9 0xb3212130321021bab1a4b38443b1a2b1b2a1)) = box12133_12_gram186_run96 := by decide +kernel

private theorem box12133_12_gram186_run : box12133_12_gram184_right.bind (run row12133Orientation.signs 105 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b851a45183b5a1ba51531054b8539851a49384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398a6b7ba85b384938443b1b5a15098ba85b3849084518343b1ba419031b580b4985398b198ba84b38493849184b08443814081a841) = box12133_12_gram186_run96 :=
  run_from_eq row12133Orientation.signs 32 73 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b851a45183b5a1ba51531054b8539851a49384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398a6b7ba85b384938443b1b5a15098ba85b3849084518343b1ba419031b580b4985398b198ba84b38493849184b08443814081a841 box12133_12_gram186_run0_eq (run_from_eq row12133Orientation.signs 32 41 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b851a45183b5a1ba51531054b8539851a49384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398ba85a8b451a4b384 box12133_12_gram186_run32_eq (run_from_eq row12133Orientation.signs 32 9 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1 box12133_12_gram186_run64_eq (box12133_12_gram186_run96_eq)))

def box12133_12_gram186 : Tree 12 := .close 105 0xb3212130321021bab1a4b38443b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51ba41531054b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b851a45183b5a1ba51531054b8539851a49384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398ba85a8b451a4b3849384518343b1b5a154b85398a6b7ba85b384938443b1b5a15098ba85b3849084518343b1ba419031b580b4985398b198ba84b38493849184b08443814081a841
private theorem box12133_12_gram186_checked : box12133_12_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram184_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram186_run (by decide +kernel)

def box12133_12_gram184 : Tree 12 := .split 5 0xb580b084403143818031 4 8 (85097288836062) box12133_12_gram185 box12133_12_gram186
private theorem box12133_12_gram184_checked : box12133_12_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram183_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram184_run box12133_12_gram184_left_eq box12133_12_gram184_right_eq box12133_12_gram185_checked box12133_12_gram186_checked

private def box12133_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram183_right.bind (run row12133Orientation.signs 13 0x4031b580b04343b14031b38443b1b198b3849184408343818031))).map Grid.toRows)
private def box12133_12_gram187_run0 : Option (Grid 12) := box12133_12_gram187_run0Rows.map Grid.ofRows
private theorem box12133_12_gram187_run0_eq : (box12133_12_gram183_right.bind (run row12133Orientation.signs 13 0x4031b580b04343b14031b38443b1b198b3849184408343818031)) = box12133_12_gram187_run0 := by decide +kernel

private theorem box12133_12_gram187_run : box12133_12_gram183_right.bind (run row12133Orientation.signs 13 0x4031b580b04343b14031b38443b1b198b3849184408343818031) = box12133_12_gram187_run0 :=
  box12133_12_gram187_run0_eq

private def box12133_12_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram187_run0 0 0 4 8 (85097288836062) false).map Grid.toRows)
private def box12133_12_gram187_left : Option (Grid 12) := box12133_12_gram187_leftRows.map Grid.ofRows
private theorem box12133_12_gram187_left_eq : splitChild? row12133Orientation.signs box12133_12_gram187_run0 0 0 4 8 (85097288836062) false = box12133_12_gram187_left := by decide +kernel

private def box12133_12_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram187_run0 0 0 4 8 (85097288836062) true).map Grid.toRows)
private def box12133_12_gram187_right : Option (Grid 12) := box12133_12_gram187_rightRows.map Grid.ofRows
private theorem box12133_12_gram187_right_eq : splitChild? row12133Orientation.signs box12133_12_gram187_run0 0 0 4 8 (85097288836062) true = box12133_12_gram187_right := by decide +kernel

private def box12133_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram187_left.bind (run row12133Orientation.signs 14 0x108551a454b8b5a1ba41b1985198ba8551a4ba848143a84154b8b498))).map Grid.toRows)
private def box12133_12_gram188_run0 : Option (Grid 12) := box12133_12_gram188_run0Rows.map Grid.ofRows
private theorem box12133_12_gram188_run0_eq : (box12133_12_gram187_left.bind (run row12133Orientation.signs 14 0x108551a454b8b5a1ba41b1985198ba8551a4ba848143a84154b8b498)) = box12133_12_gram188_run0 := by decide +kernel

private theorem box12133_12_gram188_run : box12133_12_gram187_left.bind (run row12133Orientation.signs 14 0x108551a454b8b5a1ba41b1985198ba8551a4ba848143a84154b8b498) = box12133_12_gram188_run0 :=
  box12133_12_gram188_run0_eq

def box12133_12_gram188 : Tree 12 := .close 14 0x108551a454b8b5a1ba41b1985198ba8551a4ba848143a84154b8b498
private theorem box12133_12_gram188_checked : box12133_12_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram187_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram188_run (by decide +kernel)

private def box12133_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram187_right.bind (run row12133Orientation.signs 32 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a451a49384518343b1b5a154b85398ba85a8b4b1a451a4b3849384518343b1ba41b58054b85398ba85a8b4ba84b3849384b184b04343b1b580b498b198ba85b3849184b084a841))).map Grid.toRows)
private def box12133_12_gram189_run0 : Option (Grid 12) := box12133_12_gram189_run0Rows.map Grid.ofRows
private theorem box12133_12_gram189_run0_eq : (box12133_12_gram187_right.bind (run row12133Orientation.signs 32 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a451a49384518343b1b5a154b85398ba85a8b4b1a451a4b3849384518343b1ba41b58054b85398ba85a8b4ba84b3849384b184b04343b1b580b498b198ba85b3849184b084a841)) = box12133_12_gram189_run0 := by decide +kernel

private def box12133_12_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram189_run0.bind (run row12133Orientation.signs 32 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a451a493845183))).map Grid.toRows)
private def box12133_12_gram189_run32 : Option (Grid 12) := box12133_12_gram189_run32Rows.map Grid.ofRows
private theorem box12133_12_gram189_run32_eq : (box12133_12_gram189_run0.bind (run row12133Orientation.signs 32 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a451a493845183)) = box12133_12_gram189_run32 := by decide +kernel

private def box12133_12_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram189_run32.bind (run row12133Orientation.signs 7 0xb198b1a59185a1b481b4b1a451a4))).map Grid.toRows)
private def box12133_12_gram189_run64 : Option (Grid 12) := box12133_12_gram189_run64Rows.map Grid.ofRows
private theorem box12133_12_gram189_run64_eq : (box12133_12_gram189_run32.bind (run row12133Orientation.signs 7 0xb198b1a59185a1b481b4b1a451a4)) = box12133_12_gram189_run64 := by decide +kernel

private theorem box12133_12_gram189_run : box12133_12_gram187_right.bind (run row12133Orientation.signs 71 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a451a49384518343b1b5a154b85398ba85a8b4b1a451a4b3849384518343b1ba41b58054b85398ba85a8b4ba84b3849384b184b04343b1b580b498b198ba85b3849184b084a841) = box12133_12_gram189_run64 :=
  run_from_eq row12133Orientation.signs 32 39 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a451a49384518343b1b5a154b85398ba85a8b4b1a451a4b3849384518343b1ba41b58054b85398ba85a8b4ba84b3849384b184b04343b1b580b498b198ba85b3849184b084a841 box12133_12_gram189_run0_eq (run_from_eq row12133Orientation.signs 32 7 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a451a493845183 box12133_12_gram189_run32_eq (box12133_12_gram189_run64_eq))

def box12133_12_gram189 : Tree 12 := .close 71 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a451a49384518343b1b5a154b85398ba85a8b4b1a451a4b3849384518343b1ba41b58054b85398ba85a8b4ba84b3849384b184b04343b1b580b498b198ba85b3849184b084a841
private theorem box12133_12_gram189_checked : box12133_12_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram187_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram189_run (by decide +kernel)

def box12133_12_gram187 : Tree 12 := .split 13 0x4031b580b04343b14031b38443b1b198b3849184408343818031 4 8 (85097288836062) box12133_12_gram188 box12133_12_gram189
private theorem box12133_12_gram187_checked : box12133_12_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram183_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram187_run box12133_12_gram187_left_eq box12133_12_gram187_right_eq box12133_12_gram188_checked box12133_12_gram189_checked

def box12133_12_gram183 : Tree 12 := .split 0 0x0 1 8 (186348308375781) box12133_12_gram184 box12133_12_gram187
theorem box12133_12_gram183_checked : box12133_12_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram159_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram183_run box12133_12_gram183_left_eq box12133_12_gram183_right_eq box12133_12_gram184_checked box12133_12_gram187_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
