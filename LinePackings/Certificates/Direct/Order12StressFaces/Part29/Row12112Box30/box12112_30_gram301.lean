module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram273_right.bind (run row12112Orientation.signs 16 0x9271728575327132728575327285752172837263b16286328132613251322130))).map Grid.toRows)
private def box12112_30_gram301_run0 : Option (Grid 12) := box12112_30_gram301_run0Rows.map Grid.ofRows
private theorem box12112_30_gram301_run0_eq : (box12112_30_gram273_right.bind (run row12112Orientation.signs 16 0x9271728575327132728575327285752172837263b16286328132613251322130)) = box12112_30_gram301_run0 := by decide +kernel

private theorem box12112_30_gram301_run : box12112_30_gram273_right.bind (run row12112Orientation.signs 16 0x9271728575327132728575327285752172837263b16286328132613251322130) = box12112_30_gram301_run0 :=
  box12112_30_gram301_run0_eq

private def box12112_30_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram301_run0 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram301_left : Option (Grid 12) := box12112_30_gram301_leftRows.map Grid.ofRows
private theorem box12112_30_gram301_left_eq : splitChild? row12112Orientation.signs box12112_30_gram301_run0 0 0 3 6 (10076956707081) false = box12112_30_gram301_left := by decide +kernel

private def box12112_30_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram301_run0 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram301_right : Option (Grid 12) := box12112_30_gram301_rightRows.map Grid.ofRows
private theorem box12112_30_gram301_right_eq : splitChild? row12112Orientation.signs box12112_30_gram301_run0 0 0 3 6 (10076956707081) true = box12112_30_gram301_right := by decide +kernel

private def box12112_30_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram301_left.bind (run row12112Orientation.signs 6 0xb3878673b863936286326132))).map Grid.toRows)
private def box12112_30_gram302_run0 : Option (Grid 12) := box12112_30_gram302_run0Rows.map Grid.ofRows
private theorem box12112_30_gram302_run0_eq : (box12112_30_gram301_left.bind (run row12112Orientation.signs 6 0xb3878673b863936286326132)) = box12112_30_gram302_run0 := by decide +kernel

private theorem box12112_30_gram302_run : box12112_30_gram301_left.bind (run row12112Orientation.signs 6 0xb3878673b863936286326132) = box12112_30_gram302_run0 :=
  box12112_30_gram302_run0_eq

private def box12112_30_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram302_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram302_left : Option (Grid 12) := box12112_30_gram302_leftRows.map Grid.ofRows
private theorem box12112_30_gram302_left_eq : splitChild? row12112Orientation.signs box12112_30_gram302_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram302_left := by decide +kernel

private def box12112_30_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram302_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram302_right : Option (Grid 12) := box12112_30_gram302_rightRows.map Grid.ofRows
private theorem box12112_30_gram302_right_eq : splitChild? row12112Orientation.signs box12112_30_gram302_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram302_right := by decide +kernel

private def box12112_30_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram302_left.bind (run row12112Orientation.signs 5 0x61988196918386328132))).map Grid.toRows)
private def box12112_30_gram303_run0 : Option (Grid 12) := box12112_30_gram303_run0Rows.map Grid.ofRows
private theorem box12112_30_gram303_run0_eq : (box12112_30_gram302_left.bind (run row12112Orientation.signs 5 0x61988196918386328132)) = box12112_30_gram303_run0 := by decide +kernel

private theorem box12112_30_gram303_run : box12112_30_gram302_left.bind (run row12112Orientation.signs 5 0x61988196918386328132) = box12112_30_gram303_run0 :=
  box12112_30_gram303_run0_eq

def box12112_30_gram303 : Tree 12 := .close 5 0x61988196918386328132
private theorem box12112_30_gram303_checked : box12112_30_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram303_run (by decide +kernel)

private def box12112_30_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram302_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b8635082))).map Grid.toRows)
private def box12112_30_gram304_run0 : Option (Grid 12) := box12112_30_gram304_run0Rows.map Grid.ofRows
private theorem box12112_30_gram304_run0_eq : (box12112_30_gram302_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b8635082)) = box12112_30_gram304_run0 := by decide +kernel

private theorem box12112_30_gram304_run : box12112_30_gram302_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b8635082) = box12112_30_gram304_run0 :=
  box12112_30_gram304_run0_eq

private def box12112_30_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram304_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram304_left : Option (Grid 12) := box12112_30_gram304_leftRows.map Grid.ofRows
private theorem box12112_30_gram304_left_eq : splitChild? row12112Orientation.signs box12112_30_gram304_run0 0 0 2 3 (47809034999479) false = box12112_30_gram304_left := by decide +kernel

private def box12112_30_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram304_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram304_right : Option (Grid 12) := box12112_30_gram304_rightRows.map Grid.ofRows
private theorem box12112_30_gram304_right_eq : splitChild? row12112Orientation.signs box12112_30_gram304_run0 0 0 2 3 (47809034999479) true = box12112_30_gram304_right := by decide +kernel

private def box12112_30_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram304_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b563b263b372a0528052b132b0325032a051b321b1a5a1949183b563b263b063b3729362506265328132513260322130))).map Grid.toRows)
private def box12112_30_gram305_run0 : Option (Grid 12) := box12112_30_gram305_run0Rows.map Grid.ofRows
private theorem box12112_30_gram305_run0_eq : (box12112_30_gram304_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b563b263b372a0528052b132b0325032a051b321b1a5a1949183b563b263b063b3729362506265328132513260322130)) = box12112_30_gram305_run0 := by decide +kernel

private def box12112_30_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram305_run0.bind (run row12112Orientation.signs 4 0xa1b2b1a2a152b132))).map Grid.toRows)
private def box12112_30_gram305_run32 : Option (Grid 12) := box12112_30_gram305_run32Rows.map Grid.ofRows
private theorem box12112_30_gram305_run32_eq : (box12112_30_gram305_run0.bind (run row12112Orientation.signs 4 0xa1b2b1a2a152b132)) = box12112_30_gram305_run32 := by decide +kernel

private theorem box12112_30_gram305_run : box12112_30_gram304_left.bind (run row12112Orientation.signs 36 0xa1b2b1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b563b263b372a0528052b132b0325032a051b321b1a5a1949183b563b263b063b3729362506265328132513260322130) = box12112_30_gram305_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xa1b2b1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b563b263b372a0528052b132b0325032a051b321b1a5a1949183b563b263b063b3729362506265328132513260322130 box12112_30_gram305_run0_eq (box12112_30_gram305_run32_eq)

def box12112_30_gram305 : Tree 12 := .close 36 0xa1b2b1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b563b263b372a0528052b132b0325032a051b321b1a5a1949183b563b263b063b3729362506265328132513260322130
private theorem box12112_30_gram305_checked : box12112_30_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram305_run (by decide +kernel)

private def box12112_30_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram304_right.bind (run row12112Orientation.signs 30 0x51baa1b88196a8b5b1a5b5635182b872b372b172a1727281a251863161988196a1947283918386738152b83286327632653281327132613251322130))).map Grid.toRows)
private def box12112_30_gram306_run0 : Option (Grid 12) := box12112_30_gram306_run0Rows.map Grid.ofRows
private theorem box12112_30_gram306_run0_eq : (box12112_30_gram304_right.bind (run row12112Orientation.signs 30 0x51baa1b88196a8b5b1a5b5635182b872b372b172a1727281a251863161988196a1947283918386738152b83286327632653281327132613251322130)) = box12112_30_gram306_run0 := by decide +kernel

private theorem box12112_30_gram306_run : box12112_30_gram304_right.bind (run row12112Orientation.signs 30 0x51baa1b88196a8b5b1a5b5635182b872b372b172a1727281a251863161988196a1947283918386738152b83286327632653281327132613251322130) = box12112_30_gram306_run0 :=
  box12112_30_gram306_run0_eq

def box12112_30_gram306 : Tree 12 := .close 30 0x51baa1b88196a8b5b1a5b5635182b872b372b172a1727281a251863161988196a1947283918386738152b83286327632653281327132613251322130
private theorem box12112_30_gram306_checked : box12112_30_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram306_run (by decide +kernel)

def box12112_30_gram304 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b8635082 2 3 (47809034999479) box12112_30_gram305 box12112_30_gram306
private theorem box12112_30_gram304_checked : box12112_30_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram302_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram304_run box12112_30_gram304_left_eq box12112_30_gram304_right_eq box12112_30_gram305_checked box12112_30_gram306_checked

def box12112_30_gram302 : Tree 12 := .split 6 0xb3878673b863936286326132 2 8 (-153377337276482) box12112_30_gram303 box12112_30_gram304
private theorem box12112_30_gram302_checked : box12112_30_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram301_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram302_run box12112_30_gram302_left_eq box12112_30_gram302_right_eq box12112_30_gram303_checked box12112_30_gram304_checked

private def box12112_30_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram301_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629271b38791838673b863936276326132))).map Grid.toRows)
private def box12112_30_gram307_run0 : Option (Grid 12) := box12112_30_gram307_run0Rows.map Grid.ofRows
private theorem box12112_30_gram307_run0_eq : (box12112_30_gram301_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629271b38791838673b863936276326132)) = box12112_30_gram307_run0 := by decide +kernel

private theorem box12112_30_gram307_run : box12112_30_gram301_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629271b38791838673b863936276326132) = box12112_30_gram307_run0 :=
  box12112_30_gram307_run0_eq

private def box12112_30_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram307_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram307_left : Option (Grid 12) := box12112_30_gram307_leftRows.map Grid.ofRows
private theorem box12112_30_gram307_left_eq : splitChild? row12112Orientation.signs box12112_30_gram307_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram307_left := by decide +kernel

private def box12112_30_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram307_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram307_right : Option (Grid 12) := box12112_30_gram307_rightRows.map Grid.ofRows
private theorem box12112_30_gram307_right_eq : splitChild? row12112Orientation.signs box12112_30_gram307_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram307_right := by decide +kernel

private def box12112_30_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram307_left.bind (run row12112Orientation.signs 32 0x51baa1b88196a8b5b1a5b56351635382b872b372b172a17265328132713261325132869121303298619881969286a2857285a194758372839183b263b3825382b3728152b83286328132))).map Grid.toRows)
private def box12112_30_gram308_run0 : Option (Grid 12) := box12112_30_gram308_run0Rows.map Grid.ofRows
private theorem box12112_30_gram308_run0_eq : (box12112_30_gram307_left.bind (run row12112Orientation.signs 32 0x51baa1b88196a8b5b1a5b56351635382b872b372b172a17265328132713261325132869121303298619881969286a2857285a194758372839183b263b3825382b3728152b83286328132)) = box12112_30_gram308_run0 := by decide +kernel

private def box12112_30_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram308_run0.bind (run row12112Orientation.signs 5 0x51baa1b88196a8b5b1a5))).map Grid.toRows)
private def box12112_30_gram308_run32 : Option (Grid 12) := box12112_30_gram308_run32Rows.map Grid.ofRows
private theorem box12112_30_gram308_run32_eq : (box12112_30_gram308_run0.bind (run row12112Orientation.signs 5 0x51baa1b88196a8b5b1a5)) = box12112_30_gram308_run32 := by decide +kernel

private theorem box12112_30_gram308_run : box12112_30_gram307_left.bind (run row12112Orientation.signs 37 0x51baa1b88196a8b5b1a5b56351635382b872b372b172a17265328132713261325132869121303298619881969286a2857285a194758372839183b263b3825382b3728152b83286328132) = box12112_30_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b88196a8b5b1a5b56351635382b872b372b172a17265328132713261325132869121303298619881969286a2857285a194758372839183b263b3825382b3728152b83286328132 box12112_30_gram308_run0_eq (box12112_30_gram308_run32_eq)

def box12112_30_gram308 : Tree 12 := .close 37 0x51baa1b88196a8b5b1a5b56351635382b872b372b172a17265328132713261325132869121303298619881969286a2857285a194758372839183b263b3825382b3728152b83286328132
private theorem box12112_30_gram308_checked : box12112_30_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram308_run (by decide +kernel)

private def box12112_30_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram307_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285))).map Grid.toRows)
private def box12112_30_gram309_run0 : Option (Grid 12) := box12112_30_gram309_run0Rows.map Grid.ofRows
private theorem box12112_30_gram309_run0_eq : (box12112_30_gram307_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285)) = box12112_30_gram309_run0 := by decide +kernel

private theorem box12112_30_gram309_run : box12112_30_gram307_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285) = box12112_30_gram309_run0 :=
  box12112_30_gram309_run0_eq

private def box12112_30_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram309_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram309_left : Option (Grid 12) := box12112_30_gram309_leftRows.map Grid.ofRows
private theorem box12112_30_gram309_left_eq : splitChild? row12112Orientation.signs box12112_30_gram309_run0 0 0 2 3 (47809034999479) false = box12112_30_gram309_left := by decide +kernel

private def box12112_30_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram309_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram309_right : Option (Grid 12) := box12112_30_gram309_rightRows.map Grid.ofRows
private theorem box12112_30_gram309_right_eq : splitChild? row12112Orientation.signs box12112_30_gram309_run0 0 0 2 3 (47809034999479) true = box12112_30_gram309_right := by decide +kernel

private def box12112_30_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram309_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b37293626532b132813251322130))).map Grid.toRows)
private def box12112_30_gram310_run0 : Option (Grid 12) := box12112_30_gram310_run0Rows.map Grid.ofRows
private theorem box12112_30_gram310_run0_eq : (box12112_30_gram309_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b37293626532b132813251322130)) = box12112_30_gram310_run0 := by decide +kernel

private theorem box12112_30_gram310_run : box12112_30_gram309_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b37293626532b132813251322130) = box12112_30_gram310_run0 :=
  box12112_30_gram310_run0_eq

def box12112_30_gram310 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b37293626532b132813251322130
private theorem box12112_30_gram310_checked : box12112_30_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram310_run (by decide +kernel)

private def box12112_30_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram309_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b5635382b3726532b132813251322130))).map Grid.toRows)
private def box12112_30_gram311_run0 : Option (Grid 12) := box12112_30_gram311_run0Rows.map Grid.ofRows
private theorem box12112_30_gram311_run0_eq : (box12112_30_gram309_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b5635382b3726532b132813251322130)) = box12112_30_gram311_run0 := by decide +kernel

private theorem box12112_30_gram311_run : box12112_30_gram309_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b5635382b3726532b132813251322130) = box12112_30_gram311_run0 :=
  box12112_30_gram311_run0_eq

def box12112_30_gram311 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5a1949183b5635382b3726532b132813251322130
private theorem box12112_30_gram311_checked : box12112_30_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram311_run (by decide +kernel)

def box12112_30_gram309 : Tree 12 := .split 5 0xb263b372b263b3727285 2 3 (47809034999479) box12112_30_gram310 box12112_30_gram311
private theorem box12112_30_gram309_checked : box12112_30_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram307_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram309_run box12112_30_gram309_left_eq box12112_30_gram309_right_eq box12112_30_gram310_checked box12112_30_gram311_checked

def box12112_30_gram307 : Tree 12 := .split 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629271b38791838673b863936276326132 2 8 (-153377337276482) box12112_30_gram308 box12112_30_gram309
private theorem box12112_30_gram307_checked : box12112_30_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram301_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram307_run box12112_30_gram307_left_eq box12112_30_gram307_right_eq box12112_30_gram308_checked box12112_30_gram309_checked

def box12112_30_gram301 : Tree 12 := .split 16 0x9271728575327132728575327285752172837263b16286328132613251322130 3 6 (10076956707081) box12112_30_gram302 box12112_30_gram307
theorem box12112_30_gram301_checked : box12112_30_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram273_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram301_run box12112_30_gram301_left_eq box12112_30_gram301_right_eq box12112_30_gram302_checked box12112_30_gram307_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
