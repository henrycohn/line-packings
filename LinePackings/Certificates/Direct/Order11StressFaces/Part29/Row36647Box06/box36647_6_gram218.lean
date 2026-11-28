module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_6_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram217_left.bind (run row36647Orientation.signs 2 0xa4514251))).map Grid.toRows)
private def box36647_6_gram218_run0 : Option (Grid 11) := box36647_6_gram218_run0Rows.map Grid.ofRows
private theorem box36647_6_gram218_run0_eq : (box36647_6_gram217_left.bind (run row36647Orientation.signs 2 0xa4514251)) = box36647_6_gram218_run0 := by decide +kernel

private theorem box36647_6_gram218_run : box36647_6_gram217_left.bind (run row36647Orientation.signs 2 0xa4514251) = box36647_6_gram218_run0 :=
  box36647_6_gram218_run0_eq

private def box36647_6_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram218_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram218_left : Option (Grid 11) := box36647_6_gram218_leftRows.map Grid.ofRows
private theorem box36647_6_gram218_left_eq : splitChild? row36647Orientation.signs box36647_6_gram218_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram218_left := by decide +kernel

private def box36647_6_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram218_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram218_right : Option (Grid 11) := box36647_6_gram218_rightRows.map Grid.ofRows
private theorem box36647_6_gram218_right_eq : splitChild? row36647Orientation.signs box36647_6_gram218_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram218_right := by decide +kernel

private def box36647_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram218_left.bind (run row36647Orientation.signs 5 0x429692a682a68694a964))).map Grid.toRows)
private def box36647_6_gram219_run0 : Option (Grid 11) := box36647_6_gram219_run0Rows.map Grid.ofRows
private theorem box36647_6_gram219_run0_eq : (box36647_6_gram218_left.bind (run row36647Orientation.signs 5 0x429692a682a68694a964)) = box36647_6_gram219_run0 := by decide +kernel

private theorem box36647_6_gram219_run : box36647_6_gram218_left.bind (run row36647Orientation.signs 5 0x429692a682a68694a964) = box36647_6_gram219_run0 :=
  box36647_6_gram219_run0_eq

private def box36647_6_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram219_run0 0 0 5 6 (159067640473903) false).map Grid.toRows)
private def box36647_6_gram219_left : Option (Grid 11) := box36647_6_gram219_leftRows.map Grid.ofRows
private theorem box36647_6_gram219_left_eq : splitChild? row36647Orientation.signs box36647_6_gram219_run0 0 0 5 6 (159067640473903) false = box36647_6_gram219_left := by decide +kernel

private def box36647_6_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram219_run0 0 0 5 6 (159067640473903) true).map Grid.toRows)
private def box36647_6_gram219_right : Option (Grid 11) := box36647_6_gram219_rightRows.map Grid.ofRows
private theorem box36647_6_gram219_right_eq : splitChild? row36647Orientation.signs box36647_6_gram219_run0 0 0 5 6 (159067640473903) true = box36647_6_gram219_right := by decide +kernel

private def box36647_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram219_left.bind (run row36647Orientation.signs 4 0x85a686a4a465a265))).map Grid.toRows)
private def box36647_6_gram220_run0 : Option (Grid 11) := box36647_6_gram220_run0Rows.map Grid.ofRows
private theorem box36647_6_gram220_run0_eq : (box36647_6_gram219_left.bind (run row36647Orientation.signs 4 0x85a686a4a465a265)) = box36647_6_gram220_run0 := by decide +kernel

private theorem box36647_6_gram220_run : box36647_6_gram219_left.bind (run row36647Orientation.signs 4 0x85a686a4a465a265) = box36647_6_gram220_run0 :=
  box36647_6_gram220_run0_eq

private def box36647_6_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram220_run0 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram220_left : Option (Grid 11) := box36647_6_gram220_leftRows.map Grid.ofRows
private theorem box36647_6_gram220_left_eq : splitChild? row36647Orientation.signs box36647_6_gram220_run0 0 0 4 5 (6431044800242) false = box36647_6_gram220_left := by decide +kernel

private def box36647_6_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram220_run0 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram220_right : Option (Grid 11) := box36647_6_gram220_rightRows.map Grid.ofRows
private theorem box36647_6_gram220_right_eq : splitChild? row36647Orientation.signs box36647_6_gram220_run0 0 0 4 5 (6431044800242) true = box36647_6_gram220_right := by decide +kernel

private def box36647_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram220_left.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658194865482549154815421545062605285a6a4654265956486545041))).map Grid.toRows)
private def box36647_6_gram221_run0 : Option (Grid 11) := box36647_6_gram221_run0Rows.map Grid.ofRows
private theorem box36647_6_gram221_run0_eq : (box36647_6_gram220_left.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658194865482549154815421545062605285a6a4654265956486545041)) = box36647_6_gram221_run0 := by decide +kernel

private def box36647_6_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram221_run0.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a650868065819486548254915481542154))).map Grid.toRows)
private def box36647_6_gram221_run8 : Option (Grid 11) := box36647_6_gram221_run8Rows.map Grid.ofRows
private theorem box36647_6_gram221_run8_eq : (box36647_6_gram221_run0.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a650868065819486548254915481542154)) = box36647_6_gram221_run8 := by decide +kernel

private def box36647_6_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram221_run8.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a6))).map Grid.toRows)
private def box36647_6_gram221_run16 : Option (Grid 11) := box36647_6_gram221_run16Rows.map Grid.ofRows
private theorem box36647_6_gram221_run16_eq : (box36647_6_gram221_run8.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a6)) = box36647_6_gram221_run16 := by decide +kernel

private def box36647_6_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram221_run16.bind (run row36647Orientation.signs 6 0x6085806586a45084805485a2))).map Grid.toRows)
private def box36647_6_gram221_run24 : Option (Grid 11) := box36647_6_gram221_run24Rows.map Grid.ofRows
private theorem box36647_6_gram221_run24_eq : (box36647_6_gram221_run16.bind (run row36647Orientation.signs 6 0x6085806586a45084805485a2)) = box36647_6_gram221_run24 := by decide +kernel

private theorem box36647_6_gram221_run : box36647_6_gram220_left.bind (run row36647Orientation.signs 30 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658194865482549154815421545062605285a6a4654265956486545041) = box36647_6_gram221_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658194865482549154815421545062605285a6a4654265956486545041 box36647_6_gram221_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x6085806586a45084805485a2a48250628652605240528542821085a650868065819486548254915481542154 box36647_6_gram221_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x6085806586a45084805485a2a48250628652605240528542821085a6 box36647_6_gram221_run16_eq (box36647_6_gram221_run24_eq)))

def box36647_6_gram221 : Tree 11 := .close 30 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658194865482549154815421545062605285a6a4654265956486545041
private theorem box36647_6_gram221_checked : box36647_6_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram220_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram221_run (by decide +kernel)

private def box36647_6_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram220_right.bind (run row36647Orientation.signs 8 0x85a68654405185a68065865485a6426586549154506260525041))).map Grid.toRows)
private def box36647_6_gram222_run0 : Option (Grid 11) := box36647_6_gram222_run0Rows.map Grid.ofRows
private theorem box36647_6_gram222_run0_eq : (box36647_6_gram220_right.bind (run row36647Orientation.signs 8 0x85a68654405185a68065865485a6426586549154506260525041)) = box36647_6_gram222_run0 := by decide +kernel

private def box36647_6_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram222_run0.bind (run row36647Orientation.signs 5 0x85a68654405185a68065))).map Grid.toRows)
private def box36647_6_gram222_run8 : Option (Grid 11) := box36647_6_gram222_run8Rows.map Grid.ofRows
private theorem box36647_6_gram222_run8_eq : (box36647_6_gram222_run0.bind (run row36647Orientation.signs 5 0x85a68654405185a68065)) = box36647_6_gram222_run8 := by decide +kernel

private theorem box36647_6_gram222_run : box36647_6_gram220_right.bind (run row36647Orientation.signs 13 0x85a68654405185a68065865485a6426586549154506260525041) = box36647_6_gram222_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a68654405185a68065865485a6426586549154506260525041 box36647_6_gram222_run0_eq (box36647_6_gram222_run8_eq)

private def box36647_6_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram222_run8 0 0 4 6 (-184507073086181) false).map Grid.toRows)
private def box36647_6_gram222_left : Option (Grid 11) := box36647_6_gram222_leftRows.map Grid.ofRows
private theorem box36647_6_gram222_left_eq : splitChild? row36647Orientation.signs box36647_6_gram222_run8 0 0 4 6 (-184507073086181) false = box36647_6_gram222_left := by decide +kernel

private def box36647_6_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram222_run8 0 0 4 6 (-184507073086181) true).map Grid.toRows)
private def box36647_6_gram222_right : Option (Grid 11) := box36647_6_gram222_rightRows.map Grid.ofRows
private theorem box36647_6_gram222_right_eq : splitChild? row36647Orientation.signs box36647_6_gram222_run8 0 0 4 6 (-184507073086181) true = box36647_6_gram222_right := by decide +kernel

private def box36647_6_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram222_left.bind (run row36647Orientation.signs 8 0x5084504240818120821082a981a9a98621656194985486549154805485a621a6869461949564))).map Grid.toRows)
private def box36647_6_gram223_run0 : Option (Grid 11) := box36647_6_gram223_run0Rows.map Grid.ofRows
private theorem box36647_6_gram223_run0_eq : (box36647_6_gram222_left.bind (run row36647Orientation.signs 8 0x5084504240818120821082a981a9a98621656194985486549154805485a621a6869461949564)) = box36647_6_gram223_run0 := by decide +kernel

private def box36647_6_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram223_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821082a981a9a986216561949854))).map Grid.toRows)
private def box36647_6_gram223_run8 : Option (Grid 11) := box36647_6_gram223_run8Rows.map Grid.ofRows
private theorem box36647_6_gram223_run8_eq : (box36647_6_gram223_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821082a981a9a986216561949854)) = box36647_6_gram223_run8 := by decide +kernel

private def box36647_6_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram223_run8.bind (run row36647Orientation.signs 3 0x508450424081))).map Grid.toRows)
private def box36647_6_gram223_run16 : Option (Grid 11) := box36647_6_gram223_run16Rows.map Grid.ofRows
private theorem box36647_6_gram223_run16_eq : (box36647_6_gram223_run8.bind (run row36647Orientation.signs 3 0x508450424081)) = box36647_6_gram223_run16 := by decide +kernel

private theorem box36647_6_gram223_run : box36647_6_gram222_left.bind (run row36647Orientation.signs 19 0x5084504240818120821082a981a9a98621656194985486549154805485a621a6869461949564) = box36647_6_gram223_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x5084504240818120821082a981a9a98621656194985486549154805485a621a6869461949564 box36647_6_gram223_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x5084504240818120821082a981a9a986216561949854 box36647_6_gram223_run8_eq (box36647_6_gram223_run16_eq))

def box36647_6_gram223 : Tree 11 := .close 19 0x5084504240818120821082a981a9a98621656194985486549154805485a621a6869461949564
private theorem box36647_6_gram223_checked : box36647_6_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram222_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram223_run (by decide +kernel)

private def box36647_6_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram222_right.bind (run row36647Orientation.signs 8 0x1052504240818120821081a62165806581946194865482549154425185a6426595648654))).map Grid.toRows)
private def box36647_6_gram224_run0 : Option (Grid 11) := box36647_6_gram224_run0Rows.map Grid.ofRows
private theorem box36647_6_gram224_run0_eq : (box36647_6_gram222_right.bind (run row36647Orientation.signs 8 0x1052504240818120821081a62165806581946194865482549154425185a6426595648654)) = box36647_6_gram224_run0 := by decide +kernel

private def box36647_6_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram224_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821081a62165806581946194))).map Grid.toRows)
private def box36647_6_gram224_run8 : Option (Grid 11) := box36647_6_gram224_run8Rows.map Grid.ofRows
private theorem box36647_6_gram224_run8_eq : (box36647_6_gram224_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821081a62165806581946194)) = box36647_6_gram224_run8 := by decide +kernel

private def box36647_6_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram224_run8.bind (run row36647Orientation.signs 2 0x10525042))).map Grid.toRows)
private def box36647_6_gram224_run16 : Option (Grid 11) := box36647_6_gram224_run16Rows.map Grid.ofRows
private theorem box36647_6_gram224_run16_eq : (box36647_6_gram224_run8.bind (run row36647Orientation.signs 2 0x10525042)) = box36647_6_gram224_run16 := by decide +kernel

private theorem box36647_6_gram224_run : box36647_6_gram222_right.bind (run row36647Orientation.signs 18 0x1052504240818120821081a62165806581946194865482549154425185a6426595648654) = box36647_6_gram224_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x1052504240818120821081a62165806581946194865482549154425185a6426595648654 box36647_6_gram224_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x1052504240818120821081a62165806581946194 box36647_6_gram224_run8_eq (box36647_6_gram224_run16_eq))

def box36647_6_gram224 : Tree 11 := .close 18 0x1052504240818120821081a62165806581946194865482549154425185a6426595648654
private theorem box36647_6_gram224_checked : box36647_6_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram222_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram224_run (by decide +kernel)

def box36647_6_gram222 : Tree 11 := .split 13 0x85a68654405185a68065865485a6426586549154506260525041 4 6 (-184507073086181) box36647_6_gram223 box36647_6_gram224
private theorem box36647_6_gram222_checked : box36647_6_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram220_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram222_run box36647_6_gram222_left_eq box36647_6_gram222_right_eq box36647_6_gram223_checked box36647_6_gram224_checked

def box36647_6_gram220 : Tree 11 := .split 4 0x85a686a4a465a265 4 5 (6431044800242) box36647_6_gram221 box36647_6_gram222
private theorem box36647_6_gram220_checked : box36647_6_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram219_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram220_run box36647_6_gram220_left_eq box36647_6_gram220_right_eq box36647_6_gram221_checked box36647_6_gram222_checked

private def box36647_6_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram219_right.bind (run row36647Orientation.signs 4 0x429692a621a5a265))).map Grid.toRows)
private def box36647_6_gram225_run0 : Option (Grid 11) := box36647_6_gram225_run0Rows.map Grid.ofRows
private theorem box36647_6_gram225_run0_eq : (box36647_6_gram219_right.bind (run row36647Orientation.signs 4 0x429692a621a5a265)) = box36647_6_gram225_run0 := by decide +kernel

private theorem box36647_6_gram225_run : box36647_6_gram219_right.bind (run row36647Orientation.signs 4 0x429692a621a5a265) = box36647_6_gram225_run0 :=
  box36647_6_gram225_run0_eq

private def box36647_6_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram225_run0 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram225_left : Option (Grid 11) := box36647_6_gram225_leftRows.map Grid.ofRows
private theorem box36647_6_gram225_left_eq : splitChild? row36647Orientation.signs box36647_6_gram225_run0 0 0 4 5 (6431044800242) false = box36647_6_gram225_left := by decide +kernel

private def box36647_6_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram225_run0 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram225_right : Option (Grid 11) := box36647_6_gram225_rightRows.map Grid.ofRows
private theorem box36647_6_gram225_right_eq : splitChild? row36647Orientation.signs box36647_6_gram225_run0 0 0 4 5 (6431044800242) true = box36647_6_gram225_right := by decide +kernel

private def box36647_6_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram225_left.bind (run row36647Orientation.signs 8 0xa482821042a882a686a581548542821085a6865481548054405185a68065865485a686a4a4654265506260525041))).map Grid.toRows)
private def box36647_6_gram226_run0 : Option (Grid 11) := box36647_6_gram226_run0Rows.map Grid.ofRows
private theorem box36647_6_gram226_run0_eq : (box36647_6_gram225_left.bind (run row36647Orientation.signs 8 0xa482821042a882a686a581548542821085a6865481548054405185a68065865485a686a4a4654265506260525041)) = box36647_6_gram226_run0 := by decide +kernel

private def box36647_6_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram226_run0.bind (run row36647Orientation.signs 8 0xa482821042a882a686a581548542821085a6865481548054405185a68065))).map Grid.toRows)
private def box36647_6_gram226_run8 : Option (Grid 11) := box36647_6_gram226_run8Rows.map Grid.ofRows
private theorem box36647_6_gram226_run8_eq : (box36647_6_gram226_run0.bind (run row36647Orientation.signs 8 0xa482821042a882a686a581548542821085a6865481548054405185a68065)) = box36647_6_gram226_run8 := by decide +kernel

private def box36647_6_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram226_run8.bind (run row36647Orientation.signs 7 0xa482821042a882a686a581548542))).map Grid.toRows)
private def box36647_6_gram226_run16 : Option (Grid 11) := box36647_6_gram226_run16Rows.map Grid.ofRows
private theorem box36647_6_gram226_run16_eq : (box36647_6_gram226_run8.bind (run row36647Orientation.signs 7 0xa482821042a882a686a581548542)) = box36647_6_gram226_run16 := by decide +kernel

private theorem box36647_6_gram226_run : box36647_6_gram225_left.bind (run row36647Orientation.signs 23 0xa482821042a882a686a581548542821085a6865481548054405185a68065865485a686a4a4654265506260525041) = box36647_6_gram226_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa482821042a882a686a581548542821085a6865481548054405185a68065865485a686a4a4654265506260525041 box36647_6_gram226_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa482821042a882a686a581548542821085a6865481548054405185a68065 box36647_6_gram226_run8_eq (box36647_6_gram226_run16_eq))

def box36647_6_gram226 : Tree 11 := .close 23 0xa482821042a882a686a581548542821085a6865481548054405185a68065865485a686a4a4654265506260525041
private theorem box36647_6_gram226_checked : box36647_6_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram225_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram226_run (by decide +kernel)

private def box36647_6_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram225_right.bind (run row36647Orientation.signs 7 0x405186a585a6915442659564a062))).map Grid.toRows)
private def box36647_6_gram227_run0 : Option (Grid 11) := box36647_6_gram227_run0Rows.map Grid.ofRows
private theorem box36647_6_gram227_run0_eq : (box36647_6_gram225_right.bind (run row36647Orientation.signs 7 0x405186a585a6915442659564a062)) = box36647_6_gram227_run0 := by decide +kernel

private theorem box36647_6_gram227_run : box36647_6_gram225_right.bind (run row36647Orientation.signs 7 0x405186a585a6915442659564a062) = box36647_6_gram227_run0 :=
  box36647_6_gram227_run0_eq

private def box36647_6_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram227_run0 0 0 4 6 (-184507073086181) false).map Grid.toRows)
private def box36647_6_gram227_left : Option (Grid 11) := box36647_6_gram227_leftRows.map Grid.ofRows
private theorem box36647_6_gram227_left_eq : splitChild? row36647Orientation.signs box36647_6_gram227_run0 0 0 4 6 (-184507073086181) false = box36647_6_gram227_left := by decide +kernel

private def box36647_6_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram227_run0 0 0 4 6 (-184507073086181) true).map Grid.toRows)
private def box36647_6_gram227_right : Option (Grid 11) := box36647_6_gram227_rightRows.map Grid.ofRows
private theorem box36647_6_gram227_right_eq : splitChild? row36647Orientation.signs box36647_6_gram227_run0 0 0 4 6 (-184507073086181) true = box36647_6_gram227_right := by decide +kernel

private def box36647_6_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram227_left.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a6865486725062605250614251804182a985a681a621a686a56194a9649854915485a6a465869495646154))).map Grid.toRows)
private def box36647_6_gram228_run0 : Option (Grid 11) := box36647_6_gram228_run0Rows.map Grid.ofRows
private theorem box36647_6_gram228_run0_eq : (box36647_6_gram227_left.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a6865486725062605250614251804182a985a681a621a686a56194a9649854915485a6a465869495646154)) = box36647_6_gram228_run0 := by decide +kernel

private def box36647_6_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram228_run0.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a6865486725062605250614251804182a985a681a621a686a56194))).map Grid.toRows)
private def box36647_6_gram228_run8 : Option (Grid 11) := box36647_6_gram228_run8Rows.map Grid.ofRows
private theorem box36647_6_gram228_run8_eq : (box36647_6_gram228_run0.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a6865486725062605250614251804182a985a681a621a686a56194)) = box36647_6_gram228_run8 := by decide +kernel

private def box36647_6_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram228_run8.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a686548672506260525061))).map Grid.toRows)
private def box36647_6_gram228_run16 : Option (Grid 11) := box36647_6_gram228_run16Rows.map Grid.ofRows
private theorem box36647_6_gram228_run16_eq : (box36647_6_gram228_run8.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a686548672506260525061)) = box36647_6_gram228_run16 := by decide +kernel

private def box36647_6_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram228_run16.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a98698548654805450626052))).map Grid.toRows)
private def box36647_6_gram228_run24 : Option (Grid 11) := box36647_6_gram228_run24Rows.map Grid.ofRows
private theorem box36647_6_gram228_run24_eq : (box36647_6_gram228_run16.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a98698548654805450626052)) = box36647_6_gram228_run24 := by decide +kernel

private def box36647_6_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram228_run24.bind (run row36647Orientation.signs 7 0x50845042408140518120821082a9))).map Grid.toRows)
private def box36647_6_gram228_run32 : Option (Grid 11) := box36647_6_gram228_run32Rows.map Grid.ofRows
private theorem box36647_6_gram228_run32_eq : (box36647_6_gram228_run24.bind (run row36647Orientation.signs 7 0x50845042408140518120821082a9)) = box36647_6_gram228_run32 := by decide +kernel

private theorem box36647_6_gram228_run : box36647_6_gram227_left.bind (run row36647Orientation.signs 39 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a6865486725062605250614251804182a985a681a621a686a56194a9649854915485a6a465869495646154) = box36647_6_gram228_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a6865486725062605250614251804182a985a681a621a686a56194a9649854915485a6a465869495646154 box36647_6_gram228_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a6865486725062605250614251804182a985a681a621a686a56194 box36647_6_gram228_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a686548672506260525061 box36647_6_gram228_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x50845042408140518120821082a985a681a6a98698548654805450626052 box36647_6_gram228_run24_eq (box36647_6_gram228_run32_eq))))

def box36647_6_gram228 : Tree 11 := .close 39 0x50845042408140518120821082a985a681a6a9869854865480545062605285a6865485a6865486725062605250614251804182a985a681a621a686a56194a9649854915485a6a465869495646154
private theorem box36647_6_gram228_checked : box36647_6_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram227_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram228_run (by decide +kernel)

private def box36647_6_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram227_right.bind (run row36647Orientation.signs 8 0x80418120821082a940a8a0849854805440518041a021502185a681a686542154615285a6216586a46194a9649154425121a6a465426561949564))).map Grid.toRows)
private def box36647_6_gram229_run0 : Option (Grid 11) := box36647_6_gram229_run0Rows.map Grid.ofRows
private theorem box36647_6_gram229_run0_eq : (box36647_6_gram227_right.bind (run row36647Orientation.signs 8 0x80418120821082a940a8a0849854805440518041a021502185a681a686542154615285a6216586a46194a9649154425121a6a465426561949564)) = box36647_6_gram229_run0 := by decide +kernel

private def box36647_6_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram229_run0.bind (run row36647Orientation.signs 8 0x80418120821082a940a8a0849854805440518041a021502185a681a686542154615285a6216586a46194))).map Grid.toRows)
private def box36647_6_gram229_run8 : Option (Grid 11) := box36647_6_gram229_run8Rows.map Grid.ofRows
private theorem box36647_6_gram229_run8_eq : (box36647_6_gram229_run0.bind (run row36647Orientation.signs 8 0x80418120821082a940a8a0849854805440518041a021502185a681a686542154615285a6216586a46194)) = box36647_6_gram229_run8 := by decide +kernel

private def box36647_6_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram229_run8.bind (run row36647Orientation.signs 8 0x80418120821082a940a8a0849854805440518041a021502185a6))).map Grid.toRows)
private def box36647_6_gram229_run16 : Option (Grid 11) := box36647_6_gram229_run16Rows.map Grid.ofRows
private theorem box36647_6_gram229_run16_eq : (box36647_6_gram229_run8.bind (run row36647Orientation.signs 8 0x80418120821082a940a8a0849854805440518041a021502185a6)) = box36647_6_gram229_run16 := by decide +kernel

private def box36647_6_gram229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram229_run16.bind (run row36647Orientation.signs 5 0x80418120821082a940a8))).map Grid.toRows)
private def box36647_6_gram229_run24 : Option (Grid 11) := box36647_6_gram229_run24Rows.map Grid.ofRows
private theorem box36647_6_gram229_run24_eq : (box36647_6_gram229_run16.bind (run row36647Orientation.signs 5 0x80418120821082a940a8)) = box36647_6_gram229_run24 := by decide +kernel

private theorem box36647_6_gram229_run : box36647_6_gram227_right.bind (run row36647Orientation.signs 29 0x80418120821082a940a8a0849854805440518041a021502185a681a686542154615285a6216586a46194a9649154425121a6a465426561949564) = box36647_6_gram229_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x80418120821082a940a8a0849854805440518041a021502185a681a686542154615285a6216586a46194a9649154425121a6a465426561949564 box36647_6_gram229_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x80418120821082a940a8a0849854805440518041a021502185a681a686542154615285a6216586a46194 box36647_6_gram229_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x80418120821082a940a8a0849854805440518041a021502185a6 box36647_6_gram229_run16_eq (box36647_6_gram229_run24_eq)))

def box36647_6_gram229 : Tree 11 := .close 29 0x80418120821082a940a8a0849854805440518041a021502185a681a686542154615285a6216586a46194a9649154425121a6a465426561949564
private theorem box36647_6_gram229_checked : box36647_6_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram227_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram229_run (by decide +kernel)

def box36647_6_gram227 : Tree 11 := .split 7 0x405186a585a6915442659564a062 4 6 (-184507073086181) box36647_6_gram228 box36647_6_gram229
private theorem box36647_6_gram227_checked : box36647_6_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram225_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram227_run box36647_6_gram227_left_eq box36647_6_gram227_right_eq box36647_6_gram228_checked box36647_6_gram229_checked

def box36647_6_gram225 : Tree 11 := .split 4 0x429692a621a5a265 4 5 (6431044800242) box36647_6_gram226 box36647_6_gram227
private theorem box36647_6_gram225_checked : box36647_6_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram219_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram225_run box36647_6_gram225_left_eq box36647_6_gram225_right_eq box36647_6_gram226_checked box36647_6_gram227_checked

def box36647_6_gram219 : Tree 11 := .split 5 0x429692a682a68694a964 5 6 (159067640473903) box36647_6_gram220 box36647_6_gram225
private theorem box36647_6_gram219_checked : box36647_6_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram218_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram219_run box36647_6_gram219_left_eq box36647_6_gram219_right_eq box36647_6_gram220_checked box36647_6_gram225_checked

private def box36647_6_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram218_right.bind (run row36647Orientation.signs 4 0x82a643a84296a465))).map Grid.toRows)
private def box36647_6_gram230_run0 : Option (Grid 11) := box36647_6_gram230_run0Rows.map Grid.ofRows
private theorem box36647_6_gram230_run0_eq : (box36647_6_gram218_right.bind (run row36647Orientation.signs 4 0x82a643a84296a465)) = box36647_6_gram230_run0 := by decide +kernel

private theorem box36647_6_gram230_run : box36647_6_gram218_right.bind (run row36647Orientation.signs 4 0x82a643a84296a465) = box36647_6_gram230_run0 :=
  box36647_6_gram230_run0_eq

private def box36647_6_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram230_run0 0 0 4 6 (-159067640473905) false).map Grid.toRows)
private def box36647_6_gram230_left : Option (Grid 11) := box36647_6_gram230_leftRows.map Grid.ofRows
private theorem box36647_6_gram230_left_eq : splitChild? row36647Orientation.signs box36647_6_gram230_run0 0 0 4 6 (-159067640473905) false = box36647_6_gram230_left := by decide +kernel

private def box36647_6_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram230_run0 0 0 4 6 (-159067640473905) true).map Grid.toRows)
private def box36647_6_gram230_right : Option (Grid 11) := box36647_6_gram230_rightRows.map Grid.ofRows
private theorem box36647_6_gram230_right_eq : splitChild? row36647Orientation.signs box36647_6_gram230_run0 0 0 4 6 (-159067640473905) true = box36647_6_gram230_right := by decide +kernel

private def box36647_6_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram230_left.bind (run row36647Orientation.signs 4 0x6194915486949864))).map Grid.toRows)
private def box36647_6_gram231_run0 : Option (Grid 11) := box36647_6_gram231_run0Rows.map Grid.ofRows
private theorem box36647_6_gram231_run0_eq : (box36647_6_gram230_left.bind (run row36647Orientation.signs 4 0x6194915486949864)) = box36647_6_gram231_run0 := by decide +kernel

private theorem box36647_6_gram231_run : box36647_6_gram230_left.bind (run row36647Orientation.signs 4 0x6194915486949864) = box36647_6_gram231_run0 :=
  box36647_6_gram231_run0_eq

private def box36647_6_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram231_run0 0 0 5 6 (159067640473903) false).map Grid.toRows)
private def box36647_6_gram231_left : Option (Grid 11) := box36647_6_gram231_leftRows.map Grid.ofRows
private theorem box36647_6_gram231_left_eq : splitChild? row36647Orientation.signs box36647_6_gram231_run0 0 0 5 6 (159067640473903) false = box36647_6_gram231_left := by decide +kernel

private def box36647_6_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram231_run0 0 0 5 6 (159067640473903) true).map Grid.toRows)
private def box36647_6_gram231_right : Option (Grid 11) := box36647_6_gram231_rightRows.map Grid.ofRows
private theorem box36647_6_gram231_right_eq : splitChild? row36647Orientation.signs box36647_6_gram231_run0 0 0 5 6 (159067640473903) true = box36647_6_gram231_right := by decide +kernel

private def box36647_6_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram231_left.bind (run row36647Orientation.signs 8 0x92a8928686a5a984a9649854a4828542821082a985a681a680658194916498548654506261526052506185a692a6216586a46194a96492549154615221a6a465a2654265956485646152))).map Grid.toRows)
private def box36647_6_gram232_run0 : Option (Grid 11) := box36647_6_gram232_run0Rows.map Grid.ofRows
private theorem box36647_6_gram232_run0_eq : (box36647_6_gram231_left.bind (run row36647Orientation.signs 8 0x92a8928686a5a984a9649854a4828542821082a985a681a680658194916498548654506261526052506185a692a6216586a46194a96492549154615221a6a465a2654265956485646152)) = box36647_6_gram232_run0 := by decide +kernel

private def box36647_6_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram232_run0.bind (run row36647Orientation.signs 8 0x92a8928686a5a984a9649854a4828542821082a985a681a680658194916498548654506261526052506185a692a6216586a46194a96492549154))).map Grid.toRows)
private def box36647_6_gram232_run8 : Option (Grid 11) := box36647_6_gram232_run8Rows.map Grid.ofRows
private theorem box36647_6_gram232_run8_eq : (box36647_6_gram232_run0.bind (run row36647Orientation.signs 8 0x92a8928686a5a984a9649854a4828542821082a985a681a680658194916498548654506261526052506185a692a6216586a46194a96492549154)) = box36647_6_gram232_run8 := by decide +kernel

private def box36647_6_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram232_run8.bind (run row36647Orientation.signs 8 0x92a8928686a5a984a9649854a4828542821082a985a681a6806581949164985486545062615260525061))).map Grid.toRows)
private def box36647_6_gram232_run16 : Option (Grid 11) := box36647_6_gram232_run16Rows.map Grid.ofRows
private theorem box36647_6_gram232_run16_eq : (box36647_6_gram232_run8.bind (run row36647Orientation.signs 8 0x92a8928686a5a984a9649854a4828542821082a985a681a6806581949164985486545062615260525061)) = box36647_6_gram232_run16 := by decide +kernel

private def box36647_6_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram232_run16.bind (run row36647Orientation.signs 8 0x92a8928686a5a984a9649854a4828542821082a985a681a68065))).map Grid.toRows)
private def box36647_6_gram232_run24 : Option (Grid 11) := box36647_6_gram232_run24Rows.map Grid.ofRows
private theorem box36647_6_gram232_run24_eq : (box36647_6_gram232_run16.bind (run row36647Orientation.signs 8 0x92a8928686a5a984a9649854a4828542821082a985a681a68065)) = box36647_6_gram232_run24 := by decide +kernel

private def box36647_6_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram232_run24.bind (run row36647Orientation.signs 5 0x92a8928686a5a984a964))).map Grid.toRows)
private def box36647_6_gram232_run32 : Option (Grid 11) := box36647_6_gram232_run32Rows.map Grid.ofRows
private theorem box36647_6_gram232_run32_eq : (box36647_6_gram232_run24.bind (run row36647Orientation.signs 5 0x92a8928686a5a984a964)) = box36647_6_gram232_run32 := by decide +kernel

private theorem box36647_6_gram232_run : box36647_6_gram231_left.bind (run row36647Orientation.signs 37 0x92a8928686a5a984a9649854a4828542821082a985a681a680658194916498548654506261526052506185a692a6216586a46194a96492549154615221a6a465a2654265956485646152) = box36647_6_gram232_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x92a8928686a5a984a9649854a4828542821082a985a681a680658194916498548654506261526052506185a692a6216586a46194a96492549154615221a6a465a2654265956485646152 box36647_6_gram232_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x92a8928686a5a984a9649854a4828542821082a985a681a680658194916498548654506261526052506185a692a6216586a46194a96492549154 box36647_6_gram232_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x92a8928686a5a984a9649854a4828542821082a985a681a6806581949164985486545062615260525061 box36647_6_gram232_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x92a8928686a5a984a9649854a4828542821082a985a681a68065 box36647_6_gram232_run24_eq (box36647_6_gram232_run32_eq))))

def box36647_6_gram232 : Tree 11 := .close 37 0x92a8928686a5a984a9649854a4828542821082a985a681a680658194916498548654506261526052506185a692a6216586a46194a96492549154615221a6a465a2654265956485646152
private theorem box36647_6_gram232_checked : box36647_6_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram231_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram232_run (by decide +kernel)

private def box36647_6_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram231_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686a4a96421a6a465a26542659564))).map Grid.toRows)
private def box36647_6_gram233_run0 : Option (Grid 11) := box36647_6_gram233_run0Rows.map Grid.ofRows
private theorem box36647_6_gram233_run0_eq : (box36647_6_gram231_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686a4a96421a6a465a26542659564)) = box36647_6_gram233_run0 := by decide +kernel

private def box36647_6_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram233_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_6_gram233_run8 : Option (Grid 11) := box36647_6_gram233_run8Rows.map Grid.ofRows
private theorem box36647_6_gram233_run8_eq : (box36647_6_gram233_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68654)) = box36647_6_gram233_run8 := by decide +kernel

private def box36647_6_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram233_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_6_gram233_run16 : Option (Grid 11) := box36647_6_gram233_run16Rows.map Grid.ofRows
private theorem box36647_6_gram233_run16_eq : (box36647_6_gram233_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_6_gram233_run16 := by decide +kernel

private theorem box36647_6_gram233_run : box36647_6_gram231_right.bind (run row36647Orientation.signs 22 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686a4a96421a6a465a26542659564) = box36647_6_gram233_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686a4a96421a6a465a26542659564 box36647_6_gram233_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68654 box36647_6_gram233_run8_eq (box36647_6_gram233_run16_eq))

private def box36647_6_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram233_run16 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram233_left : Option (Grid 11) := box36647_6_gram233_leftRows.map Grid.ofRows
private theorem box36647_6_gram233_left_eq : splitChild? row36647Orientation.signs box36647_6_gram233_run16 0 0 4 5 (6431044800242) false = box36647_6_gram233_left := by decide +kernel

private def box36647_6_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram233_run16 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram233_right : Option (Grid 11) := box36647_6_gram233_rightRows.map Grid.ofRows
private theorem box36647_6_gram233_right_eq : splitChild? row36647Orientation.signs box36647_6_gram233_run16 0 0 4 5 (6431044800242) true = box36647_6_gram233_right := by decide +kernel

private def box36647_6_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram233_left.bind (run row36647Orientation.signs 8 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a6508642658065859481949564985486549254915481542154506260524052425140515041))).map Grid.toRows)
private def box36647_6_gram234_run0 : Option (Grid 11) := box36647_6_gram234_run0Rows.map Grid.ofRows
private theorem box36647_6_gram234_run0_eq : (box36647_6_gram233_left.bind (run row36647Orientation.signs 8 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a6508642658065859481949564985486549254915481542154506260524052425140515041)) = box36647_6_gram234_run0 := by decide +kernel

private def box36647_6_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram234_run0.bind (run row36647Orientation.signs 8 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a65086426580658594819495649854865492549154))).map Grid.toRows)
private def box36647_6_gram234_run8 : Option (Grid 11) := box36647_6_gram234_run8Rows.map Grid.ofRows
private theorem box36647_6_gram234_run8_eq : (box36647_6_gram234_run0.bind (run row36647Orientation.signs 8 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a65086426580658594819495649854865492549154)) = box36647_6_gram234_run8 := by decide +kernel

private def box36647_6_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram234_run8.bind (run row36647Orientation.signs 8 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a650864265))).map Grid.toRows)
private def box36647_6_gram234_run16 : Option (Grid 11) := box36647_6_gram234_run16Rows.map Grid.ofRows
private theorem box36647_6_gram234_run16_eq : (box36647_6_gram234_run8.bind (run row36647Orientation.signs 8 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a650864265)) = box36647_6_gram234_run16 := by decide +kernel

private def box36647_6_gram234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram234_run16.bind (run row36647Orientation.signs 8 0x908686a5608586a450848054a4825062865260524052))).map Grid.toRows)
private def box36647_6_gram234_run24 : Option (Grid 11) := box36647_6_gram234_run24Rows.map Grid.ofRows
private theorem box36647_6_gram234_run24_eq : (box36647_6_gram234_run16.bind (run row36647Orientation.signs 8 0x908686a5608586a450848054a4825062865260524052)) = box36647_6_gram234_run24 := by decide +kernel

private def box36647_6_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram234_run24.bind (run row36647Orientation.signs 3 0x908686a56085))).map Grid.toRows)
private def box36647_6_gram234_run32 : Option (Grid 11) := box36647_6_gram234_run32Rows.map Grid.ofRows
private theorem box36647_6_gram234_run32_eq : (box36647_6_gram234_run24.bind (run row36647Orientation.signs 3 0x908686a56085)) = box36647_6_gram234_run32 := by decide +kernel

private theorem box36647_6_gram234_run : box36647_6_gram233_left.bind (run row36647Orientation.signs 35 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a6508642658065859481949564985486549254915481542154506260524052425140515041) = box36647_6_gram234_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a6508642658065859481949564985486549254915481542154506260524052425140515041 box36647_6_gram234_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a65086426580658594819495649854865492549154 box36647_6_gram234_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a650864265 box36647_6_gram234_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x908686a5608586a450848054a4825062865260524052 box36647_6_gram234_run24_eq (box36647_6_gram234_run32_eq))))

def box36647_6_gram234 : Tree 11 := .close 35 0x908686a5608586a450848054a4825062865260524052854290418210421082a985a6508642658065859481949564985486549254915481542154506260524052425140515041
private theorem box36647_6_gram234_checked : box36647_6_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram233_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram234_run (by decide +kernel)

private def box36647_6_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram233_right.bind (run row36647Orientation.signs 8 0x10424081405150218120821082a981a9a9649854925491542154805464525042425140514265216580656194956491546052504242515041))).map Grid.toRows)
private def box36647_6_gram235_run0 : Option (Grid 11) := box36647_6_gram235_run0Rows.map Grid.ofRows
private theorem box36647_6_gram235_run0_eq : (box36647_6_gram233_right.bind (run row36647Orientation.signs 8 0x10424081405150218120821082a981a9a9649854925491542154805464525042425140514265216580656194956491546052504242515041)) = box36647_6_gram235_run0 := by decide +kernel

private def box36647_6_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram235_run0.bind (run row36647Orientation.signs 8 0x10424081405150218120821082a981a9a96498549254915421548054645250424251405142652165))).map Grid.toRows)
private def box36647_6_gram235_run8 : Option (Grid 11) := box36647_6_gram235_run8Rows.map Grid.ofRows
private theorem box36647_6_gram235_run8_eq : (box36647_6_gram235_run0.bind (run row36647Orientation.signs 8 0x10424081405150218120821082a981a9a96498549254915421548054645250424251405142652165)) = box36647_6_gram235_run8 := by decide +kernel

private def box36647_6_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram235_run8.bind (run row36647Orientation.signs 8 0x10424081405150218120821082a981a9a964985492549154))).map Grid.toRows)
private def box36647_6_gram235_run16 : Option (Grid 11) := box36647_6_gram235_run16Rows.map Grid.ofRows
private theorem box36647_6_gram235_run16_eq : (box36647_6_gram235_run8.bind (run row36647Orientation.signs 8 0x10424081405150218120821082a981a9a964985492549154)) = box36647_6_gram235_run16 := by decide +kernel

private def box36647_6_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram235_run16.bind (run row36647Orientation.signs 4 0x1042408140515021))).map Grid.toRows)
private def box36647_6_gram235_run24 : Option (Grid 11) := box36647_6_gram235_run24Rows.map Grid.ofRows
private theorem box36647_6_gram235_run24_eq : (box36647_6_gram235_run16.bind (run row36647Orientation.signs 4 0x1042408140515021)) = box36647_6_gram235_run24 := by decide +kernel

private theorem box36647_6_gram235_run : box36647_6_gram233_right.bind (run row36647Orientation.signs 28 0x10424081405150218120821082a981a9a9649854925491542154805464525042425140514265216580656194956491546052504242515041) = box36647_6_gram235_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x10424081405150218120821082a981a9a9649854925491542154805464525042425140514265216580656194956491546052504242515041 box36647_6_gram235_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x10424081405150218120821082a981a9a96498549254915421548054645250424251405142652165 box36647_6_gram235_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x10424081405150218120821082a981a9a964985492549154 box36647_6_gram235_run16_eq (box36647_6_gram235_run24_eq)))

def box36647_6_gram235 : Tree 11 := .close 28 0x10424081405150218120821082a981a9a9649854925491542154805464525042425140514265216580656194956491546052504242515041
private theorem box36647_6_gram235_checked : box36647_6_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram233_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram235_run (by decide +kernel)

def box36647_6_gram233 : Tree 11 := .split 22 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686a4a96421a6a465a26542659564 4 5 (6431044800242) box36647_6_gram234 box36647_6_gram235
private theorem box36647_6_gram233_checked : box36647_6_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram231_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram233_run box36647_6_gram233_left_eq box36647_6_gram233_right_eq box36647_6_gram234_checked box36647_6_gram235_checked

def box36647_6_gram231 : Tree 11 := .split 4 0x6194915486949864 5 6 (159067640473903) box36647_6_gram232 box36647_6_gram233
private theorem box36647_6_gram231_checked : box36647_6_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram230_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram231_run box36647_6_gram231_left_eq box36647_6_gram231_right_eq box36647_6_gram232_checked box36647_6_gram233_checked

private def box36647_6_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram230_right.bind (run row36647Orientation.signs 8 0x615221a6615221a66194915498649564))).map Grid.toRows)
private def box36647_6_gram236_run0 : Option (Grid 11) := box36647_6_gram236_run0Rows.map Grid.ofRows
private theorem box36647_6_gram236_run0_eq : (box36647_6_gram230_right.bind (run row36647Orientation.signs 8 0x615221a6615221a66194915498649564)) = box36647_6_gram236_run0 := by decide +kernel

private theorem box36647_6_gram236_run : box36647_6_gram230_right.bind (run row36647Orientation.signs 8 0x615221a6615221a66194915498649564) = box36647_6_gram236_run0 :=
  box36647_6_gram236_run0_eq

private def box36647_6_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram236_run0 0 0 5 6 (159067640473903) false).map Grid.toRows)
private def box36647_6_gram236_left : Option (Grid 11) := box36647_6_gram236_leftRows.map Grid.ofRows
private theorem box36647_6_gram236_left_eq : splitChild? row36647Orientation.signs box36647_6_gram236_run0 0 0 5 6 (159067640473903) false = box36647_6_gram236_left := by decide +kernel

private def box36647_6_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram236_run0 0 0 5 6 (159067640473903) true).map Grid.toRows)
private def box36647_6_gram236_right : Option (Grid 11) := box36647_6_gram236_rightRows.map Grid.ofRows
private theorem box36647_6_gram236_right_eq : splitChild? row36647Orientation.signs box36647_6_gram236_run0 0 0 5 6 (159067640473903) true = box36647_6_gram236_right := by decide +kernel

private def box36647_6_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram236_left.bind (run row36647Orientation.signs 8 0xa210a098a065a08480615061406190419864816460524052506186a4a964916461524051a4654265216561949164a0626152))).map Grid.toRows)
private def box36647_6_gram237_run0 : Option (Grid 11) := box36647_6_gram237_run0Rows.map Grid.ofRows
private theorem box36647_6_gram237_run0_eq : (box36647_6_gram236_left.bind (run row36647Orientation.signs 8 0xa210a098a065a08480615061406190419864816460524052506186a4a964916461524051a4654265216561949164a0626152)) = box36647_6_gram237_run0 := by decide +kernel

private def box36647_6_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram237_run0.bind (run row36647Orientation.signs 8 0xa210a098a065a08480615061406190419864816460524052506186a4a96491646152))).map Grid.toRows)
private def box36647_6_gram237_run8 : Option (Grid 11) := box36647_6_gram237_run8Rows.map Grid.ofRows
private theorem box36647_6_gram237_run8_eq : (box36647_6_gram237_run0.bind (run row36647Orientation.signs 8 0xa210a098a065a08480615061406190419864816460524052506186a4a96491646152)) = box36647_6_gram237_run8 := by decide +kernel

private def box36647_6_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram237_run8.bind (run row36647Orientation.signs 8 0xa210a098a065a08480615061406190419864))).map Grid.toRows)
private def box36647_6_gram237_run16 : Option (Grid 11) := box36647_6_gram237_run16Rows.map Grid.ofRows
private theorem box36647_6_gram237_run16_eq : (box36647_6_gram237_run8.bind (run row36647Orientation.signs 8 0xa210a098a065a08480615061406190419864)) = box36647_6_gram237_run16 := by decide +kernel

private def box36647_6_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram237_run16.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_6_gram237_run24 : Option (Grid 11) := box36647_6_gram237_run24Rows.map Grid.ofRows
private theorem box36647_6_gram237_run24_eq : (box36647_6_gram237_run16.bind (run row36647Orientation.signs 1 0xa210)) = box36647_6_gram237_run24 := by decide +kernel

private theorem box36647_6_gram237_run : box36647_6_gram236_left.bind (run row36647Orientation.signs 25 0xa210a098a065a08480615061406190419864816460524052506186a4a964916461524051a4654265216561949164a0626152) = box36647_6_gram237_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa210a098a065a08480615061406190419864816460524052506186a4a964916461524051a4654265216561949164a0626152 box36647_6_gram237_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa210a098a065a08480615061406190419864816460524052506186a4a96491646152 box36647_6_gram237_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa210a098a065a08480615061406190419864 box36647_6_gram237_run16_eq (box36647_6_gram237_run24_eq)))

def box36647_6_gram237 : Tree 11 := .close 25 0xa210a098a065a08480615061406190419864816460524052506186a4a964916461524051a4654265216561949164a0626152
private theorem box36647_6_gram237_checked : box36647_6_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram236_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram237_run (by decide +kernel)

private def box36647_6_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram236_right.bind (run row36647Orientation.signs 8 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061312085a692a676a5216586a46194a96491649254a7526152a465a26542652165))).map Grid.toRows)
private def box36647_6_gram238_run0 : Option (Grid 11) := box36647_6_gram238_run0Rows.map Grid.ofRows
private theorem box36647_6_gram238_run0_eq : (box36647_6_gram236_right.bind (run row36647Orientation.signs 8 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061312085a692a676a5216586a46194a96491649254a7526152a465a26542652165)) = box36647_6_gram238_run0 := by decide +kernel

private def box36647_6_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram238_run0.bind (run row36647Orientation.signs 8 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061312085a692a676a5216586a46194a964))).map Grid.toRows)
private def box36647_6_gram238_run8 : Option (Grid 11) := box36647_6_gram238_run8Rows.map Grid.ofRows
private theorem box36647_6_gram238_run8_eq : (box36647_6_gram238_run0.bind (run row36647Orientation.signs 8 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061312085a692a676a5216586a46194a964)) = box36647_6_gram238_run8 := by decide +kernel

private def box36647_6_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram238_run8.bind (run row36647Orientation.signs 8 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061))).map Grid.toRows)
private def box36647_6_gram238_run16 : Option (Grid 11) := box36647_6_gram238_run16Rows.map Grid.ofRows
private theorem box36647_6_gram238_run16_eq : (box36647_6_gram238_run8.bind (run row36647Orientation.signs 8 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061)) = box36647_6_gram238_run16 := by decide +kernel

private def box36647_6_gram238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram238_run16.bind (run row36647Orientation.signs 8 0x84a2a482823032a1327031606384806143a87061a32131606052506182a97165806581946384))).map Grid.toRows)
private def box36647_6_gram238_run24 : Option (Grid 11) := box36647_6_gram238_run24Rows.map Grid.ofRows
private theorem box36647_6_gram238_run24_eq : (box36647_6_gram238_run16.bind (run row36647Orientation.signs 8 0x84a2a482823032a1327031606384806143a87061a32131606052506182a97165806581946384)) = box36647_6_gram238_run24 := by decide +kernel

private def box36647_6_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram238_run24.bind (run row36647Orientation.signs 8 0x84a2a482823032a1327031606384806143a87061a321))).map Grid.toRows)
private def box36647_6_gram238_run32 : Option (Grid 11) := box36647_6_gram238_run32Rows.map Grid.ofRows
private theorem box36647_6_gram238_run32_eq : (box36647_6_gram238_run24.bind (run row36647Orientation.signs 8 0x84a2a482823032a1327031606384806143a87061a321)) = box36647_6_gram238_run32 := by decide +kernel

private def box36647_6_gram238_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram238_run32.bind (run row36647Orientation.signs 3 0x84a2a4828230))).map Grid.toRows)
private def box36647_6_gram238_run40 : Option (Grid 11) := box36647_6_gram238_run40Rows.map Grid.ofRows
private theorem box36647_6_gram238_run40_eq : (box36647_6_gram238_run32.bind (run row36647Orientation.signs 3 0x84a2a4828230)) = box36647_6_gram238_run40 := by decide +kernel

private theorem box36647_6_gram238_run : box36647_6_gram236_right.bind (run row36647Orientation.signs 43 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061312085a692a676a5216586a46194a96491649254a7526152a465a26542652165) = box36647_6_gram238_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061312085a692a676a5216586a46194a96491649254a7526152a465a26542652165 box36647_6_gram238_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061312085a692a676a5216586a46194a964 box36647_6_gram238_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061 box36647_6_gram238_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x84a2a482823032a1327031606384806143a87061a32131606052506182a97165806581946384 box36647_6_gram238_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x84a2a482823032a1327031606384806143a87061a321 box36647_6_gram238_run32_eq (box36647_6_gram238_run40_eq)))))

def box36647_6_gram238 : Tree 11 := .close 43 0x84a2a482823032a1327031606384806143a87061a32131606052506182a9716580658194638491648164985463725062615260525061312085a692a676a5216586a46194a96491649254a7526152a465a26542652165
private theorem box36647_6_gram238_checked : box36647_6_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram236_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram238_run (by decide +kernel)

def box36647_6_gram236 : Tree 11 := .split 8 0x615221a6615221a66194915498649564 5 6 (159067640473903) box36647_6_gram237 box36647_6_gram238
private theorem box36647_6_gram236_checked : box36647_6_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram230_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram236_run box36647_6_gram236_left_eq box36647_6_gram236_right_eq box36647_6_gram237_checked box36647_6_gram238_checked

def box36647_6_gram230 : Tree 11 := .split 4 0x82a643a84296a465 4 6 (-159067640473905) box36647_6_gram231 box36647_6_gram236
private theorem box36647_6_gram230_checked : box36647_6_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram218_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram230_run box36647_6_gram230_left_eq box36647_6_gram230_right_eq box36647_6_gram231_checked box36647_6_gram236_checked

def box36647_6_gram218 : Tree 11 := .split 2 0xa4514251 4 6 (-171787356780043) box36647_6_gram219 box36647_6_gram230
theorem box36647_6_gram218_checked : box36647_6_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram217_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram218_run box36647_6_gram218_left_eq box36647_6_gram218_right_eq box36647_6_gram219_checked box36647_6_gram230_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
