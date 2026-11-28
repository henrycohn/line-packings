module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_7_gram191_run : box36647_7_gram190_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram190_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram190_left

private def box36647_7_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram190_left 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram191_left : Option (Grid 11) := box36647_7_gram191_leftRows.map Grid.ofRows
private theorem box36647_7_gram191_left_eq : splitChild? row36647Orientation.signs box36647_7_gram190_left 0 0 4 6 (-172313925735363) false = box36647_7_gram191_left := by decide +kernel

private def box36647_7_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram190_left 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram191_right : Option (Grid 11) := box36647_7_gram191_rightRows.map Grid.ofRows
private theorem box36647_7_gram191_right_eq : splitChild? row36647Orientation.signs box36647_7_gram190_left 0 0 4 6 (-172313925735363) true = box36647_7_gram191_right := by decide +kernel

private def box36647_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram191_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_7_gram192_run0 : Option (Grid 11) := box36647_7_gram192_run0Rows.map Grid.ofRows
private theorem box36647_7_gram192_run0_eq : (box36647_7_gram191_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_7_gram192_run0 := by decide +kernel

private theorem box36647_7_gram192_run : box36647_7_gram191_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_7_gram192_run0 :=
  box36647_7_gram192_run0_eq

private def box36647_7_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram192_run0 0 0 5 6 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram192_left : Option (Grid 11) := box36647_7_gram192_leftRows.map Grid.ofRows
private theorem box36647_7_gram192_left_eq : splitChild? row36647Orientation.signs box36647_7_gram192_run0 0 0 5 6 (121628468289456) false = box36647_7_gram192_left := by decide +kernel

private def box36647_7_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram192_run0 0 0 5 6 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram192_right : Option (Grid 11) := box36647_7_gram192_rightRows.map Grid.ofRows
private theorem box36647_7_gram192_right_eq : splitChild? row36647Orientation.signs box36647_7_gram192_run0 0 0 5 6 (121628468289456) true = box36647_7_gram192_right := by decide +kernel

private def box36647_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram192_left.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
private def box36647_7_gram193_run0 : Option (Grid 11) := box36647_7_gram193_run0Rows.map Grid.ofRows
private theorem box36647_7_gram193_run0_eq : (box36647_7_gram192_left.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_7_gram193_run0 := by decide +kernel

private theorem box36647_7_gram193_run : box36647_7_gram192_left.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_7_gram193_run0 :=
  box36647_7_gram193_run0_eq

private def box36647_7_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram193_run0 0 0 4 5 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram193_left : Option (Grid 11) := box36647_7_gram193_leftRows.map Grid.ofRows
private theorem box36647_7_gram193_left_eq : splitChild? row36647Orientation.signs box36647_7_gram193_run0 0 0 4 5 (58271646482075) false = box36647_7_gram193_left := by decide +kernel

private def box36647_7_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram193_run0 0 0 4 5 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram193_right : Option (Grid 11) := box36647_7_gram193_rightRows.map Grid.ofRows
private theorem box36647_7_gram193_right_eq : splitChild? row36647Orientation.signs box36647_7_gram193_run0 0 0 4 5 (58271646482075) true = box36647_7_gram193_right := by decide +kernel

private def box36647_7_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram193_left.bind (run row36647Orientation.signs 8 0x61546152a052425150212154425121a6426561949154))).map Grid.toRows)
private def box36647_7_gram194_run0 : Option (Grid 11) := box36647_7_gram194_run0Rows.map Grid.ofRows
private theorem box36647_7_gram194_run0_eq : (box36647_7_gram193_left.bind (run row36647Orientation.signs 8 0x61546152a052425150212154425121a6426561949154)) = box36647_7_gram194_run0 := by decide +kernel

private def box36647_7_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram194_run0.bind (run row36647Orientation.signs 3 0x61546152a052))).map Grid.toRows)
private def box36647_7_gram194_run8 : Option (Grid 11) := box36647_7_gram194_run8Rows.map Grid.ofRows
private theorem box36647_7_gram194_run8_eq : (box36647_7_gram194_run0.bind (run row36647Orientation.signs 3 0x61546152a052)) = box36647_7_gram194_run8 := by decide +kernel

private theorem box36647_7_gram194_run : box36647_7_gram193_left.bind (run row36647Orientation.signs 11 0x61546152a052425150212154425121a6426561949154) = box36647_7_gram194_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x61546152a052425150212154425121a6426561949154 box36647_7_gram194_run0_eq (box36647_7_gram194_run8_eq)

private def box36647_7_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram194_run8 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram194_left : Option (Grid 11) := box36647_7_gram194_leftRows.map Grid.ofRows
private theorem box36647_7_gram194_left_eq : splitChild? row36647Orientation.signs box36647_7_gram194_run8 0 0 4 6 (-184985290096839) false = box36647_7_gram194_left := by decide +kernel

private def box36647_7_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram194_run8 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram194_right : Option (Grid 11) := box36647_7_gram194_rightRows.map Grid.ofRows
private theorem box36647_7_gram194_right_eq : splitChild? row36647Orientation.signs box36647_7_gram194_run8 0 0 4 6 (-184985290096839) true = box36647_7_gram194_right := by decide +kernel

private def box36647_7_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram194_left.bind (run row36647Orientation.signs 8 0x81544051502185a68654215485a642a68654a45285a642a686a4a45242a6a45242a6a452904142a681a6a4658694a4524051))).map Grid.toRows)
private def box36647_7_gram195_run0 : Option (Grid 11) := box36647_7_gram195_run0Rows.map Grid.ofRows
private theorem box36647_7_gram195_run0_eq : (box36647_7_gram194_left.bind (run row36647Orientation.signs 8 0x81544051502185a68654215485a642a68654a45285a642a686a4a45242a6a45242a6a452904142a681a6a4658694a4524051)) = box36647_7_gram195_run0 := by decide +kernel

private def box36647_7_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram195_run0.bind (run row36647Orientation.signs 8 0x81544051502185a68654215485a642a68654a45285a642a686a4a45242a6a45242a6))).map Grid.toRows)
private def box36647_7_gram195_run8 : Option (Grid 11) := box36647_7_gram195_run8Rows.map Grid.ofRows
private theorem box36647_7_gram195_run8_eq : (box36647_7_gram195_run0.bind (run row36647Orientation.signs 8 0x81544051502185a68654215485a642a68654a45285a642a686a4a45242a6a45242a6)) = box36647_7_gram195_run8 := by decide +kernel

private def box36647_7_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram195_run8.bind (run row36647Orientation.signs 8 0x81544051502185a68654215485a642a68654))).map Grid.toRows)
private def box36647_7_gram195_run16 : Option (Grid 11) := box36647_7_gram195_run16Rows.map Grid.ofRows
private theorem box36647_7_gram195_run16_eq : (box36647_7_gram195_run8.bind (run row36647Orientation.signs 8 0x81544051502185a68654215485a642a68654)) = box36647_7_gram195_run16 := by decide +kernel

private def box36647_7_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram195_run16.bind (run row36647Orientation.signs 1 0x8154))).map Grid.toRows)
private def box36647_7_gram195_run24 : Option (Grid 11) := box36647_7_gram195_run24Rows.map Grid.ofRows
private theorem box36647_7_gram195_run24_eq : (box36647_7_gram195_run16.bind (run row36647Orientation.signs 1 0x8154)) = box36647_7_gram195_run24 := by decide +kernel

private theorem box36647_7_gram195_run : box36647_7_gram194_left.bind (run row36647Orientation.signs 25 0x81544051502185a68654215485a642a68654a45285a642a686a4a45242a6a45242a6a452904142a681a6a4658694a4524051) = box36647_7_gram195_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x81544051502185a68654215485a642a68654a45285a642a686a4a45242a6a45242a6a452904142a681a6a4658694a4524051 box36647_7_gram195_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x81544051502185a68654215485a642a68654a45285a642a686a4a45242a6a45242a6 box36647_7_gram195_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x81544051502185a68654215485a642a68654 box36647_7_gram195_run16_eq (box36647_7_gram195_run24_eq)))

private def box36647_7_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram195_run24 0 0 5 6 (108957103927980) false).map Grid.toRows)
private def box36647_7_gram195_left : Option (Grid 11) := box36647_7_gram195_leftRows.map Grid.ofRows
private theorem box36647_7_gram195_left_eq : splitChild? row36647Orientation.signs box36647_7_gram195_run24 0 0 5 6 (108957103927980) false = box36647_7_gram195_left := by decide +kernel

private def box36647_7_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram195_run24 0 0 5 6 (108957103927980) true).map Grid.toRows)
private def box36647_7_gram195_right : Option (Grid 11) := box36647_7_gram195_rightRows.map Grid.ofRows
private theorem box36647_7_gram195_right_eq : splitChild? row36647Orientation.signs box36647_7_gram195_run24 0 0 5 6 (108957103927980) true = box36647_7_gram195_right := by decide +kernel

private def box36647_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram195_left.bind (run row36647Orientation.signs 8 0x9574749274517120925472547154708387428041821082a642a681a67495a465a265a16595648654615461528041))).map Grid.toRows)
private def box36647_7_gram196_run0 : Option (Grid 11) := box36647_7_gram196_run0Rows.map Grid.ofRows
private theorem box36647_7_gram196_run0_eq : (box36647_7_gram195_left.bind (run row36647Orientation.signs 8 0x9574749274517120925472547154708387428041821082a642a681a67495a465a265a16595648654615461528041)) = box36647_7_gram196_run0 := by decide +kernel

private def box36647_7_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram196_run0.bind (run row36647Orientation.signs 8 0x9574749274517120925472547154708387428041821082a642a681a67495))).map Grid.toRows)
private def box36647_7_gram196_run8 : Option (Grid 11) := box36647_7_gram196_run8Rows.map Grid.ofRows
private theorem box36647_7_gram196_run8_eq : (box36647_7_gram196_run0.bind (run row36647Orientation.signs 8 0x9574749274517120925472547154708387428041821082a642a681a67495)) = box36647_7_gram196_run8 := by decide +kernel

private def box36647_7_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram196_run8.bind (run row36647Orientation.signs 7 0x9574749274517120925472547154))).map Grid.toRows)
private def box36647_7_gram196_run16 : Option (Grid 11) := box36647_7_gram196_run16Rows.map Grid.ofRows
private theorem box36647_7_gram196_run16_eq : (box36647_7_gram196_run8.bind (run row36647Orientation.signs 7 0x9574749274517120925472547154)) = box36647_7_gram196_run16 := by decide +kernel

private theorem box36647_7_gram196_run : box36647_7_gram195_left.bind (run row36647Orientation.signs 23 0x9574749274517120925472547154708387428041821082a642a681a67495a465a265a16595648654615461528041) = box36647_7_gram196_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x9574749274517120925472547154708387428041821082a642a681a67495a465a265a16595648654615461528041 box36647_7_gram196_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x9574749274517120925472547154708387428041821082a642a681a67495 box36647_7_gram196_run8_eq (box36647_7_gram196_run16_eq))

def box36647_7_gram196 : Tree 11 := .close 23 0x9574749274517120925472547154708387428041821082a642a681a67495a465a265a16595648654615461528041
private theorem box36647_7_gram196_checked : box36647_7_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram195_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram196_run (by decide +kernel)

private def box36647_7_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram195_right.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041a021502142a681a67495a465a265a16571652165956486546154615260525061))).map Grid.toRows)
private def box36647_7_gram197_run0 : Option (Grid 11) := box36647_7_gram197_run0Rows.map Grid.ofRows
private theorem box36647_7_gram197_run0_eq : (box36647_7_gram195_right.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041a021502142a681a67495a465a265a16571652165956486546154615260525061)) = box36647_7_gram197_run0 := by decide +kernel

private def box36647_7_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram197_run0.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041a021502142a681a67495a465a265a165))).map Grid.toRows)
private def box36647_7_gram197_run8 : Option (Grid 11) := box36647_7_gram197_run8Rows.map Grid.ofRows
private theorem box36647_7_gram197_run8_eq : (box36647_7_gram197_run0.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041a021502142a681a67495a465a265a165)) = box36647_7_gram197_run8 := by decide +kernel

private def box36647_7_gram197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram197_run8.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041))).map Grid.toRows)
private def box36647_7_gram197_run16 : Option (Grid 11) := box36647_7_gram197_run16Rows.map Grid.ofRows
private theorem box36647_7_gram197_run16_eq : (box36647_7_gram197_run8.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041)) = box36647_7_gram197_run16 := by decide +kernel

private def box36647_7_gram197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram197_run16.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a672549154))).map Grid.toRows)
private def box36647_7_gram197_run24 : Option (Grid 11) := box36647_7_gram197_run24Rows.map Grid.ofRows
private theorem box36647_7_gram197_run24_eq : (box36647_7_gram197_run16.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a672549154)) = box36647_7_gram197_run24 := by decide +kernel

private def box36647_7_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram197_run24.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061))).map Grid.toRows)
private def box36647_7_gram197_run32 : Option (Grid 11) := box36647_7_gram197_run32Rows.map Grid.ofRows
private theorem box36647_7_gram197_run32_eq : (box36647_7_gram197_run24.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061)) = box36647_7_gram197_run32 := by decide +kernel

private def box36647_7_gram197_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram197_run32.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a6927698547254))).map Grid.toRows)
private def box36647_7_gram197_run40 : Option (Grid 11) := box36647_7_gram197_run40Rows.map Grid.ofRows
private theorem box36647_7_gram197_run40_eq : (box36647_7_gram197_run32.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a6927698547254)) = box36647_7_gram197_run40 := by decide +kernel

private def box36647_7_gram197_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram197_run40.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120))).map Grid.toRows)
private def box36647_7_gram197_run48 : Option (Grid 11) := box36647_7_gram197_run48Rows.map Grid.ofRows
private theorem box36647_7_gram197_run48_eq : (box36647_7_gram197_run40.bind (run row36647Orientation.signs 8 0x7096907560757065769495747083807390728072874270617651745150217120)) = box36647_7_gram197_run48 := by decide +kernel

private def box36647_7_gram197_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram197_run48.bind (run row36647Orientation.signs 8 0x70969075607570657694957470838073))).map Grid.toRows)
private def box36647_7_gram197_run56 : Option (Grid 11) := box36647_7_gram197_run56Rows.map Grid.ofRows
private theorem box36647_7_gram197_run56_eq : (box36647_7_gram197_run48.bind (run row36647Orientation.signs 8 0x70969075607570657694957470838073)) = box36647_7_gram197_run56 := by decide +kernel

private theorem box36647_7_gram197_run : box36647_7_gram195_right.bind (run row36647Orientation.signs 64 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041a021502142a681a67495a465a265a16571652165956486546154615260525061) = box36647_7_gram197_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041a021502142a681a67495a465a265a16571652165956486546154615260525061 box36647_7_gram197_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041a021502142a681a67495a465a265a165 box36647_7_gram197_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041 box36647_7_gram197_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a672549154 box36647_7_gram197_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061 box36647_7_gram197_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a6927698547254 box36647_7_gram197_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x7096907560757065769495747083807390728072874270617651745150217120 box36647_7_gram197_run48_eq (box36647_7_gram197_run56_eq)))))))

def box36647_7_gram197 : Tree 11 := .close 64 0x7096907560757065769495747083807390728072874270617651745150217120821082a981a990a842a692769854725421547083a452605287427691a9617061506176518041821085a642a67254915471549054a4526052a061506140518041a021502142a681a67495a465a265a16571652165956486546154615260525061
private theorem box36647_7_gram197_checked : box36647_7_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram195_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram197_run (by decide +kernel)

def box36647_7_gram195 : Tree 11 := .split 25 0x81544051502185a68654215485a642a68654a45285a642a686a4a45242a6a45242a6a452904142a681a6a4658694a4524051 5 6 (108957103927980) box36647_7_gram196 box36647_7_gram197
private theorem box36647_7_gram195_checked : box36647_7_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram194_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram195_run box36647_7_gram195_left_eq box36647_7_gram195_right_eq box36647_7_gram196_checked box36647_7_gram197_checked

private def box36647_7_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram194_right.bind (run row36647Orientation.signs 3 0x654254616541))).map Grid.toRows)
private def box36647_7_gram198_run0 : Option (Grid 11) := box36647_7_gram198_run0Rows.map Grid.ofRows
private theorem box36647_7_gram198_run0_eq : (box36647_7_gram194_right.bind (run row36647Orientation.signs 3 0x654254616541)) = box36647_7_gram198_run0 := by decide +kernel

private theorem box36647_7_gram198_run : box36647_7_gram194_right.bind (run row36647Orientation.signs 3 0x654254616541) = box36647_7_gram198_run0 :=
  box36647_7_gram198_run0_eq

def box36647_7_gram198 : Tree 11 := .close 3 0x654254616541
private theorem box36647_7_gram198_checked : box36647_7_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram194_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram198_run (by decide +kernel)

def box36647_7_gram194 : Tree 11 := .split 11 0x61546152a052425150212154425121a6426561949154 4 6 (-184985290096839) box36647_7_gram195 box36647_7_gram198
private theorem box36647_7_gram194_checked : box36647_7_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram193_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram194_run box36647_7_gram194_left_eq box36647_7_gram194_right_eq box36647_7_gram195_checked box36647_7_gram198_checked

private def box36647_7_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram193_right.bind (run row36647Orientation.signs 8 0x3120321042a6a452a0524251502131202154425121a6a465426561949154))).map Grid.toRows)
private def box36647_7_gram199_run0 : Option (Grid 11) := box36647_7_gram199_run0Rows.map Grid.ofRows
private theorem box36647_7_gram199_run0_eq : (box36647_7_gram193_right.bind (run row36647Orientation.signs 8 0x3120321042a6a452a0524251502131202154425121a6a465426561949154)) = box36647_7_gram199_run0 := by decide +kernel

private def box36647_7_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram199_run0.bind (run row36647Orientation.signs 7 0x3120321042a6a452a05242515021))).map Grid.toRows)
private def box36647_7_gram199_run8 : Option (Grid 11) := box36647_7_gram199_run8Rows.map Grid.ofRows
private theorem box36647_7_gram199_run8_eq : (box36647_7_gram199_run0.bind (run row36647Orientation.signs 7 0x3120321042a6a452a05242515021)) = box36647_7_gram199_run8 := by decide +kernel

private theorem box36647_7_gram199_run : box36647_7_gram193_right.bind (run row36647Orientation.signs 15 0x3120321042a6a452a0524251502131202154425121a6a465426561949154) = box36647_7_gram199_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x3120321042a6a452a0524251502131202154425121a6a465426561949154 box36647_7_gram199_run0_eq (box36647_7_gram199_run8_eq)

private def box36647_7_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram199_run8 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram199_left : Option (Grid 11) := box36647_7_gram199_leftRows.map Grid.ofRows
private theorem box36647_7_gram199_left_eq : splitChild? row36647Orientation.signs box36647_7_gram199_run8 0 0 4 6 (-184985290096839) false = box36647_7_gram199_left := by decide +kernel

private def box36647_7_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram199_run8 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram199_right : Option (Grid 11) := box36647_7_gram199_rightRows.map Grid.ofRows
private theorem box36647_7_gram199_right_eq : splitChild? row36647Orientation.signs box36647_7_gram199_run8 0 0 4 6 (-184985290096839) true = box36647_7_gram199_right := by decide +kernel

private def box36647_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram199_left.bind (run row36647Orientation.signs 8 0x4051502191542154a45242a6a46586949564))).map Grid.toRows)
private def box36647_7_gram200_run0 : Option (Grid 11) := box36647_7_gram200_run0Rows.map Grid.ofRows
private theorem box36647_7_gram200_run0_eq : (box36647_7_gram199_left.bind (run row36647Orientation.signs 8 0x4051502191542154a45242a6a46586949564)) = box36647_7_gram200_run0 := by decide +kernel

private def box36647_7_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram200_run0.bind (run row36647Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36647_7_gram200_run8 : Option (Grid 11) := box36647_7_gram200_run8Rows.map Grid.ofRows
private theorem box36647_7_gram200_run8_eq : (box36647_7_gram200_run0.bind (run row36647Orientation.signs 1 0x4051)) = box36647_7_gram200_run8 := by decide +kernel

private theorem box36647_7_gram200_run : box36647_7_gram199_left.bind (run row36647Orientation.signs 9 0x4051502191542154a45242a6a46586949564) = box36647_7_gram200_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4051502191542154a45242a6a46586949564 box36647_7_gram200_run0_eq (box36647_7_gram200_run8_eq)

private def box36647_7_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram200_run8 0 0 5 6 (108957103927980) false).map Grid.toRows)
private def box36647_7_gram200_left : Option (Grid 11) := box36647_7_gram200_leftRows.map Grid.ofRows
private theorem box36647_7_gram200_left_eq : splitChild? row36647Orientation.signs box36647_7_gram200_run8 0 0 5 6 (108957103927980) false = box36647_7_gram200_left := by decide +kernel

private def box36647_7_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram200_run8 0 0 5 6 (108957103927980) true).map Grid.toRows)
private def box36647_7_gram200_right : Option (Grid 11) := box36647_7_gram200_rightRows.map Grid.ofRows
private theorem box36647_7_gram200_right_eq : splitChild? row36647Orientation.signs box36647_7_gram200_run8 0 0 5 6 (108957103927980) true = box36647_7_gram200_right := by decide +kernel

private def box36647_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram200_left.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a9615061765140518041502185a642a681a674957195a465a265a165716521659564615461526052))).map Grid.toRows)
private def box36647_7_gram201_run0 : Option (Grid 11) := box36647_7_gram201_run0Rows.map Grid.ofRows
private theorem box36647_7_gram201_run0_eq : (box36647_7_gram200_left.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a9615061765140518041502185a642a681a674957195a465a265a165716521659564615461526052)) = box36647_7_gram201_run0 := by decide +kernel

private def box36647_7_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram201_run0.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a9615061765140518041502185a642a681a674957195a465))).map Grid.toRows)
private def box36647_7_gram201_run8 : Option (Grid 11) := box36647_7_gram201_run8Rows.map Grid.ofRows
private theorem box36647_7_gram201_run8_eq : (box36647_7_gram201_run0.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a9615061765140518041502185a642a681a674957195a465)) = box36647_7_gram201_run8 := by decide +kernel

private def box36647_7_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram201_run8.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a961506176514051))).map Grid.toRows)
private def box36647_7_gram201_run16 : Option (Grid 11) := box36647_7_gram201_run16Rows.map Grid.ofRows
private theorem box36647_7_gram201_run16_eq : (box36647_7_gram201_run8.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a961506176514051)) = box36647_7_gram201_run16 := by decide +kernel

private def box36647_7_gram201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram201_run16.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a49854725491547154))).map Grid.toRows)
private def box36647_7_gram201_run24 : Option (Grid 11) := box36647_7_gram201_run24Rows.map Grid.ofRows
private theorem box36647_7_gram201_run24_eq : (box36647_7_gram201_run16.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a49854725491547154)) = box36647_7_gram201_run24 := by decide +kernel

private def box36647_7_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram201_run24.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a9))).map Grid.toRows)
private def box36647_7_gram201_run32 : Option (Grid 11) := box36647_7_gram201_run32Rows.map Grid.ofRows
private theorem box36647_7_gram201_run32_eq : (box36647_7_gram201_run24.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a9)) = box36647_7_gram201_run32 := by decide +kernel

private def box36647_7_gram201_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram201_run32.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a4526052))).map Grid.toRows)
private def box36647_7_gram201_run40 : Option (Grid 11) := box36647_7_gram201_run40Rows.map Grid.ofRows
private theorem box36647_7_gram201_run40_eq : (box36647_7_gram201_run32.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a4526052)) = box36647_7_gram201_run40 := by decide +kernel

private def box36647_7_gram201_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram201_run40.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5))).map Grid.toRows)
private def box36647_7_gram201_run48 : Option (Grid 11) := box36647_7_gram201_run48Rows.map Grid.ofRows
private theorem box36647_7_gram201_run48_eq : (box36647_7_gram201_run40.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821072a5)) = box36647_7_gram201_run48 := by decide +kernel

private def box36647_7_gram201_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram201_run48.bind (run row36647Orientation.signs 6 0x704374824382708243728072))).map Grid.toRows)
private def box36647_7_gram201_run56 : Option (Grid 11) := box36647_7_gram201_run56Rows.map Grid.ofRows
private theorem box36647_7_gram201_run56_eq : (box36647_7_gram201_run48.bind (run row36647Orientation.signs 6 0x704374824382708243728072)) = box36647_7_gram201_run56 := by decide +kernel

private theorem box36647_7_gram201_run : box36647_7_gram200_left.bind (run row36647Orientation.signs 62 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a9615061765140518041502185a642a681a674957195a465a265a165716521659564615461526052) = box36647_7_gram201_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a9615061765140518041502185a642a681a674957195a465a265a165716521659564615461526052 box36647_7_gram201_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a9615061765140518041502185a642a681a674957195a465 box36647_7_gram201_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a961506176514051 box36647_7_gram201_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a49854725491547154 box36647_7_gram201_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a9 box36647_7_gram201_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a4526052 box36647_7_gram201_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x704374824382708243728072407287428732827032708730821072a5 box36647_7_gram201_run48_eq (box36647_7_gram201_run56_eq)))))))

def box36647_7_gram201 : Tree 11 := .close 62 0x704374824382708243728072407287428732827032708730821072a5a765806586a482a470838073a45260528742a7917691706180415021821081a985a682a642a686a498547254915471542154a45260527691a9615061765140518041502185a642a681a674957195a465a265a165716521659564615461526052
private theorem box36647_7_gram201_checked : box36647_7_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram200_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram201_run (by decide +kernel)

private def box36647_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram200_right.bind (run row36647Orientation.signs 8 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a982a642a69276985476549154a452a96185a67495a465a265a165956461546152))).map Grid.toRows)
private def box36647_7_gram202_run0 : Option (Grid 11) := box36647_7_gram202_run0Rows.map Grid.ofRows
private theorem box36647_7_gram202_run0_eq : (box36647_7_gram200_right.bind (run row36647Orientation.signs 8 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a982a642a69276985476549154a452a96185a67495a465a265a165956461546152)) = box36647_7_gram202_run0 := by decide +kernel

private def box36647_7_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram202_run0.bind (run row36647Orientation.signs 8 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a982a642a69276985476549154a452a961))).map Grid.toRows)
private def box36647_7_gram202_run8 : Option (Grid 11) := box36647_7_gram202_run8Rows.map Grid.ofRows
private theorem box36647_7_gram202_run8_eq : (box36647_7_gram202_run0.bind (run row36647Orientation.signs 8 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a982a642a69276985476549154a452a961)) = box36647_7_gram202_run8 := by decide +kernel

private def box36647_7_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram202_run8.bind (run row36647Orientation.signs 8 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a9))).map Grid.toRows)
private def box36647_7_gram202_run16 : Option (Grid 11) := box36647_7_gram202_run16Rows.map Grid.ofRows
private theorem box36647_7_gram202_run16_eq : (box36647_7_gram202_run8.bind (run row36647Orientation.signs 8 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a9)) = box36647_7_gram202_run16 := by decide +kernel

private def box36647_7_gram202_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram202_run16.bind (run row36647Orientation.signs 8 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154))).map Grid.toRows)
private def box36647_7_gram202_run24 : Option (Grid 11) := box36647_7_gram202_run24Rows.map Grid.ofRows
private theorem box36647_7_gram202_run24_eq : (box36647_7_gram202_run16.bind (run row36647Orientation.signs 8 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154)) = box36647_7_gram202_run24 := by decide +kernel

private def box36647_7_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram202_run24.bind (run row36647Orientation.signs 8 0x5432324043a840a853979354a0834382a342408140518041a021))).map Grid.toRows)
private def box36647_7_gram202_run32 : Option (Grid 11) := box36647_7_gram202_run32Rows.map Grid.ofRows
private theorem box36647_7_gram202_run32_eq : (box36647_7_gram202_run24.bind (run row36647Orientation.signs 8 0x5432324043a840a853979354a0834382a342408140518041a021)) = box36647_7_gram202_run32 := by decide +kernel

private def box36647_7_gram202_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram202_run32.bind (run row36647Orientation.signs 5 0x5432324043a840a85397))).map Grid.toRows)
private def box36647_7_gram202_run40 : Option (Grid 11) := box36647_7_gram202_run40Rows.map Grid.ofRows
private theorem box36647_7_gram202_run40_eq : (box36647_7_gram202_run32.bind (run row36647Orientation.signs 5 0x5432324043a840a85397)) = box36647_7_gram202_run40 := by decide +kernel

private theorem box36647_7_gram202_run : box36647_7_gram200_right.bind (run row36647Orientation.signs 45 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a982a642a69276985476549154a452a96185a67495a465a265a165956461546152) = box36647_7_gram202_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a982a642a69276985476549154a452a96185a67495a465a265a165956461546152 box36647_7_gram202_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a982a642a69276985476549154a452a961 box36647_7_gram202_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a9 box36647_7_gram202_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154 box36647_7_gram202_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x5432324043a840a853979354a0834382a342408140518041a021 box36647_7_gram202_run32_eq (box36647_7_gram202_run40_eq)))))

def box36647_7_gram202 : Tree 11 := .close 45 0x5432324043a840a853979354a0834382a342408140518041a0215021821082a981a943a8539798542154a392a45293a192a1a961804185a981a982a642a69276985476549154a452a96185a67495a465a265a165956461546152
private theorem box36647_7_gram202_checked : box36647_7_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram200_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram202_run (by decide +kernel)

def box36647_7_gram200 : Tree 11 := .split 9 0x4051502191542154a45242a6a46586949564 5 6 (108957103927980) box36647_7_gram201 box36647_7_gram202
private theorem box36647_7_gram200_checked : box36647_7_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram199_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram200_run box36647_7_gram200_left_eq box36647_7_gram200_right_eq box36647_7_gram201_checked box36647_7_gram202_checked

private def box36647_7_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram199_right.bind (run row36647Orientation.signs 6 0x516461545462645261526542))).map Grid.toRows)
private def box36647_7_gram203_run0 : Option (Grid 11) := box36647_7_gram203_run0Rows.map Grid.ofRows
private theorem box36647_7_gram203_run0_eq : (box36647_7_gram199_right.bind (run row36647Orientation.signs 6 0x516461545462645261526542)) = box36647_7_gram203_run0 := by decide +kernel

private theorem box36647_7_gram203_run : box36647_7_gram199_right.bind (run row36647Orientation.signs 6 0x516461545462645261526542) = box36647_7_gram203_run0 :=
  box36647_7_gram203_run0_eq

def box36647_7_gram203 : Tree 11 := .close 6 0x516461545462645261526542
private theorem box36647_7_gram203_checked : box36647_7_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram199_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram203_run (by decide +kernel)

def box36647_7_gram199 : Tree 11 := .split 15 0x3120321042a6a452a0524251502131202154425121a6a465426561949154 4 6 (-184985290096839) box36647_7_gram200 box36647_7_gram203
private theorem box36647_7_gram199_checked : box36647_7_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram193_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram199_run box36647_7_gram199_left_eq box36647_7_gram199_right_eq box36647_7_gram200_checked box36647_7_gram203_checked

def box36647_7_gram193 : Tree 11 := .split 3 0x42a6a2659564 4 5 (58271646482075) box36647_7_gram194 box36647_7_gram199
private theorem box36647_7_gram193_checked : box36647_7_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram192_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram193_run box36647_7_gram193_left_eq box36647_7_gram193_right_eq box36647_7_gram194_checked box36647_7_gram199_checked

private def box36647_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram192_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_7_gram204_run0 : Option (Grid 11) := box36647_7_gram204_run0Rows.map Grid.ofRows
private theorem box36647_7_gram204_run0_eq : (box36647_7_gram192_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_7_gram204_run0 := by decide +kernel

private theorem box36647_7_gram204_run : box36647_7_gram192_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_7_gram204_run0 :=
  box36647_7_gram204_run0_eq

private def box36647_7_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram204_run0 0 0 5 6 (134299832650932) false).map Grid.toRows)
private def box36647_7_gram204_left : Option (Grid 11) := box36647_7_gram204_leftRows.map Grid.ofRows
private theorem box36647_7_gram204_left_eq : splitChild? row36647Orientation.signs box36647_7_gram204_run0 0 0 5 6 (134299832650932) false = box36647_7_gram204_left := by decide +kernel

private def box36647_7_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram204_run0 0 0 5 6 (134299832650932) true).map Grid.toRows)
private def box36647_7_gram204_right : Option (Grid 11) := box36647_7_gram204_rightRows.map Grid.ofRows
private theorem box36647_7_gram204_right_eq : splitChild? row36647Orientation.signs box36647_7_gram204_run0 0 0 5 6 (134299832650932) true = box36647_7_gram204_right := by decide +kernel

private def box36647_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram204_left.bind (run row36647Orientation.signs 5 0x82a642a69276a2657652))).map Grid.toRows)
private def box36647_7_gram205_run0 : Option (Grid 11) := box36647_7_gram205_run0Rows.map Grid.ofRows
private theorem box36647_7_gram205_run0_eq : (box36647_7_gram204_left.bind (run row36647Orientation.signs 5 0x82a642a69276a2657652)) = box36647_7_gram205_run0 := by decide +kernel

private theorem box36647_7_gram205_run : box36647_7_gram204_left.bind (run row36647Orientation.signs 5 0x82a642a69276a2657652) = box36647_7_gram205_run0 :=
  box36647_7_gram205_run0_eq

private def box36647_7_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram205_run0 0 0 4 5 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram205_left : Option (Grid 11) := box36647_7_gram205_leftRows.map Grid.ofRows
private theorem box36647_7_gram205_left_eq : splitChild? row36647Orientation.signs box36647_7_gram205_run0 0 0 4 5 (58271646482075) false = box36647_7_gram205_left := by decide +kernel

private def box36647_7_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram205_run0 0 0 4 5 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram205_right : Option (Grid 11) := box36647_7_gram205_rightRows.map Grid.ofRows
private theorem box36647_7_gram205_right_eq : splitChild? row36647Orientation.signs box36647_7_gram205_run0 0 0 4 5 (58271646482075) true = box36647_7_gram205_right := by decide +kernel

private def box36647_7_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram205_left.bind (run row36647Orientation.signs 8 0x3120321063726052506131203210615461526052502131202154a4526452a05250614251216561949154615221a64265619495649154))).map Grid.toRows)
private def box36647_7_gram206_run0 : Option (Grid 11) := box36647_7_gram206_run0Rows.map Grid.ofRows
private theorem box36647_7_gram206_run0_eq : (box36647_7_gram205_left.bind (run row36647Orientation.signs 8 0x3120321063726052506131203210615461526052502131202154a4526452a05250614251216561949154615221a64265619495649154)) = box36647_7_gram206_run0 := by decide +kernel

private def box36647_7_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram206_run0.bind (run row36647Orientation.signs 8 0x3120321063726052506131203210615461526052502131202154a4526452a052506142512165))).map Grid.toRows)
private def box36647_7_gram206_run8 : Option (Grid 11) := box36647_7_gram206_run8Rows.map Grid.ofRows
private theorem box36647_7_gram206_run8_eq : (box36647_7_gram206_run0.bind (run row36647Orientation.signs 8 0x3120321063726052506131203210615461526052502131202154a4526452a052506142512165)) = box36647_7_gram206_run8 := by decide +kernel

private def box36647_7_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram206_run8.bind (run row36647Orientation.signs 8 0x31203210637260525061312032106154615260525021))).map Grid.toRows)
private def box36647_7_gram206_run16 : Option (Grid 11) := box36647_7_gram206_run16Rows.map Grid.ofRows
private theorem box36647_7_gram206_run16_eq : (box36647_7_gram206_run8.bind (run row36647Orientation.signs 8 0x31203210637260525061312032106154615260525021)) = box36647_7_gram206_run16 := by decide +kernel

private def box36647_7_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram206_run16.bind (run row36647Orientation.signs 3 0x312032106372))).map Grid.toRows)
private def box36647_7_gram206_run24 : Option (Grid 11) := box36647_7_gram206_run24Rows.map Grid.ofRows
private theorem box36647_7_gram206_run24_eq : (box36647_7_gram206_run16.bind (run row36647Orientation.signs 3 0x312032106372)) = box36647_7_gram206_run24 := by decide +kernel

private theorem box36647_7_gram206_run : box36647_7_gram205_left.bind (run row36647Orientation.signs 27 0x3120321063726052506131203210615461526052502131202154a4526452a05250614251216561949154615221a64265619495649154) = box36647_7_gram206_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x3120321063726052506131203210615461526052502131202154a4526452a05250614251216561949154615221a64265619495649154 box36647_7_gram206_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x3120321063726052506131203210615461526052502131202154a4526452a052506142512165 box36647_7_gram206_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x31203210637260525061312032106154615260525021 box36647_7_gram206_run16_eq (box36647_7_gram206_run24_eq)))

private def box36647_7_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram206_run24 0 0 4 6 (-186795673551770) false).map Grid.toRows)
private def box36647_7_gram206_left : Option (Grid 11) := box36647_7_gram206_leftRows.map Grid.ofRows
private theorem box36647_7_gram206_left_eq : splitChild? row36647Orientation.signs box36647_7_gram206_run24 0 0 4 6 (-186795673551770) false = box36647_7_gram206_left := by decide +kernel

private def box36647_7_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram206_run24 0 0 4 6 (-186795673551770) true).map Grid.toRows)
private def box36647_7_gram206_right : Option (Grid 11) := box36647_7_gram206_rightRows.map Grid.ofRows
private theorem box36647_7_gram206_right_eq : splitChild? row36647Orientation.signs box36647_7_gram206_run24 0 0 4 6 (-186795673551770) true = box36647_7_gram206_right := by decide +kernel

private def box36647_7_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram206_left.bind (run row36647Orientation.signs 8 0xa251a1202154a083a342a061804143a842a6a4526052a361506142a681a6a465a16586946354615460525061405131203210))).map Grid.toRows)
private def box36647_7_gram207_run0 : Option (Grid 11) := box36647_7_gram207_run0Rows.map Grid.ofRows
private theorem box36647_7_gram207_run0_eq : (box36647_7_gram206_left.bind (run row36647Orientation.signs 8 0xa251a1202154a083a342a061804143a842a6a4526052a361506142a681a6a465a16586946354615460525061405131203210)) = box36647_7_gram207_run0 := by decide +kernel

private def box36647_7_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram207_run0.bind (run row36647Orientation.signs 8 0xa251a1202154a083a342a061804143a842a6a4526052a361506142a681a6a465a165))).map Grid.toRows)
private def box36647_7_gram207_run8 : Option (Grid 11) := box36647_7_gram207_run8Rows.map Grid.ofRows
private theorem box36647_7_gram207_run8_eq : (box36647_7_gram207_run0.bind (run row36647Orientation.signs 8 0xa251a1202154a083a342a061804143a842a6a4526052a361506142a681a6a465a165)) = box36647_7_gram207_run8 := by decide +kernel

private def box36647_7_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram207_run8.bind (run row36647Orientation.signs 8 0xa251a1202154a083a342a061804143a842a6))).map Grid.toRows)
private def box36647_7_gram207_run16 : Option (Grid 11) := box36647_7_gram207_run16Rows.map Grid.ofRows
private theorem box36647_7_gram207_run16_eq : (box36647_7_gram207_run8.bind (run row36647Orientation.signs 8 0xa251a1202154a083a342a061804143a842a6)) = box36647_7_gram207_run16 := by decide +kernel

private def box36647_7_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram207_run16.bind (run row36647Orientation.signs 1 0xa251))).map Grid.toRows)
private def box36647_7_gram207_run24 : Option (Grid 11) := box36647_7_gram207_run24Rows.map Grid.ofRows
private theorem box36647_7_gram207_run24_eq : (box36647_7_gram207_run16.bind (run row36647Orientation.signs 1 0xa251)) = box36647_7_gram207_run24 := by decide +kernel

private theorem box36647_7_gram207_run : box36647_7_gram206_left.bind (run row36647Orientation.signs 25 0xa251a1202154a083a342a061804143a842a6a4526052a361506142a681a6a465a16586946354615460525061405131203210) = box36647_7_gram207_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa251a1202154a083a342a061804143a842a6a4526052a361506142a681a6a465a16586946354615460525061405131203210 box36647_7_gram207_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa251a1202154a083a342a061804143a842a6a4526052a361506142a681a6a465a165 box36647_7_gram207_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa251a1202154a083a342a061804143a842a6 box36647_7_gram207_run16_eq (box36647_7_gram207_run24_eq)))

def box36647_7_gram207 : Tree 11 := .close 25 0xa251a1202154a083a342a061804143a842a6a4526052a361506142a681a6a465a16586946354615460525061405131203210
private theorem box36647_7_gram207_checked : box36647_7_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram206_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram207_run (by decide +kernel)

private def box36647_7_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram206_right.bind (run row36647Orientation.signs 3 0x615465425461))).map Grid.toRows)
private def box36647_7_gram208_run0 : Option (Grid 11) := box36647_7_gram208_run0Rows.map Grid.ofRows
private theorem box36647_7_gram208_run0_eq : (box36647_7_gram206_right.bind (run row36647Orientation.signs 3 0x615465425461)) = box36647_7_gram208_run0 := by decide +kernel

private theorem box36647_7_gram208_run : box36647_7_gram206_right.bind (run row36647Orientation.signs 3 0x615465425461) = box36647_7_gram208_run0 :=
  box36647_7_gram208_run0_eq

def box36647_7_gram208 : Tree 11 := .close 3 0x615465425461
private theorem box36647_7_gram208_checked : box36647_7_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram206_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram208_run (by decide +kernel)

def box36647_7_gram206 : Tree 11 := .split 27 0x3120321063726052506131203210615461526052502131202154a4526452a05250614251216561949154615221a64265619495649154 4 6 (-186795673551770) box36647_7_gram207 box36647_7_gram208
private theorem box36647_7_gram206_checked : box36647_7_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram205_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram206_run box36647_7_gram206_left_eq box36647_7_gram206_right_eq box36647_7_gram207_checked box36647_7_gram208_checked

private def box36647_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram205_right.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1a96142516194915421546152954292a1425121a94265a964915442a6a4659564))).map Grid.toRows)
private def box36647_7_gram209_run0 : Option (Grid 11) := box36647_7_gram209_run0Rows.map Grid.ofRows
private theorem box36647_7_gram209_run0_eq : (box36647_7_gram205_right.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1a96142516194915421546152954292a1425121a94265a964915442a6a4659564)) = box36647_7_gram209_run0 := by decide +kernel

private def box36647_7_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_run0.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1a96142516194915421546152954292a1))).map Grid.toRows)
private def box36647_7_gram209_run8 : Option (Grid 11) := box36647_7_gram209_run8Rows.map Grid.ofRows
private theorem box36647_7_gram209_run8_eq : (box36647_7_gram209_run0.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1a96142516194915421546152954292a1)) = box36647_7_gram209_run8 := by decide +kernel

private def box36647_7_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_run8.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1))).map Grid.toRows)
private def box36647_7_gram209_run16 : Option (Grid 11) := box36647_7_gram209_run16Rows.map Grid.ofRows
private theorem box36647_7_gram209_run16_eq : (box36647_7_gram209_run8.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1)) = box36647_7_gram209_run16 := by decide +kernel

private def box36647_7_gram209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_run16.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1))).map Grid.toRows)
private def box36647_7_gram209_run24 : Option (Grid 11) := box36647_7_gram209_run24Rows.map Grid.ofRows
private theorem box36647_7_gram209_run24_eq : (box36647_7_gram209_run16.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1)) = box36647_7_gram209_run24 := by decide +kernel

private def box36647_7_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_run24.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1))).map Grid.toRows)
private def box36647_7_gram209_run32 : Option (Grid 11) := box36647_7_gram209_run32Rows.map Grid.ofRows
private theorem box36647_7_gram209_run32_eq : (box36647_7_gram209_run24.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1)) = box36647_7_gram209_run32 := by decide +kernel

private def box36647_7_gram209_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_run32.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1))).map Grid.toRows)
private def box36647_7_gram209_run40 : Option (Grid 11) := box36647_7_gram209_run40Rows.map Grid.ofRows
private theorem box36647_7_gram209_run40_eq : (box36647_7_gram209_run32.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1)) = box36647_7_gram209_run40 := by decide +kernel

private def box36647_7_gram209_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_run40.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a9))).map Grid.toRows)
private def box36647_7_gram209_run48 : Option (Grid 11) := box36647_7_gram209_run48Rows.map Grid.ofRows
private theorem box36647_7_gram209_run48_eq : (box36647_7_gram209_run40.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a9)) = box36647_7_gram209_run48 := by decide +kernel

private def box36647_7_gram209_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_run48.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a1659154))).map Grid.toRows)
private def box36647_7_gram209_run56 : Option (Grid 11) := box36647_7_gram209_run56Rows.map Grid.ofRows
private theorem box36647_7_gram209_run56_eq : (box36647_7_gram209_run48.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a1659154)) = box36647_7_gram209_run56 := by decide +kernel

private def box36647_7_gram209_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_run56.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a16598549154))).map Grid.toRows)
private def box36647_7_gram209_run64 : Option (Grid 11) := box36647_7_gram209_run64Rows.map Grid.ofRows
private theorem box36647_7_gram209_run64_eq : (box36647_7_gram209_run56.bind (run row36647Orientation.signs 8 0x82a94296a165985491549562615292a1a9613120321085a9a16598549154)) = box36647_7_gram209_run64 := by decide +kernel

private def box36647_7_gram209_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_run64.bind (run row36647Orientation.signs 7 0x82a94296a1659854915495626152))).map Grid.toRows)
private def box36647_7_gram209_run72 : Option (Grid 11) := box36647_7_gram209_run72Rows.map Grid.ofRows
private theorem box36647_7_gram209_run72_eq : (box36647_7_gram209_run64.bind (run row36647Orientation.signs 7 0x82a94296a1659854915495626152)) = box36647_7_gram209_run72 := by decide +kernel

private theorem box36647_7_gram209_run : box36647_7_gram205_right.bind (run row36647Orientation.signs 79 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1a96142516194915421546152954292a1425121a94265a964915442a6a4659564) = box36647_7_gram209_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1a96142516194915421546152954292a1425121a94265a964915442a6a4659564 box36647_7_gram209_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1a96142516194915421546152954292a1 box36647_7_gram209_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1 box36647_7_gram209_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1 box36647_7_gram209_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1 box36647_7_gram209_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1 box36647_7_gram209_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a9 box36647_7_gram209_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a1659154 box36647_7_gram209_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x82a94296a165985491549562615292a1a9613120321085a9a16598549154 box36647_7_gram209_run64_eq (box36647_7_gram209_run72_eq)))))))))

private def box36647_7_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram209_run72 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram209_left : Option (Grid 11) := box36647_7_gram209_leftRows.map Grid.ofRows
private theorem box36647_7_gram209_left_eq : splitChild? row36647Orientation.signs box36647_7_gram209_run72 0 0 4 6 (-184985290096839) false = box36647_7_gram209_left := by decide +kernel

private def box36647_7_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram209_run72 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram209_right : Option (Grid 11) := box36647_7_gram209_rightRows.map Grid.ofRows
private theorem box36647_7_gram209_right_eq : splitChild? row36647Orientation.signs box36647_7_gram209_run72 0 0 4 6 (-184985290096839) true = box36647_7_gram209_right := by decide +kernel

private def box36647_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_left.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243a8a342804181a943a84296a465a1656154a3929382a45292a1a9615061405150213210))).map Grid.toRows)
private def box36647_7_gram210_run0 : Option (Grid 11) := box36647_7_gram210_run0Rows.map Grid.ofRows
private theorem box36647_7_gram210_run0_eq : (box36647_7_gram209_left.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243a8a342804181a943a84296a465a1656154a3929382a45292a1a9615061405150213210)) = box36647_7_gram210_run0 := by decide +kernel

private def box36647_7_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram210_run0.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243a8a342804181a943a84296a465a1656154a392))).map Grid.toRows)
private def box36647_7_gram210_run8 : Option (Grid 11) := box36647_7_gram210_run8Rows.map Grid.ofRows
private theorem box36647_7_gram210_run8_eq : (box36647_7_gram210_run0.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243a8a342804181a943a84296a465a1656154a392)) = box36647_7_gram210_run8 := by decide +kernel

private def box36647_7_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram210_run8.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243a8a342))).map Grid.toRows)
private def box36647_7_gram210_run16 : Option (Grid 11) := box36647_7_gram210_run16Rows.map Grid.ofRows
private theorem box36647_7_gram210_run16_eq : (box36647_7_gram210_run8.bind (run row36647Orientation.signs 8 0xa120a065a083a0626052a34243a8a342)) = box36647_7_gram210_run16 := by decide +kernel

private theorem box36647_7_gram210_run : box36647_7_gram209_left.bind (run row36647Orientation.signs 24 0xa120a065a083a0626052a34243a8a342804181a943a84296a465a1656154a3929382a45292a1a9615061405150213210) = box36647_7_gram210_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0xa120a065a083a0626052a34243a8a342804181a943a84296a465a1656154a3929382a45292a1a9615061405150213210 box36647_7_gram210_run0_eq (run_from_eq row36647Orientation.signs 8 8 0xa120a065a083a0626052a34243a8a342804181a943a84296a465a1656154a392 box36647_7_gram210_run8_eq (box36647_7_gram210_run16_eq))

def box36647_7_gram210 : Tree 11 := .close 24 0xa120a065a083a0626052a34243a8a342804181a943a84296a465a1656154a3929382a45292a1a9615061405150213210
private theorem box36647_7_gram210_checked : box36647_7_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram209_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram210_run (by decide +kernel)

private def box36647_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram209_right.bind (run row36647Orientation.signs 2 0x54616154))).map Grid.toRows)
private def box36647_7_gram211_run0 : Option (Grid 11) := box36647_7_gram211_run0Rows.map Grid.ofRows
private theorem box36647_7_gram211_run0_eq : (box36647_7_gram209_right.bind (run row36647Orientation.signs 2 0x54616154)) = box36647_7_gram211_run0 := by decide +kernel

private theorem box36647_7_gram211_run : box36647_7_gram209_right.bind (run row36647Orientation.signs 2 0x54616154) = box36647_7_gram211_run0 :=
  box36647_7_gram211_run0_eq

def box36647_7_gram211 : Tree 11 := .close 2 0x54616154
private theorem box36647_7_gram211_checked : box36647_7_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram209_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram211_run (by decide +kernel)

def box36647_7_gram209 : Tree 11 := .split 79 0x82a94296a165985491549562615292a1a9613120321085a9a1659854915421549562615292a1a9614296a165915421549562615292a1a9613120321085a94296a1659854915421549562615292a1a961312085a9429691542154956292a1a9619154956292a1a9619154956292a1a961a1658254915495626152854292a1a96142516194915421546152954292a1425121a94265a964915442a6a4659564 4 6 (-184985290096839) box36647_7_gram210 box36647_7_gram211
private theorem box36647_7_gram209_checked : box36647_7_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram205_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram209_run box36647_7_gram209_left_eq box36647_7_gram209_right_eq box36647_7_gram210_checked box36647_7_gram211_checked

def box36647_7_gram205 : Tree 11 := .split 5 0x82a642a69276a2657652 4 5 (58271646482075) box36647_7_gram206 box36647_7_gram209
private theorem box36647_7_gram205_checked : box36647_7_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram204_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram205_run box36647_7_gram205_left_eq box36647_7_gram205_right_eq box36647_7_gram206_checked box36647_7_gram209_checked

private def box36647_7_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram204_right.bind (run row36647Orientation.signs 8 0xa964615285a682a642a6927621a5a26595647652))).map Grid.toRows)
private def box36647_7_gram212_run0 : Option (Grid 11) := box36647_7_gram212_run0Rows.map Grid.ofRows
private theorem box36647_7_gram212_run0_eq : (box36647_7_gram204_right.bind (run row36647Orientation.signs 8 0xa964615285a682a642a6927621a5a26595647652)) = box36647_7_gram212_run0 := by decide +kernel

private def box36647_7_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram212_run0.bind (run row36647Orientation.signs 2 0xa9646152))).map Grid.toRows)
private def box36647_7_gram212_run8 : Option (Grid 11) := box36647_7_gram212_run8Rows.map Grid.ofRows
private theorem box36647_7_gram212_run8_eq : (box36647_7_gram212_run0.bind (run row36647Orientation.signs 2 0xa9646152)) = box36647_7_gram212_run8 := by decide +kernel

private theorem box36647_7_gram212_run : box36647_7_gram204_right.bind (run row36647Orientation.signs 10 0xa964615285a682a642a6927621a5a26595647652) = box36647_7_gram212_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa964615285a682a642a6927621a5a26595647652 box36647_7_gram212_run0_eq (box36647_7_gram212_run8_eq)

private def box36647_7_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram212_run8 0 0 4 5 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram212_left : Option (Grid 11) := box36647_7_gram212_leftRows.map Grid.ofRows
private theorem box36647_7_gram212_left_eq : splitChild? row36647Orientation.signs box36647_7_gram212_run8 0 0 4 5 (58271646482075) false = box36647_7_gram212_left := by decide +kernel

private def box36647_7_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram212_run8 0 0 4 5 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram212_right : Option (Grid 11) := box36647_7_gram212_rightRows.map Grid.ofRows
private theorem box36647_7_gram212_right_eq : splitChild? row36647Orientation.signs box36647_7_gram212_run8 0 0 4 5 (58271646482075) true = box36647_7_gram212_right := by decide +kernel

private def box36647_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram212_left.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a4929562615292a1a961425121a9429661949154615292a1a96121a6619495649154))).map Grid.toRows)
private def box36647_7_gram213_run0 : Option (Grid 11) := box36647_7_gram213_run0Rows.map Grid.ofRows
private theorem box36647_7_gram213_run0_eq : (box36647_7_gram212_left.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a4929562615292a1a961425121a9429661949154615292a1a96121a6619495649154)) = box36647_7_gram213_run0 := by decide +kernel

private def box36647_7_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run0.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a4929562615292a1a961425121a942966194))).map Grid.toRows)
private def box36647_7_gram213_run8 : Option (Grid 11) := box36647_7_gram213_run8Rows.map Grid.ofRows
private theorem box36647_7_gram213_run8_eq : (box36647_7_gram213_run0.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a4929562615292a1a961425121a942966194)) = box36647_7_gram213_run8 := by decide +kernel

private def box36647_7_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run8.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a492))).map Grid.toRows)
private def box36647_7_gram213_run16 : Option (Grid 11) := box36647_7_gram213_run16Rows.map Grid.ofRows
private theorem box36647_7_gram213_run16_eq : (box36647_7_gram213_run8.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a492)) = box36647_7_gram213_run16 := by decide +kernel

private def box36647_7_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run16.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a961))).map Grid.toRows)
private def box36647_7_gram213_run24 : Option (Grid 11) := box36647_7_gram213_run24Rows.map Grid.ofRows
private theorem box36647_7_gram213_run24_eq : (box36647_7_gram213_run16.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a961)) = box36647_7_gram213_run24 := by decide +kernel

private def box36647_7_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run24.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a9619498549154))).map Grid.toRows)
private def box36647_7_gram213_run32 : Option (Grid 11) := box36647_7_gram213_run32Rows.map Grid.ofRows
private theorem box36647_7_gram213_run32_eq : (box36647_7_gram213_run24.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a9619498549154)) = box36647_7_gram213_run32 := by decide +kernel

private def box36647_7_gram213_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run32.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1))).map Grid.toRows)
private def box36647_7_gram213_run40 : Option (Grid 11) := box36647_7_gram213_run40Rows.map Grid.ofRows
private theorem box36647_7_gram213_run40_eq : (box36647_7_gram213_run32.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1)) = box36647_7_gram213_run40 := by decide +kernel

private def box36647_7_gram213_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run40.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a9615061405131203210))).map Grid.toRows)
private def box36647_7_gram213_run48 : Option (Grid 11) := box36647_7_gram213_run48Rows.map Grid.ofRows
private theorem box36647_7_gram213_run48_eq : (box36647_7_gram213_run40.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a9615061405131203210)) = box36647_7_gram213_run48 := by decide +kernel

private def box36647_7_gram213_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run48.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a99854915421549562))).map Grid.toRows)
private def box36647_7_gram213_run56 : Option (Grid 11) := box36647_7_gram213_run56Rows.map Grid.ofRows
private theorem box36647_7_gram213_run56_eq : (box36647_7_gram213_run48.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a99854915421549562)) = box36647_7_gram213_run56 := by decide +kernel

private def box36647_7_gram213_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run56.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a961405180415021))).map Grid.toRows)
private def box36647_7_gram213_run64 : Option (Grid 11) := box36647_7_gram213_run64Rows.map Grid.ofRows
private theorem box36647_7_gram213_run64_eq : (box36647_7_gram213_run56.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a961405180415021)) = box36647_7_gram213_run64 := by decide +kernel

private def box36647_7_gram213_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run64.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a94296985491548154))).map Grid.toRows)
private def box36647_7_gram213_run72 : Option (Grid 11) := box36647_7_gram213_run72Rows.map Grid.ofRows
private theorem box36647_7_gram213_run72_eq : (box36647_7_gram213_run64.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a94296985491548154)) = box36647_7_gram213_run72 := by decide +kernel

private def box36647_7_gram213_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run72.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a9613120))).map Grid.toRows)
private def box36647_7_gram213_run80 : Option (Grid 11) := box36647_7_gram213_run80Rows.map Grid.ofRows
private theorem box36647_7_gram213_run80_eq : (box36647_7_gram213_run72.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a9613120)) = box36647_7_gram213_run80 := by decide +kernel

private def box36647_7_gram213_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run80.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a84296985491548154))).map Grid.toRows)
private def box36647_7_gram213_run88 : Option (Grid 11) := box36647_7_gram213_run88Rows.map Grid.ofRows
private theorem box36647_7_gram213_run88_eq : (box36647_7_gram213_run80.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a84296985491548154)) = box36647_7_gram213_run88 := by decide +kernel

private def box36647_7_gram213_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run88.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a021))).map Grid.toRows)
private def box36647_7_gram213_run96 : Option (Grid 11) := box36647_7_gram213_run96Rows.map Grid.ofRows
private theorem box36647_7_gram213_run96_eq : (box36647_7_gram213_run88.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a021)) = box36647_7_gram213_run96 := by decide +kernel

private def box36647_7_gram213_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run96.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054))).map Grid.toRows)
private def box36647_7_gram213_run104 : Option (Grid 11) := box36647_7_gram213_run104Rows.map Grid.ofRows
private theorem box36647_7_gram213_run104_eq : (box36647_7_gram213_run96.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054)) = box36647_7_gram213_run104 := by decide +kernel

private def box36647_7_gram213_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run104.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021))).map Grid.toRows)
private def box36647_7_gram213_run112 : Option (Grid 11) := box36647_7_gram213_run112Rows.map Grid.ofRows
private theorem box36647_7_gram213_run112_eq : (box36647_7_gram213_run104.bind (run row36647Orientation.signs 8 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021)) = box36647_7_gram213_run112 := by decide +kernel

private def box36647_7_gram213_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram213_run112.bind (run row36647Orientation.signs 5 0x20a5a065a08450848054))).map Grid.toRows)
private def box36647_7_gram213_run120 : Option (Grid 11) := box36647_7_gram213_run120Rows.map Grid.ofRows
private theorem box36647_7_gram213_run120_eq : (box36647_7_gram213_run112.bind (run row36647Orientation.signs 5 0x20a5a065a08450848054)) = box36647_7_gram213_run120 := by decide +kernel

private theorem box36647_7_gram213_run : box36647_7_gram212_left.bind (run row36647Orientation.signs 125 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a4929562615292a1a961425121a9429661949154615292a1a96121a6619495649154) = box36647_7_gram213_run120 :=
  run_from_eq row36647Orientation.signs 8 117 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a4929562615292a1a961425121a9429661949154615292a1a96121a6619495649154 box36647_7_gram213_run0_eq (run_from_eq row36647Orientation.signs 8 109 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a4929562615292a1a961425121a942966194 box36647_7_gram213_run8_eq (run_from_eq row36647Orientation.signs 8 101 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a492 box36647_7_gram213_run16_eq (run_from_eq row36647Orientation.signs 8 93 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a961 box36647_7_gram213_run24_eq (run_from_eq row36647Orientation.signs 8 85 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a9619498549154 box36647_7_gram213_run32_eq (run_from_eq row36647Orientation.signs 8 77 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1 box36647_7_gram213_run40_eq (run_from_eq row36647Orientation.signs 8 69 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a9615061405131203210 box36647_7_gram213_run48_eq (run_from_eq row36647Orientation.signs 8 61 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a99854915421549562 box36647_7_gram213_run56_eq (run_from_eq row36647Orientation.signs 8 53 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a961405180415021 box36647_7_gram213_run64_eq (run_from_eq row36647Orientation.signs 8 45 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a94296985491548154 box36647_7_gram213_run72_eq (run_from_eq row36647Orientation.signs 8 37 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a9613120 box36647_7_gram213_run80_eq (run_from_eq row36647Orientation.signs 8 29 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a84296985491548154 box36647_7_gram213_run88_eq (run_from_eq row36647Orientation.signs 8 21 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a021 box36647_7_gram213_run96_eq (run_from_eq row36647Orientation.signs 8 13 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054 box36647_7_gram213_run104_eq (run_from_eq row36647Orientation.signs 8 5 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021 box36647_7_gram213_run112_eq (box36647_7_gram213_run120_eq)))))))))))))))

def box36647_7_gram213 : Tree 11 := .close 125 0x20a5a065a0845084805485a260a240a2a482a451a251a0215021a120821082a942969854815421548054a0839562a34292a1408140518041a0215021321085a943a842969854915481542154a39293829562a45292a1a96131208210321085a982a9429698549154815480549562615292a1a9614051804150213120321085a981a998549154215495626052954292a1a961506140513120321085a942969854915495626152854292a1a96150213120321082a961949854915421549562a06261526052954292a1a96142513120a4654265619491542154a4929562615292a1a961425121a9429661949154615292a1a96121a6619495649154
private theorem box36647_7_gram213_checked : box36647_7_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram212_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram213_run (by decide +kernel)

private def box36647_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram212_right.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961425121a942966194915491a29562615292a1a96121a96194a9649154a4524251))).map Grid.toRows)
private def box36647_7_gram214_run0 : Option (Grid 11) := box36647_7_gram214_run0Rows.map Grid.ofRows
private theorem box36647_7_gram214_run0_eq : (box36647_7_gram212_right.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961425121a942966194915491a29562615292a1a96121a96194a9649154a4524251)) = box36647_7_gram214_run0 := by decide +kernel

private def box36647_7_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram214_run0.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961425121a942966194915491a295626152))).map Grid.toRows)
private def box36647_7_gram214_run8 : Option (Grid 11) := box36647_7_gram214_run8Rows.map Grid.ofRows
private theorem box36647_7_gram214_run8_eq : (box36647_7_gram214_run0.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961425121a942966194915491a295626152)) = box36647_7_gram214_run8 := by decide +kernel

private def box36647_7_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram214_run8.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961))).map Grid.toRows)
private def box36647_7_gram214_run16 : Option (Grid 11) := box36647_7_gram214_run16Rows.map Grid.ofRows
private theorem box36647_7_gram214_run16_eq : (box36647_7_gram214_run8.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961)) = box36647_7_gram214_run16 := by decide +kernel

private def box36647_7_gram214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram214_run16.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a942967165))).map Grid.toRows)
private def box36647_7_gram214_run24 : Option (Grid 11) := box36647_7_gram214_run24Rows.map Grid.ofRows
private theorem box36647_7_gram214_run24_eq : (box36647_7_gram214_run16.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a942967165)) = box36647_7_gram214_run24 := by decide +kernel

private def box36647_7_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram214_run24.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961))).map Grid.toRows)
private def box36647_7_gram214_run32 : Option (Grid 11) := box36647_7_gram214_run32Rows.map Grid.ofRows
private theorem box36647_7_gram214_run32_eq : (box36647_7_gram214_run24.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961)) = box36647_7_gram214_run32 := by decide +kernel

private def box36647_7_gram214_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram214_run32.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a9))).map Grid.toRows)
private def box36647_7_gram214_run40 : Option (Grid 11) := box36647_7_gram214_run40Rows.map Grid.ofRows
private theorem box36647_7_gram214_run40_eq : (box36647_7_gram214_run32.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a9)) = box36647_7_gram214_run40 := by decide +kernel

private def box36647_7_gram214_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram214_run40.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1))).map Grid.toRows)
private def box36647_7_gram214_run48 : Option (Grid 11) := box36647_7_gram214_run48Rows.map Grid.ofRows
private theorem box36647_7_gram214_run48_eq : (box36647_7_gram214_run40.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1)) = box36647_7_gram214_run48 := by decide +kernel

private def box36647_7_gram214_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram214_run48.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054))).map Grid.toRows)
private def box36647_7_gram214_run56 : Option (Grid 11) := box36647_7_gram214_run56Rows.map Grid.ofRows
private theorem box36647_7_gram214_run56_eq : (box36647_7_gram214_run48.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054)) = box36647_7_gram214_run56 := by decide +kernel

private def box36647_7_gram214_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram214_run56.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a3425061802182103210))).map Grid.toRows)
private def box36647_7_gram214_run64 : Option (Grid 11) := box36647_7_gram214_run64Rows.map Grid.ofRows
private theorem box36647_7_gram214_run64_eq : (box36647_7_gram214_run56.bind (run row36647Orientation.signs 8 0x20a660a5a065a08350826052a3425061802182103210)) = box36647_7_gram214_run64 := by decide +kernel

private def box36647_7_gram214_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram214_run64.bind (run row36647Orientation.signs 3 0x20a660a5a065))).map Grid.toRows)
private def box36647_7_gram214_run72 : Option (Grid 11) := box36647_7_gram214_run72Rows.map Grid.ofRows
private theorem box36647_7_gram214_run72_eq : (box36647_7_gram214_run64.bind (run row36647Orientation.signs 3 0x20a660a5a065)) = box36647_7_gram214_run72 := by decide +kernel

private theorem box36647_7_gram214_run : box36647_7_gram212_right.bind (run row36647Orientation.signs 75 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961425121a942966194915491a29562615292a1a96121a96194a9649154a4524251) = box36647_7_gram214_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961425121a942966194915491a29562615292a1a96121a96194a9649154a4524251 box36647_7_gram214_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961425121a942966194915491a295626152 box36647_7_gram214_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961 box36647_7_gram214_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a942967165 box36647_7_gram214_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961 box36647_7_gram214_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a9 box36647_7_gram214_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1 box36647_7_gram214_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054 box36647_7_gram214_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x20a660a5a065a08350826052a3425061802182103210 box36647_7_gram214_run64_eq (box36647_7_gram214_run72_eq)))))))))

def box36647_7_gram214 : Tree 11 := .close 75 0x20a660a5a065a08350826052a342506180218210321085a982a943a831849854815421548054a492a39243729562a452615293a192a1a96174514051804150213120321085a942969854915421549562615292a1a961506140515021312085a981a94296716561949154215491a29562615292a1a961425121a942966194915491a29562615292a1a96121a96194a9649154a4524251
private theorem box36647_7_gram214_checked : box36647_7_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram212_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram214_run (by decide +kernel)

def box36647_7_gram212 : Tree 11 := .split 10 0xa964615285a682a642a6927621a5a26595647652 4 5 (58271646482075) box36647_7_gram213 box36647_7_gram214
private theorem box36647_7_gram212_checked : box36647_7_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram204_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram212_run box36647_7_gram212_left_eq box36647_7_gram212_right_eq box36647_7_gram213_checked box36647_7_gram214_checked

def box36647_7_gram204 : Tree 11 := .split 1 0x9564 5 6 (134299832650932) box36647_7_gram205 box36647_7_gram212
private theorem box36647_7_gram204_checked : box36647_7_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram192_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram204_run box36647_7_gram204_left_eq box36647_7_gram204_right_eq box36647_7_gram205_checked box36647_7_gram212_checked

def box36647_7_gram192 : Tree 11 := .split 3 0x9864a4968694 5 6 (121628468289456) box36647_7_gram193 box36647_7_gram204
private theorem box36647_7_gram192_checked : box36647_7_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram191_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram192_run box36647_7_gram192_left_eq box36647_7_gram192_right_eq box36647_7_gram193_checked box36647_7_gram204_checked

private theorem box36647_7_gram215_run : box36647_7_gram191_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram191_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram191_right

private def box36647_7_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram191_right 0 0 5 6 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram215_left : Option (Grid 11) := box36647_7_gram215_leftRows.map Grid.ofRows
private theorem box36647_7_gram215_left_eq : splitChild? row36647Orientation.signs box36647_7_gram191_right 0 0 5 6 (121628468289456) false = box36647_7_gram215_left := by decide +kernel

private def box36647_7_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram191_right 0 0 5 6 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram215_right : Option (Grid 11) := box36647_7_gram215_rightRows.map Grid.ofRows
private theorem box36647_7_gram215_right_eq : splitChild? row36647Orientation.signs box36647_7_gram191_right 0 0 5 6 (121628468289456) true = box36647_7_gram215_right := by decide +kernel

private def box36647_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram215_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_7_gram216_run0 : Option (Grid 11) := box36647_7_gram216_run0Rows.map Grid.ofRows
private theorem box36647_7_gram216_run0_eq : (box36647_7_gram215_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564)) = box36647_7_gram216_run0 := by decide +kernel

private def box36647_7_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram216_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_7_gram216_run8 : Option (Grid 11) := box36647_7_gram216_run8Rows.map Grid.ofRows
private theorem box36647_7_gram216_run8_eq : (box36647_7_gram216_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_7_gram216_run8 := by decide +kernel

private theorem box36647_7_gram216_run : box36647_7_gram215_left.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a2659564) = box36647_7_gram216_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a2659564 box36647_7_gram216_run0_eq (box36647_7_gram216_run8_eq)

def box36647_7_gram216 : Tree 11 := .close 9 0x6542425121a642656194915442a6a2659564
private theorem box36647_7_gram216_checked : box36647_7_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram215_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram216_run (by decide +kernel)

private def box36647_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram215_right.bind (run row36647Orientation.signs 6 0x9154615242a621a5a2659564))).map Grid.toRows)
private def box36647_7_gram217_run0 : Option (Grid 11) := box36647_7_gram217_run0Rows.map Grid.ofRows
private theorem box36647_7_gram217_run0_eq : (box36647_7_gram215_right.bind (run row36647Orientation.signs 6 0x9154615242a621a5a2659564)) = box36647_7_gram217_run0 := by decide +kernel

private theorem box36647_7_gram217_run : box36647_7_gram215_right.bind (run row36647Orientation.signs 6 0x9154615242a621a5a2659564) = box36647_7_gram217_run0 :=
  box36647_7_gram217_run0_eq

private def box36647_7_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram217_run0 0 0 4 6 (-159642561373887) false).map Grid.toRows)
private def box36647_7_gram217_left : Option (Grid 11) := box36647_7_gram217_leftRows.map Grid.ofRows
private theorem box36647_7_gram217_left_eq : splitChild? row36647Orientation.signs box36647_7_gram217_run0 0 0 4 6 (-159642561373887) false = box36647_7_gram217_left := by decide +kernel

private def box36647_7_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram217_run0 0 0 4 6 (-159642561373887) true).map Grid.toRows)
private def box36647_7_gram217_right : Option (Grid 11) := box36647_7_gram217_rightRows.map Grid.ofRows
private theorem box36647_7_gram217_right_eq : splitChild? row36647Orientation.signs box36647_7_gram217_run0 0 0 4 6 (-159642561373887) true = box36647_7_gram217_right := by decide +kernel

private def box36647_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram217_left.bind (run row36647Orientation.signs 8 0x526454626542425121a642656194915442a6a4969564))).map Grid.toRows)
private def box36647_7_gram218_run0 : Option (Grid 11) := box36647_7_gram218_run0Rows.map Grid.ofRows
private theorem box36647_7_gram218_run0_eq : (box36647_7_gram217_left.bind (run row36647Orientation.signs 8 0x526454626542425121a642656194915442a6a4969564)) = box36647_7_gram218_run0 := by decide +kernel

private def box36647_7_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram218_run0.bind (run row36647Orientation.signs 3 0x526454626542))).map Grid.toRows)
private def box36647_7_gram218_run8 : Option (Grid 11) := box36647_7_gram218_run8Rows.map Grid.ofRows
private theorem box36647_7_gram218_run8_eq : (box36647_7_gram218_run0.bind (run row36647Orientation.signs 3 0x526454626542)) = box36647_7_gram218_run8 := by decide +kernel

private theorem box36647_7_gram218_run : box36647_7_gram217_left.bind (run row36647Orientation.signs 11 0x526454626542425121a642656194915442a6a4969564) = box36647_7_gram218_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x526454626542425121a642656194915442a6a4969564 box36647_7_gram218_run0_eq (box36647_7_gram218_run8_eq)

def box36647_7_gram218 : Tree 11 := .close 11 0x526454626542425121a642656194915442a6a4969564
private theorem box36647_7_gram218_checked : box36647_7_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram217_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram218_run (by decide +kernel)

private def box36647_7_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram217_right.bind (run row36647Orientation.signs 5 0x6542425121a642656194))).map Grid.toRows)
private def box36647_7_gram219_run0 : Option (Grid 11) := box36647_7_gram219_run0Rows.map Grid.ofRows
private theorem box36647_7_gram219_run0_eq : (box36647_7_gram217_right.bind (run row36647Orientation.signs 5 0x6542425121a642656194)) = box36647_7_gram219_run0 := by decide +kernel

private theorem box36647_7_gram219_run : box36647_7_gram217_right.bind (run row36647Orientation.signs 5 0x6542425121a642656194) = box36647_7_gram219_run0 :=
  box36647_7_gram219_run0_eq

def box36647_7_gram219 : Tree 11 := .close 5 0x6542425121a642656194
private theorem box36647_7_gram219_checked : box36647_7_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram217_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram219_run (by decide +kernel)

def box36647_7_gram217 : Tree 11 := .split 6 0x9154615242a621a5a2659564 4 6 (-159642561373887) box36647_7_gram218 box36647_7_gram219
private theorem box36647_7_gram217_checked : box36647_7_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram215_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram217_run box36647_7_gram217_left_eq box36647_7_gram217_right_eq box36647_7_gram218_checked box36647_7_gram219_checked

def box36647_7_gram215 : Tree 11 := .split 0 0x0 5 6 (121628468289456) box36647_7_gram216 box36647_7_gram217
private theorem box36647_7_gram215_checked : box36647_7_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram191_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram215_run box36647_7_gram215_left_eq box36647_7_gram215_right_eq box36647_7_gram216_checked box36647_7_gram217_checked

def box36647_7_gram191 : Tree 11 := .split 0 0x0 4 6 (-172313925735363) box36647_7_gram192 box36647_7_gram215
theorem box36647_7_gram191_checked : box36647_7_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram190_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram191_run box36647_7_gram191_left_eq box36647_7_gram191_right_eq box36647_7_gram192_checked box36647_7_gram215_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
