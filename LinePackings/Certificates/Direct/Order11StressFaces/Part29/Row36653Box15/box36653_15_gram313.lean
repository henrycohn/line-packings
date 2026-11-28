module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_15_gram313_run : box36653_15_gram312_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram312_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram312_left

private def box36653_15_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram312_left 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram313_left : Option (Grid 11) := box36653_15_gram313_leftRows.map Grid.ofRows
private theorem box36653_15_gram313_left_eq : splitChild? row36653Orientation.signs box36653_15_gram312_left 0 0 0 8 (78309170554478) false = box36653_15_gram313_left := by decide +kernel

private def box36653_15_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram312_left 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram313_right : Option (Grid 11) := box36653_15_gram313_rightRows.map Grid.ofRows
private theorem box36653_15_gram313_right_eq : splitChild? row36653Orientation.signs box36653_15_gram312_left 0 0 0 8 (78309170554478) true = box36653_15_gram313_right := by decide +kernel

private theorem box36653_15_gram314_run : box36653_15_gram313_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram313_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram313_left

private def box36653_15_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram313_left 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram314_left : Option (Grid 11) := box36653_15_gram314_leftRows.map Grid.ofRows
private theorem box36653_15_gram314_left_eq : splitChild? row36653Orientation.signs box36653_15_gram313_left 0 0 5 8 (-127423732327198) false = box36653_15_gram314_left := by decide +kernel

private def box36653_15_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram313_left 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram314_right : Option (Grid 11) := box36653_15_gram314_rightRows.map Grid.ofRows
private theorem box36653_15_gram314_right_eq : splitChild? row36653Orientation.signs box36653_15_gram313_left 0 0 5 8 (-127423732327198) true = box36653_15_gram314_right := by decide +kernel

private def box36653_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram314_left.bind (run row36653Orientation.signs 4 0x60526520605265a8))).map Grid.toRows)
private def box36653_15_gram315_run0 : Option (Grid 11) := box36653_15_gram315_run0Rows.map Grid.ofRows
private theorem box36653_15_gram315_run0_eq : (box36653_15_gram314_left.bind (run row36653Orientation.signs 4 0x60526520605265a8)) = box36653_15_gram315_run0 := by decide +kernel

private theorem box36653_15_gram315_run : box36653_15_gram314_left.bind (run row36653Orientation.signs 4 0x60526520605265a8) = box36653_15_gram315_run0 :=
  box36653_15_gram315_run0_eq

private def box36653_15_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram315_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram315_left : Option (Grid 11) := box36653_15_gram315_leftRows.map Grid.ofRows
private theorem box36653_15_gram315_left_eq : splitChild? row36653Orientation.signs box36653_15_gram315_run0 0 0 0 5 (164259653656738) false = box36653_15_gram315_left := by decide +kernel

private def box36653_15_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram315_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram315_right : Option (Grid 11) := box36653_15_gram315_rightRows.map Grid.ofRows
private theorem box36653_15_gram315_right_eq : splitChild? row36653Orientation.signs box36653_15_gram315_run0 0 0 0 5 (164259653656738) true = box36653_15_gram315_right := by decide +kernel

private def box36653_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram315_left.bind (run row36653Orientation.signs 8 0x6184612060524051548064a8a685a052405154806520a285605240518250815021506520))).map Grid.toRows)
private def box36653_15_gram316_run0 : Option (Grid 11) := box36653_15_gram316_run0Rows.map Grid.ofRows
private theorem box36653_15_gram316_run0_eq : (box36653_15_gram315_left.bind (run row36653Orientation.signs 8 0x6184612060524051548064a8a685a052405154806520a285605240518250815021506520)) = box36653_15_gram316_run0 := by decide +kernel

private def box36653_15_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram316_run0.bind (run row36653Orientation.signs 8 0x6184612060524051548064a8a685a05240515480))).map Grid.toRows)
private def box36653_15_gram316_run8 : Option (Grid 11) := box36653_15_gram316_run8Rows.map Grid.ofRows
private theorem box36653_15_gram316_run8_eq : (box36653_15_gram316_run0.bind (run row36653Orientation.signs 8 0x6184612060524051548064a8a685a05240515480)) = box36653_15_gram316_run8 := by decide +kernel

private def box36653_15_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram316_run8.bind (run row36653Orientation.signs 2 0x61846120))).map Grid.toRows)
private def box36653_15_gram316_run16 : Option (Grid 11) := box36653_15_gram316_run16Rows.map Grid.ofRows
private theorem box36653_15_gram316_run16_eq : (box36653_15_gram316_run8.bind (run row36653Orientation.signs 2 0x61846120)) = box36653_15_gram316_run16 := by decide +kernel

private theorem box36653_15_gram316_run : box36653_15_gram315_left.bind (run row36653Orientation.signs 18 0x6184612060524051548064a8a685a052405154806520a285605240518250815021506520) = box36653_15_gram316_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x6184612060524051548064a8a685a052405154806520a285605240518250815021506520 box36653_15_gram316_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6184612060524051548064a8a685a05240515480 box36653_15_gram316_run8_eq (box36653_15_gram316_run16_eq))

private def box36653_15_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram316_run16 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram316_left : Option (Grid 11) := box36653_15_gram316_leftRows.map Grid.ofRows
private theorem box36653_15_gram316_left_eq : splitChild? row36653Orientation.signs box36653_15_gram316_run16 0 0 0 8 (66030530111298) false = box36653_15_gram316_left := by decide +kernel

private def box36653_15_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram316_run16 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram316_right : Option (Grid 11) := box36653_15_gram316_rightRows.map Grid.ofRows
private theorem box36653_15_gram316_right_eq : splitChild? row36653Orientation.signs box36653_15_gram316_run16 0 0 0 8 (66030530111298) true = box36653_15_gram316_right := by decide +kernel

private def box36653_15_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram316_left.bind (run row36653Orientation.signs 8 0x10866184816260526132608165103210218661846052613264314380618082103210618465826132318082508150))).map Grid.toRows)
private def box36653_15_gram317_run0 : Option (Grid 11) := box36653_15_gram317_run0Rows.map Grid.ofRows
private theorem box36653_15_gram317_run0_eq : (box36653_15_gram316_left.bind (run row36653Orientation.signs 8 0x10866184816260526132608165103210218661846052613264314380618082103210618465826132318082508150)) = box36653_15_gram317_run0 := by decide +kernel

private def box36653_15_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram317_run0.bind (run row36653Orientation.signs 8 0x108661848162605261326081651032102186618460526132643143806180))).map Grid.toRows)
private def box36653_15_gram317_run8 : Option (Grid 11) := box36653_15_gram317_run8Rows.map Grid.ofRows
private theorem box36653_15_gram317_run8_eq : (box36653_15_gram317_run0.bind (run row36653Orientation.signs 8 0x108661848162605261326081651032102186618460526132643143806180)) = box36653_15_gram317_run8 := by decide +kernel

private def box36653_15_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram317_run8.bind (run row36653Orientation.signs 7 0x1086618481626052613260816510))).map Grid.toRows)
private def box36653_15_gram317_run16 : Option (Grid 11) := box36653_15_gram317_run16Rows.map Grid.ofRows
private theorem box36653_15_gram317_run16_eq : (box36653_15_gram317_run8.bind (run row36653Orientation.signs 7 0x1086618481626052613260816510)) = box36653_15_gram317_run16 := by decide +kernel

private theorem box36653_15_gram317_run : box36653_15_gram316_left.bind (run row36653Orientation.signs 23 0x10866184816260526132608165103210218661846052613264314380618082103210618465826132318082508150) = box36653_15_gram317_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x10866184816260526132608165103210218661846052613264314380618082103210618465826132318082508150 box36653_15_gram317_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x108661848162605261326081651032102186618460526132643143806180 box36653_15_gram317_run8_eq (box36653_15_gram317_run16_eq))

def box36653_15_gram317 : Tree 11 := .close 23 0x10866184816260526132608165103210218661846052613264314380618082103210618465826132318082508150
private theorem box36653_15_gram317_checked : box36653_15_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram316_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram317_run (by decide +kernel)

private def box36653_15_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram316_right.bind (run row36653Orientation.signs 8 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310821042104286a285a0854085a054a08340516431548043803180825081508210))).map Grid.toRows)
private def box36653_15_gram318_run0 : Option (Grid 11) := box36653_15_gram318_run0Rows.map Grid.ofRows
private theorem box36653_15_gram318_run0_eq : (box36653_15_gram316_right.bind (run row36653Orientation.signs 8 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310821042104286a285a0854085a054a08340516431548043803180825081508210)) = box36653_15_gram318_run0 := by decide +kernel

private def box36653_15_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram318_run0.bind (run row36653Orientation.signs 8 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310821042104286a285a0854085a054a083))).map Grid.toRows)
private def box36653_15_gram318_run8 : Option (Grid 11) := box36653_15_gram318_run8Rows.map Grid.ofRows
private theorem box36653_15_gram318_run8_eq : (box36653_15_gram318_run0.bind (run row36653Orientation.signs 8 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310821042104286a285a0854085a054a083)) = box36653_15_gram318_run8 := by decide +kernel

private def box36653_15_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram318_run8.bind (run row36653Orientation.signs 8 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310))).map Grid.toRows)
private def box36653_15_gram318_run16 : Option (Grid 11) := box36653_15_gram318_run16Rows.map Grid.ofRows
private theorem box36653_15_gram318_run16_eq : (box36653_15_gram318_run8.bind (run row36653Orientation.signs 8 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310)) = box36653_15_gram318_run16 := by decide +kernel

private def box36653_15_gram318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram318_run16.bind (run row36653Orientation.signs 8 0x6084605240524051653154216520421053a84286408660a46184a364))).map Grid.toRows)
private def box36653_15_gram318_run24 : Option (Grid 11) := box36653_15_gram318_run24Rows.map Grid.ofRows
private theorem box36653_15_gram318_run24_eq : (box36653_15_gram318_run16.bind (run row36653Orientation.signs 8 0x6084605240524051653154216520421053a84286408660a46184a364)) = box36653_15_gram318_run24 := by decide +kernel

private def box36653_15_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram318_run24.bind (run row36653Orientation.signs 6 0x608460524052405165315421))).map Grid.toRows)
private def box36653_15_gram318_run32 : Option (Grid 11) := box36653_15_gram318_run32Rows.map Grid.ofRows
private theorem box36653_15_gram318_run32_eq : (box36653_15_gram318_run24.bind (run row36653Orientation.signs 6 0x608460524052405165315421)) = box36653_15_gram318_run32 := by decide +kernel

private theorem box36653_15_gram318_run : box36653_15_gram316_right.bind (run row36653Orientation.signs 38 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310821042104286a285a0854085a054a08340516431548043803180825081508210) = box36653_15_gram318_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310821042104286a285a0854085a054a08340516431548043803180825081508210 box36653_15_gram318_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310821042104286a285a0854085a054a083 box36653_15_gram318_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310 box36653_15_gram318_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x6084605240524051653154216520421053a84286408660a46184a364 box36653_15_gram318_run24_eq (box36653_15_gram318_run32_eq))))

def box36653_15_gram318 : Tree 11 := .close 38 0x6084605240524051653154216520421053a84286408660a46184a364a0834052a34264a0a680548043805310821042104286a285a0854085a054a08340516431548043803180825081508210
private theorem box36653_15_gram318_checked : box36653_15_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram316_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram318_run (by decide +kernel)

def box36653_15_gram316 : Tree 11 := .split 18 0x6184612060524051548064a8a685a052405154806520a285605240518250815021506520 0 8 (66030530111298) box36653_15_gram317 box36653_15_gram318
private theorem box36653_15_gram316_checked : box36653_15_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram315_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram316_run box36653_15_gram316_left_eq box36653_15_gram316_right_eq box36653_15_gram317_checked box36653_15_gram318_checked

private def box36653_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram315_right.bind (run row36653Orientation.signs 8 0x60526520612064a8a685a052605240515480a28540854051825021506520))).map Grid.toRows)
private def box36653_15_gram319_run0 : Option (Grid 11) := box36653_15_gram319_run0Rows.map Grid.ofRows
private theorem box36653_15_gram319_run0_eq : (box36653_15_gram315_right.bind (run row36653Orientation.signs 8 0x60526520612064a8a685a052605240515480a28540854051825021506520)) = box36653_15_gram319_run0 := by decide +kernel

private def box36653_15_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram319_run0.bind (run row36653Orientation.signs 7 0x60526520612064a8a685a0526052))).map Grid.toRows)
private def box36653_15_gram319_run8 : Option (Grid 11) := box36653_15_gram319_run8Rows.map Grid.ofRows
private theorem box36653_15_gram319_run8_eq : (box36653_15_gram319_run0.bind (run row36653Orientation.signs 7 0x60526520612064a8a685a0526052)) = box36653_15_gram319_run8 := by decide +kernel

private theorem box36653_15_gram319_run : box36653_15_gram315_right.bind (run row36653Orientation.signs 15 0x60526520612064a8a685a052605240515480a28540854051825021506520) = box36653_15_gram319_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x60526520612064a8a685a052605240515480a28540854051825021506520 box36653_15_gram319_run0_eq (box36653_15_gram319_run8_eq)

private def box36653_15_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram319_run8 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram319_left : Option (Grid 11) := box36653_15_gram319_leftRows.map Grid.ofRows
private theorem box36653_15_gram319_left_eq : splitChild? row36653Orientation.signs box36653_15_gram319_run8 0 0 0 8 (66030530111298) false = box36653_15_gram319_left := by decide +kernel

private def box36653_15_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram319_run8 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram319_right : Option (Grid 11) := box36653_15_gram319_rightRows.map Grid.ofRows
private theorem box36653_15_gram319_right_eq : splitChild? row36653Orientation.signs box36653_15_gram319_run8 0 0 0 8 (66030530111298) true = box36653_15_gram319_right := by decide +kernel

private def box36653_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram319_left.bind (run row36653Orientation.signs 8 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051a14242104286a28564315480438082106184a154a08340515480318082508150))).map Grid.toRows)
private def box36653_15_gram320_run0 : Option (Grid 11) := box36653_15_gram320_run0Rows.map Grid.ofRows
private theorem box36653_15_gram320_run0_eq : (box36653_15_gram319_left.bind (run row36653Orientation.signs 8 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051a14242104286a28564315480438082106184a154a08340515480318082508150)) = box36653_15_gram320_run0 := by decide +kernel

private def box36653_15_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram320_run0.bind (run row36653Orientation.signs 8 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051a14242104286a2856431548043808210))).map Grid.toRows)
private def box36653_15_gram320_run8 : Option (Grid 11) := box36653_15_gram320_run8Rows.map Grid.ofRows
private theorem box36653_15_gram320_run8_eq : (box36653_15_gram320_run0.bind (run row36653Orientation.signs 8 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051a14242104286a2856431548043808210)) = box36653_15_gram320_run8 := by decide +kernel

private def box36653_15_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram320_run8.bind (run row36653Orientation.signs 8 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051))).map Grid.toRows)
private def box36653_15_gram320_run16 : Option (Grid 11) := box36653_15_gram320_run16Rows.map Grid.ofRows
private theorem box36653_15_gram320_run16_eq : (box36653_15_gram320_run8.bind (run row36653Orientation.signs 8 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051)) = box36653_15_gram320_run16 := by decide +kernel

private def box36653_15_gram320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram320_run16.bind (run row36653Orientation.signs 8 0xa6206084a254a083405240515421a360a34054104210))).map Grid.toRows)
private def box36653_15_gram320_run24 : Option (Grid 11) := box36653_15_gram320_run24Rows.map Grid.ofRows
private theorem box36653_15_gram320_run24_eq : (box36653_15_gram320_run16.bind (run row36653Orientation.signs 8 0xa6206084a254a083405240515421a360a34054104210)) = box36653_15_gram320_run24 := by decide +kernel

private def box36653_15_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram320_run24.bind (run row36653Orientation.signs 3 0xa6206084a254))).map Grid.toRows)
private def box36653_15_gram320_run32 : Option (Grid 11) := box36653_15_gram320_run32Rows.map Grid.ofRows
private theorem box36653_15_gram320_run32_eq : (box36653_15_gram320_run24.bind (run row36653Orientation.signs 3 0xa6206084a254)) = box36653_15_gram320_run32 := by decide +kernel

private theorem box36653_15_gram320_run : box36653_15_gram319_left.bind (run row36653Orientation.signs 35 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051a14242104286a28564315480438082106184a154a08340515480318082508150) = box36653_15_gram320_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051a14242104286a28564315480438082106184a154a08340515480318082508150 box36653_15_gram320_run0_eq (run_from_eq row36653Orientation.signs 8 19 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051a14242104286a2856431548043808210 box36653_15_gram320_run8_eq (run_from_eq row36653Orientation.signs 8 11 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051 box36653_15_gram320_run16_eq (run_from_eq row36653Orientation.signs 8 3 0xa6206084a254a083405240515421a360a34054104210 box36653_15_gram320_run24_eq (box36653_15_gram320_run32_eq))))

def box36653_15_gram320 : Tree 11 := .close 35 0xa6206084a254a083405240515421a360a3405410421042a6408664a0a680a085a054a0514051a14242104286a28564315480438082106184a154a08340515480318082508150
private theorem box36653_15_gram320_checked : box36653_15_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram319_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram320_run (by decide +kernel)

private def box36653_15_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram319_right.bind (run row36653Orientation.signs 8 0x63206084325440524051648043805410421053a842864086a35464a0a68054804380a340531082104085a054a08360524051658054805380438031808150))).map Grid.toRows)
private def box36653_15_gram321_run0 : Option (Grid 11) := box36653_15_gram321_run0Rows.map Grid.ofRows
private theorem box36653_15_gram321_run0_eq : (box36653_15_gram319_right.bind (run row36653Orientation.signs 8 0x63206084325440524051648043805410421053a842864086a35464a0a68054804380a340531082104085a054a08360524051658054805380438031808150)) = box36653_15_gram321_run0 := by decide +kernel

private def box36653_15_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram321_run0.bind (run row36653Orientation.signs 8 0x63206084325440524051648043805410421053a842864086a35464a0a68054804380a340531082104085a054a083))).map Grid.toRows)
private def box36653_15_gram321_run8 : Option (Grid 11) := box36653_15_gram321_run8Rows.map Grid.ofRows
private theorem box36653_15_gram321_run8_eq : (box36653_15_gram321_run0.bind (run row36653Orientation.signs 8 0x63206084325440524051648043805410421053a842864086a35464a0a68054804380a340531082104085a054a083)) = box36653_15_gram321_run8 := by decide +kernel

private def box36653_15_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram321_run8.bind (run row36653Orientation.signs 8 0x63206084325440524051648043805410421053a842864086a35464a0a680))).map Grid.toRows)
private def box36653_15_gram321_run16 : Option (Grid 11) := box36653_15_gram321_run16Rows.map Grid.ofRows
private theorem box36653_15_gram321_run16_eq : (box36653_15_gram321_run8.bind (run row36653Orientation.signs 8 0x63206084325440524051648043805410421053a842864086a35464a0a680)) = box36653_15_gram321_run16 := by decide +kernel

private def box36653_15_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram321_run16.bind (run row36653Orientation.signs 7 0x6320608432544052405164804380))).map Grid.toRows)
private def box36653_15_gram321_run24 : Option (Grid 11) := box36653_15_gram321_run24Rows.map Grid.ofRows
private theorem box36653_15_gram321_run24_eq : (box36653_15_gram321_run16.bind (run row36653Orientation.signs 7 0x6320608432544052405164804380)) = box36653_15_gram321_run24 := by decide +kernel

private theorem box36653_15_gram321_run : box36653_15_gram319_right.bind (run row36653Orientation.signs 31 0x63206084325440524051648043805410421053a842864086a35464a0a68054804380a340531082104085a054a08360524051658054805380438031808150) = box36653_15_gram321_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x63206084325440524051648043805410421053a842864086a35464a0a68054804380a340531082104085a054a08360524051658054805380438031808150 box36653_15_gram321_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x63206084325440524051648043805410421053a842864086a35464a0a68054804380a340531082104085a054a083 box36653_15_gram321_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x63206084325440524051648043805410421053a842864086a35464a0a680 box36653_15_gram321_run16_eq (box36653_15_gram321_run24_eq)))

def box36653_15_gram321 : Tree 11 := .close 31 0x63206084325440524051648043805410421053a842864086a35464a0a68054804380a340531082104085a054a08360524051658054805380438031808150
private theorem box36653_15_gram321_checked : box36653_15_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram319_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram321_run (by decide +kernel)

def box36653_15_gram319 : Tree 11 := .split 15 0x60526520612064a8a685a052605240515480a28540854051825021506520 0 8 (66030530111298) box36653_15_gram320 box36653_15_gram321
private theorem box36653_15_gram319_checked : box36653_15_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram315_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram319_run box36653_15_gram319_left_eq box36653_15_gram319_right_eq box36653_15_gram320_checked box36653_15_gram321_checked

def box36653_15_gram315 : Tree 11 := .split 4 0x60526520605265a8 0 5 (164259653656738) box36653_15_gram316 box36653_15_gram319
private theorem box36653_15_gram315_checked : box36653_15_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram314_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram315_run box36653_15_gram315_left_eq box36653_15_gram315_right_eq box36653_15_gram316_checked box36653_15_gram319_checked

private theorem box36653_15_gram322_run : box36653_15_gram314_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram314_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram314_right

private def box36653_15_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram314_right 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram322_left : Option (Grid 11) := box36653_15_gram322_leftRows.map Grid.ofRows
private theorem box36653_15_gram322_left_eq : splitChild? row36653Orientation.signs box36653_15_gram314_right 0 0 0 5 (164259653656738) false = box36653_15_gram322_left := by decide +kernel

private def box36653_15_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram314_right 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram322_right : Option (Grid 11) := box36653_15_gram322_rightRows.map Grid.ofRows
private theorem box36653_15_gram322_right_eq : splitChild? row36653Orientation.signs box36653_15_gram314_right 0 0 0 5 (164259653656738) true = box36653_15_gram322_right := by decide +kernel

private def box36653_15_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram322_left.bind (run row36653Orientation.signs 8 0x4051a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_15_gram323_run0 : Option (Grid 11) := box36653_15_gram323_run0Rows.map Grid.ofRows
private theorem box36653_15_gram323_run0_eq : (box36653_15_gram322_left.bind (run row36653Orientation.signs 8 0x4051a350a085a05253805310a285318082508150)) = box36653_15_gram323_run0 := by decide +kernel

private def box36653_15_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram323_run0.bind (run row36653Orientation.signs 2 0x4051a350))).map Grid.toRows)
private def box36653_15_gram323_run8 : Option (Grid 11) := box36653_15_gram323_run8Rows.map Grid.ofRows
private theorem box36653_15_gram323_run8_eq : (box36653_15_gram323_run0.bind (run row36653Orientation.signs 2 0x4051a350)) = box36653_15_gram323_run8 := by decide +kernel

private theorem box36653_15_gram323_run : box36653_15_gram322_left.bind (run row36653Orientation.signs 10 0x4051a350a085a05253805310a285318082508150) = box36653_15_gram323_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4051a350a085a05253805310a285318082508150 box36653_15_gram323_run0_eq (box36653_15_gram323_run8_eq)

private def box36653_15_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram323_run8 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram323_left : Option (Grid 11) := box36653_15_gram323_leftRows.map Grid.ofRows
private theorem box36653_15_gram323_left_eq : splitChild? row36653Orientation.signs box36653_15_gram323_run8 0 0 0 8 (66030530111298) false = box36653_15_gram323_left := by decide +kernel

private def box36653_15_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram323_run8 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram323_right : Option (Grid 11) := box36653_15_gram323_rightRows.map Grid.ofRows
private theorem box36653_15_gram323_right_eq : splitChild? row36653Orientation.signs box36653_15_gram323_run8 0 0 0 8 (66030530111298) true = box36653_15_gram323_right := by decide +kernel

private def box36653_15_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram323_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083408143808150))).map Grid.toRows)
private def box36653_15_gram324_run0 : Option (Grid 11) := box36653_15_gram324_run0Rows.map Grid.ofRows
private theorem box36653_15_gram324_run0_eq : (box36653_15_gram323_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083408143808150)) = box36653_15_gram324_run0 := by decide +kernel

private theorem box36653_15_gram324_run : box36653_15_gram323_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083408143808150) = box36653_15_gram324_run0 :=
  box36653_15_gram324_run0_eq

def box36653_15_gram324 : Tree 11 := .close 8 0x80a5a083a340a085a083408143808150
private theorem box36653_15_gram324_checked : box36653_15_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram323_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram324_run (by decide +kernel)

private def box36653_15_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram323_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083408143808150))).map Grid.toRows)
private def box36653_15_gram325_run0 : Option (Grid 11) := box36653_15_gram325_run0Rows.map Grid.ofRows
private theorem box36653_15_gram325_run0_eq : (box36653_15_gram323_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083408143808150)) = box36653_15_gram325_run0 := by decide +kernel

private theorem box36653_15_gram325_run : box36653_15_gram323_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083408143808150) = box36653_15_gram325_run0 :=
  box36653_15_gram325_run0_eq

def box36653_15_gram325 : Tree 11 := .close 8 0x80a5a083a340a085a083408143808150
private theorem box36653_15_gram325_checked : box36653_15_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram323_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram325_run (by decide +kernel)

def box36653_15_gram323 : Tree 11 := .split 10 0x4051a350a085a05253805310a285318082508150 0 8 (66030530111298) box36653_15_gram324 box36653_15_gram325
private theorem box36653_15_gram323_checked : box36653_15_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram322_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram323_run box36653_15_gram323_left_eq box36653_15_gram323_right_eq box36653_15_gram324_checked box36653_15_gram325_checked

private def box36653_15_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram322_right.bind (run row36653Orientation.signs 5 0x61203210318081502150))).map Grid.toRows)
private def box36653_15_gram326_run0 : Option (Grid 11) := box36653_15_gram326_run0Rows.map Grid.ofRows
private theorem box36653_15_gram326_run0_eq : (box36653_15_gram322_right.bind (run row36653Orientation.signs 5 0x61203210318081502150)) = box36653_15_gram326_run0 := by decide +kernel

private theorem box36653_15_gram326_run : box36653_15_gram322_right.bind (run row36653Orientation.signs 5 0x61203210318081502150) = box36653_15_gram326_run0 :=
  box36653_15_gram326_run0_eq

private def box36653_15_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram326_run0 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram326_left : Option (Grid 11) := box36653_15_gram326_leftRows.map Grid.ofRows
private theorem box36653_15_gram326_left_eq : splitChild? row36653Orientation.signs box36653_15_gram326_run0 0 0 0 8 (66030530111298) false = box36653_15_gram326_left := by decide +kernel

private def box36653_15_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram326_run0 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram326_right : Option (Grid 11) := box36653_15_gram326_rightRows.map Grid.ofRows
private theorem box36653_15_gram326_right_eq : splitChild? row36653Orientation.signs box36653_15_gram326_run0 0 0 0 8 (66030530111298) true = box36653_15_gram326_right := by decide +kernel

private def box36653_15_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram326_left.bind (run row36653Orientation.signs 8 0x803282613261618461326120321064a8a68565826032318082508150))).map Grid.toRows)
private def box36653_15_gram327_run0 : Option (Grid 11) := box36653_15_gram327_run0Rows.map Grid.ofRows
private theorem box36653_15_gram327_run0_eq : (box36653_15_gram326_left.bind (run row36653Orientation.signs 8 0x803282613261618461326120321064a8a68565826032318082508150)) = box36653_15_gram327_run0 := by decide +kernel

private def box36653_15_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram327_run0.bind (run row36653Orientation.signs 6 0x803282613261618461326120))).map Grid.toRows)
private def box36653_15_gram327_run8 : Option (Grid 11) := box36653_15_gram327_run8Rows.map Grid.ofRows
private theorem box36653_15_gram327_run8_eq : (box36653_15_gram327_run0.bind (run row36653Orientation.signs 6 0x803282613261618461326120)) = box36653_15_gram327_run8 := by decide +kernel

private theorem box36653_15_gram327_run : box36653_15_gram326_left.bind (run row36653Orientation.signs 14 0x803282613261618461326120321064a8a68565826032318082508150) = box36653_15_gram327_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x803282613261618461326120321064a8a68565826032318082508150 box36653_15_gram327_run0_eq (box36653_15_gram327_run8_eq)

def box36653_15_gram327 : Tree 11 := .close 14 0x803282613261618461326120321064a8a68565826032318082508150
private theorem box36653_15_gram327_checked : box36653_15_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram326_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram327_run (by decide +kernel)

private def box36653_15_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram326_right.bind (run row36653Orientation.signs 8 0x603232816081826132616321312061848162613232616431612061846032326164316120618460323261643143806120618460324051643154804380321064a8a685618465824051318082508150))).map Grid.toRows)
private def box36653_15_gram328_run0 : Option (Grid 11) := box36653_15_gram328_run0Rows.map Grid.ofRows
private theorem box36653_15_gram328_run0_eq : (box36653_15_gram326_right.bind (run row36653Orientation.signs 8 0x603232816081826132616321312061848162613232616431612061846032326164316120618460323261643143806120618460324051643154804380321064a8a685618465824051318082508150)) = box36653_15_gram328_run0 := by decide +kernel

private def box36653_15_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram328_run0.bind (run row36653Orientation.signs 8 0x6032328160818261326163213120618481626132326164316120618460323261643161206184603232616431438061206184603240516431548043803210))).map Grid.toRows)
private def box36653_15_gram328_run8 : Option (Grid 11) := box36653_15_gram328_run8Rows.map Grid.ofRows
private theorem box36653_15_gram328_run8_eq : (box36653_15_gram328_run0.bind (run row36653Orientation.signs 8 0x6032328160818261326163213120618481626132326164316120618460323261643161206184603232616431438061206184603240516431548043803210)) = box36653_15_gram328_run8 := by decide +kernel

private def box36653_15_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram328_run8.bind (run row36653Orientation.signs 8 0x60323281608182613261632131206184816261323261643161206184603232616431612061846032326164314380))).map Grid.toRows)
private def box36653_15_gram328_run16 : Option (Grid 11) := box36653_15_gram328_run16Rows.map Grid.ofRows
private theorem box36653_15_gram328_run16_eq : (box36653_15_gram328_run8.bind (run row36653Orientation.signs 8 0x60323281608182613261632131206184816261323261643161206184603232616431612061846032326164314380)) = box36653_15_gram328_run16 := by decide +kernel

private def box36653_15_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram328_run16.bind (run row36653Orientation.signs 8 0x603232816081826132616321312061848162613232616431612061846032))).map Grid.toRows)
private def box36653_15_gram328_run24 : Option (Grid 11) := box36653_15_gram328_run24Rows.map Grid.ofRows
private theorem box36653_15_gram328_run24_eq : (box36653_15_gram328_run16.bind (run row36653Orientation.signs 8 0x603232816081826132616321312061848162613232616431612061846032)) = box36653_15_gram328_run24 := by decide +kernel

private def box36653_15_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram328_run24.bind (run row36653Orientation.signs 7 0x6032328160818261326163213120))).map Grid.toRows)
private def box36653_15_gram328_run32 : Option (Grid 11) := box36653_15_gram328_run32Rows.map Grid.ofRows
private theorem box36653_15_gram328_run32_eq : (box36653_15_gram328_run24.bind (run row36653Orientation.signs 7 0x6032328160818261326163213120)) = box36653_15_gram328_run32 := by decide +kernel

private theorem box36653_15_gram328_run : box36653_15_gram326_right.bind (run row36653Orientation.signs 39 0x603232816081826132616321312061848162613232616431612061846032326164316120618460323261643143806120618460324051643154804380321064a8a685618465824051318082508150) = box36653_15_gram328_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x603232816081826132616321312061848162613232616431612061846032326164316120618460323261643143806120618460324051643154804380321064a8a685618465824051318082508150 box36653_15_gram328_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x6032328160818261326163213120618481626132326164316120618460323261643161206184603232616431438061206184603240516431548043803210 box36653_15_gram328_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x60323281608182613261632131206184816261323261643161206184603232616431612061846032326164314380 box36653_15_gram328_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x603232816081826132616321312061848162613232616431612061846032 box36653_15_gram328_run24_eq (box36653_15_gram328_run32_eq))))

def box36653_15_gram328 : Tree 11 := .close 39 0x603232816081826132616321312061848162613232616431612061846032326164316120618460323261643143806120618460324051643154804380321064a8a685618465824051318082508150
private theorem box36653_15_gram328_checked : box36653_15_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram326_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram328_run (by decide +kernel)

def box36653_15_gram326 : Tree 11 := .split 5 0x61203210318081502150 0 8 (66030530111298) box36653_15_gram327 box36653_15_gram328
private theorem box36653_15_gram326_checked : box36653_15_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram322_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram326_run box36653_15_gram326_left_eq box36653_15_gram326_right_eq box36653_15_gram327_checked box36653_15_gram328_checked

def box36653_15_gram322 : Tree 11 := .split 0 0x0 0 5 (164259653656738) box36653_15_gram323 box36653_15_gram326
private theorem box36653_15_gram322_checked : box36653_15_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram314_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram322_run box36653_15_gram322_left_eq box36653_15_gram322_right_eq box36653_15_gram323_checked box36653_15_gram326_checked

def box36653_15_gram314 : Tree 11 := .split 0 0x0 5 8 (-127423732327198) box36653_15_gram315 box36653_15_gram322
private theorem box36653_15_gram314_checked : box36653_15_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram313_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram314_run box36653_15_gram314_left_eq box36653_15_gram314_right_eq box36653_15_gram315_checked box36653_15_gram322_checked

private theorem box36653_15_gram329_run : box36653_15_gram313_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram313_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram313_right

private def box36653_15_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram313_right 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram329_left : Option (Grid 11) := box36653_15_gram329_leftRows.map Grid.ofRows
private theorem box36653_15_gram329_left_eq : splitChild? row36653Orientation.signs box36653_15_gram313_right 0 0 5 8 (-127423732327198) false = box36653_15_gram329_left := by decide +kernel

private def box36653_15_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram313_right 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram329_right : Option (Grid 11) := box36653_15_gram329_rightRows.map Grid.ofRows
private theorem box36653_15_gram329_right_eq : splitChild? row36653Orientation.signs box36653_15_gram313_right 0 0 5 8 (-127423732327198) true = box36653_15_gram329_right := by decide +kernel

private def box36653_15_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram329_left.bind (run row36653Orientation.signs 8 0xa083a364605240515480438032606520a6856052405154806520a2854085605240516580))).map Grid.toRows)
private def box36653_15_gram330_run0 : Option (Grid 11) := box36653_15_gram330_run0Rows.map Grid.ofRows
private theorem box36653_15_gram330_run0_eq : (box36653_15_gram329_left.bind (run row36653Orientation.signs 8 0xa083a364605240515480438032606520a6856052405154806520a2854085605240516580)) = box36653_15_gram330_run0 := by decide +kernel

private def box36653_15_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram330_run0.bind (run row36653Orientation.signs 8 0xa083a364605240515480438032606520a6856052))).map Grid.toRows)
private def box36653_15_gram330_run8 : Option (Grid 11) := box36653_15_gram330_run8Rows.map Grid.ofRows
private theorem box36653_15_gram330_run8_eq : (box36653_15_gram330_run0.bind (run row36653Orientation.signs 8 0xa083a364605240515480438032606520a6856052)) = box36653_15_gram330_run8 := by decide +kernel

private def box36653_15_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram330_run8.bind (run row36653Orientation.signs 2 0xa083a364))).map Grid.toRows)
private def box36653_15_gram330_run16 : Option (Grid 11) := box36653_15_gram330_run16Rows.map Grid.ofRows
private theorem box36653_15_gram330_run16_eq : (box36653_15_gram330_run8.bind (run row36653Orientation.signs 2 0xa083a364)) = box36653_15_gram330_run16 := by decide +kernel

private theorem box36653_15_gram330_run : box36653_15_gram329_left.bind (run row36653Orientation.signs 18 0xa083a364605240515480438032606520a6856052405154806520a2854085605240516580) = box36653_15_gram330_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa083a364605240515480438032606520a6856052405154806520a2854085605240516580 box36653_15_gram330_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa083a364605240515480438032606520a6856052 box36653_15_gram330_run8_eq (box36653_15_gram330_run16_eq))

private def box36653_15_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram330_run16 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram330_left : Option (Grid 11) := box36653_15_gram330_leftRows.map Grid.ofRows
private theorem box36653_15_gram330_left_eq : splitChild? row36653Orientation.signs box36653_15_gram330_run16 0 0 0 5 (164259653656738) false = box36653_15_gram330_left := by decide +kernel

private def box36653_15_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram330_run16 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram330_right : Option (Grid 11) := box36653_15_gram330_rightRows.map Grid.ofRows
private theorem box36653_15_gram330_right_eq : splitChild? row36653Orientation.signs box36653_15_gram330_run16 0 0 0 5 (164259653656738) true = box36653_15_gram330_right := by decide +kernel

private def box36653_15_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram330_left.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480a360a34065208210a6856184a154a054a0526052405154803180815021506520))).map Grid.toRows)
private def box36653_15_gram331_run0 : Option (Grid 11) := box36653_15_gram331_run0Rows.map Grid.ofRows
private theorem box36653_15_gram331_run0_eq : (box36653_15_gram330_left.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480a360a34065208210a6856184a154a054a0526052405154803180815021506520)) = box36653_15_gram331_run0 := by decide +kernel

private def box36653_15_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram331_run0.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480a360a34065208210a6856184a154a054))).map Grid.toRows)
private def box36653_15_gram331_run8 : Option (Grid 11) := box36653_15_gram331_run8Rows.map Grid.ofRows
private theorem box36653_15_gram331_run8_eq : (box36653_15_gram331_run0.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480a360a34065208210a6856184a154a054)) = box36653_15_gram331_run8 := by decide +kernel

private def box36653_15_gram331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram331_run8.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480))).map Grid.toRows)
private def box36653_15_gram331_run16 : Option (Grid 11) := box36653_15_gram331_run16Rows.map Grid.ofRows
private theorem box36653_15_gram331_run16_eq : (box36653_15_gram331_run8.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480)) = box36653_15_gram331_run16 := by decide +kernel

private def box36653_15_gram331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram331_run16.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286))).map Grid.toRows)
private def box36653_15_gram331_run24 : Option (Grid 11) := box36653_15_gram331_run24Rows.map Grid.ofRows
private theorem box36653_15_gram331_run24_eq : (box36653_15_gram331_run16.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286)) = box36653_15_gram331_run24 := by decide +kernel

private def box36653_15_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram331_run24.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a250))).map Grid.toRows)
private def box36653_15_gram331_run32 : Option (Grid 11) := box36653_15_gram331_run32Rows.map Grid.ofRows
private theorem box36653_15_gram331_run32_eq : (box36653_15_gram331_run24.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a250)) = box36653_15_gram331_run32 := by decide +kernel

private def box36653_15_gram331_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram331_run32.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083))).map Grid.toRows)
private def box36653_15_gram331_run40 : Option (Grid 11) := box36653_15_gram331_run40Rows.map Grid.ofRows
private theorem box36653_15_gram331_run40_eq : (box36653_15_gram331_run32.bind (run row36653Orientation.signs 8 0x546265424251653154a0315053406520541053a8408643856084a083)) = box36653_15_gram331_run40 := by decide +kernel

private def box36653_15_gram331_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram331_run40.bind (run row36653Orientation.signs 6 0x546265424251653154a03150))).map Grid.toRows)
private def box36653_15_gram331_run48 : Option (Grid 11) := box36653_15_gram331_run48Rows.map Grid.ofRows
private theorem box36653_15_gram331_run48_eq : (box36653_15_gram331_run40.bind (run row36653Orientation.signs 6 0x546265424251653154a03150)) = box36653_15_gram331_run48 := by decide +kernel

private theorem box36653_15_gram331_run : box36653_15_gram330_left.bind (run row36653Orientation.signs 54 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480a360a34065208210a6856184a154a054a0526052405154803180815021506520) = box36653_15_gram331_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480a360a34065208210a6856184a154a054a0526052405154803180815021506520 box36653_15_gram331_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480a360a34065208210a6856184a154a054 box36653_15_gram331_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480 box36653_15_gram331_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286 box36653_15_gram331_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a250 box36653_15_gram331_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x546265424251653154a0315053406520541053a8408643856084a083 box36653_15_gram331_run40_eq (box36653_15_gram331_run48_eq))))))

def box36653_15_gram331 : Tree 11 := .close 54 0x546265424251653154a0315053406520541053a8408643856084a083614340a26052a05164a04380a360a2506520a12061203120421053a840a64286a685a285a054a0836052405164a05480a360a34065208210a6856184a154a054a0526052405154803180815021506520
private theorem box36653_15_gram331_checked : box36653_15_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram330_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram331_run (by decide +kernel)

private def box36653_15_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram330_right.bind (run row36653Orientation.signs 8 0x546065406520651054104086608461436052405164805480438064306520312043a6a6854085618460524051658054803180815021506520))).map Grid.toRows)
private def box36653_15_gram332_run0 : Option (Grid 11) := box36653_15_gram332_run0Rows.map Grid.ofRows
private theorem box36653_15_gram332_run0_eq : (box36653_15_gram330_right.bind (run row36653Orientation.signs 8 0x546065406520651054104086608461436052405164805480438064306520312043a6a6854085618460524051658054803180815021506520)) = box36653_15_gram332_run0 := by decide +kernel

private def box36653_15_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram332_run0.bind (run row36653Orientation.signs 8 0x546065406520651054104086608461436052405164805480438064306520312043a6a68540856184))).map Grid.toRows)
private def box36653_15_gram332_run8 : Option (Grid 11) := box36653_15_gram332_run8Rows.map Grid.ofRows
private theorem box36653_15_gram332_run8_eq : (box36653_15_gram332_run0.bind (run row36653Orientation.signs 8 0x546065406520651054104086608461436052405164805480438064306520312043a6a68540856184)) = box36653_15_gram332_run8 := by decide +kernel

private def box36653_15_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram332_run8.bind (run row36653Orientation.signs 8 0x546065406520651054104086608461436052405164805480))).map Grid.toRows)
private def box36653_15_gram332_run16 : Option (Grid 11) := box36653_15_gram332_run16Rows.map Grid.ofRows
private theorem box36653_15_gram332_run16_eq : (box36653_15_gram332_run8.bind (run row36653Orientation.signs 8 0x546065406520651054104086608461436052405164805480)) = box36653_15_gram332_run16 := by decide +kernel

private def box36653_15_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram332_run16.bind (run row36653Orientation.signs 4 0x5460654065206510))).map Grid.toRows)
private def box36653_15_gram332_run24 : Option (Grid 11) := box36653_15_gram332_run24Rows.map Grid.ofRows
private theorem box36653_15_gram332_run24_eq : (box36653_15_gram332_run16.bind (run row36653Orientation.signs 4 0x5460654065206510)) = box36653_15_gram332_run24 := by decide +kernel

private theorem box36653_15_gram332_run : box36653_15_gram330_right.bind (run row36653Orientation.signs 28 0x546065406520651054104086608461436052405164805480438064306520312043a6a6854085618460524051658054803180815021506520) = box36653_15_gram332_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x546065406520651054104086608461436052405164805480438064306520312043a6a6854085618460524051658054803180815021506520 box36653_15_gram332_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x546065406520651054104086608461436052405164805480438064306520312043a6a68540856184 box36653_15_gram332_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x546065406520651054104086608461436052405164805480 box36653_15_gram332_run16_eq (box36653_15_gram332_run24_eq)))

def box36653_15_gram332 : Tree 11 := .close 28 0x546065406520651054104086608461436052405164805480438064306520312043a6a6854085618460524051658054803180815021506520
private theorem box36653_15_gram332_checked : box36653_15_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram330_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram332_run (by decide +kernel)

def box36653_15_gram330 : Tree 11 := .split 18 0xa083a364605240515480438032606520a6856052405154806520a2854085605240516580 0 5 (164259653656738) box36653_15_gram331 box36653_15_gram332
private theorem box36653_15_gram330_checked : box36653_15_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram329_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram330_run box36653_15_gram330_left_eq box36653_15_gram330_right_eq box36653_15_gram331_checked box36653_15_gram332_checked

private theorem box36653_15_gram333_run : box36653_15_gram329_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram329_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram329_right

private def box36653_15_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram329_right 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram333_left : Option (Grid 11) := box36653_15_gram333_leftRows.map Grid.ofRows
private theorem box36653_15_gram333_left_eq : splitChild? row36653Orientation.signs box36653_15_gram329_right 0 0 0 5 (164259653656738) false = box36653_15_gram333_left := by decide +kernel

private def box36653_15_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram329_right 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram333_right : Option (Grid 11) := box36653_15_gram333_rightRows.map Grid.ofRows
private theorem box36653_15_gram333_right_eq : splitChild? row36653Orientation.signs box36653_15_gram329_right 0 0 0 5 (164259653656738) true = box36653_15_gram333_right := by decide +kernel

private def box36653_15_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram333_left.bind (run row36653Orientation.signs 8 0x612060324251405132106184318081502150))).map Grid.toRows)
private def box36653_15_gram334_run0 : Option (Grid 11) := box36653_15_gram334_run0Rows.map Grid.ofRows
private theorem box36653_15_gram334_run0_eq : (box36653_15_gram333_left.bind (run row36653Orientation.signs 8 0x612060324251405132106184318081502150)) = box36653_15_gram334_run0 := by decide +kernel

private def box36653_15_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram334_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_15_gram334_run8 : Option (Grid 11) := box36653_15_gram334_run8Rows.map Grid.ofRows
private theorem box36653_15_gram334_run8_eq : (box36653_15_gram334_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_15_gram334_run8 := by decide +kernel

private theorem box36653_15_gram334_run : box36653_15_gram333_left.bind (run row36653Orientation.signs 9 0x612060324251405132106184318081502150) = box36653_15_gram334_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x612060324251405132106184318081502150 box36653_15_gram334_run0_eq (box36653_15_gram334_run8_eq)

private def box36653_15_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram334_run8 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram334_left : Option (Grid 11) := box36653_15_gram334_leftRows.map Grid.ofRows
private theorem box36653_15_gram334_left_eq : splitChild? row36653Orientation.signs box36653_15_gram334_run8 0 0 0 8 (90587810997658) false = box36653_15_gram334_left := by decide +kernel

private def box36653_15_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram334_run8 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram334_right : Option (Grid 11) := box36653_15_gram334_rightRows.map Grid.ofRows
private theorem box36653_15_gram334_right_eq : splitChild? row36653Orientation.signs box36653_15_gram334_run8 0 0 0 8 (90587810997658) true = box36653_15_gram334_right := by decide +kernel

private def box36653_15_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram334_left.bind (run row36653Orientation.signs 8 0x85a0a083a340a085a083a0524051a285a384548043808250))).map Grid.toRows)
private def box36653_15_gram335_run0 : Option (Grid 11) := box36653_15_gram335_run0Rows.map Grid.ofRows
private theorem box36653_15_gram335_run0_eq : (box36653_15_gram334_left.bind (run row36653Orientation.signs 8 0x85a0a083a340a085a083a0524051a285a384548043808250)) = box36653_15_gram335_run0 := by decide +kernel

private def box36653_15_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram335_run0.bind (run row36653Orientation.signs 4 0x85a0a083a340a085))).map Grid.toRows)
private def box36653_15_gram335_run8 : Option (Grid 11) := box36653_15_gram335_run8Rows.map Grid.ofRows
private theorem box36653_15_gram335_run8_eq : (box36653_15_gram335_run0.bind (run row36653Orientation.signs 4 0x85a0a083a340a085)) = box36653_15_gram335_run8 := by decide +kernel

private theorem box36653_15_gram335_run : box36653_15_gram334_left.bind (run row36653Orientation.signs 12 0x85a0a083a340a085a083a0524051a285a384548043808250) = box36653_15_gram335_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x85a0a083a340a085a083a0524051a285a384548043808250 box36653_15_gram335_run0_eq (box36653_15_gram335_run8_eq)

def box36653_15_gram335 : Tree 11 := .close 12 0x85a0a083a340a085a083a0524051a285a384548043808250
private theorem box36653_15_gram335_checked : box36653_15_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram334_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram335_run (by decide +kernel)

private def box36653_15_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram334_right.bind (run row36653Orientation.signs 8 0x10848162615240524251405165315431432143806520612053a8428661846052a34232614051653164314231432154804380326061205310821053a84286a2854085a38461846052643165804380318082508150))).map Grid.toRows)
private def box36653_15_gram336_run0 : Option (Grid 11) := box36653_15_gram336_run0Rows.map Grid.ofRows
private theorem box36653_15_gram336_run0_eq : (box36653_15_gram334_right.bind (run row36653Orientation.signs 8 0x10848162615240524251405165315431432143806520612053a8428661846052a34232614051653164314231432154804380326061205310821053a84286a2854085a38461846052643165804380318082508150)) = box36653_15_gram336_run0 := by decide +kernel

private def box36653_15_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram336_run0.bind (run row36653Orientation.signs 8 0x10848162615240524251405165315431432143806520612053a8428661846052a34232614051653164314231432154804380326061205310821053a84286a2854085a384))).map Grid.toRows)
private def box36653_15_gram336_run8 : Option (Grid 11) := box36653_15_gram336_run8Rows.map Grid.ofRows
private theorem box36653_15_gram336_run8_eq : (box36653_15_gram336_run0.bind (run row36653Orientation.signs 8 0x10848162615240524251405165315431432143806520612053a8428661846052a34232614051653164314231432154804380326061205310821053a84286a2854085a384)) = box36653_15_gram336_run8 := by decide +kernel

private def box36653_15_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram336_run8.bind (run row36653Orientation.signs 8 0x10848162615240524251405165315431432143806520612053a8428661846052a342326140516531643142314321548043803260))).map Grid.toRows)
private def box36653_15_gram336_run16 : Option (Grid 11) := box36653_15_gram336_run16Rows.map Grid.ofRows
private theorem box36653_15_gram336_run16_eq : (box36653_15_gram336_run8.bind (run row36653Orientation.signs 8 0x10848162615240524251405165315431432143806520612053a8428661846052a342326140516531643142314321548043803260)) = box36653_15_gram336_run16 := by decide +kernel

private def box36653_15_gram336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram336_run16.bind (run row36653Orientation.signs 8 0x10848162615240524251405165315431432143806520612053a8428661846052a3423261))).map Grid.toRows)
private def box36653_15_gram336_run24 : Option (Grid 11) := box36653_15_gram336_run24Rows.map Grid.ofRows
private theorem box36653_15_gram336_run24_eq : (box36653_15_gram336_run16.bind (run row36653Orientation.signs 8 0x10848162615240524251405165315431432143806520612053a8428661846052a3423261)) = box36653_15_gram336_run24 := by decide +kernel

private def box36653_15_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram336_run24.bind (run row36653Orientation.signs 8 0x1084816261524052425140516531543143214380))).map Grid.toRows)
private def box36653_15_gram336_run32 : Option (Grid 11) := box36653_15_gram336_run32Rows.map Grid.ofRows
private theorem box36653_15_gram336_run32_eq : (box36653_15_gram336_run24.bind (run row36653Orientation.signs 8 0x1084816261524052425140516531543143214380)) = box36653_15_gram336_run32 := by decide +kernel

private def box36653_15_gram336_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram336_run32.bind (run row36653Orientation.signs 2 0x10848162))).map Grid.toRows)
private def box36653_15_gram336_run40 : Option (Grid 11) := box36653_15_gram336_run40Rows.map Grid.ofRows
private theorem box36653_15_gram336_run40_eq : (box36653_15_gram336_run32.bind (run row36653Orientation.signs 2 0x10848162)) = box36653_15_gram336_run40 := by decide +kernel

private theorem box36653_15_gram336_run : box36653_15_gram334_right.bind (run row36653Orientation.signs 42 0x10848162615240524251405165315431432143806520612053a8428661846052a34232614051653164314231432154804380326061205310821053a84286a2854085a38461846052643165804380318082508150) = box36653_15_gram336_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x10848162615240524251405165315431432143806520612053a8428661846052a34232614051653164314231432154804380326061205310821053a84286a2854085a38461846052643165804380318082508150 box36653_15_gram336_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x10848162615240524251405165315431432143806520612053a8428661846052a34232614051653164314231432154804380326061205310821053a84286a2854085a384 box36653_15_gram336_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x10848162615240524251405165315431432143806520612053a8428661846052a342326140516531643142314321548043803260 box36653_15_gram336_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x10848162615240524251405165315431432143806520612053a8428661846052a3423261 box36653_15_gram336_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x1084816261524052425140516531543143214380 box36653_15_gram336_run32_eq (box36653_15_gram336_run40_eq)))))

def box36653_15_gram336 : Tree 11 := .close 42 0x10848162615240524251405165315431432143806520612053a8428661846052a34232614051653164314231432154804380326061205310821053a84286a2854085a38461846052643165804380318082508150
private theorem box36653_15_gram336_checked : box36653_15_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram334_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram336_run (by decide +kernel)

def box36653_15_gram334 : Tree 11 := .split 9 0x612060324251405132106184318081502150 0 8 (90587810997658) box36653_15_gram335 box36653_15_gram336
private theorem box36653_15_gram334_checked : box36653_15_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram333_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram334_run box36653_15_gram334_left_eq box36653_15_gram334_right_eq box36653_15_gram335_checked box36653_15_gram336_checked

private def box36653_15_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram333_right.bind (run row36653Orientation.signs 8 0x61206032425140515480321040854051318081502150))).map Grid.toRows)
private def box36653_15_gram337_run0 : Option (Grid 11) := box36653_15_gram337_run0Rows.map Grid.ofRows
private theorem box36653_15_gram337_run0_eq : (box36653_15_gram333_right.bind (run row36653Orientation.signs 8 0x61206032425140515480321040854051318081502150)) = box36653_15_gram337_run0 := by decide +kernel

private def box36653_15_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram337_run0.bind (run row36653Orientation.signs 3 0x612060324251))).map Grid.toRows)
private def box36653_15_gram337_run8 : Option (Grid 11) := box36653_15_gram337_run8Rows.map Grid.ofRows
private theorem box36653_15_gram337_run8_eq : (box36653_15_gram337_run0.bind (run row36653Orientation.signs 3 0x612060324251)) = box36653_15_gram337_run8 := by decide +kernel

private theorem box36653_15_gram337_run : box36653_15_gram333_right.bind (run row36653Orientation.signs 11 0x61206032425140515480321040854051318081502150) = box36653_15_gram337_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61206032425140515480321040854051318081502150 box36653_15_gram337_run0_eq (box36653_15_gram337_run8_eq)

private def box36653_15_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram337_run8 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram337_left : Option (Grid 11) := box36653_15_gram337_leftRows.map Grid.ofRows
private theorem box36653_15_gram337_left_eq : splitChild? row36653Orientation.signs box36653_15_gram337_run8 0 0 0 8 (90587810997658) false = box36653_15_gram337_left := by decide +kernel

private def box36653_15_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram337_run8 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram337_right : Option (Grid 11) := box36653_15_gram337_rightRows.map Grid.ofRows
private theorem box36653_15_gram337_right_eq : splitChild? row36653Orientation.signs box36653_15_gram337_run8 0 0 0 8 (90587810997658) true = box36653_15_gram337_right := by decide +kernel

private def box36653_15_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram337_left.bind (run row36653Orientation.signs 8 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531643143803260612042866184603240516431423154805380438053103210a28561846483405154804380318082508150))).map Grid.toRows)
private def box36653_15_gram338_run0 : Option (Grid 11) := box36653_15_gram338_run0Rows.map Grid.ofRows
private theorem box36653_15_gram338_run0_eq : (box36653_15_gram337_left.bind (run row36653Orientation.signs 8 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531643143803260612042866184603240516431423154805380438053103210a28561846483405154804380318082508150)) = box36653_15_gram338_run0 := by decide +kernel

private def box36653_15_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram338_run0.bind (run row36653Orientation.signs 8 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531643143803260612042866184603240516431423154805380438053103210a285))).map Grid.toRows)
private def box36653_15_gram338_run8 : Option (Grid 11) := box36653_15_gram338_run8Rows.map Grid.ofRows
private theorem box36653_15_gram338_run8_eq : (box36653_15_gram338_run0.bind (run row36653Orientation.signs 8 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531643143803260612042866184603240516431423154805380438053103210a285)) = box36653_15_gram338_run8 := by decide +kernel

private def box36653_15_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram338_run8.bind (run row36653Orientation.signs 8 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a342653164314380326061204286618460324051))).map Grid.toRows)
private def box36653_15_gram338_run16 : Option (Grid 11) := box36653_15_gram338_run16Rows.map Grid.ofRows
private theorem box36653_15_gram338_run16_eq : (box36653_15_gram338_run8.bind (run row36653Orientation.signs 8 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a342653164314380326061204286618460324051)) = box36653_15_gram338_run16 := by decide +kernel

private def box36653_15_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram338_run16.bind (run row36653Orientation.signs 8 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531))).map Grid.toRows)
private def box36653_15_gram338_run24 : Option (Grid 11) := box36653_15_gram338_run24Rows.map Grid.ofRows
private theorem box36653_15_gram338_run24_eq : (box36653_15_gram338_run16.bind (run row36653Orientation.signs 8 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531)) = box36653_15_gram338_run24 := by decide +kernel

private def box36653_15_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram338_run24.bind (run row36653Orientation.signs 8 0x84104086816260528230652061206510618460523261653164314321))).map Grid.toRows)
private def box36653_15_gram338_run32 : Option (Grid 11) := box36653_15_gram338_run32Rows.map Grid.ofRows
private theorem box36653_15_gram338_run32_eq : (box36653_15_gram338_run24.bind (run row36653Orientation.signs 8 0x84104086816260528230652061206510618460523261653164314321)) = box36653_15_gram338_run32 := by decide +kernel

private def box36653_15_gram338_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram338_run32.bind (run row36653Orientation.signs 6 0x841040868162605282306520))).map Grid.toRows)
private def box36653_15_gram338_run40 : Option (Grid 11) := box36653_15_gram338_run40Rows.map Grid.ofRows
private theorem box36653_15_gram338_run40_eq : (box36653_15_gram338_run32.bind (run row36653Orientation.signs 6 0x841040868162605282306520)) = box36653_15_gram338_run40 := by decide +kernel

private theorem box36653_15_gram338_run : box36653_15_gram337_left.bind (run row36653Orientation.signs 46 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531643143803260612042866184603240516431423154805380438053103210a28561846483405154804380318082508150) = box36653_15_gram338_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531643143803260612042866184603240516431423154805380438053103210a28561846483405154804380318082508150 box36653_15_gram338_run0_eq (run_from_eq row36653Orientation.signs 8 30 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531643143803260612042866184603240516431423154805380438053103210a285 box36653_15_gram338_run8_eq (run_from_eq row36653Orientation.signs 8 22 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a342653164314380326061204286618460324051 box36653_15_gram338_run16_eq (run_from_eq row36653Orientation.signs 8 14 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531 box36653_15_gram338_run24_eq (run_from_eq row36653Orientation.signs 8 6 0x84104086816260528230652061206510618460523261653164314321 box36653_15_gram338_run32_eq (box36653_15_gram338_run40_eq)))))

def box36653_15_gram338 : Tree 11 := .close 46 0x841040868162605282306520612065106184605232616531643143216520612053a8428661846052a3426531643143803260612042866184603240516431423154805380438053103210a28561846483405154804380318082508150
private theorem box36653_15_gram338_checked : box36653_15_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram337_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram338_run (by decide +kernel)

private def box36653_15_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram337_right.bind (run row36653Orientation.signs 8 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184a643643154804380652053206120408561846052405165805480318082508150))).map Grid.toRows)
private def box36653_15_gram339_run0 : Option (Grid 11) := box36653_15_gram339_run0Rows.map Grid.ofRows
private theorem box36653_15_gram339_run0_eq : (box36653_15_gram337_right.bind (run row36653Orientation.signs 8 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184a643643154804380652053206120408561846052405165805480318082508150)) = box36653_15_gram339_run0 := by decide +kernel

private def box36653_15_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram339_run0.bind (run row36653Orientation.signs 8 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184a6436431548043806520532061204085))).map Grid.toRows)
private def box36653_15_gram339_run8 : Option (Grid 11) := box36653_15_gram339_run8Rows.map Grid.ofRows
private theorem box36653_15_gram339_run8_eq : (box36653_15_gram339_run0.bind (run row36653Orientation.signs 8 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184a6436431548043806520532061204085)) = box36653_15_gram339_run8 := by decide +kernel

private def box36653_15_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram339_run8.bind (run row36653Orientation.signs 8 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184))).map Grid.toRows)
private def box36653_15_gram339_run16 : Option (Grid 11) := box36653_15_gram339_run16Rows.map Grid.ofRows
private theorem box36653_15_gram339_run16_eq : (box36653_15_gram339_run8.bind (run row36653Orientation.signs 8 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184)) = box36653_15_gram339_run16 := by decide +kernel

private def box36653_15_gram339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram339_run16.bind (run row36653Orientation.signs 8 0x5062654265316480318081405410421053a84086))).map Grid.toRows)
private def box36653_15_gram339_run24 : Option (Grid 11) := box36653_15_gram339_run24Rows.map Grid.ofRows
private theorem box36653_15_gram339_run24_eq : (box36653_15_gram339_run16.bind (run row36653Orientation.signs 8 0x5062654265316480318081405410421053a84086)) = box36653_15_gram339_run24 := by decide +kernel

private def box36653_15_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram339_run24.bind (run row36653Orientation.signs 2 0x50626542))).map Grid.toRows)
private def box36653_15_gram339_run32 : Option (Grid 11) := box36653_15_gram339_run32Rows.map Grid.ofRows
private theorem box36653_15_gram339_run32_eq : (box36653_15_gram339_run24.bind (run row36653Orientation.signs 2 0x50626542)) = box36653_15_gram339_run32 := by decide +kernel

private theorem box36653_15_gram339_run : box36653_15_gram337_right.bind (run row36653Orientation.signs 34 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184a643643154804380652053206120408561846052405165805480318082508150) = box36653_15_gram339_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184a643643154804380652053206120408561846052405165805480318082508150 box36653_15_gram339_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184a6436431548043806520532061204085 box36653_15_gram339_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184 box36653_15_gram339_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x5062654265316480318081405410421053a84086 box36653_15_gram339_run24_eq (box36653_15_gram339_run32_eq))))

def box36653_15_gram339 : Tree 11 := .close 34 0x5062654265316480318081405410421053a8408660524052a342421065a84286a2856184a643643154804380652053206120408561846052405165805480318082508150
private theorem box36653_15_gram339_checked : box36653_15_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram337_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram339_run (by decide +kernel)

def box36653_15_gram337 : Tree 11 := .split 11 0x61206032425140515480321040854051318081502150 0 8 (90587810997658) box36653_15_gram338 box36653_15_gram339
private theorem box36653_15_gram337_checked : box36653_15_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram333_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram337_run box36653_15_gram337_left_eq box36653_15_gram337_right_eq box36653_15_gram338_checked box36653_15_gram339_checked

def box36653_15_gram333 : Tree 11 := .split 0 0x0 0 5 (164259653656738) box36653_15_gram334 box36653_15_gram337
private theorem box36653_15_gram333_checked : box36653_15_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram329_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram333_run box36653_15_gram333_left_eq box36653_15_gram333_right_eq box36653_15_gram334_checked box36653_15_gram337_checked

def box36653_15_gram329 : Tree 11 := .split 0 0x0 5 8 (-127423732327198) box36653_15_gram330 box36653_15_gram333
private theorem box36653_15_gram329_checked : box36653_15_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram313_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram329_run box36653_15_gram329_left_eq box36653_15_gram329_right_eq box36653_15_gram330_checked box36653_15_gram333_checked

def box36653_15_gram313 : Tree 11 := .split 0 0x0 0 8 (78309170554478) box36653_15_gram314 box36653_15_gram329
theorem box36653_15_gram313_checked : box36653_15_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram312_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram313_run box36653_15_gram313_left_eq box36653_15_gram313_right_eq box36653_15_gram314_checked box36653_15_gram329_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
