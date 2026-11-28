module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

/-! # Gram checks for row 27924 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram60_left.bind (run row27924Orientation.signs 3 0x859792879783))).map Grid.toRows)
private def box27924_15_gram61_run0 : Option (Grid 12) := box27924_15_gram61_run0Rows.map Grid.ofRows
private theorem box27924_15_gram61_run0_eq : (box27924_15_gram60_left.bind (run row27924Orientation.signs 3 0x859792879783)) = box27924_15_gram61_run0 := by decide +kernel

private theorem box27924_15_gram61_run : box27924_15_gram60_left.bind (run row27924Orientation.signs 3 0x859792879783) = box27924_15_gram61_run0 :=
  box27924_15_gram61_run0_eq

private def box27924_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram61_run0 0 0 1 7 (-81569979923895) false).map Grid.toRows)
private def box27924_15_gram61_left : Option (Grid 12) := box27924_15_gram61_leftRows.map Grid.ofRows
private theorem box27924_15_gram61_left_eq : splitChild? row27924Orientation.signs box27924_15_gram61_run0 0 0 1 7 (-81569979923895) false = box27924_15_gram61_left := by decide +kernel

private def box27924_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram61_run0 0 0 1 7 (-81569979923895) true).map Grid.toRows)
private def box27924_15_gram61_right : Option (Grid 12) := box27924_15_gram61_rightRows.map Grid.ofRows
private theorem box27924_15_gram61_right_eq : splitChild? row27924Orientation.signs box27924_15_gram61_run0 0 0 1 7 (-81569979923895) true = box27924_15_gram61_right := by decide +kernel

private def box27924_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram61_left.bind (run row27924Orientation.signs 13 0x3210213032102130321021308471437581735471537182713271))).map Grid.toRows)
private def box27924_15_gram62_run0 : Option (Grid 12) := box27924_15_gram62_run0Rows.map Grid.ofRows
private theorem box27924_15_gram62_run0_eq : (box27924_15_gram61_left.bind (run row27924Orientation.signs 13 0x3210213032102130321021308471437581735471537182713271)) = box27924_15_gram62_run0 := by decide +kernel

private theorem box27924_15_gram62_run : box27924_15_gram61_left.bind (run row27924Orientation.signs 13 0x3210213032102130321021308471437581735471537182713271) = box27924_15_gram62_run0 :=
  box27924_15_gram62_run0_eq

private def box27924_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram62_run0 0 0 3 7 (75444393986217) false).map Grid.toRows)
private def box27924_15_gram62_left : Option (Grid 12) := box27924_15_gram62_leftRows.map Grid.ofRows
private theorem box27924_15_gram62_left_eq : splitChild? row27924Orientation.signs box27924_15_gram62_run0 0 0 3 7 (75444393986217) false = box27924_15_gram62_left := by decide +kernel

private def box27924_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram62_run0 0 0 3 7 (75444393986217) true).map Grid.toRows)
private def box27924_15_gram62_right : Option (Grid 12) := box27924_15_gram62_rightRows.map Grid.ofRows
private theorem box27924_15_gram62_right_eq : splitChild? row27924Orientation.signs box27924_15_gram62_run0 0 0 3 7 (75444393986217) true = box27924_15_gram62_right := by decide +kernel

private def box27924_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram62_left.bind (run row27924Orientation.signs 24 0xa574a174a791a781a174a791a174a791a174a791a174a7915287a1848573927382739173847132709783817353717031))).map Grid.toRows)
private def box27924_15_gram63_run0 : Option (Grid 12) := box27924_15_gram63_run0Rows.map Grid.ofRows
private theorem box27924_15_gram63_run0_eq : (box27924_15_gram62_left.bind (run row27924Orientation.signs 24 0xa574a174a791a781a174a791a174a791a174a791a174a7915287a1848573927382739173847132709783817353717031)) = box27924_15_gram63_run0 := by decide +kernel

private theorem box27924_15_gram63_run : box27924_15_gram62_left.bind (run row27924Orientation.signs 24 0xa574a174a791a781a174a791a174a791a174a791a174a7915287a1848573927382739173847132709783817353717031) = box27924_15_gram63_run0 :=
  box27924_15_gram63_run0_eq

private def box27924_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram63_run0 0 0 1 7 (-86739340720924) false).map Grid.toRows)
private def box27924_15_gram63_left : Option (Grid 12) := box27924_15_gram63_leftRows.map Grid.ofRows
private theorem box27924_15_gram63_left_eq : splitChild? row27924Orientation.signs box27924_15_gram63_run0 0 0 1 7 (-86739340720924) false = box27924_15_gram63_left := by decide +kernel

private def box27924_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram63_run0 0 0 1 7 (-86739340720924) true).map Grid.toRows)
private def box27924_15_gram63_right : Option (Grid 12) := box27924_15_gram63_rightRows.map Grid.ofRows
private theorem box27924_15_gram63_right_eq : splitChild? row27924Orientation.signs box27924_15_gram63_run0 0 0 1 7 (-86739340720924) true = box27924_15_gram63_right := by decide +kernel

private def box27924_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram63_left.bind (run row27924Orientation.signs 19 0x312021a9a2b692a5a574a1749573b2739173ba53b753a352a791a391a781a281547153713271))).map Grid.toRows)
private def box27924_15_gram64_run0 : Option (Grid 12) := box27924_15_gram64_run0Rows.map Grid.ofRows
private theorem box27924_15_gram64_run0_eq : (box27924_15_gram63_left.bind (run row27924Orientation.signs 19 0x312021a9a2b692a5a574a1749573b2739173ba53b753a352a791a391a781a281547153713271)) = box27924_15_gram64_run0 := by decide +kernel

private theorem box27924_15_gram64_run : box27924_15_gram63_left.bind (run row27924Orientation.signs 19 0x312021a9a2b692a5a574a1749573b2739173ba53b753a352a791a391a781a281547153713271) = box27924_15_gram64_run0 :=
  box27924_15_gram64_run0_eq

def box27924_15_gram64 : Tree 12 := .close 19 0x312021a9a2b692a5a574a1749573b2739173ba53b753a352a791a391a781a281547153713271
private theorem box27924_15_gram64_checked : box27924_15_gram64.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram64_run (by decide +kernel)

private def box27924_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram63_right.bind (run row27924Orientation.signs 25 0xa072a791a091a281a72121909270a2b692a5a574a1749573b27391739073ba53b753a072a352a891a791a391a28153717031))).map Grid.toRows)
private def box27924_15_gram65_run0 : Option (Grid 12) := box27924_15_gram65_run0Rows.map Grid.ofRows
private theorem box27924_15_gram65_run0_eq : (box27924_15_gram63_right.bind (run row27924Orientation.signs 25 0xa072a791a091a281a72121909270a2b692a5a574a1749573b27391739073ba53b753a072a352a891a791a391a28153717031)) = box27924_15_gram65_run0 := by decide +kernel

private theorem box27924_15_gram65_run : box27924_15_gram63_right.bind (run row27924Orientation.signs 25 0xa072a791a091a281a72121909270a2b692a5a574a1749573b27391739073ba53b753a072a352a891a791a391a28153717031) = box27924_15_gram65_run0 :=
  box27924_15_gram65_run0_eq

def box27924_15_gram65 : Tree 12 := .close 25 0xa072a791a091a281a72121909270a2b692a5a574a1749573b27391739073ba53b753a072a352a891a791a391a28153717031
private theorem box27924_15_gram65_checked : box27924_15_gram65.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram65_run (by decide +kernel)

def box27924_15_gram63 : Tree 12 := .split 24 0xa574a174a791a781a174a791a174a791a174a791a174a7915287a1848573927382739173847132709783817353717031 1 7 (-86739340720924) box27924_15_gram64 box27924_15_gram65
private theorem box27924_15_gram63_checked : box27924_15_gram63.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram63_run box27924_15_gram63_left_eq box27924_15_gram63_right_eq box27924_15_gram64_checked box27924_15_gram65_checked

private def box27924_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram62_right.bind (run row27924Orientation.signs 32 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a17482736173a072a891a791a091a781a281862121306320321061a8a17482736173a072a891a791a2818621213086206320321061a7b397a174827361736052a79121306320321076b95097a784a184a174957391739073b75361526052a79184714031213050975287a18497839573857391738173907380735371437132717031))).map Grid.toRows)
private def box27924_15_gram66_run0 : Option (Grid 12) := box27924_15_gram66_run0Rows.map Grid.ofRows
private theorem box27924_15_gram66_run0_eq : (box27924_15_gram62_right.bind (run row27924Orientation.signs 32 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a17482736173a072a891a791a091a781a281862121306320321061a8a17482736173a072a891a791a2818621213086206320321061a7b397a174827361736052a79121306320321076b95097a784a184a174957391739073b75361526052a79184714031213050975287a18497839573857391738173907380735371437132717031)) = box27924_15_gram66_run0 := by decide +kernel

private def box27924_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram66_run0.bind (run row27924Orientation.signs 32 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a17482736173a072a891a791a091a781a281862121306320321061a8a17482736173a072a891a791a2818621213086206320321061a7b397a174827361736052a791))).map Grid.toRows)
private def box27924_15_gram66_run32 : Option (Grid 12) := box27924_15_gram66_run32Rows.map Grid.ofRows
private theorem box27924_15_gram66_run32_eq : (box27924_15_gram66_run0.bind (run row27924Orientation.signs 32 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a17482736173a072a891a791a091a781a281862121306320321061a8a17482736173a072a891a791a2818621213086206320321061a7b397a174827361736052a791)) = box27924_15_gram66_run32 := by decide +kernel

private def box27924_15_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram66_run32.bind (run row27924Orientation.signs 32 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a174))).map Grid.toRows)
private def box27924_15_gram66_run64 : Option (Grid 12) := box27924_15_gram66_run64Rows.map Grid.ofRows
private theorem box27924_15_gram66_run64_eq : (box27924_15_gram66_run32.bind (run row27924Orientation.signs 32 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a174)) = box27924_15_gram66_run64 := by decide +kernel

private def box27924_15_gram66_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram66_run64.bind (run row27924Orientation.signs 26 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397))).map Grid.toRows)
private def box27924_15_gram66_run96 : Option (Grid 12) := box27924_15_gram66_run96Rows.map Grid.ofRows
private theorem box27924_15_gram66_run96_eq : (box27924_15_gram66_run64.bind (run row27924Orientation.signs 26 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397)) = box27924_15_gram66_run96 := by decide +kernel

private theorem box27924_15_gram66_run : box27924_15_gram62_right.bind (run row27924Orientation.signs 122 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a17482736173a072a891a791a091a781a281862121306320321061a8a17482736173a072a891a791a2818621213086206320321061a7b397a174827361736052a79121306320321076b95097a784a184a174957391739073b75361526052a79184714031213050975287a18497839573857391738173907380735371437132717031) = box27924_15_gram66_run96 :=
  run_from_eq row27924Orientation.signs 32 90 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a17482736173a072a891a791a091a781a281862121306320321061a8a17482736173a072a891a791a2818621213086206320321061a7b397a174827361736052a79121306320321076b95097a784a184a174957391739073b75361526052a79184714031213050975287a18497839573857391738173907380735371437132717031 box27924_15_gram66_run0_eq (run_from_eq row27924Orientation.signs 32 58 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a17482736173a072a891a791a091a781a281862121306320321061a8a17482736173a072a891a791a2818621213086206320321061a7b397a174827361736052a791 box27924_15_gram66_run32_eq (run_from_eq row27924Orientation.signs 32 26 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a174 box27924_15_gram66_run64_eq (box27924_15_gram66_run96_eq)))

private def box27924_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram66_run96 0 0 1 7 (-86739340720924) false).map Grid.toRows)
private def box27924_15_gram66_left : Option (Grid 12) := box27924_15_gram66_leftRows.map Grid.ofRows
private theorem box27924_15_gram66_left_eq : splitChild? row27924Orientation.signs box27924_15_gram66_run96 0 0 1 7 (-86739340720924) false = box27924_15_gram66_left := by decide +kernel

private def box27924_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram66_run96 0 0 1 7 (-86739340720924) true).map Grid.toRows)
private def box27924_15_gram66_right : Option (Grid 12) := box27924_15_gram66_rightRows.map Grid.ofRows
private theorem box27924_15_gram66_right_eq : splitChild? row27924Orientation.signs box27924_15_gram66_run96 0 0 1 7 (-86739340720924) true = box27924_15_gram66_right := by decide +kernel

private def box27924_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram66_left.bind (run row27924Orientation.signs 12 0x21a9a2b692a5a574a174b273ba53b753a372547153713271))).map Grid.toRows)
private def box27924_15_gram67_run0 : Option (Grid 12) := box27924_15_gram67_run0Rows.map Grid.ofRows
private theorem box27924_15_gram67_run0_eq : (box27924_15_gram66_left.bind (run row27924Orientation.signs 12 0x21a9a2b692a5a574a174b273ba53b753a372547153713271)) = box27924_15_gram67_run0 := by decide +kernel

private theorem box27924_15_gram67_run : box27924_15_gram66_left.bind (run row27924Orientation.signs 12 0x21a9a2b692a5a574a174b273ba53b753a372547153713271) = box27924_15_gram67_run0 :=
  box27924_15_gram67_run0_eq

def box27924_15_gram67 : Tree 12 := .close 12 0x21a9a2b692a5a574a174b273ba53b753a372547153713271
private theorem box27924_15_gram67_checked : box27924_15_gram67.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram67_run (by decide +kernel)

private def box27924_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram66_right.bind (run row27924Orientation.signs 16 0x21a9a2b692a5a574a17495739173ba53b253a372a28154715371a721a790a190))).map Grid.toRows)
private def box27924_15_gram68_run0 : Option (Grid 12) := box27924_15_gram68_run0Rows.map Grid.ofRows
private theorem box27924_15_gram68_run0_eq : (box27924_15_gram66_right.bind (run row27924Orientation.signs 16 0x21a9a2b692a5a574a17495739173ba53b253a372a28154715371a721a790a190)) = box27924_15_gram68_run0 := by decide +kernel

private theorem box27924_15_gram68_run : box27924_15_gram66_right.bind (run row27924Orientation.signs 16 0x21a9a2b692a5a574a17495739173ba53b253a372a28154715371a721a790a190) = box27924_15_gram68_run0 :=
  box27924_15_gram68_run0_eq

def box27924_15_gram68 : Tree 12 := .close 16 0x21a9a2b692a5a574a17495739173ba53b253a372a28154715371a721a790a190
private theorem box27924_15_gram68_checked : box27924_15_gram68.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram68_run (by decide +kernel)

def box27924_15_gram66 : Tree 12 := .split 122 0xa395a574a174a062a891a091a281a790a190a740a174a062a891a091a281a790a174a062a79060a9a06260a9962060a960a8b397b753a062a891a091a28186718621962061a860a892a5a574a174967392738273617376a2a062a891a791a091a781a2816371862121306320321061a860a8a17482736173a072a891a791a091a781a281862121306320321061a8a17482736173a072a891a791a2818621213086206320321061a7b397a174827361736052a79121306320321076b95097a784a184a174957391739073b75361526052a79184714031213050975287a18497839573857391738173907380735371437132717031 1 7 (-86739340720924) box27924_15_gram67 box27924_15_gram68
private theorem box27924_15_gram66_checked : box27924_15_gram66.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram66_run box27924_15_gram66_left_eq box27924_15_gram66_right_eq box27924_15_gram67_checked box27924_15_gram68_checked

def box27924_15_gram62 : Tree 12 := .split 13 0x3210213032102130321021308471437581735471537182713271 3 7 (75444393986217) box27924_15_gram63 box27924_15_gram66
private theorem box27924_15_gram62_checked : box27924_15_gram62.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram62_run box27924_15_gram62_left_eq box27924_15_gram62_right_eq box27924_15_gram63_checked box27924_15_gram66_checked

private def box27924_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram61_right.bind (run row27924Orientation.signs 4 0x8471437581735471))).map Grid.toRows)
private def box27924_15_gram69_run0 : Option (Grid 12) := box27924_15_gram69_run0Rows.map Grid.ofRows
private theorem box27924_15_gram69_run0_eq : (box27924_15_gram61_right.bind (run row27924Orientation.signs 4 0x8471437581735471)) = box27924_15_gram69_run0 := by decide +kernel

private theorem box27924_15_gram69_run : box27924_15_gram61_right.bind (run row27924Orientation.signs 4 0x8471437581735471) = box27924_15_gram69_run0 :=
  box27924_15_gram69_run0_eq

private def box27924_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram69_run0 0 0 3 7 (75444393986217) false).map Grid.toRows)
private def box27924_15_gram69_left : Option (Grid 12) := box27924_15_gram69_leftRows.map Grid.ofRows
private theorem box27924_15_gram69_left_eq : splitChild? row27924Orientation.signs box27924_15_gram69_run0 0 0 3 7 (75444393986217) false = box27924_15_gram69_left := by decide +kernel

private def box27924_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram69_run0 0 0 3 7 (75444393986217) true).map Grid.toRows)
private def box27924_15_gram69_right : Option (Grid 12) := box27924_15_gram69_rightRows.map Grid.ofRows
private theorem box27924_15_gram69_right_eq : splitChild? row27924Orientation.signs box27924_15_gram69_run0 0 0 3 7 (75444393986217) true = box27924_15_gram69_right := by decide +kernel

private def box27924_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram69_left.bind (run row27924Orientation.signs 32 0x321021a932b7a2b6b2a692a5a174ba53ba62a352a791a2812190a2b6b2a692a5a395a574a174ba53a352a891a791a781a281a395a574a174a791a784a184a1749573b273927382735273917321739073b753a791847153413270a18497839173817343717031))).map Grid.toRows)
private def box27924_15_gram70_run0 : Option (Grid 12) := box27924_15_gram70_run0Rows.map Grid.ofRows
private theorem box27924_15_gram70_run0_eq : (box27924_15_gram69_left.bind (run row27924Orientation.signs 32 0x321021a932b7a2b6b2a692a5a174ba53ba62a352a791a2812190a2b6b2a692a5a395a574a174ba53a352a891a791a781a281a395a574a174a791a784a184a1749573b273927382735273917321739073b753a791847153413270a18497839173817343717031)) = box27924_15_gram70_run0 := by decide +kernel

private def box27924_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram70_run0.bind (run row27924Orientation.signs 19 0x321021a932b7a2b6b2a692a5a174ba53ba62a352a791a2812190a2b6b2a692a5a395a574a174))).map Grid.toRows)
private def box27924_15_gram70_run32 : Option (Grid 12) := box27924_15_gram70_run32Rows.map Grid.ofRows
private theorem box27924_15_gram70_run32_eq : (box27924_15_gram70_run0.bind (run row27924Orientation.signs 19 0x321021a932b7a2b6b2a692a5a174ba53ba62a352a791a2812190a2b6b2a692a5a395a574a174)) = box27924_15_gram70_run32 := by decide +kernel

private theorem box27924_15_gram70_run : box27924_15_gram69_left.bind (run row27924Orientation.signs 51 0x321021a932b7a2b6b2a692a5a174ba53ba62a352a791a2812190a2b6b2a692a5a395a574a174ba53a352a891a791a781a281a395a574a174a791a784a184a1749573b273927382735273917321739073b753a791847153413270a18497839173817343717031) = box27924_15_gram70_run32 :=
  run_from_eq row27924Orientation.signs 32 19 0x321021a932b7a2b6b2a692a5a174ba53ba62a352a791a2812190a2b6b2a692a5a395a574a174ba53a352a891a791a781a281a395a574a174a791a784a184a1749573b273927382735273917321739073b753a791847153413270a18497839173817343717031 box27924_15_gram70_run0_eq (box27924_15_gram70_run32_eq)

def box27924_15_gram70 : Tree 12 := .close 51 0x321021a932b7a2b6b2a692a5a174ba53ba62a352a791a2812190a2b6b2a692a5a395a574a174ba53a352a891a791a781a281a395a574a174a791a784a184a1749573b273927382735273917321739073b753a791847153413270a18497839173817343717031
private theorem box27924_15_gram70_checked : box27924_15_gram70.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram70_run (by decide +kernel)

private def box27924_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram69_right.bind (run row27924Orientation.signs 32 0x329792a5a395a574a174a072a891a791a781a174a791b397a174b753a791a2812190b397a174b753a891a791b39792a5a574a174b753a791a781a281a174a791b3975287a184a174957385739273827391739073b753a7918471534132702130b397a184978391738173b7535371437132717031))).map Grid.toRows)
private def box27924_15_gram71_run0 : Option (Grid 12) := box27924_15_gram71_run0Rows.map Grid.ofRows
private theorem box27924_15_gram71_run0_eq : (box27924_15_gram69_right.bind (run row27924Orientation.signs 32 0x329792a5a395a574a174a072a891a791a781a174a791b397a174b753a791a2812190b397a174b753a891a791b39792a5a574a174b753a791a781a281a174a791b3975287a184a174957385739273827391739073b753a7918471534132702130b397a184978391738173b7535371437132717031)) = box27924_15_gram71_run0 := by decide +kernel

private def box27924_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram71_run0.bind (run row27924Orientation.signs 26 0x329792a5a395a574a174a072a891a791a781a174a791b397a174b753a791a2812190b397a174b753a891a791b39792a5a574a174))).map Grid.toRows)
private def box27924_15_gram71_run32 : Option (Grid 12) := box27924_15_gram71_run32Rows.map Grid.ofRows
private theorem box27924_15_gram71_run32_eq : (box27924_15_gram71_run0.bind (run row27924Orientation.signs 26 0x329792a5a395a574a174a072a891a791a781a174a791b397a174b753a791a2812190b397a174b753a891a791b39792a5a574a174)) = box27924_15_gram71_run32 := by decide +kernel

private theorem box27924_15_gram71_run : box27924_15_gram69_right.bind (run row27924Orientation.signs 58 0x329792a5a395a574a174a072a891a791a781a174a791b397a174b753a791a2812190b397a174b753a891a791b39792a5a574a174b753a791a781a281a174a791b3975287a184a174957385739273827391739073b753a7918471534132702130b397a184978391738173b7535371437132717031) = box27924_15_gram71_run32 :=
  run_from_eq row27924Orientation.signs 32 26 0x329792a5a395a574a174a072a891a791a781a174a791b397a174b753a791a2812190b397a174b753a891a791b39792a5a574a174b753a791a781a281a174a791b3975287a184a174957385739273827391739073b753a7918471534132702130b397a184978391738173b7535371437132717031 box27924_15_gram71_run0_eq (box27924_15_gram71_run32_eq)

private def box27924_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram71_run32 0 0 1 7 (-76400619126866) false).map Grid.toRows)
private def box27924_15_gram71_left : Option (Grid 12) := box27924_15_gram71_leftRows.map Grid.ofRows
private theorem box27924_15_gram71_left_eq : splitChild? row27924Orientation.signs box27924_15_gram71_run32 0 0 1 7 (-76400619126866) false = box27924_15_gram71_left := by decide +kernel

private def box27924_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram71_run32 0 0 1 7 (-76400619126866) true).map Grid.toRows)
private def box27924_15_gram71_right : Option (Grid 12) := box27924_15_gram71_rightRows.map Grid.ofRows
private theorem box27924_15_gram71_right_eq : splitChild? row27924Orientation.signs box27924_15_gram71_run32 0 0 1 7 (-76400619126866) true = box27924_15_gram71_right := by decide +kernel

private def box27924_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram71_left.bind (run row27924Orientation.signs 13 0x321021a9a2b692a5a174b2739173ba53b753a352537152713271))).map Grid.toRows)
private def box27924_15_gram72_run0 : Option (Grid 12) := box27924_15_gram72_run0Rows.map Grid.ofRows
private theorem box27924_15_gram72_run0_eq : (box27924_15_gram71_left.bind (run row27924Orientation.signs 13 0x321021a9a2b692a5a174b2739173ba53b753a352537152713271)) = box27924_15_gram72_run0 := by decide +kernel

private theorem box27924_15_gram72_run : box27924_15_gram71_left.bind (run row27924Orientation.signs 13 0x321021a9a2b692a5a174b2739173ba53b753a352537152713271) = box27924_15_gram72_run0 :=
  box27924_15_gram72_run0_eq

def box27924_15_gram72 : Tree 12 := .close 13 0x321021a9a2b692a5a174b2739173ba53b753a352537152713271
private theorem box27924_15_gram72_checked : box27924_15_gram72.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram72_run (by decide +kernel)

private def box27924_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram71_right.bind (run row27924Orientation.signs 27 0x907292a1a19021909270a2b692a5a574a1749573b27391739073ba53b753a072a352a791a091a781a281547153718271527170312190))).map Grid.toRows)
private def box27924_15_gram73_run0 : Option (Grid 12) := box27924_15_gram73_run0Rows.map Grid.ofRows
private theorem box27924_15_gram73_run0_eq : (box27924_15_gram71_right.bind (run row27924Orientation.signs 27 0x907292a1a19021909270a2b692a5a574a1749573b27391739073ba53b753a072a352a791a091a781a281547153718271527170312190)) = box27924_15_gram73_run0 := by decide +kernel

private theorem box27924_15_gram73_run : box27924_15_gram71_right.bind (run row27924Orientation.signs 27 0x907292a1a19021909270a2b692a5a574a1749573b27391739073ba53b753a072a352a791a091a781a281547153718271527170312190) = box27924_15_gram73_run0 :=
  box27924_15_gram73_run0_eq

def box27924_15_gram73 : Tree 12 := .close 27 0x907292a1a19021909270a2b692a5a574a1749573b27391739073ba53b753a072a352a791a091a781a281547153718271527170312190
private theorem box27924_15_gram73_checked : box27924_15_gram73.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram73_run (by decide +kernel)

def box27924_15_gram71 : Tree 12 := .split 58 0x329792a5a395a574a174a072a891a791a781a174a791b397a174b753a791a2812190b397a174b753a891a791b39792a5a574a174b753a791a781a281a174a791b3975287a184a174957385739273827391739073b753a7918471534132702130b397a184978391738173b7535371437132717031 1 7 (-76400619126866) box27924_15_gram72 box27924_15_gram73
private theorem box27924_15_gram71_checked : box27924_15_gram71.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram71_run box27924_15_gram71_left_eq box27924_15_gram71_right_eq box27924_15_gram72_checked box27924_15_gram73_checked

def box27924_15_gram69 : Tree 12 := .split 4 0x8471437581735471 3 7 (75444393986217) box27924_15_gram70 box27924_15_gram71
private theorem box27924_15_gram69_checked : box27924_15_gram69.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram69_run box27924_15_gram69_left_eq box27924_15_gram69_right_eq box27924_15_gram70_checked box27924_15_gram71_checked

def box27924_15_gram61 : Tree 12 := .split 3 0x859792879783 1 7 (-81569979923895) box27924_15_gram62 box27924_15_gram69
theorem box27924_15_gram61_checked : box27924_15_gram61.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram61_run box27924_15_gram61_left_eq box27924_15_gram61_right_eq box27924_15_gram62_checked box27924_15_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
