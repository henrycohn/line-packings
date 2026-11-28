module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.Bounds

/-! # Gram checks for row 22706 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22706_10_gram10_run : box22706_10_gram6_right.bind (run row22706Orientation.signs 0 0x0) = box22706_10_gram6_right :=
  run_from_zero row22706Orientation.signs 0 box22706_10_gram6_right

private def box22706_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram6_right 0 0 4 5 (83887701218914) false).map Grid.toRows)
private def box22706_10_gram10_left : Option (Grid 12) := box22706_10_gram10_leftRows.map Grid.ofRows
private theorem box22706_10_gram10_left_eq : splitChild? row22706Orientation.signs box22706_10_gram6_right 0 0 4 5 (83887701218914) false = box22706_10_gram10_left := by decide +kernel

private def box22706_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram6_right 0 0 4 5 (83887701218914) true).map Grid.toRows)
private def box22706_10_gram10_right : Option (Grid 12) := box22706_10_gram10_rightRows.map Grid.ofRows
private theorem box22706_10_gram10_right_eq : splitChild? row22706Orientation.signs box22706_10_gram6_right 0 0 4 5 (83887701218914) true = box22706_10_gram10_right := by decide +kernel

private def box22706_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram10_left.bind (run row22706Orientation.signs 8 0xa940a640a051a3416490a15443514051))).map Grid.toRows)
private def box22706_10_gram11_run0 : Option (Grid 12) := box22706_10_gram11_run0Rows.map Grid.ofRows
private theorem box22706_10_gram11_run0_eq : (box22706_10_gram10_left.bind (run row22706Orientation.signs 8 0xa940a640a051a3416490a15443514051)) = box22706_10_gram11_run0 := by decide +kernel

private theorem box22706_10_gram11_run : box22706_10_gram10_left.bind (run row22706Orientation.signs 8 0xa940a640a051a3416490a15443514051) = box22706_10_gram11_run0 :=
  box22706_10_gram11_run0_eq

private def box22706_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram11_run0 0 0 0 5 (198249703637799) false).map Grid.toRows)
private def box22706_10_gram11_left : Option (Grid 12) := box22706_10_gram11_leftRows.map Grid.ofRows
private theorem box22706_10_gram11_left_eq : splitChild? row22706Orientation.signs box22706_10_gram11_run0 0 0 0 5 (198249703637799) false = box22706_10_gram11_left := by decide +kernel

private def box22706_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram11_run0 0 0 0 5 (198249703637799) true).map Grid.toRows)
private def box22706_10_gram11_right : Option (Grid 12) := box22706_10_gram11_rightRows.map Grid.ofRows
private theorem box22706_10_gram11_right_eq : splitChild? row22706Orientation.signs box22706_10_gram11_run0 0 0 0 5 (198249703637799) true = box22706_10_gram11_right := by decide +kernel

private def box22706_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram11_left.bind (run row22706Orientation.signs 32 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2b1a2956263526052a832a7327532b7818271b761a34140316490a9406540b296439571a47354915492a390a36193b9a2b3a2b1a2956232a06490a9409540b29692a390a3a253b9a2956263526052a7327532a341a94065403210b2a692a390a3a2539143615260527642a35173514351a0518051405142503250215065405310))).map Grid.toRows)
private def box22706_10_gram12_run0 : Option (Grid 12) := box22706_10_gram12_run0Rows.map Grid.ofRows
private theorem box22706_10_gram12_run0_eq : (box22706_10_gram11_left.bind (run row22706Orientation.signs 32 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2b1a2956263526052a832a7327532b7818271b761a34140316490a9406540b296439571a47354915492a390a36193b9a2b3a2b1a2956232a06490a9409540b29692a390a3a253b9a2956263526052a7327532a341a94065403210b2a692a390a3a2539143615260527642a35173514351a0518051405142503250215065405310)) = box22706_10_gram12_run0 := by decide +kernel

private def box22706_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram12_run0.bind (run row22706Orientation.signs 32 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2b1a2956263526052a832a7327532b7818271b761a34140316490a9406540b296439571a47354915492a390a36193b9a2b3a2b1a2956232a06490a9409540b296))).map Grid.toRows)
private def box22706_10_gram12_run32 : Option (Grid 12) := box22706_10_gram12_run32Rows.map Grid.ofRows
private theorem box22706_10_gram12_run32_eq : (box22706_10_gram12_run0.bind (run row22706Orientation.signs 32 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2b1a2956263526052a832a7327532b7818271b761a34140316490a9406540b296439571a47354915492a390a36193b9a2b3a2b1a2956232a06490a9409540b296)) = box22706_10_gram12_run32 := by decide +kernel

private def box22706_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram12_run32.bind (run row22706Orientation.signs 32 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2))).map Grid.toRows)
private def box22706_10_gram12_run64 : Option (Grid 12) := box22706_10_gram12_run64Rows.map Grid.ofRows
private theorem box22706_10_gram12_run64_eq : (box22706_10_gram12_run32.bind (run row22706Orientation.signs 32 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2)) = box22706_10_gram12_run64 := by decide +kernel

private def box22706_10_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram12_run64.bind (run row22706Orientation.signs 7 0xb576b574b5647654753276b1b781))).map Grid.toRows)
private def box22706_10_gram12_run96 : Option (Grid 12) := box22706_10_gram12_run96Rows.map Grid.ofRows
private theorem box22706_10_gram12_run96_eq : (box22706_10_gram12_run64.bind (run row22706Orientation.signs 7 0xb576b574b5647654753276b1b781)) = box22706_10_gram12_run96 := by decide +kernel

private theorem box22706_10_gram12_run : box22706_10_gram11_left.bind (run row22706Orientation.signs 103 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2b1a2956263526052a832a7327532b7818271b761a34140316490a9406540b296439571a47354915492a390a36193b9a2b3a2b1a2956232a06490a9409540b29692a390a3a253b9a2956263526052a7327532a341a94065403210b2a692a390a3a2539143615260527642a35173514351a0518051405142503250215065405310) = box22706_10_gram12_run96 :=
  run_from_eq row22706Orientation.signs 32 71 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2b1a2956263526052a832a7327532b7818271b761a34140316490a9406540b296439571a47354915492a390a36193b9a2b3a2b1a2956232a06490a9409540b29692a390a3a253b9a2956263526052a7327532a341a94065403210b2a692a390a3a2539143615260527642a35173514351a0518051405142503250215065405310 box22706_10_gram12_run0_eq (run_from_eq row22706Orientation.signs 32 39 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2b1a2956263526052a832a7327532b7818271b761a34140316490a9406540b296439571a47354915492a390a36193b9a2b3a2b1a2956232a06490a9409540b296 box22706_10_gram12_run32_eq (run_from_eq row22706Orientation.signs 32 7 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2 box22706_10_gram12_run64_eq (box22706_10_gram12_run96_eq)))

def box22706_10_gram12 : Tree 12 := .close 103 0xb576b574b5647654753276b1b781b4a06490b46073b890a3b083b5a2b3a2b1a2b0a280726052b761a34140316490a940654082bab296439571a470a4a754765492a390a36193b083a2539143b9a2b1a2956263526052a832a7327532b7818271b761a34140316490a9406540b296439571a47354915492a390a36193b9a2b3a2b1a2956232a06490a9409540b29692a390a3a253b9a2956263526052a7327532a341a94065403210b2a692a390a3a2539143615260527642a35173514351a0518051405142503250215065405310
private theorem box22706_10_gram12_checked : box22706_10_gram12.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box22706_10_gram12_run (by decide +kernel)

private def box22706_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram11_right.bind (run row22706Orientation.signs 28 0xb29692a3b9a23210b296a2532153b9a2a9403210b296b9a292a390a3a25321538032a341a9403210b2a6a253a3514351a051405121505310))).map Grid.toRows)
private def box22706_10_gram13_run0 : Option (Grid 12) := box22706_10_gram13_run0Rows.map Grid.ofRows
private theorem box22706_10_gram13_run0_eq : (box22706_10_gram11_right.bind (run row22706Orientation.signs 28 0xb29692a3b9a23210b296a2532153b9a2a9403210b296b9a292a390a3a25321538032a341a9403210b2a6a253a3514351a051405121505310)) = box22706_10_gram13_run0 := by decide +kernel

private theorem box22706_10_gram13_run : box22706_10_gram11_right.bind (run row22706Orientation.signs 28 0xb29692a3b9a23210b296a2532153b9a2a9403210b296b9a292a390a3a25321538032a341a9403210b2a6a253a3514351a051405121505310) = box22706_10_gram13_run0 :=
  box22706_10_gram13_run0_eq

private def box22706_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram13_run0 0 0 4 5 (78358749137057) false).map Grid.toRows)
private def box22706_10_gram13_left : Option (Grid 12) := box22706_10_gram13_leftRows.map Grid.ofRows
private theorem box22706_10_gram13_left_eq : splitChild? row22706Orientation.signs box22706_10_gram13_run0 0 0 4 5 (78358749137057) false = box22706_10_gram13_left := by decide +kernel

private def box22706_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram13_run0 0 0 4 5 (78358749137057) true).map Grid.toRows)
private def box22706_10_gram13_right : Option (Grid 12) := box22706_10_gram13_rightRows.map Grid.ofRows
private theorem box22706_10_gram13_right_eq : splitChild? row22706Orientation.signs box22706_10_gram13_run0 0 0 4 5 (78358749137057) true = box22706_10_gram13_right := by decide +kernel

private def box22706_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram13_left.bind (run row22706Orientation.signs 32 0xb064b4a3b083a3b2b3a2b382b4728072b7818271a341b721b4a06490b46082bab296439571a4a75492a390a3a2534253b9a2b1a2b0a295626052a832a732753232a0a9406540b29692a390a3b083a253b9a2b3a28271a051a34132a0a940b29671a470a4a754a354a154a0549043b9a243514051))).map Grid.toRows)
private def box22706_10_gram14_run0 : Option (Grid 12) := box22706_10_gram14_run0Rows.map Grid.ofRows
private theorem box22706_10_gram14_run0_eq : (box22706_10_gram13_left.bind (run row22706Orientation.signs 32 0xb064b4a3b083a3b2b3a2b382b4728072b7818271a341b721b4a06490b46082bab296439571a4a75492a390a3a2534253b9a2b1a2b0a295626052a832a732753232a0a9406540b29692a390a3b083a253b9a2b3a28271a051a34132a0a940b29671a470a4a754a354a154a0549043b9a243514051)) = box22706_10_gram14_run0 := by decide +kernel

private def box22706_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram14_run0.bind (run row22706Orientation.signs 26 0xb064b4a3b083a3b2b3a2b382b4728072b7818271a341b721b4a06490b46082bab296439571a4a75492a390a3a2534253b9a2b1a2))).map Grid.toRows)
private def box22706_10_gram14_run32 : Option (Grid 12) := box22706_10_gram14_run32Rows.map Grid.ofRows
private theorem box22706_10_gram14_run32_eq : (box22706_10_gram14_run0.bind (run row22706Orientation.signs 26 0xb064b4a3b083a3b2b3a2b382b4728072b7818271a341b721b4a06490b46082bab296439571a4a75492a390a3a2534253b9a2b1a2)) = box22706_10_gram14_run32 := by decide +kernel

private theorem box22706_10_gram14_run : box22706_10_gram13_left.bind (run row22706Orientation.signs 58 0xb064b4a3b083a3b2b3a2b382b4728072b7818271a341b721b4a06490b46082bab296439571a4a75492a390a3a2534253b9a2b1a2b0a295626052a832a732753232a0a9406540b29692a390a3b083a253b9a2b3a28271a051a34132a0a940b29671a470a4a754a354a154a0549043b9a243514051) = box22706_10_gram14_run32 :=
  run_from_eq row22706Orientation.signs 32 26 0xb064b4a3b083a3b2b3a2b382b4728072b7818271a341b721b4a06490b46082bab296439571a4a75492a390a3a2534253b9a2b1a2b0a295626052a832a732753232a0a9406540b29692a390a3b083a253b9a2b3a28271a051a34132a0a940b29671a470a4a754a354a154a0549043b9a243514051 box22706_10_gram14_run0_eq (box22706_10_gram14_run32_eq)

def box22706_10_gram14 : Tree 12 := .close 58 0xb064b4a3b083a3b2b3a2b382b4728072b7818271a341b721b4a06490b46082bab296439571a4a75492a390a3a2534253b9a2b1a2b0a295626052a832a732753232a0a9406540b29692a390a3b083a253b9a2b3a28271a051a34132a0a940b29671a470a4a754a354a154a0549043b9a243514051
private theorem box22706_10_gram14_checked : box22706_10_gram14.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box22706_10_gram14_run (by decide +kernel)

private def box22706_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram13_right.bind (run row22706Orientation.signs 29 0x521021b8b29692a3a253b9a2b1a232a0a940b29692a390a3a2532153b9a28271a051a34132a0a940b29671a4a754a154a0549043b9a243514051))).map Grid.toRows)
private def box22706_10_gram15_run0 : Option (Grid 12) := box22706_10_gram15_run0Rows.map Grid.ofRows
private theorem box22706_10_gram15_run0_eq : (box22706_10_gram13_right.bind (run row22706Orientation.signs 29 0x521021b8b29692a3a253b9a2b1a232a0a940b29692a390a3a2532153b9a28271a051a34132a0a940b29671a4a754a154a0549043b9a243514051)) = box22706_10_gram15_run0 := by decide +kernel

private theorem box22706_10_gram15_run : box22706_10_gram13_right.bind (run row22706Orientation.signs 29 0x521021b8b29692a3a253b9a2b1a232a0a940b29692a390a3a2532153b9a28271a051a34132a0a940b29671a4a754a154a0549043b9a243514051) = box22706_10_gram15_run0 :=
  box22706_10_gram15_run0_eq

def box22706_10_gram15 : Tree 12 := .close 29 0x521021b8b29692a3a253b9a2b1a232a0a940b29692a390a3a2532153b9a28271a051a34132a0a940b29671a4a754a154a0549043b9a243514051
private theorem box22706_10_gram15_checked : box22706_10_gram15.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box22706_10_gram15_run (by decide +kernel)

def box22706_10_gram13 : Tree 12 := .split 28 0xb29692a3b9a23210b296a2532153b9a2a9403210b296b9a292a390a3a25321538032a341a9403210b2a6a253a3514351a051405121505310 4 5 (78358749137057) box22706_10_gram14 box22706_10_gram15
private theorem box22706_10_gram13_checked : box22706_10_gram13.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box22706_10_gram13_run box22706_10_gram13_left_eq box22706_10_gram13_right_eq box22706_10_gram14_checked box22706_10_gram15_checked

def box22706_10_gram11 : Tree 12 := .split 8 0xa940a640a051a3416490a15443514051 0 5 (198249703637799) box22706_10_gram12 box22706_10_gram13
private theorem box22706_10_gram11_checked : box22706_10_gram11.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box22706_10_gram11_run box22706_10_gram11_left_eq box22706_10_gram11_right_eq box22706_10_gram12_checked box22706_10_gram13_checked

private def box22706_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram10_right.bind (run row22706Orientation.signs 6 0xa051a3416490a15443514051))).map Grid.toRows)
private def box22706_10_gram16_run0 : Option (Grid 12) := box22706_10_gram16_run0Rows.map Grid.ofRows
private theorem box22706_10_gram16_run0_eq : (box22706_10_gram10_right.bind (run row22706Orientation.signs 6 0xa051a3416490a15443514051)) = box22706_10_gram16_run0 := by decide +kernel

private theorem box22706_10_gram16_run : box22706_10_gram10_right.bind (run row22706Orientation.signs 6 0xa051a3416490a15443514051) = box22706_10_gram16_run0 :=
  box22706_10_gram16_run0_eq

private def box22706_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram16_run0 0 0 0 5 (198249703637799) false).map Grid.toRows)
private def box22706_10_gram16_left : Option (Grid 12) := box22706_10_gram16_leftRows.map Grid.ofRows
private theorem box22706_10_gram16_left_eq : splitChild? row22706Orientation.signs box22706_10_gram16_run0 0 0 0 5 (198249703637799) false = box22706_10_gram16_left := by decide +kernel

private def box22706_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram16_run0 0 0 0 5 (198249703637799) true).map Grid.toRows)
private def box22706_10_gram16_right : Option (Grid 12) := box22706_10_gram16_rightRows.map Grid.ofRows
private theorem box22706_10_gram16_right_eq : splitChild? row22706Orientation.signs box22706_10_gram16_run0 0 0 0 5 (198249703637799) true = box22706_10_gram16_right := by decide +kernel

private def box22706_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram16_left.bind (run row22706Orientation.signs 32 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b9a2b3a26052b4a064906540b296b083b9a2b3a2b0a26052b296b083b9a2b3a2b29692a3a253b9a2956280328271a34192a0a9403210b2a671a4a75492a3a2537532a35173514351a0514051853132502150a64065405310))).map Grid.toRows)
private def box22706_10_gram17_run0 : Option (Grid 12) := box22706_10_gram17_run0Rows.map Grid.ofRows
private theorem box22706_10_gram17_run0_eq : (box22706_10_gram16_left.bind (run row22706Orientation.signs 32 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b9a2b3a26052b4a064906540b296b083b9a2b3a2b0a26052b296b083b9a2b3a2b29692a3a253b9a2956280328271a34192a0a9403210b2a671a4a75492a3a2537532a35173514351a0514051853132502150a64065405310)) = box22706_10_gram17_run0 := by decide +kernel

private def box22706_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram17_run0.bind (run row22706Orientation.signs 32 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b9a2b3a26052b4a064906540b296b083b9a2b3a2b0a26052))).map Grid.toRows)
private def box22706_10_gram17_run32 : Option (Grid 12) := box22706_10_gram17_run32Rows.map Grid.ofRows
private theorem box22706_10_gram17_run32_eq : (box22706_10_gram17_run0.bind (run row22706Orientation.signs 32 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b9a2b3a26052b4a064906540b296b083b9a2b3a2b0a26052)) = box22706_10_gram17_run32 := by decide +kernel

private def box22706_10_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram17_run32.bind (run row22706Orientation.signs 32 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0))).map Grid.toRows)
private def box22706_10_gram17_run64 : Option (Grid 12) := box22706_10_gram17_run64Rows.map Grid.ofRows
private theorem box22706_10_gram17_run64_eq : (box22706_10_gram17_run32.bind (run row22706Orientation.signs 32 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0)) = box22706_10_gram17_run64 := by decide +kernel

private def box22706_10_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram17_run64.bind (run row22706Orientation.signs 1 0xb296))).map Grid.toRows)
private def box22706_10_gram17_run96 : Option (Grid 12) := box22706_10_gram17_run96Rows.map Grid.ofRows
private theorem box22706_10_gram17_run96_eq : (box22706_10_gram17_run64.bind (run row22706Orientation.signs 1 0xb296)) = box22706_10_gram17_run96 := by decide +kernel

private theorem box22706_10_gram17_run : box22706_10_gram16_left.bind (run row22706Orientation.signs 97 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b9a2b3a26052b4a064906540b296b083b9a2b3a2b0a26052b296b083b9a2b3a2b29692a3a253b9a2956280328271a34192a0a9403210b2a671a4a75492a3a2537532a35173514351a0514051853132502150a64065405310) = box22706_10_gram17_run96 :=
  run_from_eq row22706Orientation.signs 32 65 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b9a2b3a26052b4a064906540b296b083b9a2b3a2b0a26052b296b083b9a2b3a2b29692a3a253b9a2956280328271a34192a0a9403210b2a671a4a75492a3a2537532a35173514351a0514051853132502150a64065405310 box22706_10_gram17_run0_eq (run_from_eq row22706Orientation.signs 32 33 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b9a2b3a26052b4a064906540b296b083b9a2b3a2b0a26052 box22706_10_gram17_run32_eq (run_from_eq row22706Orientation.signs 32 1 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0 box22706_10_gram17_run64_eq (box22706_10_gram17_run96_eq)))

private def box22706_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram17_run96 0 0 4 5 (89416653300771) false).map Grid.toRows)
private def box22706_10_gram17_left : Option (Grid 12) := box22706_10_gram17_leftRows.map Grid.ofRows
private theorem box22706_10_gram17_left_eq : splitChild? row22706Orientation.signs box22706_10_gram17_run96 0 0 4 5 (89416653300771) false = box22706_10_gram17_left := by decide +kernel

private def box22706_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram17_run96 0 0 4 5 (89416653300771) true).map Grid.toRows)
private def box22706_10_gram17_right : Option (Grid 12) := box22706_10_gram17_rightRows.map Grid.ofRows
private theorem box22706_10_gram17_right_eq : splitChild? row22706Orientation.signs box22706_10_gram17_run96 0 0 4 5 (89416653300771) true = box22706_10_gram17_right := by decide +kernel

private def box22706_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram17_left.bind (run row22706Orientation.signs 32 0xb576b78585b475b4b574b56476548453b47276428532753276b1b781b2718461b72132a0b4906490b960b94082bab29661a5735492a390a36193b083a253b3a2b1a2b0a263526052a832753286b182b1b7818271a051a341a6b0b4a032a04250b940a940a6406540b29661a571a4a754a3547354a1549154a0546193b0839143b3a2b1a2b0a26352605243514051a6b0b4a06490b940a6406540))).map Grid.toRows)
private def box22706_10_gram18_run0 : Option (Grid 12) := box22706_10_gram18_run0Rows.map Grid.ofRows
private theorem box22706_10_gram18_run0_eq : (box22706_10_gram17_left.bind (run row22706Orientation.signs 32 0xb576b78585b475b4b574b56476548453b47276428532753276b1b781b2718461b72132a0b4906490b960b94082bab29661a5735492a390a36193b083a253b3a2b1a2b0a263526052a832753286b182b1b7818271a051a341a6b0b4a032a04250b940a940a6406540b29661a571a4a754a3547354a1549154a0546193b0839143b3a2b1a2b0a26352605243514051a6b0b4a06490b940a6406540)) = box22706_10_gram18_run0 := by decide +kernel

private def box22706_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram18_run0.bind (run row22706Orientation.signs 32 0xb576b78585b475b4b574b56476548453b47276428532753276b1b781b2718461b72132a0b4906490b960b94082bab29661a5735492a390a36193b083a253b3a2b1a2b0a263526052a832753286b182b1b7818271a051a341a6b0))).map Grid.toRows)
private def box22706_10_gram18_run32 : Option (Grid 12) := box22706_10_gram18_run32Rows.map Grid.ofRows
private theorem box22706_10_gram18_run32_eq : (box22706_10_gram18_run0.bind (run row22706Orientation.signs 32 0xb576b78585b475b4b574b56476548453b47276428532753276b1b781b2718461b72132a0b4906490b960b94082bab29661a5735492a390a36193b083a253b3a2b1a2b0a263526052a832753286b182b1b7818271a051a341a6b0)) = box22706_10_gram18_run32 := by decide +kernel

private def box22706_10_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram18_run32.bind (run row22706Orientation.signs 13 0xb576b78585b475b4b574b56476548453b47276428532753276b1))).map Grid.toRows)
private def box22706_10_gram18_run64 : Option (Grid 12) := box22706_10_gram18_run64Rows.map Grid.ofRows
private theorem box22706_10_gram18_run64_eq : (box22706_10_gram18_run32.bind (run row22706Orientation.signs 13 0xb576b78585b475b4b574b56476548453b47276428532753276b1)) = box22706_10_gram18_run64 := by decide +kernel

private theorem box22706_10_gram18_run : box22706_10_gram17_left.bind (run row22706Orientation.signs 77 0xb576b78585b475b4b574b56476548453b47276428532753276b1b781b2718461b72132a0b4906490b960b94082bab29661a5735492a390a36193b083a253b3a2b1a2b0a263526052a832753286b182b1b7818271a051a341a6b0b4a032a04250b940a940a6406540b29661a571a4a754a3547354a1549154a0546193b0839143b3a2b1a2b0a26352605243514051a6b0b4a06490b940a6406540) = box22706_10_gram18_run64 :=
  run_from_eq row22706Orientation.signs 32 45 0xb576b78585b475b4b574b56476548453b47276428532753276b1b781b2718461b72132a0b4906490b960b94082bab29661a5735492a390a36193b083a253b3a2b1a2b0a263526052a832753286b182b1b7818271a051a341a6b0b4a032a04250b940a940a6406540b29661a571a4a754a3547354a1549154a0546193b0839143b3a2b1a2b0a26352605243514051a6b0b4a06490b940a6406540 box22706_10_gram18_run0_eq (run_from_eq row22706Orientation.signs 32 13 0xb576b78585b475b4b574b56476548453b47276428532753276b1b781b2718461b72132a0b4906490b960b94082bab29661a5735492a390a36193b083a253b3a2b1a2b0a263526052a832753286b182b1b7818271a051a341a6b0 box22706_10_gram18_run32_eq (box22706_10_gram18_run64_eq))

def box22706_10_gram18 : Tree 12 := .close 77 0xb576b78585b475b4b574b56476548453b47276428532753276b1b781b2718461b72132a0b4906490b960b94082bab29661a5735492a390a36193b083a253b3a2b1a2b0a263526052a832753286b182b1b7818271a051a341a6b0b4a032a04250b940a940a6406540b29661a571a4a754a3547354a1549154a0546193b0839143b3a2b1a2b0a26352605243514051a6b0b4a06490b940a6406540
private theorem box22706_10_gram18_checked : box22706_10_gram18.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box22706_10_gram18_run (by decide +kernel)

private def box22706_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram17_right.bind (run row22706Orientation.signs 16 0x32b8b29692a3a253b3a28271a341b9a032a0a94071a4a754a154a05443514051))).map Grid.toRows)
private def box22706_10_gram19_run0 : Option (Grid 12) := box22706_10_gram19_run0Rows.map Grid.ofRows
private theorem box22706_10_gram19_run0_eq : (box22706_10_gram17_right.bind (run row22706Orientation.signs 16 0x32b8b29692a3a253b3a28271a341b9a032a0a94071a4a754a154a05443514051)) = box22706_10_gram19_run0 := by decide +kernel

private theorem box22706_10_gram19_run : box22706_10_gram17_right.bind (run row22706Orientation.signs 16 0x32b8b29692a3a253b3a28271a341b9a032a0a94071a4a754a154a05443514051) = box22706_10_gram19_run0 :=
  box22706_10_gram19_run0_eq

def box22706_10_gram19 : Tree 12 := .close 16 0x32b8b29692a3a253b3a28271a341b9a032a0a94071a4a754a154a05443514051
private theorem box22706_10_gram19_checked : box22706_10_gram19.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box22706_10_gram19_run (by decide +kernel)

def box22706_10_gram17 : Tree 12 := .split 97 0xb296b083b3a2b0a26052b4a06490b9406540b296b083b3a2b0a26052b4a0b9406540b296b083b3a2b4a0b940b296b083b3a2b0a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b9a2b3a26052b4a064906540b296b083b9a2b3a2b0a26052b296b083b9a2b3a2b29692a3a253b9a2956280328271a34192a0a9403210b2a671a4a75492a3a2537532a35173514351a0514051853132502150a64065405310 4 5 (89416653300771) box22706_10_gram18 box22706_10_gram19
private theorem box22706_10_gram17_checked : box22706_10_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box22706_10_gram17_run box22706_10_gram17_left_eq box22706_10_gram17_right_eq box22706_10_gram18_checked box22706_10_gram19_checked

private def box22706_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram16_right.bind (run row22706Orientation.signs 21 0xb29692a3a253b9a23210b2a692a3a2532153a940a6403210a05460527532a35140513250215065405310))).map Grid.toRows)
private def box22706_10_gram20_run0 : Option (Grid 12) := box22706_10_gram20_run0Rows.map Grid.ofRows
private theorem box22706_10_gram20_run0_eq : (box22706_10_gram16_right.bind (run row22706Orientation.signs 21 0xb29692a3a253b9a23210b2a692a3a2532153a940a6403210a05460527532a35140513250215065405310)) = box22706_10_gram20_run0 := by decide +kernel

private theorem box22706_10_gram20_run : box22706_10_gram16_right.bind (run row22706Orientation.signs 21 0xb29692a3a253b9a23210b2a692a3a2532153a940a6403210a05460527532a35140513250215065405310) = box22706_10_gram20_run0 :=
  box22706_10_gram20_run0_eq

private def box22706_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram20_run0 0 0 4 5 (89416653300771) false).map Grid.toRows)
private def box22706_10_gram20_left : Option (Grid 12) := box22706_10_gram20_leftRows.map Grid.ofRows
private theorem box22706_10_gram20_left_eq : splitChild? row22706Orientation.signs box22706_10_gram20_run0 0 0 4 5 (89416653300771) false = box22706_10_gram20_left := by decide +kernel

private def box22706_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram20_run0 0 0 4 5 (89416653300771) true).map Grid.toRows)
private def box22706_10_gram20_right : Option (Grid 12) := box22706_10_gram20_rightRows.map Grid.ofRows
private theorem box22706_10_gram20_right_eq : splitChild? row22706Orientation.signs box22706_10_gram20_run0 0 0 4 5 (89416653300771) true = box22706_10_gram20_right := by decide +kernel

private def box22706_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram20_left.bind (run row22706Orientation.signs 32 0x21b8b29681b2b9a2b172b781b29692a3b9a2b1a232a0a940b29692a390a3a253b9a28271a051a34192a032a0a940b29671a4a754a354a154a0549043b9a243514051))).map Grid.toRows)
private def box22706_10_gram21_run0 : Option (Grid 12) := box22706_10_gram21_run0Rows.map Grid.ofRows
private theorem box22706_10_gram21_run0_eq : (box22706_10_gram20_left.bind (run row22706Orientation.signs 32 0x21b8b29681b2b9a2b172b781b29692a3b9a2b1a232a0a940b29692a390a3a253b9a28271a051a34192a032a0a940b29671a4a754a354a154a0549043b9a243514051)) = box22706_10_gram21_run0 := by decide +kernel

private def box22706_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram21_run0.bind (run row22706Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box22706_10_gram21_run32 : Option (Grid 12) := box22706_10_gram21_run32Rows.map Grid.ofRows
private theorem box22706_10_gram21_run32_eq : (box22706_10_gram21_run0.bind (run row22706Orientation.signs 1 0x21b8)) = box22706_10_gram21_run32 := by decide +kernel

private theorem box22706_10_gram21_run : box22706_10_gram20_left.bind (run row22706Orientation.signs 33 0x21b8b29681b2b9a2b172b781b29692a3b9a2b1a232a0a940b29692a390a3a253b9a28271a051a34192a032a0a940b29671a4a754a354a154a0549043b9a243514051) = box22706_10_gram21_run32 :=
  run_from_eq row22706Orientation.signs 32 1 0x21b8b29681b2b9a2b172b781b29692a3b9a2b1a232a0a940b29692a390a3a253b9a28271a051a34192a032a0a940b29671a4a754a354a154a0549043b9a243514051 box22706_10_gram21_run0_eq (box22706_10_gram21_run32_eq)

def box22706_10_gram21 : Tree 12 := .close 33 0x21b8b29681b2b9a2b172b781b29692a3b9a2b1a232a0a940b29692a390a3a253b9a28271a051a34192a032a0a940b29671a4a754a354a154a0549043b9a243514051
private theorem box22706_10_gram21_checked : box22706_10_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box22706_10_gram21_run (by decide +kernel)

private def box22706_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram20_right.bind (run row22706Orientation.signs 32 0x32b8b29692a3b9a2b3a232a0a94082bab29692a390a3b283a253b9a2b3a2a832827192a032a0a940b29692a390a3a253b9a2a351a05192a032a0a940b29671a4a754a154a0549043b9a243514051))).map Grid.toRows)
private def box22706_10_gram22_run0 : Option (Grid 12) := box22706_10_gram22_run0Rows.map Grid.ofRows
private theorem box22706_10_gram22_run0_eq : (box22706_10_gram20_right.bind (run row22706Orientation.signs 32 0x32b8b29692a3b9a2b3a232a0a94082bab29692a390a3b283a253b9a2b3a2a832827192a032a0a940b29692a390a3a253b9a2a351a05192a032a0a940b29671a4a754a154a0549043b9a243514051)) = box22706_10_gram22_run0 := by decide +kernel

private def box22706_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram22_run0.bind (run row22706Orientation.signs 7 0x32b8b29692a3b9a2b3a232a0a940))).map Grid.toRows)
private def box22706_10_gram22_run32 : Option (Grid 12) := box22706_10_gram22_run32Rows.map Grid.ofRows
private theorem box22706_10_gram22_run32_eq : (box22706_10_gram22_run0.bind (run row22706Orientation.signs 7 0x32b8b29692a3b9a2b3a232a0a940)) = box22706_10_gram22_run32 := by decide +kernel

private theorem box22706_10_gram22_run : box22706_10_gram20_right.bind (run row22706Orientation.signs 39 0x32b8b29692a3b9a2b3a232a0a94082bab29692a390a3b283a253b9a2b3a2a832827192a032a0a940b29692a390a3a253b9a2a351a05192a032a0a940b29671a4a754a154a0549043b9a243514051) = box22706_10_gram22_run32 :=
  run_from_eq row22706Orientation.signs 32 7 0x32b8b29692a3b9a2b3a232a0a94082bab29692a390a3b283a253b9a2b3a2a832827192a032a0a940b29692a390a3a253b9a2a351a05192a032a0a940b29671a4a754a154a0549043b9a243514051 box22706_10_gram22_run0_eq (box22706_10_gram22_run32_eq)

def box22706_10_gram22 : Tree 12 := .close 39 0x32b8b29692a3b9a2b3a232a0a94082bab29692a390a3b283a253b9a2b3a2a832827192a032a0a940b29692a390a3a253b9a2a351a05192a032a0a940b29671a4a754a154a0549043b9a243514051
private theorem box22706_10_gram22_checked : box22706_10_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box22706_10_gram22_run (by decide +kernel)

def box22706_10_gram20 : Tree 12 := .split 21 0xb29692a3a253b9a23210b2a692a3a2532153a940a6403210a05460527532a35140513250215065405310 4 5 (89416653300771) box22706_10_gram21 box22706_10_gram22
private theorem box22706_10_gram20_checked : box22706_10_gram20.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box22706_10_gram20_run box22706_10_gram20_left_eq box22706_10_gram20_right_eq box22706_10_gram21_checked box22706_10_gram22_checked

def box22706_10_gram16 : Tree 12 := .split 6 0xa051a3416490a15443514051 0 5 (198249703637799) box22706_10_gram17 box22706_10_gram20
private theorem box22706_10_gram16_checked : box22706_10_gram16.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box22706_10_gram16_run box22706_10_gram16_left_eq box22706_10_gram16_right_eq box22706_10_gram17_checked box22706_10_gram20_checked

def box22706_10_gram10 : Tree 12 := .split 0 0x0 4 5 (83887701218914) box22706_10_gram11 box22706_10_gram16
theorem box22706_10_gram10_checked : box22706_10_gram10.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box22706_10_gram10_run box22706_10_gram10_left_eq box22706_10_gram10_right_eq box22706_10_gram11_checked box22706_10_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
