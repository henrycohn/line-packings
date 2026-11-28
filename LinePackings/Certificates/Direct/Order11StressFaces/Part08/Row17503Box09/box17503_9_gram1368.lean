module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1352_right.bind (run row17503Orientation.signs 4 0x9183938191838431))).map Grid.toRows)
private def box17503_9_gram1368_run0 : Option (Grid 11) := box17503_9_gram1368_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1368_run0_eq : (box17503_9_gram1352_right.bind (run row17503Orientation.signs 4 0x9183938191838431)) = box17503_9_gram1368_run0 := by decide +kernel

private theorem box17503_9_gram1368_run : box17503_9_gram1352_right.bind (run row17503Orientation.signs 4 0x9183938191838431) = box17503_9_gram1368_run0 :=
  box17503_9_gram1368_run0_eq

private def box17503_9_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1368_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1368_left : Option (Grid 11) := box17503_9_gram1368_leftRows.map Grid.ofRows
private theorem box17503_9_gram1368_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1368_run0 0 0 1 10 (135645544046627) false = box17503_9_gram1368_left := by decide +kernel

private def box17503_9_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1368_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1368_right : Option (Grid 11) := box17503_9_gram1368_rightRows.map Grid.ofRows
private theorem box17503_9_gram1368_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1368_run0 0 0 1 10 (135645544046627) true = box17503_9_gram1368_right := by decide +kernel

private def box17503_9_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1368_left.bind (run row17503Orientation.signs 4 0xa941903191839381))).map Grid.toRows)
private def box17503_9_gram1369_run0 : Option (Grid 11) := box17503_9_gram1369_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1369_run0_eq : (box17503_9_gram1368_left.bind (run row17503Orientation.signs 4 0xa941903191839381)) = box17503_9_gram1369_run0 := by decide +kernel

private theorem box17503_9_gram1369_run : box17503_9_gram1368_left.bind (run row17503Orientation.signs 4 0xa941903191839381) = box17503_9_gram1369_run0 :=
  box17503_9_gram1369_run0_eq

private def box17503_9_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1369_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1369_left : Option (Grid 11) := box17503_9_gram1369_leftRows.map Grid.ofRows
private theorem box17503_9_gram1369_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1369_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1369_left := by decide +kernel

private def box17503_9_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1369_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1369_right : Option (Grid 11) := box17503_9_gram1369_rightRows.map Grid.ofRows
private theorem box17503_9_gram1369_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1369_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1369_right := by decide +kernel

private def box17503_9_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1369_left.bind (run row17503Orientation.signs 5 0x74a1745175a154a151a8))).map Grid.toRows)
private def box17503_9_gram1370_run0 : Option (Grid 11) := box17503_9_gram1370_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1370_run0_eq : (box17503_9_gram1369_left.bind (run row17503Orientation.signs 5 0x74a1745175a154a151a8)) = box17503_9_gram1370_run0 := by decide +kernel

private theorem box17503_9_gram1370_run : box17503_9_gram1369_left.bind (run row17503Orientation.signs 5 0x74a1745175a154a151a8) = box17503_9_gram1370_run0 :=
  box17503_9_gram1370_run0_eq

private def box17503_9_gram1370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1370_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1370_left : Option (Grid 11) := box17503_9_gram1370_leftRows.map Grid.ofRows
private theorem box17503_9_gram1370_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1370_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1370_left := by decide +kernel

private def box17503_9_gram1370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1370_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1370_right : Option (Grid 11) := box17503_9_gram1370_rightRows.map Grid.ofRows
private theorem box17503_9_gram1370_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1370_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1370_right := by decide +kernel

private def box17503_9_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1370_left.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a143814081a251a94193a853a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1371_run0 : Option (Grid 11) := box17503_9_gram1371_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1371_run0_eq : (box17503_9_gram1370_left.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a143814081a251a94193a853a851a850a89184918384a1a3819381a0818031)) = box17503_9_gram1371_run0 := by decide +kernel

private def box17503_9_gram1371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1371_run0.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a143814081a251a94193a853a851a8))).map Grid.toRows)
private def box17503_9_gram1371_run8 : Option (Grid 11) := box17503_9_gram1371_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1371_run8_eq : (box17503_9_gram1371_run0.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a143814081a251a94193a853a851a8)) = box17503_9_gram1371_run8 := by decide +kernel

private def box17503_9_gram1371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1371_run8.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a1))).map Grid.toRows)
private def box17503_9_gram1371_run16 : Option (Grid 11) := box17503_9_gram1371_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1371_run16_eq : (box17503_9_gram1371_run8.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a1)) = box17503_9_gram1371_run16 := by decide +kernel

private def box17503_9_gram1371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1371_run16.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a0))).map Grid.toRows)
private def box17503_9_gram1371_run24 : Option (Grid 11) := box17503_9_gram1371_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1371_run24_eq : (box17503_9_gram1371_run16.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a0)) = box17503_9_gram1371_run24 := by decide +kernel

private def box17503_9_gram1371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1371_run24.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a2859285))).map Grid.toRows)
private def box17503_9_gram1371_run32 : Option (Grid 11) := box17503_9_gram1371_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1371_run32_eq : (box17503_9_gram1371_run24.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a2859285)) = box17503_9_gram1371_run32 := by decide +kernel

private def box17503_9_gram1371_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1371_run32.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296))).map Grid.toRows)
private def box17503_9_gram1371_run40 : Option (Grid 11) := box17503_9_gram1371_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1371_run40_eq : (box17503_9_gram1371_run32.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296)) = box17503_9_gram1371_run40 := by decide +kernel

private def box17503_9_gram1371_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1371_run40.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251))).map Grid.toRows)
private def box17503_9_gram1371_run48 : Option (Grid 11) := box17503_9_gram1371_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1371_run48_eq : (box17503_9_gram1371_run40.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251)) = box17503_9_gram1371_run48 := by decide +kernel

private def box17503_9_gram1371_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1371_run48.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a2859285))).map Grid.toRows)
private def box17503_9_gram1371_run56 : Option (Grid 11) := box17503_9_gram1371_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1371_run56_eq : (box17503_9_gram1371_run48.bind (run row17503Orientation.signs 8 0xa921a94021409130421021a993a8409842a772969276a2859285)) = box17503_9_gram1371_run56 := by decide +kernel

private def box17503_9_gram1371_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1371_run56.bind (run row17503Orientation.signs 5 0xa921a940214091304210))).map Grid.toRows)
private def box17503_9_gram1371_run64 : Option (Grid 11) := box17503_9_gram1371_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1371_run64_eq : (box17503_9_gram1371_run56.bind (run row17503Orientation.signs 5 0xa921a940214091304210)) = box17503_9_gram1371_run64 := by decide +kernel

private theorem box17503_9_gram1371_run : box17503_9_gram1370_left.bind (run row17503Orientation.signs 69 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a143814081a251a94193a853a851a850a89184918384a1a3819381a0818031) = box17503_9_gram1371_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a143814081a251a94193a853a851a850a89184918384a1a3819381a0818031 box17503_9_gram1371_run0_eq (run_from_eq row17503Orientation.signs 8 53 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a143814081a251a94193a853a851a8 box17503_9_gram1371_run8_eq (run_from_eq row17503Orientation.signs 8 45 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a1 box17503_9_gram1371_run16_eq (run_from_eq row17503Orientation.signs 8 37 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a0 box17503_9_gram1371_run24_eq (run_from_eq row17503Orientation.signs 8 29 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a2859285 box17503_9_gram1371_run32_eq (run_from_eq row17503Orientation.signs 8 21 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296 box17503_9_gram1371_run40_eq (run_from_eq row17503Orientation.signs 8 13 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251 box17503_9_gram1371_run48_eq (run_from_eq row17503Orientation.signs 8 5 0xa921a94021409130421021a993a8409842a772969276a2859285 box17503_9_gram1371_run56_eq (box17503_9_gram1371_run64_eq))))))))

def box17503_9_gram1371 : Tree 11 := .close 69 0xa921a94021409130421021a993a8409842a772969276a285928597a491a490439762905240a172514251a04182a021a0a980a94090a840987296a28592859543905282a093a8a28592859543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a143814081a251a94193a853a851a850a89184918384a1a3819381a0818031
private theorem box17503_9_gram1371_checked : box17503_9_gram1371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1370_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1371_run (by decide +kernel)

private def box17503_9_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1370_right.bind (run row17503Orientation.signs 8 0x918393a8a9419183954393a8a94393a854a14381a251a941215053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1372_run0 : Option (Grid 11) := box17503_9_gram1372_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1372_run0_eq : (box17503_9_gram1370_right.bind (run row17503Orientation.signs 8 0x918393a8a9419183954393a8a94393a854a14381a251a941215053a891a851a850a884a1a381a0818031)) = box17503_9_gram1372_run0 := by decide +kernel

private def box17503_9_gram1372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1372_run0.bind (run row17503Orientation.signs 8 0x918393a8a9419183954393a8a94393a854a14381a251a9412150))).map Grid.toRows)
private def box17503_9_gram1372_run8 : Option (Grid 11) := box17503_9_gram1372_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1372_run8_eq : (box17503_9_gram1372_run0.bind (run row17503Orientation.signs 8 0x918393a8a9419183954393a8a94393a854a14381a251a9412150)) = box17503_9_gram1372_run8 := by decide +kernel

private def box17503_9_gram1372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1372_run8.bind (run row17503Orientation.signs 5 0x918393a8a94191839543))).map Grid.toRows)
private def box17503_9_gram1372_run16 : Option (Grid 11) := box17503_9_gram1372_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1372_run16_eq : (box17503_9_gram1372_run8.bind (run row17503Orientation.signs 5 0x918393a8a94191839543)) = box17503_9_gram1372_run16 := by decide +kernel

private theorem box17503_9_gram1372_run : box17503_9_gram1370_right.bind (run row17503Orientation.signs 21 0x918393a8a9419183954393a8a94393a854a14381a251a941215053a891a851a850a884a1a381a0818031) = box17503_9_gram1372_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x918393a8a9419183954393a8a94393a854a14381a251a941215053a891a851a850a884a1a381a0818031 box17503_9_gram1372_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x918393a8a9419183954393a8a94393a854a14381a251a9412150 box17503_9_gram1372_run8_eq (box17503_9_gram1372_run16_eq))

private def box17503_9_gram1372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1372_run16 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram1372_left : Option (Grid 11) := box17503_9_gram1372_leftRows.map Grid.ofRows
private theorem box17503_9_gram1372_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1372_run16 0 0 1 10 (129358459992259) false = box17503_9_gram1372_left := by decide +kernel

private def box17503_9_gram1372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1372_run16 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram1372_right : Option (Grid 11) := box17503_9_gram1372_rightRows.map Grid.ofRows
private theorem box17503_9_gram1372_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1372_run16 0 0 1 10 (129358459992259) true = box17503_9_gram1372_right := by decide +kernel

private def box17503_9_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1372_left.bind (run row17503Orientation.signs 8 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1a251a94182a0215095a893a851a850a8918487a384a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_9_gram1373_run0 : Option (Grid 11) := box17503_9_gram1373_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1373_run0_eq : (box17503_9_gram1372_left.bind (run row17503Orientation.signs 8 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1a251a94182a0215095a893a851a850a8918487a384a140a1a381a081a251a941)) = box17503_9_gram1373_run0 := by decide +kernel

private def box17503_9_gram1373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1373_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1a251a94182a0215095a893a851a850a8))).map Grid.toRows)
private def box17503_9_gram1373_run8 : Option (Grid 11) := box17503_9_gram1373_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1373_run8_eq : (box17503_9_gram1373_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1a251a94182a0215095a893a851a850a8)) = box17503_9_gram1373_run8 := by decide +kernel

private def box17503_9_gram1373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1373_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1))).map Grid.toRows)
private def box17503_9_gram1373_run16 : Option (Grid 11) := box17503_9_gram1373_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1373_run16_eq : (box17503_9_gram1373_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1)) = box17503_9_gram1373_run16 := by decide +kernel

private def box17503_9_gram1373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1373_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a08490))).map Grid.toRows)
private def box17503_9_gram1373_run24 : Option (Grid 11) := box17503_9_gram1373_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1373_run24_eq : (box17503_9_gram1373_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a08490)) = box17503_9_gram1373_run24 := by decide +kernel

private def box17503_9_gram1373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1373_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a271a25121a0a980a94050a840987296))).map Grid.toRows)
private def box17503_9_gram1373_run32 : Option (Grid 11) := box17503_9_gram1373_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1373_run32_eq : (box17503_9_gram1373_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a271a25121a0a980a94050a840987296)) = box17503_9_gram1373_run32 := by decide +kernel

private def box17503_9_gram1373_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1373_run32.bind (run row17503Orientation.signs 3 0x905292a190a1))).map Grid.toRows)
private def box17503_9_gram1373_run40 : Option (Grid 11) := box17503_9_gram1373_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1373_run40_eq : (box17503_9_gram1373_run32.bind (run row17503Orientation.signs 3 0x905292a190a1)) = box17503_9_gram1373_run40 := by decide +kernel

private theorem box17503_9_gram1373_run : box17503_9_gram1372_left.bind (run row17503Orientation.signs 43 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1a251a94182a0215095a893a851a850a8918487a384a140a1a381a081a251a941) = box17503_9_gram1373_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1a251a94182a0215095a893a851a850a8918487a384a140a1a381a081a251a941 box17503_9_gram1373_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1a251a94182a0215095a893a851a850a8 box17503_9_gram1373_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1 box17503_9_gram1373_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a08490 box17503_9_gram1373_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a190a1a271a25121a0a980a94050a840987296 box17503_9_gram1373_run32_eq (box17503_9_gram1373_run40_eq)))))

def box17503_9_gram1373 : Tree 11 := .close 43 0x905292a190a1a271a25121a0a980a94050a840987296a2859285918490849052a04182a0849097a895a84098928591839043905292a1a251a94182a0215095a893a851a850a8918487a384a140a1a381a081a251a941
private theorem box17503_9_gram1373_checked : box17503_9_gram1373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1372_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1373_run (by decide +kernel)

private def box17503_9_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1372_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943504354a14381a25182a0215095a893a853a851a850a884a140a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram1374_run0 : Option (Grid 11) := box17503_9_gram1374_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1374_run0_eq : (box17503_9_gram1372_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943504354a14381a25182a0215095a893a853a851a850a884a140a1a381a081a941)) = box17503_9_gram1374_run0 := by decide +kernel

private def box17503_9_gram1374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1374_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943504354a14381a25182a0215095a893a8))).map Grid.toRows)
private def box17503_9_gram1374_run8 : Option (Grid 11) := box17503_9_gram1374_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1374_run8_eq : (box17503_9_gram1374_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943504354a14381a25182a0215095a893a8)) = box17503_9_gram1374_run8 := by decide +kernel

private def box17503_9_gram1374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1374_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943))).map Grid.toRows)
private def box17503_9_gram1374_run16 : Option (Grid 11) := box17503_9_gram1374_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1374_run16_eq : (box17503_9_gram1374_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943)) = box17503_9_gram1374_run16 := by decide +kernel

private def box17503_9_gram1374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1374_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285))).map Grid.toRows)
private def box17503_9_gram1374_run24 : Option (Grid 11) := box17503_9_gram1374_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1374_run24_eq : (box17503_9_gram1374_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285)) = box17503_9_gram1374_run24 := by decide +kernel

private def box17503_9_gram1374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1374_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a1))).map Grid.toRows)
private def box17503_9_gram1374_run32 : Option (Grid 11) := box17503_9_gram1374_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1374_run32_eq : (box17503_9_gram1374_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a1)) = box17503_9_gram1374_run32 := by decide +kernel

private def box17503_9_gram1374_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1374_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091409130))).map Grid.toRows)
private def box17503_9_gram1374_run40 : Option (Grid 11) := box17503_9_gram1374_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1374_run40_eq : (box17503_9_gram1374_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091409130)) = box17503_9_gram1374_run40 := by decide +kernel

private def box17503_9_gram1374_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1374_run40.bind (run row17503Orientation.signs 3 0x905292a190a1))).map Grid.toRows)
private def box17503_9_gram1374_run48 : Option (Grid 11) := box17503_9_gram1374_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1374_run48_eq : (box17503_9_gram1374_run40.bind (run row17503Orientation.signs 3 0x905292a190a1)) = box17503_9_gram1374_run48 := by decide +kernel

private theorem box17503_9_gram1374_run : box17503_9_gram1372_right.bind (run row17503Orientation.signs 51 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943504354a14381a25182a0215095a893a853a851a850a884a140a1a381a081a941) = box17503_9_gram1374_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943504354a14381a25182a0215095a893a853a851a850a884a140a1a381a081a941 box17503_9_gram1374_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943504354a14381a25182a0215095a893a8 box17503_9_gram1374_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943 box17503_9_gram1374_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285 box17503_9_gram1374_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a1 box17503_9_gram1374_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a190a150a1a251a941a04121a0a98091409130 box17503_9_gram1374_run40_eq (box17503_9_gram1374_run48_eq))))))

def box17503_9_gram1374 : Tree 11 := .close 51 0x905292a190a150a1a251a941a04121a0a980914091304098a285918490845043905250a140a14381a04182a0849095a84098a2859285a9439043905282a095a893a89285a943504354a14381a25182a0215095a893a853a851a850a884a140a1a381a081a941
private theorem box17503_9_gram1374_checked : box17503_9_gram1374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1372_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1374_run (by decide +kernel)

def box17503_9_gram1372 : Tree 11 := .split 21 0x918393a8a9419183954393a8a94393a854a14381a251a941215053a891a851a850a884a1a381a0818031 1 10 (129358459992259) box17503_9_gram1373 box17503_9_gram1374
private theorem box17503_9_gram1372_checked : box17503_9_gram1372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1370_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1372_run box17503_9_gram1372_left_eq box17503_9_gram1372_right_eq box17503_9_gram1373_checked box17503_9_gram1374_checked

def box17503_9_gram1370 : Tree 11 := .split 5 0x74a1745175a154a151a8 1 8 (186321595754437) box17503_9_gram1371 box17503_9_gram1372
private theorem box17503_9_gram1370_checked : box17503_9_gram1370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1369_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1370_run box17503_9_gram1370_left_eq box17503_9_gram1370_right_eq box17503_9_gram1371_checked box17503_9_gram1372_checked

private theorem box17503_9_gram1375_run : box17503_9_gram1369_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1369_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1369_right

private def box17503_9_gram1375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1369_right 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1375_left : Option (Grid 11) := box17503_9_gram1375_leftRows.map Grid.ofRows
private theorem box17503_9_gram1375_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1369_right 0 0 1 8 (186321595754437) false = box17503_9_gram1375_left := by decide +kernel

private def box17503_9_gram1375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1369_right 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1375_right : Option (Grid 11) := box17503_9_gram1375_rightRows.map Grid.ofRows
private theorem box17503_9_gram1375_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1369_right 0 0 1 8 (186321595754437) true = box17503_9_gram1375_right := by decide +kernel

private def box17503_9_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1375_left.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918387a14381a25151a8918487a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1376_run0 : Option (Grid 11) := box17503_9_gram1376_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1376_run0_eq : (box17503_9_gram1375_left.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918387a14381a25151a8918487a384a1a3819381a0818031)) = box17503_9_gram1376_run0 := by decide +kernel

private def box17503_9_gram1376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1376_run0.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918387a14381a251))).map Grid.toRows)
private def box17503_9_gram1376_run8 : Option (Grid 11) := box17503_9_gram1376_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1376_run8_eq : (box17503_9_gram1376_run0.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918387a14381a251)) = box17503_9_gram1376_run8 := by decide +kernel

private theorem box17503_9_gram1376_run : box17503_9_gram1375_left.bind (run row17503Orientation.signs 16 0x918393a8a94182a0918387a14381a25151a8918487a384a1a3819381a0818031) = box17503_9_gram1376_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393a8a94182a0918387a14381a25151a8918487a384a1a3819381a0818031 box17503_9_gram1376_run0_eq (box17503_9_gram1376_run8_eq)

private def box17503_9_gram1376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1376_run8 0 0 8 10 (-28765115122377) false).map Grid.toRows)
private def box17503_9_gram1376_left : Option (Grid 11) := box17503_9_gram1376_leftRows.map Grid.ofRows
private theorem box17503_9_gram1376_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1376_run8 0 0 8 10 (-28765115122377) false = box17503_9_gram1376_left := by decide +kernel

private def box17503_9_gram1376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1376_run8 0 0 8 10 (-28765115122377) true).map Grid.toRows)
private def box17503_9_gram1376_right : Option (Grid 11) := box17503_9_gram1376_rightRows.map Grid.ofRows
private theorem box17503_9_gram1376_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1376_run8 0 0 8 10 (-28765115122377) true = box17503_9_gram1376_right := by decide +kernel

private def box17503_9_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1376_left.bind (run row17503Orientation.signs 8 0x934242512130321021a993a8a2984298927654a192a1a2517251a94182a0215097a875a851a850a8a285918484a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram1377_run0 : Option (Grid 11) := box17503_9_gram1377_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1377_run0_eq : (box17503_9_gram1376_left.bind (run row17503Orientation.signs 8 0x934242512130321021a993a8a2984298927654a192a1a2517251a94182a0215097a875a851a850a8a285918484a1a381a081a941)) = box17503_9_gram1377_run0 := by decide +kernel

private def box17503_9_gram1377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1377_run0.bind (run row17503Orientation.signs 8 0x934242512130321021a993a8a2984298927654a192a1a2517251a94182a0215097a875a8))).map Grid.toRows)
private def box17503_9_gram1377_run8 : Option (Grid 11) := box17503_9_gram1377_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1377_run8_eq : (box17503_9_gram1377_run0.bind (run row17503Orientation.signs 8 0x934242512130321021a993a8a2984298927654a192a1a2517251a94182a0215097a875a8)) = box17503_9_gram1377_run8 := by decide +kernel

private def box17503_9_gram1377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1377_run8.bind (run row17503Orientation.signs 8 0x934242512130321021a993a8a2984298927654a1))).map Grid.toRows)
private def box17503_9_gram1377_run16 : Option (Grid 11) := box17503_9_gram1377_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1377_run16_eq : (box17503_9_gram1377_run8.bind (run row17503Orientation.signs 8 0x934242512130321021a993a8a2984298927654a1)) = box17503_9_gram1377_run16 := by decide +kernel

private def box17503_9_gram1377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1377_run16.bind (run row17503Orientation.signs 2 0x93424251))).map Grid.toRows)
private def box17503_9_gram1377_run24 : Option (Grid 11) := box17503_9_gram1377_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1377_run24_eq : (box17503_9_gram1377_run16.bind (run row17503Orientation.signs 2 0x93424251)) = box17503_9_gram1377_run24 := by decide +kernel

private theorem box17503_9_gram1377_run : box17503_9_gram1376_left.bind (run row17503Orientation.signs 26 0x934242512130321021a993a8a2984298927654a192a1a2517251a94182a0215097a875a851a850a8a285918484a1a381a081a941) = box17503_9_gram1377_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x934242512130321021a993a8a2984298927654a192a1a2517251a94182a0215097a875a851a850a8a285918484a1a381a081a941 box17503_9_gram1377_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x934242512130321021a993a8a2984298927654a192a1a2517251a94182a0215097a875a8 box17503_9_gram1377_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x934242512130321021a993a8a2984298927654a1 box17503_9_gram1377_run16_eq (box17503_9_gram1377_run24_eq)))

def box17503_9_gram1377 : Tree 11 := .close 26 0x934242512130321021a993a8a2984298927654a192a1a2517251a94182a0215097a875a851a850a8a285918484a1a381a081a941
private theorem box17503_9_gram1377_checked : box17503_9_gram1377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1376_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1377_run (by decide +kernel)

private def box17503_9_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1376_right.bind (run row17503Orientation.signs 8 0x905292a190a89276954354a17251a941215097a895a875a853a851a850a8918487a184a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram1378_run0 : Option (Grid 11) := box17503_9_gram1378_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1378_run0_eq : (box17503_9_gram1376_right.bind (run row17503Orientation.signs 8 0x905292a190a89276954354a17251a941215097a895a875a853a851a850a8918487a184a1a381a081a941)) = box17503_9_gram1378_run0 := by decide +kernel

private def box17503_9_gram1378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1378_run0.bind (run row17503Orientation.signs 8 0x905292a190a89276954354a17251a941215097a895a875a853a8))).map Grid.toRows)
private def box17503_9_gram1378_run8 : Option (Grid 11) := box17503_9_gram1378_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1378_run8_eq : (box17503_9_gram1378_run0.bind (run row17503Orientation.signs 8 0x905292a190a89276954354a17251a941215097a895a875a853a8)) = box17503_9_gram1378_run8 := by decide +kernel

private def box17503_9_gram1378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1378_run8.bind (run row17503Orientation.signs 5 0x905292a190a892769543))).map Grid.toRows)
private def box17503_9_gram1378_run16 : Option (Grid 11) := box17503_9_gram1378_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1378_run16_eq : (box17503_9_gram1378_run8.bind (run row17503Orientation.signs 5 0x905292a190a892769543)) = box17503_9_gram1378_run16 := by decide +kernel

private theorem box17503_9_gram1378_run : box17503_9_gram1376_right.bind (run row17503Orientation.signs 21 0x905292a190a89276954354a17251a941215097a895a875a853a851a850a8918487a184a1a381a081a941) = box17503_9_gram1378_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292a190a89276954354a17251a941215097a895a875a853a851a850a8918487a184a1a381a081a941 box17503_9_gram1378_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a190a89276954354a17251a941215097a895a875a853a8 box17503_9_gram1378_run8_eq (box17503_9_gram1378_run16_eq))

def box17503_9_gram1378 : Tree 11 := .close 21 0x905292a190a89276954354a17251a941215097a895a875a853a851a850a8918487a184a1a381a081a941
private theorem box17503_9_gram1378_checked : box17503_9_gram1378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1376_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1378_run (by decide +kernel)

def box17503_9_gram1376 : Tree 11 := .split 16 0x918393a8a94182a0918387a14381a25151a8918487a384a1a3819381a0818031 8 10 (-28765115122377) box17503_9_gram1377 box17503_9_gram1378
private theorem box17503_9_gram1376_checked : box17503_9_gram1376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1375_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1376_run box17503_9_gram1376_left_eq box17503_9_gram1376_right_eq box17503_9_gram1377_checked box17503_9_gram1378_checked

private def box17503_9_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1375_right.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94193a891839381918487a3918384a1a3818031))).map Grid.toRows)
private def box17503_9_gram1379_run0 : Option (Grid 11) := box17503_9_gram1379_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1379_run0_eq : (box17503_9_gram1375_right.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94193a891839381918487a3918384a1a3818031)) = box17503_9_gram1379_run0 := by decide +kernel

private def box17503_9_gram1379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1379_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94193a8))).map Grid.toRows)
private def box17503_9_gram1379_run8 : Option (Grid 11) := box17503_9_gram1379_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1379_run8_eq : (box17503_9_gram1379_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94193a8)) = box17503_9_gram1379_run8 := by decide +kernel

private def box17503_9_gram1379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1379_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_9_gram1379_run16 : Option (Grid 11) := box17503_9_gram1379_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1379_run16_eq : (box17503_9_gram1379_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183)) = box17503_9_gram1379_run16 := by decide +kernel

private def box17503_9_gram1379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1379_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_9_gram1379_run24 : Option (Grid 11) := box17503_9_gram1379_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1379_run24_eq : (box17503_9_gram1379_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183)) = box17503_9_gram1379_run24 := by decide +kernel

private def box17503_9_gram1379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1379_run24.bind (run row17503Orientation.signs 5 0x93a891a8849391834381))).map Grid.toRows)
private def box17503_9_gram1379_run32 : Option (Grid 11) := box17503_9_gram1379_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1379_run32_eq : (box17503_9_gram1379_run24.bind (run row17503Orientation.signs 5 0x93a891a8849391834381)) = box17503_9_gram1379_run32 := by decide +kernel

private theorem box17503_9_gram1379_run : box17503_9_gram1375_right.bind (run row17503Orientation.signs 37 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94193a891839381918487a3918384a1a3818031) = box17503_9_gram1379_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94193a891839381918487a3918384a1a3818031 box17503_9_gram1379_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94193a8 box17503_9_gram1379_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183 box17503_9_gram1379_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x93a891a8849391834381a94193a891a89183a94193a891a89183 box17503_9_gram1379_run24_eq (box17503_9_gram1379_run32_eq))))

private def box17503_9_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1379_run32 0 0 8 10 (-28765115122377) false).map Grid.toRows)
private def box17503_9_gram1379_left : Option (Grid 11) := box17503_9_gram1379_leftRows.map Grid.ofRows
private theorem box17503_9_gram1379_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1379_run32 0 0 8 10 (-28765115122377) false = box17503_9_gram1379_left := by decide +kernel

private def box17503_9_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1379_run32 0 0 8 10 (-28765115122377) true).map Grid.toRows)
private def box17503_9_gram1379_right : Option (Grid 11) := box17503_9_gram1379_rightRows.map Grid.ofRows
private theorem box17503_9_gram1379_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1379_run32 0 0 8 10 (-28765115122377) true = box17503_9_gram1379_right := by decide +kernel

private def box17503_9_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1379_left.bind (run row17503Orientation.signs 8 0x4098809484934093905292a195a893a891a8954354a14381a25153a851a890a850a840a1a081a941))).map Grid.toRows)
private def box17503_9_gram1380_run0 : Option (Grid 11) := box17503_9_gram1380_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1380_run0_eq : (box17503_9_gram1379_left.bind (run row17503Orientation.signs 8 0x4098809484934093905292a195a893a891a8954354a14381a25153a851a890a850a840a1a081a941)) = box17503_9_gram1380_run0 := by decide +kernel

private def box17503_9_gram1380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1380_run0.bind (run row17503Orientation.signs 8 0x4098809484934093905292a195a893a891a8954354a14381))).map Grid.toRows)
private def box17503_9_gram1380_run8 : Option (Grid 11) := box17503_9_gram1380_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1380_run8_eq : (box17503_9_gram1380_run0.bind (run row17503Orientation.signs 8 0x4098809484934093905292a195a893a891a8954354a14381)) = box17503_9_gram1380_run8 := by decide +kernel

private def box17503_9_gram1380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1380_run8.bind (run row17503Orientation.signs 4 0x4098809484934093))).map Grid.toRows)
private def box17503_9_gram1380_run16 : Option (Grid 11) := box17503_9_gram1380_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1380_run16_eq : (box17503_9_gram1380_run8.bind (run row17503Orientation.signs 4 0x4098809484934093)) = box17503_9_gram1380_run16 := by decide +kernel

private theorem box17503_9_gram1380_run : box17503_9_gram1379_left.bind (run row17503Orientation.signs 20 0x4098809484934093905292a195a893a891a8954354a14381a25153a851a890a850a840a1a081a941) = box17503_9_gram1380_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4098809484934093905292a195a893a891a8954354a14381a25153a851a890a850a840a1a081a941 box17503_9_gram1380_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809484934093905292a195a893a891a8954354a14381 box17503_9_gram1380_run8_eq (box17503_9_gram1380_run16_eq))

def box17503_9_gram1380 : Tree 11 := .close 20 0x4098809484934093905292a195a893a891a8954354a14381a25153a851a890a850a840a1a081a941
private theorem box17503_9_gram1380_checked : box17503_9_gram1380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1379_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1380_run (by decide +kernel)

private def box17503_9_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1379_right.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941215097a893a891a851a870a850a88493918387a184a140a1a3814381a081a941))).map Grid.toRows)
private def box17503_9_gram1381_run0 : Option (Grid 11) := box17503_9_gram1381_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1381_run0_eq : (box17503_9_gram1379_right.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941215097a893a891a851a870a850a88493918387a184a140a1a3814381a081a941)) = box17503_9_gram1381_run0 := by decide +kernel

private def box17503_9_gram1381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1381_run0.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941215097a893a891a851a870a850a88493))).map Grid.toRows)
private def box17503_9_gram1381_run8 : Option (Grid 11) := box17503_9_gram1381_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1381_run8_eq : (box17503_9_gram1381_run0.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941215097a893a891a851a870a850a88493)) = box17503_9_gram1381_run8 := by decide +kernel

private def box17503_9_gram1381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1381_run8.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941))).map Grid.toRows)
private def box17503_9_gram1381_run16 : Option (Grid 11) := box17503_9_gram1381_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1381_run16_eq : (box17503_9_gram1381_run8.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941)) = box17503_9_gram1381_run16 := by decide +kernel

private def box17503_9_gram1381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1381_run16.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a8))).map Grid.toRows)
private def box17503_9_gram1381_run24 : Option (Grid 11) := box17503_9_gram1381_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1381_run24_eq : (box17503_9_gram1381_run16.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a8)) = box17503_9_gram1381_run24 := by decide +kernel

private def box17503_9_gram1381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1381_run24.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296a28584939183))).map Grid.toRows)
private def box17503_9_gram1381_run32 : Option (Grid 11) := box17503_9_gram1381_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1381_run32_eq : (box17503_9_gram1381_run24.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296a28584939183)) = box17503_9_gram1381_run32 := by decide +kernel

private def box17503_9_gram1381_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1381_run32.bind (run row17503Orientation.signs 6 0x841040988493906292a14381))).map Grid.toRows)
private def box17503_9_gram1381_run40 : Option (Grid 11) := box17503_9_gram1381_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1381_run40_eq : (box17503_9_gram1381_run32.bind (run row17503Orientation.signs 6 0x841040988493906292a14381)) = box17503_9_gram1381_run40 := by decide +kernel

private theorem box17503_9_gram1381_run : box17503_9_gram1379_right.bind (run row17503Orientation.signs 46 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941215097a893a891a851a870a850a88493918387a184a140a1a3814381a081a941) = box17503_9_gram1381_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941215097a893a891a851a870a850a88493918387a184a140a1a3814381a081a941 box17503_9_gram1381_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941215097a893a891a851a870a850a88493 box17503_9_gram1381_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941 box17503_9_gram1381_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a8 box17503_9_gram1381_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x841040988493906292a14381a271a94193a891a87296a28584939183 box17503_9_gram1381_run32_eq (box17503_9_gram1381_run40_eq)))))

def box17503_9_gram1381 : Tree 11 := .close 46 0x841040988493906292a14381a271a94193a891a87296a28584939183607292a14381a271a94182a097a893a891a872968493918392a14381a251a941215097a893a891a851a870a850a88493918387a184a140a1a3814381a081a941
private theorem box17503_9_gram1381_checked : box17503_9_gram1381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1379_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1381_run (by decide +kernel)

def box17503_9_gram1379 : Tree 11 := .split 37 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94193a891839381918487a3918384a1a3818031 8 10 (-28765115122377) box17503_9_gram1380 box17503_9_gram1381
private theorem box17503_9_gram1379_checked : box17503_9_gram1379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1375_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1379_run box17503_9_gram1379_left_eq box17503_9_gram1379_right_eq box17503_9_gram1380_checked box17503_9_gram1381_checked

def box17503_9_gram1375 : Tree 11 := .split 0 0x0 1 8 (186321595754437) box17503_9_gram1376 box17503_9_gram1379
private theorem box17503_9_gram1375_checked : box17503_9_gram1375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1369_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1375_run box17503_9_gram1375_left_eq box17503_9_gram1375_right_eq box17503_9_gram1376_checked box17503_9_gram1379_checked

def box17503_9_gram1369 : Tree 11 := .split 4 0xa941903191839381 8 10 (-35052199176745) box17503_9_gram1370 box17503_9_gram1375
private theorem box17503_9_gram1369_checked : box17503_9_gram1369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1368_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1369_run box17503_9_gram1369_left_eq box17503_9_gram1369_right_eq box17503_9_gram1370_checked box17503_9_gram1375_checked

private def box17503_9_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1368_right.bind (run row17503Orientation.signs 6 0x938191a451a491839381a371))).map Grid.toRows)
private def box17503_9_gram1382_run0 : Option (Grid 11) := box17503_9_gram1382_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1382_run0_eq : (box17503_9_gram1368_right.bind (run row17503Orientation.signs 6 0x938191a451a491839381a371)) = box17503_9_gram1382_run0 := by decide +kernel

private theorem box17503_9_gram1382_run : box17503_9_gram1368_right.bind (run row17503Orientation.signs 6 0x938191a451a491839381a371) = box17503_9_gram1382_run0 :=
  box17503_9_gram1382_run0_eq

private def box17503_9_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1382_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1382_left : Option (Grid 11) := box17503_9_gram1382_leftRows.map Grid.ofRows
private theorem box17503_9_gram1382_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1382_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1382_left := by decide +kernel

private def box17503_9_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1382_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1382_right : Option (Grid 11) := box17503_9_gram1382_rightRows.map Grid.ofRows
private theorem box17503_9_gram1382_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1382_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1382_right := by decide +kernel

private def box17503_9_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1382_left.bind (run row17503Orientation.signs 4 0x918393a8a9419183))).map Grid.toRows)
private def box17503_9_gram1383_run0 : Option (Grid 11) := box17503_9_gram1383_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1383_run0_eq : (box17503_9_gram1382_left.bind (run row17503Orientation.signs 4 0x918393a8a9419183)) = box17503_9_gram1383_run0 := by decide +kernel

private theorem box17503_9_gram1383_run : box17503_9_gram1382_left.bind (run row17503Orientation.signs 4 0x918393a8a9419183) = box17503_9_gram1383_run0 :=
  box17503_9_gram1383_run0_eq

private def box17503_9_gram1383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1383_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1383_left : Option (Grid 11) := box17503_9_gram1383_leftRows.map Grid.ofRows
private theorem box17503_9_gram1383_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1383_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1383_left := by decide +kernel

private def box17503_9_gram1383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1383_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1383_right : Option (Grid 11) := box17503_9_gram1383_rightRows.map Grid.ofRows
private theorem box17503_9_gram1383_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1383_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1383_right := by decide +kernel

private def box17503_9_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1383_left.bind (run row17503Orientation.signs 8 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a28582a0a943954354a14381a25193a853a851a850a884a1a381a081a94190318031))).map Grid.toRows)
private def box17503_9_gram1384_run0 : Option (Grid 11) := box17503_9_gram1384_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1384_run0_eq : (box17503_9_gram1383_left.bind (run row17503Orientation.signs 8 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a28582a0a943954354a14381a25193a853a851a850a884a1a381a081a94190318031)) = box17503_9_gram1384_run0 := by decide +kernel

private def box17503_9_gram1384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1384_run0.bind (run row17503Orientation.signs 8 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a28582a0a943954354a14381a25193a853a8))).map Grid.toRows)
private def box17503_9_gram1384_run8 : Option (Grid 11) := box17503_9_gram1384_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1384_run8_eq : (box17503_9_gram1384_run0.bind (run row17503Orientation.signs 8 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a28582a0a943954354a14381a25193a853a8)) = box17503_9_gram1384_run8 := by decide +kernel

private def box17503_9_gram1384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1384_run8.bind (run row17503Orientation.signs 8 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_9_gram1384_run16 : Option (Grid 11) := box17503_9_gram1384_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1384_run16_eq : (box17503_9_gram1384_run8.bind (run row17503Orientation.signs 8 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a285)) = box17503_9_gram1384_run16 := by decide +kernel

private def box17503_9_gram1384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1384_run16.bind (run row17503Orientation.signs 8 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a285))).map Grid.toRows)
private def box17503_9_gram1384_run24 : Option (Grid 11) := box17503_9_gram1384_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1384_run24_eq : (box17503_9_gram1384_run16.bind (run row17503Orientation.signs 8 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a285)) = box17503_9_gram1384_run24 := by decide +kernel

private def box17503_9_gram1384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1384_run24.bind (run row17503Orientation.signs 8 0x40989285905240a182a0a285928582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1384_run32 : Option (Grid 11) := box17503_9_gram1384_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1384_run32_eq : (box17503_9_gram1384_run24.bind (run row17503Orientation.signs 8 0x40989285905240a182a0a285928582a0a28582a0)) = box17503_9_gram1384_run32 := by decide +kernel

private def box17503_9_gram1384_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1384_run32.bind (run row17503Orientation.signs 2 0x40989285))).map Grid.toRows)
private def box17503_9_gram1384_run40 : Option (Grid 11) := box17503_9_gram1384_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1384_run40_eq : (box17503_9_gram1384_run32.bind (run row17503Orientation.signs 2 0x40989285)) = box17503_9_gram1384_run40 := by decide +kernel

private theorem box17503_9_gram1384_run : box17503_9_gram1383_left.bind (run row17503Orientation.signs 42 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a28582a0a943954354a14381a25193a853a851a850a884a1a381a081a94190318031) = box17503_9_gram1384_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a28582a0a943954354a14381a25193a853a851a850a884a1a381a081a94190318031 box17503_9_gram1384_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a28582a0a943954354a14381a25193a853a8 box17503_9_gram1384_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a285 box17503_9_gram1384_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a285 box17503_9_gram1384_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x40989285905240a182a0a285928582a0a28582a0 box17503_9_gram1384_run32_eq (box17503_9_gram1384_run40_eq)))))

private def box17503_9_gram1384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1384_run40 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram1384_left : Option (Grid 11) := box17503_9_gram1384_leftRows.map Grid.ofRows
private theorem box17503_9_gram1384_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1384_run40 0 0 1 10 (141932628100995) false = box17503_9_gram1384_left := by decide +kernel

private def box17503_9_gram1384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1384_run40 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram1384_right : Option (Grid 11) := box17503_9_gram1384_rightRows.map Grid.ofRows
private theorem box17503_9_gram1384_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1384_run40 0 0 1 10 (141932628100995) true = box17503_9_gram1384_right := by decide +kernel

private def box17503_9_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1384_left.bind (run row17503Orientation.signs 7 0x8094905250a140a1a081a0418490))).map Grid.toRows)
private def box17503_9_gram1385_run0 : Option (Grid 11) := box17503_9_gram1385_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1385_run0_eq : (box17503_9_gram1384_left.bind (run row17503Orientation.signs 7 0x8094905250a140a1a081a0418490)) = box17503_9_gram1385_run0 := by decide +kernel

private theorem box17503_9_gram1385_run : box17503_9_gram1384_left.bind (run row17503Orientation.signs 7 0x8094905250a140a1a081a0418490) = box17503_9_gram1385_run0 :=
  box17503_9_gram1385_run0_eq

def box17503_9_gram1385 : Tree 11 := .close 7 0x8094905250a140a1a081a0418490
private theorem box17503_9_gram1385_checked : box17503_9_gram1385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1384_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1385_run (by decide +kernel)

private def box17503_9_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1384_right.bind (run row17503Orientation.signs 7 0x8094905284a150a140a1a0418490))).map Grid.toRows)
private def box17503_9_gram1386_run0 : Option (Grid 11) := box17503_9_gram1386_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1386_run0_eq : (box17503_9_gram1384_right.bind (run row17503Orientation.signs 7 0x8094905284a150a140a1a0418490)) = box17503_9_gram1386_run0 := by decide +kernel

private theorem box17503_9_gram1386_run : box17503_9_gram1384_right.bind (run row17503Orientation.signs 7 0x8094905284a150a140a1a0418490) = box17503_9_gram1386_run0 :=
  box17503_9_gram1386_run0_eq

def box17503_9_gram1386 : Tree 11 := .close 7 0x8094905284a150a140a1a0418490
private theorem box17503_9_gram1386_checked : box17503_9_gram1386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1384_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1386_run (by decide +kernel)

def box17503_9_gram1384 : Tree 11 := .split 42 0x40989285905240a182a0a285928582a0a28582a0a28582a095a8a285a94382a093a8a28582a0a28582a0a28582a0a28582a0a28582a0a943954354a14381a25193a853a851a850a884a1a381a081a94190318031 1 10 (141932628100995) box17503_9_gram1385 box17503_9_gram1386
private theorem box17503_9_gram1384_checked : box17503_9_gram1384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1383_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1384_run box17503_9_gram1384_left_eq box17503_9_gram1384_right_eq box17503_9_gram1385_checked box17503_9_gram1386_checked

private def box17503_9_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1383_right.bind (run row17503Orientation.signs 8 0xa2858295928595a8a94393a8a94393a882a5a943954354a14381a251215093a853a851a850a884a150a1a381a081a94190318031))).map Grid.toRows)
private def box17503_9_gram1387_run0 : Option (Grid 11) := box17503_9_gram1387_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1387_run0_eq : (box17503_9_gram1383_right.bind (run row17503Orientation.signs 8 0xa2858295928595a8a94393a8a94393a882a5a943954354a14381a251215093a853a851a850a884a150a1a381a081a94190318031)) = box17503_9_gram1387_run0 := by decide +kernel

private def box17503_9_gram1387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1387_run0.bind (run row17503Orientation.signs 8 0xa2858295928595a8a94393a8a94393a882a5a943954354a14381a251215093a853a851a8))).map Grid.toRows)
private def box17503_9_gram1387_run8 : Option (Grid 11) := box17503_9_gram1387_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1387_run8_eq : (box17503_9_gram1387_run0.bind (run row17503Orientation.signs 8 0xa2858295928595a8a94393a8a94393a882a5a943954354a14381a251215093a853a851a8)) = box17503_9_gram1387_run8 := by decide +kernel

private def box17503_9_gram1387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1387_run8.bind (run row17503Orientation.signs 8 0xa2858295928595a8a94393a8a94393a882a5a943))).map Grid.toRows)
private def box17503_9_gram1387_run16 : Option (Grid 11) := box17503_9_gram1387_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1387_run16_eq : (box17503_9_gram1387_run8.bind (run row17503Orientation.signs 8 0xa2858295928595a8a94393a8a94393a882a5a943)) = box17503_9_gram1387_run16 := by decide +kernel

private def box17503_9_gram1387_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1387_run16.bind (run row17503Orientation.signs 2 0xa2858295))).map Grid.toRows)
private def box17503_9_gram1387_run24 : Option (Grid 11) := box17503_9_gram1387_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1387_run24_eq : (box17503_9_gram1387_run16.bind (run row17503Orientation.signs 2 0xa2858295)) = box17503_9_gram1387_run24 := by decide +kernel

private theorem box17503_9_gram1387_run : box17503_9_gram1383_right.bind (run row17503Orientation.signs 26 0xa2858295928595a8a94393a8a94393a882a5a943954354a14381a251215093a853a851a850a884a150a1a381a081a94190318031) = box17503_9_gram1387_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa2858295928595a8a94393a8a94393a882a5a943954354a14381a251215093a853a851a850a884a150a1a381a081a94190318031 box17503_9_gram1387_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa2858295928595a8a94393a8a94393a882a5a943954354a14381a251215093a853a851a8 box17503_9_gram1387_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa2858295928595a8a94393a8a94393a882a5a943 box17503_9_gram1387_run16_eq (box17503_9_gram1387_run24_eq)))

private def box17503_9_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1387_run24 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram1387_left : Option (Grid 11) := box17503_9_gram1387_leftRows.map Grid.ofRows
private theorem box17503_9_gram1387_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1387_run24 0 0 1 10 (141932628100995) false = box17503_9_gram1387_left := by decide +kernel

private def box17503_9_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1387_run24 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram1387_right : Option (Grid 11) := box17503_9_gram1387_rightRows.map Grid.ofRows
private theorem box17503_9_gram1387_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1387_run24 0 0 1 10 (141932628100995) true = box17503_9_gram1387_right := by decide +kernel

private def box17503_9_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1387_left.bind (run row17503Orientation.signs 8 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_9_gram1388_run0 : Option (Grid 11) := box17503_9_gram1388_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1388_run0_eq : (box17503_9_gram1387_left.bind (run row17503Orientation.signs 8 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a851a850a8a94384a140a1a381a081a251)) = box17503_9_gram1388_run0 := by decide +kernel

private def box17503_9_gram1388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1388_run0.bind (run row17503Orientation.signs 8 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a8))).map Grid.toRows)
private def box17503_9_gram1388_run8 : Option (Grid 11) := box17503_9_gram1388_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1388_run8_eq : (box17503_9_gram1388_run0.bind (run row17503Orientation.signs 8 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a8)) = box17503_9_gram1388_run8 := by decide +kernel

private def box17503_9_gram1388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1388_run8.bind (run row17503Orientation.signs 8 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a1))).map Grid.toRows)
private def box17503_9_gram1388_run16 : Option (Grid 11) := box17503_9_gram1388_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1388_run16_eq : (box17503_9_gram1388_run8.bind (run row17503Orientation.signs 8 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a1)) = box17503_9_gram1388_run16 := by decide +kernel

private def box17503_9_gram1388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1388_run16.bind (run row17503Orientation.signs 8 0x40988094905250a1a041849095a840989285a94350439052438182a0))).map Grid.toRows)
private def box17503_9_gram1388_run24 : Option (Grid 11) := box17503_9_gram1388_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1388_run24_eq : (box17503_9_gram1388_run16.bind (run row17503Orientation.signs 8 0x40988094905250a1a041849095a840989285a94350439052438182a0)) = box17503_9_gram1388_run24 := by decide +kernel

private def box17503_9_gram1388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1388_run24.bind (run row17503Orientation.signs 6 0x40988094905250a1a0418490))).map Grid.toRows)
private def box17503_9_gram1388_run32 : Option (Grid 11) := box17503_9_gram1388_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1388_run32_eq : (box17503_9_gram1388_run24.bind (run row17503Orientation.signs 6 0x40988094905250a1a0418490)) = box17503_9_gram1388_run32 := by decide +kernel

private theorem box17503_9_gram1388_run : box17503_9_gram1387_left.bind (run row17503Orientation.signs 38 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a851a850a8a94384a140a1a381a081a251) = box17503_9_gram1388_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a851a850a8a94384a140a1a381a081a251 box17503_9_gram1388_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a8 box17503_9_gram1388_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a1 box17503_9_gram1388_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x40988094905250a1a041849095a840989285a94350439052438182a0 box17503_9_gram1388_run24_eq (box17503_9_gram1388_run32_eq))))

def box17503_9_gram1388 : Tree 11 := .close 38 0x40988094905250a1a041849095a840989285a94350439052438182a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a851a850a8a94384a140a1a381a081a251
private theorem box17503_9_gram1388_checked : box17503_9_gram1388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1387_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1388_run (by decide +kernel)

private def box17503_9_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1387_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a94390524381a2515031215095a893a853a851a850a851a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1389_run0 : Option (Grid 11) := box17503_9_gram1389_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1389_run0_eq : (box17503_9_gram1387_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a94390524381a2515031215095a893a853a851a850a851a4a94384a140a1a381a081)) = box17503_9_gram1389_run0 := by decide +kernel

private def box17503_9_gram1389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1389_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a94390524381a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_9_gram1389_run8 : Option (Grid 11) := box17503_9_gram1389_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1389_run8_eq : (box17503_9_gram1389_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a94390524381a2515031215095a893a853a8)) = box17503_9_gram1389_run8 := by decide +kernel

private def box17503_9_gram1389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1389_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a943))).map Grid.toRows)
private def box17503_9_gram1389_run16 : Option (Grid 11) := box17503_9_gram1389_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1389_run16_eq : (box17503_9_gram1389_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a943)) = box17503_9_gram1389_run16 := by decide +kernel

private def box17503_9_gram1389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1389_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a25184902150))).map Grid.toRows)
private def box17503_9_gram1389_run24 : Option (Grid 11) := box17503_9_gram1389_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1389_run24_eq : (box17503_9_gram1389_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a25184902150)) = box17503_9_gram1389_run24 := by decide +kernel

private def box17503_9_gram1389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1389_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098))).map Grid.toRows)
private def box17503_9_gram1389_run32 : Option (Grid 11) := box17503_9_gram1389_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1389_run32_eq : (box17503_9_gram1389_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098)) = box17503_9_gram1389_run32 := by decide +kernel

private def box17503_9_gram1389_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1389_run32.bind (run row17503Orientation.signs 7 0x321032a921a993a891a8a29882a5))).map Grid.toRows)
private def box17503_9_gram1389_run40 : Option (Grid 11) := box17503_9_gram1389_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1389_run40_eq : (box17503_9_gram1389_run32.bind (run row17503Orientation.signs 7 0x321032a921a993a891a8a29882a5)) = box17503_9_gram1389_run40 := by decide +kernel

private theorem box17503_9_gram1389_run : box17503_9_gram1387_right.bind (run row17503Orientation.signs 47 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a94390524381a2515031215095a893a853a851a850a851a4a94384a140a1a381a081) = box17503_9_gram1389_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a94390524381a2515031215095a893a853a851a850a851a4a94384a140a1a381a081 box17503_9_gram1389_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a94390524381a2515031215095a893a853a8 box17503_9_gram1389_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a943 box17503_9_gram1389_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a25184902150 box17503_9_gram1389_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098 box17503_9_gram1389_run32_eq (box17503_9_gram1389_run40_eq)))))

def box17503_9_gram1389 : Tree 11 := .close 47 0x321032a921a993a891a8a29882a5a384a251a94121a0849091809130a098a285a943904390524381a2518490215095a893a892a8509882a5829591a4a94390524381a2515031215095a893a853a851a850a851a4a94384a140a1a381a081
private theorem box17503_9_gram1389_checked : box17503_9_gram1389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1387_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1389_run (by decide +kernel)

def box17503_9_gram1387 : Tree 11 := .split 26 0xa2858295928595a8a94393a8a94393a882a5a943954354a14381a251215093a853a851a850a884a150a1a381a081a94190318031 1 10 (141932628100995) box17503_9_gram1388 box17503_9_gram1389
private theorem box17503_9_gram1387_checked : box17503_9_gram1387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1383_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1387_run box17503_9_gram1387_left_eq box17503_9_gram1387_right_eq box17503_9_gram1388_checked box17503_9_gram1389_checked

def box17503_9_gram1383 : Tree 11 := .split 4 0x918393a8a9419183 1 8 (186321595754437) box17503_9_gram1384 box17503_9_gram1387
private theorem box17503_9_gram1383_checked : box17503_9_gram1383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1382_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1383_run box17503_9_gram1383_left_eq box17503_9_gram1383_right_eq box17503_9_gram1384_checked box17503_9_gram1387_checked

private theorem box17503_9_gram1390_run : box17503_9_gram1382_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1382_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1382_right

private def box17503_9_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1382_right 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1390_left : Option (Grid 11) := box17503_9_gram1390_leftRows.map Grid.ofRows
private theorem box17503_9_gram1390_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1382_right 0 0 1 8 (186321595754437) false = box17503_9_gram1390_left := by decide +kernel

private def box17503_9_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1382_right 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1390_right : Option (Grid 11) := box17503_9_gram1390_rightRows.map Grid.ofRows
private theorem box17503_9_gram1390_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1382_right 0 0 1 8 (186321595754437) true = box17503_9_gram1390_right := by decide +kernel

private def box17503_9_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1390_left.bind (run row17503Orientation.signs 8 0x93a8a9419183a25193a851a8a381a94190318031))).map Grid.toRows)
private def box17503_9_gram1391_run0 : Option (Grid 11) := box17503_9_gram1391_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1391_run0_eq : (box17503_9_gram1390_left.bind (run row17503Orientation.signs 8 0x93a8a9419183a25193a851a8a381a94190318031)) = box17503_9_gram1391_run0 := by decide +kernel

private def box17503_9_gram1391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1391_run0.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_9_gram1391_run8 : Option (Grid 11) := box17503_9_gram1391_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1391_run8_eq : (box17503_9_gram1391_run0.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_9_gram1391_run8 := by decide +kernel

private theorem box17503_9_gram1391_run : box17503_9_gram1390_left.bind (run row17503Orientation.signs 10 0x93a8a9419183a25193a851a8a381a94190318031) = box17503_9_gram1391_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a9419183a25193a851a8a381a94190318031 box17503_9_gram1391_run0_eq (box17503_9_gram1391_run8_eq)

private def box17503_9_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1391_run8 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram1391_left : Option (Grid 11) := box17503_9_gram1391_leftRows.map Grid.ofRows
private theorem box17503_9_gram1391_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1391_run8 0 0 1 10 (141932628100995) false = box17503_9_gram1391_left := by decide +kernel

private def box17503_9_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1391_run8 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram1391_right : Option (Grid 11) := box17503_9_gram1391_rightRows.map Grid.ofRows
private theorem box17503_9_gram1391_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1391_run8 0 0 1 10 (141932628100995) true = box17503_9_gram1391_right := by decide +kernel

private def box17503_9_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1391_left.bind (run row17503Orientation.signs 8 0x809440939062849092856072905282a093a890a87296a285928582a097a8a285954354a14381a94182a053a851a870a850a8918487a3918384a140a1a381a081a251))).map Grid.toRows)
private def box17503_9_gram1392_run0 : Option (Grid 11) := box17503_9_gram1392_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1392_run0_eq : (box17503_9_gram1391_left.bind (run row17503Orientation.signs 8 0x809440939062849092856072905282a093a890a87296a285928582a097a8a285954354a14381a94182a053a851a870a850a8918487a3918384a140a1a381a081a251)) = box17503_9_gram1392_run0 := by decide +kernel

private def box17503_9_gram1392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1392_run0.bind (run row17503Orientation.signs 8 0x809440939062849092856072905282a093a890a87296a285928582a097a8a285954354a14381a94182a053a851a870a850a8))).map Grid.toRows)
private def box17503_9_gram1392_run8 : Option (Grid 11) := box17503_9_gram1392_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1392_run8_eq : (box17503_9_gram1392_run0.bind (run row17503Orientation.signs 8 0x809440939062849092856072905282a093a890a87296a285928582a097a8a285954354a14381a94182a053a851a870a850a8)) = box17503_9_gram1392_run8 := by decide +kernel

private def box17503_9_gram1392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1392_run8.bind (run row17503Orientation.signs 8 0x809440939062849092856072905282a093a890a87296a285928582a097a8a2859543))).map Grid.toRows)
private def box17503_9_gram1392_run16 : Option (Grid 11) := box17503_9_gram1392_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1392_run16_eq : (box17503_9_gram1392_run8.bind (run row17503Orientation.signs 8 0x809440939062849092856072905282a093a890a87296a285928582a097a8a2859543)) = box17503_9_gram1392_run16 := by decide +kernel

private def box17503_9_gram1392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1392_run16.bind (run row17503Orientation.signs 8 0x809440939062849092856072905282a093a8))).map Grid.toRows)
private def box17503_9_gram1392_run24 : Option (Grid 11) := box17503_9_gram1392_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1392_run24_eq : (box17503_9_gram1392_run16.bind (run row17503Orientation.signs 8 0x809440939062849092856072905282a093a8)) = box17503_9_gram1392_run24 := by decide +kernel

private def box17503_9_gram1392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1392_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1392_run32 : Option (Grid 11) := box17503_9_gram1392_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1392_run32_eq : (box17503_9_gram1392_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1392_run32 := by decide +kernel

private theorem box17503_9_gram1392_run : box17503_9_gram1391_left.bind (run row17503Orientation.signs 33 0x809440939062849092856072905282a093a890a87296a285928582a097a8a285954354a14381a94182a053a851a870a850a8918487a3918384a140a1a381a081a251) = box17503_9_gram1392_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x809440939062849092856072905282a093a890a87296a285928582a097a8a285954354a14381a94182a053a851a870a850a8918487a3918384a140a1a381a081a251 box17503_9_gram1392_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x809440939062849092856072905282a093a890a87296a285928582a097a8a285954354a14381a94182a053a851a870a850a8 box17503_9_gram1392_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x809440939062849092856072905282a093a890a87296a285928582a097a8a2859543 box17503_9_gram1392_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x809440939062849092856072905282a093a8 box17503_9_gram1392_run24_eq (box17503_9_gram1392_run32_eq))))

def box17503_9_gram1392 : Tree 11 := .close 33 0x809440939062849092856072905282a093a890a87296a285928582a097a8a285954354a14381a94182a053a851a870a850a8918487a3918384a140a1a381a081a251
private theorem box17503_9_gram1392_checked : box17503_9_gram1392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1391_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1392_run (by decide +kernel)

private def box17503_9_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1391_right.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a14381a94182a053a851a850a851a49184918384a154a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1393_run0 : Option (Grid 11) := box17503_9_gram1393_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1393_run0_eq : (box17503_9_gram1391_right.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a14381a94182a053a851a850a851a49184918384a154a140a1a381a081)) = box17503_9_gram1393_run0 := by decide +kernel

private def box17503_9_gram1393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1393_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a14381a94182a053a851a850a8))).map Grid.toRows)
private def box17503_9_gram1393_run8 : Option (Grid 11) := box17503_9_gram1393_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1393_run8_eq : (box17503_9_gram1393_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a14381a94182a053a851a850a8)) = box17503_9_gram1393_run8 := by decide +kernel

private def box17503_9_gram1393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1393_run8.bind (run row17503Orientation.signs 5 0x84104098905295a89285))).map Grid.toRows)
private def box17503_9_gram1393_run16 : Option (Grid 11) := box17503_9_gram1393_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1393_run16_eq : (box17503_9_gram1393_run8.bind (run row17503Orientation.signs 5 0x84104098905295a89285)) = box17503_9_gram1393_run16 := by decide +kernel

private theorem box17503_9_gram1393_run : box17503_9_gram1391_right.bind (run row17503Orientation.signs 21 0x84104098905295a89285954354a14381a94182a053a851a850a851a49184918384a154a140a1a381a081) = box17503_9_gram1393_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x84104098905295a89285954354a14381a94182a053a851a850a851a49184918384a154a140a1a381a081 box17503_9_gram1393_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x84104098905295a89285954354a14381a94182a053a851a850a8 box17503_9_gram1393_run8_eq (box17503_9_gram1393_run16_eq))

def box17503_9_gram1393 : Tree 11 := .close 21 0x84104098905295a89285954354a14381a94182a053a851a850a851a49184918384a154a140a1a381a081
private theorem box17503_9_gram1393_checked : box17503_9_gram1393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1391_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1393_run (by decide +kernel)

def box17503_9_gram1391 : Tree 11 := .split 10 0x93a8a9419183a25193a851a8a381a94190318031 1 10 (141932628100995) box17503_9_gram1392 box17503_9_gram1393
private theorem box17503_9_gram1391_checked : box17503_9_gram1391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1390_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1391_run box17503_9_gram1391_left_eq box17503_9_gram1391_right_eq box17503_9_gram1392_checked box17503_9_gram1393_checked

private def box17503_9_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1390_right.bind (run row17503Orientation.signs 8 0x918393a8a9419183215093a853a851a850a884a1a381a0815081a94190318031))).map Grid.toRows)
private def box17503_9_gram1394_run0 : Option (Grid 11) := box17503_9_gram1394_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1394_run0_eq : (box17503_9_gram1390_right.bind (run row17503Orientation.signs 8 0x918393a8a9419183215093a853a851a850a884a1a381a0815081a94190318031)) = box17503_9_gram1394_run0 := by decide +kernel

private def box17503_9_gram1394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1394_run0.bind (run row17503Orientation.signs 8 0x918393a8a9419183215093a853a851a8))).map Grid.toRows)
private def box17503_9_gram1394_run8 : Option (Grid 11) := box17503_9_gram1394_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1394_run8_eq : (box17503_9_gram1394_run0.bind (run row17503Orientation.signs 8 0x918393a8a9419183215093a853a851a8)) = box17503_9_gram1394_run8 := by decide +kernel

private theorem box17503_9_gram1394_run : box17503_9_gram1390_right.bind (run row17503Orientation.signs 16 0x918393a8a9419183215093a853a851a850a884a1a381a0815081a94190318031) = box17503_9_gram1394_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393a8a9419183215093a853a851a850a884a1a381a0815081a94190318031 box17503_9_gram1394_run0_eq (box17503_9_gram1394_run8_eq)

private def box17503_9_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1394_run8 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram1394_left : Option (Grid 11) := box17503_9_gram1394_leftRows.map Grid.ofRows
private theorem box17503_9_gram1394_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1394_run8 0 0 1 10 (141932628100995) false = box17503_9_gram1394_left := by decide +kernel

private def box17503_9_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1394_run8 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram1394_right : Option (Grid 11) := box17503_9_gram1394_rightRows.map Grid.ofRows
private theorem box17503_9_gram1394_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1394_run8 0 0 1 10 (141932628100995) true = box17503_9_gram1394_right := by decide +kernel

private def box17503_9_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1394_left.bind (run row17503Orientation.signs 8 0x9084905250a1a041849040989285905292a182a095a891a890a850a8954384a154a140a14381a081a251a941))).map Grid.toRows)
private def box17503_9_gram1395_run0 : Option (Grid 11) := box17503_9_gram1395_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1395_run0_eq : (box17503_9_gram1394_left.bind (run row17503Orientation.signs 8 0x9084905250a1a041849040989285905292a182a095a891a890a850a8954384a154a140a14381a081a251a941)) = box17503_9_gram1395_run0 := by decide +kernel

private def box17503_9_gram1395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1395_run0.bind (run row17503Orientation.signs 8 0x9084905250a1a041849040989285905292a182a095a891a890a850a8))).map Grid.toRows)
private def box17503_9_gram1395_run8 : Option (Grid 11) := box17503_9_gram1395_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1395_run8_eq : (box17503_9_gram1395_run0.bind (run row17503Orientation.signs 8 0x9084905250a1a041849040989285905292a182a095a891a890a850a8)) = box17503_9_gram1395_run8 := by decide +kernel

private def box17503_9_gram1395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1395_run8.bind (run row17503Orientation.signs 6 0x9084905250a1a04184904098))).map Grid.toRows)
private def box17503_9_gram1395_run16 : Option (Grid 11) := box17503_9_gram1395_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1395_run16_eq : (box17503_9_gram1395_run8.bind (run row17503Orientation.signs 6 0x9084905250a1a04184904098)) = box17503_9_gram1395_run16 := by decide +kernel

private theorem box17503_9_gram1395_run : box17503_9_gram1394_left.bind (run row17503Orientation.signs 22 0x9084905250a1a041849040989285905292a182a095a891a890a850a8954384a154a140a14381a081a251a941) = box17503_9_gram1395_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9084905250a1a041849040989285905292a182a095a891a890a850a8954384a154a140a14381a081a251a941 box17503_9_gram1395_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9084905250a1a041849040989285905292a182a095a891a890a850a8 box17503_9_gram1395_run8_eq (box17503_9_gram1395_run16_eq))

def box17503_9_gram1395 : Tree 11 := .close 22 0x9084905250a1a041849040989285905292a182a095a891a890a850a8954384a154a140a14381a081a251a941
private theorem box17503_9_gram1395_checked : box17503_9_gram1395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1394_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1395_run (by decide +kernel)

private def box17503_9_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1394_right.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a0215095a893a853a851a850a891a451a4954384a154a140a1a3814381a081a251a941))).map Grid.toRows)
private def box17503_9_gram1396_run0 : Option (Grid 11) := box17503_9_gram1396_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1396_run0_eq : (box17503_9_gram1394_right.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a0215095a893a853a851a850a891a451a4954384a154a140a1a3814381a081a251a941)) = box17503_9_gram1396_run0 := by decide +kernel

private def box17503_9_gram1396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1396_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a0215095a893a853a851a850a891a451a49543))).map Grid.toRows)
private def box17503_9_gram1396_run8 : Option (Grid 11) := box17503_9_gram1396_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1396_run8_eq : (box17503_9_gram1396_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a0215095a893a853a851a850a891a451a49543)) = box17503_9_gram1396_run8 := by decide +kernel

private def box17503_9_gram1396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1396_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a02150))).map Grid.toRows)
private def box17503_9_gram1396_run16 : Option (Grid 11) := box17503_9_gram1396_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1396_run16_eq : (box17503_9_gram1396_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a02150)) = box17503_9_gram1396_run16 := by decide +kernel

private def box17503_9_gram1396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1396_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a0415031849091809130431093a84098928551a490439052))).map Grid.toRows)
private def box17503_9_gram1396_run24 : Option (Grid 11) := box17503_9_gram1396_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1396_run24_eq : (box17503_9_gram1396_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a0415031849091809130431093a84098928551a490439052)) = box17503_9_gram1396_run24 := by decide +kernel

private def box17503_9_gram1396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1396_run24.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a041503184909180))).map Grid.toRows)
private def box17503_9_gram1396_run32 : Option (Grid 11) := box17503_9_gram1396_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1396_run32_eq : (box17503_9_gram1396_run24.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a041503184909180)) = box17503_9_gram1396_run32 := by decide +kernel

private def box17503_9_gram1396_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1396_run32.bind (run row17503Orientation.signs 2 0x90844093))).map Grid.toRows)
private def box17503_9_gram1396_run40 : Option (Grid 11) := box17503_9_gram1396_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1396_run40_eq : (box17503_9_gram1396_run32.bind (run row17503Orientation.signs 2 0x90844093)) = box17503_9_gram1396_run40 := by decide +kernel

private theorem box17503_9_gram1396_run : box17503_9_gram1394_right.bind (run row17503Orientation.signs 42 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a0215095a893a853a851a850a891a451a4954384a154a140a1a3814381a081a251a941) = box17503_9_gram1396_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a0215095a893a853a851a850a891a451a4954384a154a140a1a3814381a081a251a941 box17503_9_gram1396_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a0215095a893a853a851a850a891a451a49543 box17503_9_gram1396_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a02150 box17503_9_gram1396_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x90844093905250a140a19541a0415031849091809130431093a84098928551a490439052 box17503_9_gram1396_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x90844093905250a140a19541a041503184909180 box17503_9_gram1396_run32_eq (box17503_9_gram1396_run40_eq)))))

def box17503_9_gram1396 : Tree 11 := .close 42 0x90844093905250a140a19541a0415031849091809130431093a84098928551a49043905254a192a14381a251a941503182a0215095a893a853a851a850a891a451a4954384a154a140a1a3814381a081a251a941
private theorem box17503_9_gram1396_checked : box17503_9_gram1396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1394_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1396_run (by decide +kernel)

def box17503_9_gram1394 : Tree 11 := .split 16 0x918393a8a9419183215093a853a851a850a884a1a381a0815081a94190318031 1 10 (141932628100995) box17503_9_gram1395 box17503_9_gram1396
private theorem box17503_9_gram1394_checked : box17503_9_gram1394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1390_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1394_run box17503_9_gram1394_left_eq box17503_9_gram1394_right_eq box17503_9_gram1395_checked box17503_9_gram1396_checked

def box17503_9_gram1390 : Tree 11 := .split 0 0x0 1 8 (186321595754437) box17503_9_gram1391 box17503_9_gram1394
private theorem box17503_9_gram1390_checked : box17503_9_gram1390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1382_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1390_run box17503_9_gram1390_left_eq box17503_9_gram1390_right_eq box17503_9_gram1391_checked box17503_9_gram1394_checked

def box17503_9_gram1382 : Tree 11 := .split 6 0x938191a451a491839381a371 8 10 (-35052199176745) box17503_9_gram1383 box17503_9_gram1390
private theorem box17503_9_gram1382_checked : box17503_9_gram1382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1368_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1382_run box17503_9_gram1382_left_eq box17503_9_gram1382_right_eq box17503_9_gram1383_checked box17503_9_gram1390_checked

def box17503_9_gram1368 : Tree 11 := .split 4 0x9183938191838431 1 10 (135645544046627) box17503_9_gram1369 box17503_9_gram1382
theorem box17503_9_gram1368_checked : box17503_9_gram1368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1352_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1368_run box17503_9_gram1368_left_eq box17503_9_gram1368_right_eq box17503_9_gram1369_checked box17503_9_gram1382_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
