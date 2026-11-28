module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram373_run : box17503_13_gram343_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram343_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram343_right

private def box17503_13_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram343_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram373_left : Option (Grid 11) := box17503_13_gram373_leftRows.map Grid.ofRows
private theorem box17503_13_gram373_left_eq : splitChild? row17503Orientation.signs box17503_13_gram343_right 0 0 1 8 (176191523173517) false = box17503_13_gram373_left := by decide +kernel

private def box17503_13_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram343_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram373_right : Option (Grid 11) := box17503_13_gram373_rightRows.map Grid.ofRows
private theorem box17503_13_gram373_right_eq : splitChild? row17503Orientation.signs box17503_13_gram343_right 0 0 1 8 (176191523173517) true = box17503_13_gram373_right := by decide +kernel

private def box17503_13_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram373_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram374_run0 : Option (Grid 11) := box17503_13_gram374_run0Rows.map Grid.ofRows
private theorem box17503_13_gram374_run0_eq : (box17503_13_gram373_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram374_run0 := by decide +kernel

private theorem box17503_13_gram374_run : box17503_13_gram373_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram374_run0 :=
  box17503_13_gram374_run0_eq

private def box17503_13_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram374_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram374_left : Option (Grid 11) := box17503_13_gram374_leftRows.map Grid.ofRows
private theorem box17503_13_gram374_left_eq : splitChild? row17503Orientation.signs box17503_13_gram374_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram374_left := by decide +kernel

private def box17503_13_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram374_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram374_right : Option (Grid 11) := box17503_13_gram374_rightRows.map Grid.ofRows
private theorem box17503_13_gram374_right_eq : splitChild? row17503Orientation.signs box17503_13_gram374_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram374_right := by decide +kernel

private def box17503_13_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram374_left.bind (run row17503Orientation.signs 8 0x87a187a575a151a8518353a8a083a381))).map Grid.toRows)
private def box17503_13_gram375_run0 : Option (Grid 11) := box17503_13_gram375_run0Rows.map Grid.ofRows
private theorem box17503_13_gram375_run0_eq : (box17503_13_gram374_left.bind (run row17503Orientation.signs 8 0x87a187a575a151a8518353a8a083a381)) = box17503_13_gram375_run0 := by decide +kernel

private theorem box17503_13_gram375_run : box17503_13_gram374_left.bind (run row17503Orientation.signs 8 0x87a187a575a151a8518353a8a083a381) = box17503_13_gram375_run0 :=
  box17503_13_gram375_run0_eq

private def box17503_13_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram375_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram375_left : Option (Grid 11) := box17503_13_gram375_leftRows.map Grid.ofRows
private theorem box17503_13_gram375_left_eq : splitChild? row17503Orientation.signs box17503_13_gram375_run0 0 0 1 10 (64079977208826) false = box17503_13_gram375_left := by decide +kernel

private def box17503_13_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram375_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram375_right : Option (Grid 11) := box17503_13_gram375_rightRows.map Grid.ofRows
private theorem box17503_13_gram375_right_eq : splitChild? row17503Orientation.signs box17503_13_gram375_run0 0 0 1 10 (64079977208826) true = box17503_13_gram375_right := by decide +kernel

private def box17503_13_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram375_left.bind (run row17503Orientation.signs 8 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a285938475a154a19781438182a051a85187a08782a5a9849184708387a184a1a081a251))).map Grid.toRows)
private def box17503_13_gram376_run0 : Option (Grid 11) := box17503_13_gram376_run0Rows.map Grid.ofRows
private theorem box17503_13_gram376_run0_eq : (box17503_13_gram375_left.bind (run row17503Orientation.signs 8 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a285938475a154a19781438182a051a85187a08782a5a9849184708387a184a1a081a251)) = box17503_13_gram376_run0 := by decide +kernel

private def box17503_13_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram376_run0.bind (run row17503Orientation.signs 8 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a285938475a154a19781438182a051a85187a087))).map Grid.toRows)
private def box17503_13_gram376_run8 : Option (Grid 11) := box17503_13_gram376_run8Rows.map Grid.ofRows
private theorem box17503_13_gram376_run8_eq : (box17503_13_gram376_run0.bind (run row17503Orientation.signs 8 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a285938475a154a19781438182a051a85187a087)) = box17503_13_gram376_run8 := by decide +kernel

private def box17503_13_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram376_run8.bind (run row17503Orientation.signs 8 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a2859384))).map Grid.toRows)
private def box17503_13_gram376_run16 : Option (Grid 11) := box17503_13_gram376_run16Rows.map Grid.ofRows
private theorem box17503_13_gram376_run16_eq : (box17503_13_gram376_run8.bind (run row17503Orientation.signs 8 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a2859384)) = box17503_13_gram376_run16 := by decide +kernel

private def box17503_13_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram376_run16.bind (run row17503Orientation.signs 8 0x321021a992763294a94272a142a121a04298))).map Grid.toRows)
private def box17503_13_gram376_run24 : Option (Grid 11) := box17503_13_gram376_run24Rows.map Grid.ofRows
private theorem box17503_13_gram376_run24_eq : (box17503_13_gram376_run16.bind (run row17503Orientation.signs 8 0x321021a992763294a94272a142a121a04298)) = box17503_13_gram376_run24 := by decide +kernel

private def box17503_13_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram376_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_13_gram376_run32 : Option (Grid 11) := box17503_13_gram376_run32Rows.map Grid.ofRows
private theorem box17503_13_gram376_run32_eq : (box17503_13_gram376_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_13_gram376_run32 := by decide +kernel

private theorem box17503_13_gram376_run : box17503_13_gram375_left.bind (run row17503Orientation.signs 33 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a285938475a154a19781438182a051a85187a08782a5a9849184708387a184a1a081a251) = box17503_13_gram376_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a285938475a154a19781438182a051a85187a08782a5a9849184708387a184a1a081a251 box17503_13_gram376_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a285938475a154a19781438182a051a85187a087 box17503_13_gram376_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a2859384 box17503_13_gram376_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a992763294a94272a142a121a04298 box17503_13_gram376_run24_eq (box17503_13_gram376_run32_eq))))

def box17503_13_gram376 : Tree 11 := .close 33 0x321021a992763294a94272a142a121a042989276a2857251425182a021a0a285938475a154a19781438182a051a85187a08782a5a9849184708387a184a1a081a251
private theorem box17503_13_gram376_checked : box17503_13_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram375_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram376_run (by decide +kernel)

private def box17503_13_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram375_right.bind (run row17503Orientation.signs 8 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0a285425182a021a0a28582a0a28582a0a28582a0a25151a8a98484a154a1a081))).map Grid.toRows)
private def box17503_13_gram377_run0 : Option (Grid 11) := box17503_13_gram377_run0Rows.map Grid.ofRows
private theorem box17503_13_gram377_run0_eq : (box17503_13_gram375_right.bind (run row17503Orientation.signs 8 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0a285425182a021a0a28582a0a28582a0a28582a0a25151a8a98484a154a1a081)) = box17503_13_gram377_run0 := by decide +kernel

private def box17503_13_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram377_run0.bind (run row17503Orientation.signs 8 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0a285425182a021a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram377_run8 : Option (Grid 11) := box17503_13_gram377_run8Rows.map Grid.ofRows
private theorem box17503_13_gram377_run8_eq : (box17503_13_gram377_run0.bind (run row17503Orientation.signs 8 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0a285425182a021a0a28582a0a28582a0)) = box17503_13_gram377_run8 := by decide +kernel

private def box17503_13_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram377_run8.bind (run row17503Orientation.signs 8 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram377_run16 : Option (Grid 11) := box17503_13_gram377_run16Rows.map Grid.ofRows
private theorem box17503_13_gram377_run16_eq : (box17503_13_gram377_run8.bind (run row17503Orientation.signs 8 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0)) = box17503_13_gram377_run16 := by decide +kernel

private def box17503_13_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram377_run16.bind (run row17503Orientation.signs 4 0x91a29276a28572a1))).map Grid.toRows)
private def box17503_13_gram377_run24 : Option (Grid 11) := box17503_13_gram377_run24Rows.map Grid.ofRows
private theorem box17503_13_gram377_run24_eq : (box17503_13_gram377_run16.bind (run row17503Orientation.signs 4 0x91a29276a28572a1)) = box17503_13_gram377_run24 := by decide +kernel

private theorem box17503_13_gram377_run : box17503_13_gram375_right.bind (run row17503Orientation.signs 28 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0a285425182a021a0a28582a0a28582a0a28582a0a25151a8a98484a154a1a081) = box17503_13_gram377_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0a285425182a021a0a28582a0a28582a0a28582a0a25151a8a98484a154a1a081 box17503_13_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0a285425182a021a0a28582a0a28582a0 box17503_13_gram377_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0 box17503_13_gram377_run16_eq (box17503_13_gram377_run24_eq)))

private def box17503_13_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram377_run24 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram377_left : Option (Grid 11) := box17503_13_gram377_leftRows.map Grid.ofRows
private theorem box17503_13_gram377_left_eq : splitChild? row17503Orientation.signs box17503_13_gram377_run24 0 0 1 8 (164169362333132) false = box17503_13_gram377_left := by decide +kernel

private def box17503_13_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram377_run24 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram377_right : Option (Grid 11) := box17503_13_gram377_rightRows.map Grid.ofRows
private theorem box17503_13_gram377_right_eq : splitChild? row17503Orientation.signs box17503_13_gram377_run24 0 0 1 8 (164169362333132) true = box17503_13_gram377_right := by decide +kernel

private def box17503_13_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram377_left.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a98491849083904391a284a172a1a981978193814381a081803182a021a0))).map Grid.toRows)
private def box17503_13_gram378_run0 : Option (Grid 11) := box17503_13_gram378_run0Rows.map Grid.ofRows
private theorem box17503_13_gram378_run0_eq : (box17503_13_gram377_left.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a98491849083904391a284a172a1a981978193814381a081803182a021a0)) = box17503_13_gram378_run0 := by decide +kernel

private def box17503_13_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram378_run0.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a98491849083904391a284a172a1))).map Grid.toRows)
private def box17503_13_gram378_run8 : Option (Grid 11) := box17503_13_gram378_run8Rows.map Grid.ofRows
private theorem box17503_13_gram378_run8_eq : (box17503_13_gram378_run0.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a98491849083904391a284a172a1)) = box17503_13_gram378_run8 := by decide +kernel

private def box17503_13_gram378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram378_run8.bind (run row17503Orientation.signs 5 0xa92121a0a98021a99276))).map Grid.toRows)
private def box17503_13_gram378_run16 : Option (Grid 11) := box17503_13_gram378_run16Rows.map Grid.ofRows
private theorem box17503_13_gram378_run16_eq : (box17503_13_gram378_run8.bind (run row17503Orientation.signs 5 0xa92121a0a98021a99276)) = box17503_13_gram378_run16 := by decide +kernel

private theorem box17503_13_gram378_run : box17503_13_gram377_left.bind (run row17503Orientation.signs 21 0xa92121a0a98021a99276a285a98491849083904391a284a172a1a981978193814381a081803182a021a0) = box17503_13_gram378_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa92121a0a98021a99276a285a98491849083904391a284a172a1a981978193814381a081803182a021a0 box17503_13_gram378_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa92121a0a98021a99276a285a98491849083904391a284a172a1 box17503_13_gram378_run8_eq (box17503_13_gram378_run16_eq))

def box17503_13_gram378 : Tree 11 := .close 21 0xa92121a0a98021a99276a285a98491849083904391a284a172a1a981978193814381a081803182a021a0
private theorem box17503_13_gram378_checked : box17503_13_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram377_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram378_run (by decide +kernel)

private def box17503_13_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram377_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285918484a192a1a9819781a081803182a0))).map Grid.toRows)
private def box17503_13_gram379_run0 : Option (Grid 11) := box17503_13_gram379_run0Rows.map Grid.ofRows
private theorem box17503_13_gram379_run0_eq : (box17503_13_gram377_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285918484a192a1a9819781a081803182a0)) = box17503_13_gram379_run0 := by decide +kernel

private def box17503_13_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram379_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285))).map Grid.toRows)
private def box17503_13_gram379_run8 : Option (Grid 11) := box17503_13_gram379_run8Rows.map Grid.ofRows
private theorem box17503_13_gram379_run8_eq : (box17503_13_gram379_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285)) = box17503_13_gram379_run8 := by decide +kernel

private theorem box17503_13_gram379_run : box17503_13_gram377_right.bind (run row17503Orientation.signs 16 0xa94292a142a1a92121a042989276a285918484a192a1a9819781a081803182a0) = box17503_13_gram379_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa94292a142a1a92121a042989276a285918484a192a1a9819781a081803182a0 box17503_13_gram379_run0_eq (box17503_13_gram379_run8_eq)

def box17503_13_gram379 : Tree 11 := .close 16 0xa94292a142a1a92121a042989276a285918484a192a1a9819781a081803182a0
private theorem box17503_13_gram379_checked : box17503_13_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram377_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram379_run (by decide +kernel)

def box17503_13_gram377 : Tree 11 := .split 28 0x91a29276a28572a182a021a0a28582a0a28582a0a28582a0a285425182a021a0a28582a0a28582a0a28582a0a25151a8a98484a154a1a081 1 8 (164169362333132) box17503_13_gram378 box17503_13_gram379
private theorem box17503_13_gram377_checked : box17503_13_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram375_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram377_run box17503_13_gram377_left_eq box17503_13_gram377_right_eq box17503_13_gram378_checked box17503_13_gram379_checked

def box17503_13_gram375 : Tree 11 := .split 8 0x87a187a575a151a8518353a8a083a381 1 10 (64079977208826) box17503_13_gram376 box17503_13_gram377
private theorem box17503_13_gram375_checked : box17503_13_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram374_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram375_run box17503_13_gram375_left_eq box17503_13_gram375_right_eq box17503_13_gram376_checked box17503_13_gram377_checked

private def box17503_13_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram374_right.bind (run row17503Orientation.signs 8 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087708387a1875375a1a251904151a8518390434381a081408153a8a08384a1a381))).map Grid.toRows)
private def box17503_13_gram380_run0 : Option (Grid 11) := box17503_13_gram380_run0Rows.map Grid.ofRows
private theorem box17503_13_gram380_run0_eq : (box17503_13_gram374_right.bind (run row17503Orientation.signs 8 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087708387a1875375a1a251904151a8518390434381a081408153a8a08384a1a381)) = box17503_13_gram380_run0 := by decide +kernel

private def box17503_13_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram380_run0.bind (run row17503Orientation.signs 8 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087708387a1875375a1a251904151a85183))).map Grid.toRows)
private def box17503_13_gram380_run8 : Option (Grid 11) := box17503_13_gram380_run8Rows.map Grid.ofRows
private theorem box17503_13_gram380_run8_eq : (box17503_13_gram380_run0.bind (run row17503Orientation.signs 8 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087708387a1875375a1a251904151a85183)) = box17503_13_gram380_run8 := by decide +kernel

private def box17503_13_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram380_run8.bind (run row17503Orientation.signs 8 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087))).map Grid.toRows)
private def box17503_13_gram380_run16 : Option (Grid 11) := box17503_13_gram380_run16Rows.map Grid.ofRows
private theorem box17503_13_gram380_run16_eq : (box17503_13_gram380_run8.bind (run row17503Orientation.signs 8 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087)) = box17503_13_gram380_run16 := by decide +kernel

private def box17503_13_gram380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram380_run16.bind (run row17503Orientation.signs 8 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a0))).map Grid.toRows)
private def box17503_13_gram380_run24 : Option (Grid 11) := box17503_13_gram380_run24Rows.map Grid.ofRows
private theorem box17503_13_gram380_run24_eq : (box17503_13_gram380_run16.bind (run row17503Orientation.signs 8 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a0)) = box17503_13_gram380_run24 := by decide +kernel

private def box17503_13_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram380_run24.bind (run row17503Orientation.signs 8 0x914242989276976292a172a142a19781a941a28591a282a021a0))).map Grid.toRows)
private def box17503_13_gram380_run32 : Option (Grid 11) := box17503_13_gram380_run32Rows.map Grid.ofRows
private theorem box17503_13_gram380_run32_eq : (box17503_13_gram380_run24.bind (run row17503Orientation.signs 8 0x914242989276976292a172a142a19781a941a28591a282a021a0)) = box17503_13_gram380_run32 := by decide +kernel

private def box17503_13_gram380_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram380_run32.bind (run row17503Orientation.signs 5 0x914242989276976292a1))).map Grid.toRows)
private def box17503_13_gram380_run40 : Option (Grid 11) := box17503_13_gram380_run40Rows.map Grid.ofRows
private theorem box17503_13_gram380_run40_eq : (box17503_13_gram380_run32.bind (run row17503Orientation.signs 5 0x914242989276976292a1)) = box17503_13_gram380_run40 := by decide +kernel

private theorem box17503_13_gram380_run : box17503_13_gram374_right.bind (run row17503Orientation.signs 45 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087708387a1875375a1a251904151a8518390434381a081408153a8a08384a1a381) = box17503_13_gram380_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087708387a1875375a1a251904151a8518390434381a081408153a8a08384a1a381 box17503_13_gram380_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087708387a1875375a1a251904151a85183 box17503_13_gram380_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087 box17503_13_gram380_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a0 box17503_13_gram380_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x914242989276976292a172a142a19781a941a28591a282a021a0 box17503_13_gram380_run32_eq (box17503_13_gram380_run40_eq)))))

def box17503_13_gram380 : Tree 11 := .close 45 0x914242989276976292a172a142a19781a941a28591a282a021a09276a28572a182a021a0a285425182a021a0a28582a0a28554a182a0a980a087708387a1875375a1a251904151a8518390434381a081408153a8a08384a1a381
private theorem box17503_13_gram380_checked : box17503_13_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram374_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram380_run (by decide +kernel)

def box17503_13_gram374 : Tree 11 := .split 1 0x8031 8 10 (-113591201807177) box17503_13_gram375 box17503_13_gram380
private theorem box17503_13_gram374_checked : box17503_13_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram373_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram374_run box17503_13_gram374_left_eq box17503_13_gram374_right_eq box17503_13_gram375_checked box17503_13_gram380_checked

private def box17503_13_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram373_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_13_gram381_run0 : Option (Grid 11) := box17503_13_gram381_run0Rows.map Grid.ofRows
private theorem box17503_13_gram381_run0_eq : (box17503_13_gram373_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram381_run0 := by decide +kernel

private theorem box17503_13_gram381_run : box17503_13_gram373_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram381_run0 :=
  box17503_13_gram381_run0_eq

private def box17503_13_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram381_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram381_left : Option (Grid 11) := box17503_13_gram381_leftRows.map Grid.ofRows
private theorem box17503_13_gram381_left_eq : splitChild? row17503Orientation.signs box17503_13_gram381_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram381_left := by decide +kernel

private def box17503_13_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram381_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram381_right : Option (Grid 11) := box17503_13_gram381_rightRows.map Grid.ofRows
private theorem box17503_13_gram381_right_eq : splitChild? row17503Orientation.signs box17503_13_gram381_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram381_right := by decide +kernel

private def box17503_13_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram381_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram382_run0 : Option (Grid 11) := box17503_13_gram382_run0Rows.map Grid.ofRows
private theorem box17503_13_gram382_run0_eq : (box17503_13_gram381_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram382_run0 := by decide +kernel

private theorem box17503_13_gram382_run : box17503_13_gram381_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_13_gram382_run0 :=
  box17503_13_gram382_run0_eq

private def box17503_13_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram382_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram382_left : Option (Grid 11) := box17503_13_gram382_leftRows.map Grid.ofRows
private theorem box17503_13_gram382_left_eq : splitChild? row17503Orientation.signs box17503_13_gram382_run0 0 0 1 10 (64079977208826) false = box17503_13_gram382_left := by decide +kernel

private def box17503_13_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram382_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram382_right : Option (Grid 11) := box17503_13_gram382_rightRows.map Grid.ofRows
private theorem box17503_13_gram382_right_eq : splitChild? row17503Orientation.signs box17503_13_gram382_run0 0 0 1 10 (64079977208826) true = box17503_13_gram382_right := by decide +kernel

private def box17503_13_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram382_left.bind (run row17503Orientation.signs 6 0xa0414031438153a8a381a371))).map Grid.toRows)
private def box17503_13_gram383_run0 : Option (Grid 11) := box17503_13_gram383_run0Rows.map Grid.ofRows
private theorem box17503_13_gram383_run0_eq : (box17503_13_gram382_left.bind (run row17503Orientation.signs 6 0xa0414031438153a8a381a371)) = box17503_13_gram383_run0 := by decide +kernel

private theorem box17503_13_gram383_run : box17503_13_gram382_left.bind (run row17503Orientation.signs 6 0xa0414031438153a8a381a371) = box17503_13_gram383_run0 :=
  box17503_13_gram383_run0_eq

private def box17503_13_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram383_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram383_left : Option (Grid 11) := box17503_13_gram383_leftRows.map Grid.ofRows
private theorem box17503_13_gram383_left_eq : splitChild? row17503Orientation.signs box17503_13_gram383_run0 0 0 1 8 (188213684013902) false = box17503_13_gram383_left := by decide +kernel

private def box17503_13_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram383_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram383_right : Option (Grid 11) := box17503_13_gram383_rightRows.map Grid.ofRows
private theorem box17503_13_gram383_right_eq : splitChild? row17503Orientation.signs box17503_13_gram383_run0 0 0 1 8 (188213684013902) true = box17503_13_gram383_right := by decide +kernel

private def box17503_13_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram383_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a98075a190a1a251a941904151a89184518384a140a1a0818031))).map Grid.toRows)
private def box17503_13_gram384_run0 : Option (Grid 11) := box17503_13_gram384_run0Rows.map Grid.ofRows
private theorem box17503_13_gram384_run0_eq : (box17503_13_gram383_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a98075a190a1a251a941904151a89184518384a140a1a0818031)) = box17503_13_gram384_run0 := by decide +kernel

private def box17503_13_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram384_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a98075a190a1a251a941))).map Grid.toRows)
private def box17503_13_gram384_run8 : Option (Grid 11) := box17503_13_gram384_run8Rows.map Grid.ofRows
private theorem box17503_13_gram384_run8_eq : (box17503_13_gram384_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a98075a190a1a251a941)) = box17503_13_gram384_run8 := by decide +kernel

private def box17503_13_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram384_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a28597a1))).map Grid.toRows)
private def box17503_13_gram384_run16 : Option (Grid 11) := box17503_13_gram384_run16Rows.map Grid.ofRows
private theorem box17503_13_gram384_run16_eq : (box17503_13_gram384_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a28597a1)) = box17503_13_gram384_run16 := by decide +kernel

private theorem box17503_13_gram384_run : box17503_13_gram383_left.bind (run row17503Orientation.signs 21 0xa21021a99276a28597a1725182a021a0a98075a190a1a251a941904151a89184518384a140a1a0818031) = box17503_13_gram384_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a28597a1725182a021a0a98075a190a1a251a941904151a89184518384a140a1a0818031 box17503_13_gram384_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a28597a1725182a021a0a98075a190a1a251a941 box17503_13_gram384_run8_eq (box17503_13_gram384_run16_eq))

def box17503_13_gram384 : Tree 11 := .close 21 0xa21021a99276a28597a1725182a021a0a98075a190a1a251a941904151a89184518384a140a1a0818031
private theorem box17503_13_gram384_checked : box17503_13_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram383_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram384_run (by decide +kernel)

private def box17503_13_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram383_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_13_gram385_run0 : Option (Grid 11) := box17503_13_gram385_run0Rows.map Grid.ofRows
private theorem box17503_13_gram385_run0_eq : (box17503_13_gram383_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041512050a8918484a140a1a0818031)) = box17503_13_gram385_run0 := by decide +kernel

private def box17503_13_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram385_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a84381))).map Grid.toRows)
private def box17503_13_gram385_run8 : Option (Grid 11) := box17503_13_gram385_run8Rows.map Grid.ofRows
private theorem box17503_13_gram385_run8_eq : (box17503_13_gram385_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a84381)) = box17503_13_gram385_run8 := by decide +kernel

private def box17503_13_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram385_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980))).map Grid.toRows)
private def box17503_13_gram385_run16 : Option (Grid 11) := box17503_13_gram385_run16Rows.map Grid.ofRows
private theorem box17503_13_gram385_run16_eq : (box17503_13_gram385_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980)) = box17503_13_gram385_run16 := by decide +kernel

private def box17503_13_gram385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram385_run16.bind (run row17503Orientation.signs 3 0xa52121a05120))).map Grid.toRows)
private def box17503_13_gram385_run24 : Option (Grid 11) := box17503_13_gram385_run24Rows.map Grid.ofRows
private theorem box17503_13_gram385_run24_eq : (box17503_13_gram385_run16.bind (run row17503Orientation.signs 3 0xa52121a05120)) = box17503_13_gram385_run24 := by decide +kernel

private theorem box17503_13_gram385_run : box17503_13_gram383_right.bind (run row17503Orientation.signs 27 0xa52121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041512050a8918484a140a1a0818031) = box17503_13_gram385_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa52121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041512050a8918484a140a1a0818031 box17503_13_gram385_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa52121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a84381 box17503_13_gram385_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121a05120a21021a9927697a1a251725121a0a980 box17503_13_gram385_run16_eq (box17503_13_gram385_run24_eq)))

def box17503_13_gram385 : Tree 11 := .close 27 0xa52121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041512050a8918484a140a1a0818031
private theorem box17503_13_gram385_checked : box17503_13_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram383_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram385_run (by decide +kernel)

def box17503_13_gram383 : Tree 11 := .split 6 0xa0414031438153a8a381a371 1 8 (188213684013902) box17503_13_gram384 box17503_13_gram385
private theorem box17503_13_gram383_checked : box17503_13_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram382_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram383_run box17503_13_gram383_left_eq box17503_13_gram383_right_eq box17503_13_gram384_checked box17503_13_gram385_checked

private def box17503_13_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram382_right.bind (run row17503Orientation.signs 8 0xa041904140314381a94191a884a140a1a081))).map Grid.toRows)
private def box17503_13_gram386_run0 : Option (Grid 11) := box17503_13_gram386_run0Rows.map Grid.ofRows
private theorem box17503_13_gram386_run0_eq : (box17503_13_gram382_right.bind (run row17503Orientation.signs 8 0xa041904140314381a94191a884a140a1a081)) = box17503_13_gram386_run0 := by decide +kernel

private def box17503_13_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram386_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram386_run8 : Option (Grid 11) := box17503_13_gram386_run8Rows.map Grid.ofRows
private theorem box17503_13_gram386_run8_eq : (box17503_13_gram386_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram386_run8 := by decide +kernel

private theorem box17503_13_gram386_run : box17503_13_gram382_right.bind (run row17503Orientation.signs 9 0xa041904140314381a94191a884a140a1a081) = box17503_13_gram386_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa041904140314381a94191a884a140a1a081 box17503_13_gram386_run0_eq (box17503_13_gram386_run8_eq)

private def box17503_13_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram386_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram386_left : Option (Grid 11) := box17503_13_gram386_leftRows.map Grid.ofRows
private theorem box17503_13_gram386_left_eq : splitChild? row17503Orientation.signs box17503_13_gram386_run8 0 0 1 8 (188213684013902) false = box17503_13_gram386_left := by decide +kernel

private def box17503_13_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram386_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram386_right : Option (Grid 11) := box17503_13_gram386_rightRows.map Grid.ofRows
private theorem box17503_13_gram386_right_eq : splitChild? row17503Orientation.signs box17503_13_gram386_run8 0 0 1 8 (188213684013902) true = box17503_13_gram386_right := by decide +kernel

private def box17503_13_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram386_left.bind (run row17503Orientation.signs 8 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1a251403151a8938443812150512053a851a850a8918484a190a140a1a0818031))).map Grid.toRows)
private def box17503_13_gram387_run0 : Option (Grid 11) := box17503_13_gram387_run0Rows.map Grid.ofRows
private theorem box17503_13_gram387_run0_eq : (box17503_13_gram386_left.bind (run row17503Orientation.signs 8 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1a251403151a8938443812150512053a851a850a8918484a190a140a1a0818031)) = box17503_13_gram387_run0 := by decide +kernel

private def box17503_13_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram387_run0.bind (run row17503Orientation.signs 8 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1a251403151a8938443812150512053a8))).map Grid.toRows)
private def box17503_13_gram387_run8 : Option (Grid 11) := box17503_13_gram387_run8Rows.map Grid.ofRows
private theorem box17503_13_gram387_run8_eq : (box17503_13_gram387_run0.bind (run row17503Orientation.signs 8 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1a251403151a8938443812150512053a8)) = box17503_13_gram387_run8 := by decide +kernel

private def box17503_13_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram387_run8.bind (run row17503Orientation.signs 8 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1))).map Grid.toRows)
private def box17503_13_gram387_run16 : Option (Grid 11) := box17503_13_gram387_run16Rows.map Grid.ofRows
private theorem box17503_13_gram387_run16_eq : (box17503_13_gram387_run8.bind (run row17503Orientation.signs 8 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1)) = box17503_13_gram387_run16 := by decide +kernel

private def box17503_13_gram387_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram387_run16.bind (run row17503Orientation.signs 8 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a25172514251))).map Grid.toRows)
private def box17503_13_gram387_run24 : Option (Grid 11) := box17503_13_gram387_run24Rows.map Grid.ofRows
private theorem box17503_13_gram387_run24_eq : (box17503_13_gram387_run16.bind (run row17503Orientation.signs 8 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a25172514251)) = box17503_13_gram387_run24 := by decide +kernel

private def box17503_13_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram387_run24.bind (run row17503Orientation.signs 8 0x928582944293934292a142a1a25182a021a03210))).map Grid.toRows)
private def box17503_13_gram387_run32 : Option (Grid 11) := box17503_13_gram387_run32Rows.map Grid.ofRows
private theorem box17503_13_gram387_run32_eq : (box17503_13_gram387_run24.bind (run row17503Orientation.signs 8 0x928582944293934292a142a1a25182a021a03210)) = box17503_13_gram387_run32 := by decide +kernel

private def box17503_13_gram387_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram387_run32.bind (run row17503Orientation.signs 2 0x92858294))).map Grid.toRows)
private def box17503_13_gram387_run40 : Option (Grid 11) := box17503_13_gram387_run40Rows.map Grid.ofRows
private theorem box17503_13_gram387_run40_eq : (box17503_13_gram387_run32.bind (run row17503Orientation.signs 2 0x92858294)) = box17503_13_gram387_run40 := by decide +kernel

private theorem box17503_13_gram387_run : box17503_13_gram386_left.bind (run row17503Orientation.signs 42 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1a251403151a8938443812150512053a851a850a8918484a190a140a1a0818031) = box17503_13_gram387_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1a251403151a8938443812150512053a851a850a8918484a190a140a1a0818031 box17503_13_gram387_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1a251403151a8938443812150512053a8 box17503_13_gram387_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1 box17503_13_gram387_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a25172514251 box17503_13_gram387_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x928582944293934292a142a1a25182a021a03210 box17503_13_gram387_run32_eq (box17503_13_gram387_run40_eq)))))

def box17503_13_gram387 : Tree 11 := .close 42 0x928582944293934292a142a1a25182a021a0321021a94298927697a192a1a2517251425182a021a0a98082a59084954375a154a1a251403151a8938443812150512053a851a850a8918484a190a140a1a0818031
private theorem box17503_13_gram387_checked : box17503_13_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram386_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram387_run (by decide +kernel)

private def box17503_13_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram386_right.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25121a051a8512050a8938497a14381a941a041403191a884a14381a08184318031))).map Grid.toRows)
private def box17503_13_gram388_run0 : Option (Grid 11) := box17503_13_gram388_run0Rows.map Grid.ofRows
private theorem box17503_13_gram388_run0_eq : (box17503_13_gram386_right.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25121a051a8512050a8938497a14381a941a041403191a884a14381a08184318031)) = box17503_13_gram388_run0 := by decide +kernel

private def box17503_13_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram388_run0.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25121a051a8512050a8938497a14381a941))).map Grid.toRows)
private def box17503_13_gram388_run8 : Option (Grid 11) := box17503_13_gram388_run8Rows.map Grid.ofRows
private theorem box17503_13_gram388_run8_eq : (box17503_13_gram388_run0.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25121a051a8512050a8938497a14381a941)) = box17503_13_gram388_run8 := by decide +kernel

private def box17503_13_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram388_run8.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a251))).map Grid.toRows)
private def box17503_13_gram388_run16 : Option (Grid 11) := box17503_13_gram388_run16Rows.map Grid.ofRows
private theorem box17503_13_gram388_run16_eq : (box17503_13_gram388_run8.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a251)) = box17503_13_gram388_run16 := by decide +kernel

private def box17503_13_gram388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram388_run16.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a0))).map Grid.toRows)
private def box17503_13_gram388_run24 : Option (Grid 11) := box17503_13_gram388_run24Rows.map Grid.ofRows
private theorem box17503_13_gram388_run24_eq : (box17503_13_gram388_run16.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a0)) = box17503_13_gram388_run24 := by decide +kernel

private def box17503_13_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram388_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_13_gram388_run32 : Option (Grid 11) := box17503_13_gram388_run32Rows.map Grid.ofRows
private theorem box17503_13_gram388_run32_eq : (box17503_13_gram388_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_13_gram388_run32 := by decide +kernel

private theorem box17503_13_gram388_run : box17503_13_gram386_right.bind (run row17503Orientation.signs 33 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25121a051a8512050a8938497a14381a941a041403191a884a14381a08184318031) = box17503_13_gram388_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25121a051a8512050a8938497a14381a941a041403191a884a14381a08184318031 box17503_13_gram388_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25121a051a8512050a8938497a14381a941 box17503_13_gram388_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a251 box17503_13_gram388_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a99276329492a142a1a251725121a0 box17503_13_gram388_run24_eq (box17503_13_gram388_run32_eq))))

def box17503_13_gram388 : Tree 11 := .close 33 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25121a051a8512050a8938497a14381a941a041403191a884a14381a08184318031
private theorem box17503_13_gram388_checked : box17503_13_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram386_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram388_run (by decide +kernel)

def box17503_13_gram386 : Tree 11 := .split 9 0xa041904140314381a94191a884a140a1a081 1 8 (188213684013902) box17503_13_gram387 box17503_13_gram388
private theorem box17503_13_gram386_checked : box17503_13_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram382_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram386_run box17503_13_gram386_left_eq box17503_13_gram386_right_eq box17503_13_gram387_checked box17503_13_gram388_checked

def box17503_13_gram382 : Tree 11 := .split 1 0xa285 1 10 (64079977208826) box17503_13_gram383 box17503_13_gram386
private theorem box17503_13_gram382_checked : box17503_13_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram381_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram382_run box17503_13_gram382_left_eq box17503_13_gram382_right_eq box17503_13_gram383_checked box17503_13_gram386_checked

private def box17503_13_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram381_right.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_13_gram389_run0 : Option (Grid 11) := box17503_13_gram389_run0Rows.map Grid.ofRows
private theorem box17503_13_gram389_run0_eq : (box17503_13_gram381_right.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_13_gram389_run0 := by decide +kernel

private theorem box17503_13_gram389_run : box17503_13_gram381_right.bind (run row17503Orientation.signs 2 0x40314381) = box17503_13_gram389_run0 :=
  box17503_13_gram389_run0_eq

private def box17503_13_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram389_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram389_left : Option (Grid 11) := box17503_13_gram389_leftRows.map Grid.ofRows
private theorem box17503_13_gram389_left_eq : splitChild? row17503Orientation.signs box17503_13_gram389_run0 0 0 1 10 (64079977208826) false = box17503_13_gram389_left := by decide +kernel

private def box17503_13_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram389_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram389_right : Option (Grid 11) := box17503_13_gram389_rightRows.map Grid.ofRows
private theorem box17503_13_gram389_right_eq : splitChild? row17503Orientation.signs box17503_13_gram389_run0 0 0 1 10 (64079977208826) true = box17503_13_gram389_right := by decide +kernel

private def box17503_13_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram389_left.bind (run row17503Orientation.signs 4 0x518353a8a381a041))).map Grid.toRows)
private def box17503_13_gram390_run0 : Option (Grid 11) := box17503_13_gram390_run0Rows.map Grid.ofRows
private theorem box17503_13_gram390_run0_eq : (box17503_13_gram389_left.bind (run row17503Orientation.signs 4 0x518353a8a381a041)) = box17503_13_gram390_run0 := by decide +kernel

private theorem box17503_13_gram390_run : box17503_13_gram389_left.bind (run row17503Orientation.signs 4 0x518353a8a381a041) = box17503_13_gram390_run0 :=
  box17503_13_gram390_run0_eq

private def box17503_13_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram390_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram390_left : Option (Grid 11) := box17503_13_gram390_leftRows.map Grid.ofRows
private theorem box17503_13_gram390_left_eq : splitChild? row17503Orientation.signs box17503_13_gram390_run0 0 0 1 8 (188213684013902) false = box17503_13_gram390_left := by decide +kernel

private def box17503_13_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram390_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram390_right : Option (Grid 11) := box17503_13_gram390_rightRows.map Grid.ofRows
private theorem box17503_13_gram390_right_eq : splitChild? row17503Orientation.signs box17503_13_gram390_run0 0 0 1 8 (188213684013902) true = box17503_13_gram390_right := by decide +kernel

private def box17503_13_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram390_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram391_run0 : Option (Grid 11) := box17503_13_gram391_run0Rows.map Grid.ofRows
private theorem box17503_13_gram391_run0_eq : (box17503_13_gram390_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a981a251215051a850a8918484a1a0818031)) = box17503_13_gram391_run0 := by decide +kernel

private def box17503_13_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram391_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a981))).map Grid.toRows)
private def box17503_13_gram391_run8 : Option (Grid 11) := box17503_13_gram391_run8Rows.map Grid.ofRows
private theorem box17503_13_gram391_run8_eq : (box17503_13_gram391_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a981)) = box17503_13_gram391_run8 := by decide +kernel

private def box17503_13_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram391_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_13_gram391_run16 : Option (Grid 11) := box17503_13_gram391_run16Rows.map Grid.ofRows
private theorem box17503_13_gram391_run16_eq : (box17503_13_gram391_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_13_gram391_run16 := by decide +kernel

private theorem box17503_13_gram391_run : box17503_13_gram390_left.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a1a25182a021a0a981a251215051a850a8918484a1a0818031) = box17503_13_gram391_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a1a25182a021a0a981a251215051a850a8918484a1a0818031 box17503_13_gram391_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a1a25182a021a0a981 box17503_13_gram391_run8_eq (box17503_13_gram391_run16_eq))

def box17503_13_gram391 : Tree 11 := .close 17 0x21a77296a28597a192a1a25182a021a0a981a251215051a850a8918484a1a0818031
private theorem box17503_13_gram391_checked : box17503_13_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram390_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram391_run (by decide +kernel)

private def box17503_13_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram390_right.bind (run row17503Orientation.signs 8 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a98093849084904375a154a14381a2519041215051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_13_gram392_run0 : Option (Grid 11) := box17503_13_gram392_run0Rows.map Grid.ofRows
private theorem box17503_13_gram392_run0_eq : (box17503_13_gram390_right.bind (run row17503Orientation.signs 8 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a98093849084904375a154a14381a2519041215051a850a8918484a140a1a0818031)) = box17503_13_gram392_run0 := by decide +kernel

private def box17503_13_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram392_run0.bind (run row17503Orientation.signs 8 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a98093849084904375a154a14381a2519041))).map Grid.toRows)
private def box17503_13_gram392_run8 : Option (Grid 11) := box17503_13_gram392_run8Rows.map Grid.ofRows
private theorem box17503_13_gram392_run8_eq : (box17503_13_gram392_run0.bind (run row17503Orientation.signs 8 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a98093849084904375a154a14381a2519041)) = box17503_13_gram392_run8 := by decide +kernel

private def box17503_13_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram392_run8.bind (run row17503Orientation.signs 8 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a980))).map Grid.toRows)
private def box17503_13_gram392_run16 : Option (Grid 11) := box17503_13_gram392_run16Rows.map Grid.ofRows
private theorem box17503_13_gram392_run16_eq : (box17503_13_gram392_run8.bind (run row17503Orientation.signs 8 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a980)) = box17503_13_gram392_run16 := by decide +kernel

private def box17503_13_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram392_run16.bind (run row17503Orientation.signs 7 0x943242a121a0321021a942989276))).map Grid.toRows)
private def box17503_13_gram392_run24 : Option (Grid 11) := box17503_13_gram392_run24Rows.map Grid.ofRows
private theorem box17503_13_gram392_run24_eq : (box17503_13_gram392_run16.bind (run row17503Orientation.signs 7 0x943242a121a0321021a942989276)) = box17503_13_gram392_run24 := by decide +kernel

private theorem box17503_13_gram392_run : box17503_13_gram390_right.bind (run row17503Orientation.signs 31 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a98093849084904375a154a14381a2519041215051a850a8918484a140a1a0818031) = box17503_13_gram392_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a98093849084904375a154a14381a2519041215051a850a8918484a140a1a0818031 box17503_13_gram392_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a98093849084904375a154a14381a2519041 box17503_13_gram392_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a980 box17503_13_gram392_run16_eq (box17503_13_gram392_run24_eq)))

def box17503_13_gram392 : Tree 11 := .close 31 0x943242a121a0321021a94298927697a192a1a2517251425182a021a0a98093849084904375a154a14381a2519041215051a850a8918484a140a1a0818031
private theorem box17503_13_gram392_checked : box17503_13_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram390_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram392_run (by decide +kernel)

def box17503_13_gram390 : Tree 11 := .split 4 0x518353a8a381a041 1 8 (188213684013902) box17503_13_gram391 box17503_13_gram392
private theorem box17503_13_gram390_checked : box17503_13_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram389_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram390_run box17503_13_gram390_left_eq box17503_13_gram390_right_eq box17503_13_gram391_checked box17503_13_gram392_checked

private def box17503_13_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram389_right.bind (run row17503Orientation.signs 4 0xa04153a8a381a371))).map Grid.toRows)
private def box17503_13_gram393_run0 : Option (Grid 11) := box17503_13_gram393_run0Rows.map Grid.ofRows
private theorem box17503_13_gram393_run0_eq : (box17503_13_gram389_right.bind (run row17503Orientation.signs 4 0xa04153a8a381a371)) = box17503_13_gram393_run0 := by decide +kernel

private theorem box17503_13_gram393_run : box17503_13_gram389_right.bind (run row17503Orientation.signs 4 0xa04153a8a381a371) = box17503_13_gram393_run0 :=
  box17503_13_gram393_run0_eq

private def box17503_13_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram393_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram393_left : Option (Grid 11) := box17503_13_gram393_leftRows.map Grid.ofRows
private theorem box17503_13_gram393_left_eq : splitChild? row17503Orientation.signs box17503_13_gram393_run0 0 0 1 8 (188213684013902) false = box17503_13_gram393_left := by decide +kernel

private def box17503_13_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram393_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram393_right : Option (Grid 11) := box17503_13_gram393_rightRows.map Grid.ofRows
private theorem box17503_13_gram393_right_eq : splitChild? row17503Orientation.signs box17503_13_gram393_run0 0 0 1 8 (188213684013902) true = box17503_13_gram393_right := by decide +kernel

private def box17503_13_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram393_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a9809084904375a190a1a98143814081a251903151a850a893849184518384a1a0818031))).map Grid.toRows)
private def box17503_13_gram394_run0 : Option (Grid 11) := box17503_13_gram394_run0Rows.map Grid.ofRows
private theorem box17503_13_gram394_run0_eq : (box17503_13_gram393_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a9809084904375a190a1a98143814081a251903151a850a893849184518384a1a0818031)) = box17503_13_gram394_run0 := by decide +kernel

private def box17503_13_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram394_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a9809084904375a190a1a98143814081a2519031))).map Grid.toRows)
private def box17503_13_gram394_run8 : Option (Grid 11) := box17503_13_gram394_run8Rows.map Grid.ofRows
private theorem box17503_13_gram394_run8_eq : (box17503_13_gram394_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a9809084904375a190a1a98143814081a2519031)) = box17503_13_gram394_run8 := by decide +kernel

private def box17503_13_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram394_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a9809084))).map Grid.toRows)
private def box17503_13_gram394_run16 : Option (Grid 11) := box17503_13_gram394_run16Rows.map Grid.ofRows
private theorem box17503_13_gram394_run16_eq : (box17503_13_gram394_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a9809084)) = box17503_13_gram394_run16 := by decide +kernel

private def box17503_13_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram394_run16.bind (run row17503Orientation.signs 3 0x8051512021a9))).map Grid.toRows)
private def box17503_13_gram394_run24 : Option (Grid 11) := box17503_13_gram394_run24Rows.map Grid.ofRows
private theorem box17503_13_gram394_run24_eq : (box17503_13_gram394_run16.bind (run row17503Orientation.signs 3 0x8051512021a9)) = box17503_13_gram394_run24 := by decide +kernel

private theorem box17503_13_gram394_run : box17503_13_gram393_left.bind (run row17503Orientation.signs 27 0x8051512021a99276a28597a1725182a021a0a9809084904375a190a1a98143814081a251903151a850a893849184518384a1a0818031) = box17503_13_gram394_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8051512021a99276a28597a1725182a021a0a9809084904375a190a1a98143814081a251903151a850a893849184518384a1a0818031 box17503_13_gram394_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8051512021a99276a28597a1725182a021a0a9809084904375a190a1a98143814081a2519031 box17503_13_gram394_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8051512021a99276a28597a1725182a021a0a9809084 box17503_13_gram394_run16_eq (box17503_13_gram394_run24_eq)))

def box17503_13_gram394 : Tree 11 := .close 27 0x8051512021a99276a28597a1725182a021a0a9809084904375a190a1a98143814081a251903151a850a893849184518384a1a0818031
private theorem box17503_13_gram394_checked : box17503_13_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram393_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram394_run (by decide +kernel)

private def box17503_13_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram393_right.bind (run row17503Orientation.signs 8 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a175a154a14381a94190412150512053a891a851a850a884a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram395_run0 : Option (Grid 11) := box17503_13_gram395_run0Rows.map Grid.ofRows
private theorem box17503_13_gram395_run0_eq : (box17503_13_gram393_right.bind (run row17503Orientation.signs 8 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a175a154a14381a94190412150512053a891a851a850a884a140a1a381a0818031)) = box17503_13_gram395_run0 := by decide +kernel

private def box17503_13_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram395_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a175a154a14381a94190412150512053a8))).map Grid.toRows)
private def box17503_13_gram395_run8 : Option (Grid 11) := box17503_13_gram395_run8Rows.map Grid.ofRows
private theorem box17503_13_gram395_run8_eq : (box17503_13_gram395_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a175a154a14381a94190412150512053a8)) = box17503_13_gram395_run8 := by decide +kernel

private def box17503_13_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram395_run8.bind (run row17503Orientation.signs 8 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a1))).map Grid.toRows)
private def box17503_13_gram395_run16 : Option (Grid 11) := box17503_13_gram395_run16Rows.map Grid.ofRows
private theorem box17503_13_gram395_run16_eq : (box17503_13_gram395_run8.bind (run row17503Orientation.signs 8 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a1)) = box17503_13_gram395_run16 := by decide +kernel

private def box17503_13_gram395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram395_run16.bind (run row17503Orientation.signs 8 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a1))).map Grid.toRows)
private def box17503_13_gram395_run24 : Option (Grid 11) := box17503_13_gram395_run24Rows.map Grid.ofRows
private theorem box17503_13_gram395_run24_eq : (box17503_13_gram395_run16.bind (run row17503Orientation.signs 8 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a1)) = box17503_13_gram395_run24 := by decide +kernel

private def box17503_13_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram395_run24.bind (run row17503Orientation.signs 8 0x927697a492a1a251a94121a0a920927691a2905292a1a25172515021))).map Grid.toRows)
private def box17503_13_gram395_run32 : Option (Grid 11) := box17503_13_gram395_run32Rows.map Grid.ofRows
private theorem box17503_13_gram395_run32_eq : (box17503_13_gram395_run24.bind (run row17503Orientation.signs 8 0x927697a492a1a251a94121a0a920927691a2905292a1a25172515021)) = box17503_13_gram395_run32 := by decide +kernel

private def box17503_13_gram395_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram395_run32.bind (run row17503Orientation.signs 6 0x927697a492a1a251a94121a0))).map Grid.toRows)
private def box17503_13_gram395_run40 : Option (Grid 11) := box17503_13_gram395_run40Rows.map Grid.ofRows
private theorem box17503_13_gram395_run40_eq : (box17503_13_gram395_run32.bind (run row17503Orientation.signs 6 0x927697a492a1a251a94121a0)) = box17503_13_gram395_run40 := by decide +kernel

private theorem box17503_13_gram395_run : box17503_13_gram393_right.bind (run row17503Orientation.signs 46 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a175a154a14381a94190412150512053a891a851a850a884a140a1a381a0818031) = box17503_13_gram395_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a175a154a14381a94190412150512053a891a851a850a884a140a1a381a0818031 box17503_13_gram395_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a175a154a14381a94190412150512053a8 box17503_13_gram395_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a1 box17503_13_gram395_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a1 box17503_13_gram395_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x927697a492a1a251a94121a0a920927691a2905292a1a25172515021 box17503_13_gram395_run32_eq (box17503_13_gram395_run40_eq)))))

def box17503_13_gram395 : Tree 11 := .close 46 0x927697a492a1a251a94121a0a920927691a2905292a1a2517251502121a09276a251725121a09084954375a174a154a17451a251403151a8938497a175a154a14381a94190412150512053a891a851a850a884a140a1a381a0818031
private theorem box17503_13_gram395_checked : box17503_13_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram393_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram395_run (by decide +kernel)

def box17503_13_gram393 : Tree 11 := .split 4 0xa04153a8a381a371 1 8 (188213684013902) box17503_13_gram394 box17503_13_gram395
private theorem box17503_13_gram393_checked : box17503_13_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram389_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram393_run box17503_13_gram393_left_eq box17503_13_gram393_right_eq box17503_13_gram394_checked box17503_13_gram395_checked

def box17503_13_gram389 : Tree 11 := .split 2 0x40314381 1 10 (64079977208826) box17503_13_gram390 box17503_13_gram393
private theorem box17503_13_gram389_checked : box17503_13_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram381_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram389_run box17503_13_gram389_left_eq box17503_13_gram389_right_eq box17503_13_gram390_checked box17503_13_gram393_checked

def box17503_13_gram381 : Tree 11 := .split 1 0x8431 8 10 (-113591201807177) box17503_13_gram382 box17503_13_gram389
private theorem box17503_13_gram381_checked : box17503_13_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram373_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram381_run box17503_13_gram381_left_eq box17503_13_gram381_right_eq box17503_13_gram382_checked box17503_13_gram389_checked

def box17503_13_gram373 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram374 box17503_13_gram381
theorem box17503_13_gram373_checked : box17503_13_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram343_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram373_run box17503_13_gram373_left_eq box17503_13_gram373_right_eq box17503_13_gram374_checked box17503_13_gram381_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
