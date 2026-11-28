module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

/-! # Gram checks for row 27919 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram148_right.bind (run row27919Orientation.signs 5 0x42533270547143717031))).map Grid.toRows)
private def box27919_15_gram156_run0 : Option (Grid 12) := box27919_15_gram156_run0Rows.map Grid.ofRows
private theorem box27919_15_gram156_run0_eq : (box27919_15_gram148_right.bind (run row27919Orientation.signs 5 0x42533270547143717031)) = box27919_15_gram156_run0 := by decide +kernel

private theorem box27919_15_gram156_run : box27919_15_gram148_right.bind (run row27919Orientation.signs 5 0x42533270547143717031) = box27919_15_gram156_run0 :=
  box27919_15_gram156_run0_eq

private def box27919_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram156_run0 0 0 3 7 (79374127569073) false).map Grid.toRows)
private def box27919_15_gram156_left : Option (Grid 12) := box27919_15_gram156_leftRows.map Grid.ofRows
private theorem box27919_15_gram156_left_eq : splitChild? row27919Orientation.signs box27919_15_gram156_run0 0 0 3 7 (79374127569073) false = box27919_15_gram156_left := by decide +kernel

private def box27919_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram156_run0 0 0 3 7 (79374127569073) true).map Grid.toRows)
private def box27919_15_gram156_right : Option (Grid 12) := box27919_15_gram156_rightRows.map Grid.ofRows
private theorem box27919_15_gram156_right_eq : splitChild? row27919Orientation.signs box27919_15_gram156_run0 0 0 3 7 (79374127569073) true = box27919_15_gram156_right := by decide +kernel

private def box27919_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram156_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_15_gram157_run0 : Option (Grid 12) := box27919_15_gram157_run0Rows.map Grid.ofRows
private theorem box27919_15_gram157_run0_eq : (box27919_15_gram156_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_15_gram157_run0 := by decide +kernel

private theorem box27919_15_gram157_run : box27919_15_gram156_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_15_gram157_run0 :=
  box27919_15_gram157_run0_eq

private def box27919_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram157_run0 0 0 1 7 (-77415875224478) false).map Grid.toRows)
private def box27919_15_gram157_left : Option (Grid 12) := box27919_15_gram157_leftRows.map Grid.ofRows
private theorem box27919_15_gram157_left_eq : splitChild? row27919Orientation.signs box27919_15_gram157_run0 0 0 1 7 (-77415875224478) false = box27919_15_gram157_left := by decide +kernel

private def box27919_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram157_run0 0 0 1 7 (-77415875224478) true).map Grid.toRows)
private def box27919_15_gram157_right : Option (Grid 12) := box27919_15_gram157_rightRows.map Grid.ofRows
private theorem box27919_15_gram157_right_eq : splitChild? row27919Orientation.signs box27919_15_gram157_run0 0 0 1 7 (-77415875224478) true = box27919_15_gram157_right := by decide +kernel

private def box27919_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram157_left.bind (run row27919Orientation.signs 32 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740a395a574a793a253a543a043a062a352a281a395a1846084a543a352a891a28164a8a395a184a574a891a791648161a8a184b084a842a891a291a841b475a174a791b7814271218061b8b175a1948273947184714031927032705287b78598738573927382739173817390738073975394535471537143718271327150717031))).map Grid.toRows)
private def box27919_15_gram158_run0 : Option (Grid 12) := box27919_15_gram158_run0Rows.map Grid.ofRows
private theorem box27919_15_gram158_run0_eq : (box27919_15_gram157_left.bind (run row27919Orientation.signs 32 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740a395a574a793a253a543a043a062a352a281a395a1846084a543a352a891a28164a8a395a184a574a891a791648161a8a184b084a842a891a291a841b475a174a791b7814271218061b8b175a1948273947184714031927032705287b78598738573927382739173817390738073975394535471537143718271327150717031)) = box27919_15_gram158_run0 := by decide +kernel

private def box27919_15_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram158_run0.bind (run row27919Orientation.signs 32 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740a395a574a793a253a543a043a062a352a281a395a1846084a543a352a891a28164a8a395a184a574a891a791648161a8a184b084a842a891a291a841b475a174))).map Grid.toRows)
private def box27919_15_gram158_run32 : Option (Grid 12) := box27919_15_gram158_run32Rows.map Grid.ofRows
private theorem box27919_15_gram158_run32_eq : (box27919_15_gram158_run0.bind (run row27919Orientation.signs 32 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740a395a574a793a253a543a043a062a352a281a395a1846084a543a352a891a28164a8a395a184a574a891a791648161a8a184b084a842a891a291a841b475a174)) = box27919_15_gram158_run32 := by decide +kernel

private def box27919_15_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram158_run32.bind (run row27919Orientation.signs 32 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740))).map Grid.toRows)
private def box27919_15_gram158_run64 : Option (Grid 12) := box27919_15_gram158_run64Rows.map Grid.ofRows
private theorem box27919_15_gram158_run64_eq : (box27919_15_gram158_run32.bind (run row27919Orientation.signs 32 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740)) = box27919_15_gram158_run64 := by decide +kernel

private def box27919_15_gram158_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram158_run64.bind (run row27919Orientation.signs 1 0x3120))).map Grid.toRows)
private def box27919_15_gram158_run96 : Option (Grid 12) := box27919_15_gram158_run96Rows.map Grid.ofRows
private theorem box27919_15_gram158_run96_eq : (box27919_15_gram158_run64.bind (run row27919Orientation.signs 1 0x3120)) = box27919_15_gram158_run96 := by decide +kernel

private theorem box27919_15_gram158_run : box27919_15_gram157_left.bind (run row27919Orientation.signs 97 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740a395a574a793a253a543a043a062a352a281a395a1846084a543a352a891a28164a8a395a184a574a891a791648161a8a184b084a842a891a291a841b475a174a791b7814271218061b8b175a1948273947184714031927032705287b78598738573927382739173817390738073975394535471537143718271327150717031) = box27919_15_gram158_run96 :=
  run_from_eq row27919Orientation.signs 32 65 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740a395a574a793a253a543a043a062a352a281a395a1846084a543a352a891a28164a8a395a184a574a891a791648161a8a184b084a842a891a291a841b475a174a791b7814271218061b8b175a1948273947184714031927032705287b78598738573927382739173817390738073975394535471537143718271327150717031 box27919_15_gram158_run0_eq (run_from_eq row27919Orientation.signs 32 33 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740a395a574a793a253a543a043a062a352a281a395a1846084a543a352a891a28164a8a395a184a574a891a791648161a8a184b084a842a891a291a841b475a174 box27919_15_gram158_run32_eq (run_from_eq row27919Orientation.signs 32 1 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740 box27919_15_gram158_run64_eq (box27919_15_gram158_run96_eq)))

def box27919_15_gram158 : Tree 12 := .close 97 0x312021a9329792a5a574a1749174a7939273a253954395b2a352a281974194a0a590a740b2a692a5a395a574a174a893a7939143a072a35294a0ba90a790ba40a740a395a574a793a253a543a043a062a352a281a395a1846084a543a352a891a28164a8a395a184a574a891a791648161a8a184b084a842a891a291a841b475a174a791b7814271218061b8b175a1948273947184714031927032705287b78598738573927382739173817390738073975394535471537143718271327150717031
private theorem box27919_15_gram158_checked : box27919_15_gram158.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram157_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram158_run (by decide +kernel)

private def box27919_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram157_right.bind (run row27919Orientation.signs 32 0x312021a9329792a5a574a174a79392739173a352a7212130972092a532a5a395a574a174a793a753a253a543a352a395a574a793a753a253a543a352a395a295a574a274a791a184a8914271a841a17498739273527321739073a7918471534192703270a19491738173975394535471537143717031))).map Grid.toRows)
private def box27919_15_gram159_run0 : Option (Grid 12) := box27919_15_gram159_run0Rows.map Grid.ofRows
private theorem box27919_15_gram159_run0_eq : (box27919_15_gram157_right.bind (run row27919Orientation.signs 32 0x312021a9329792a5a574a174a79392739173a352a7212130972092a532a5a395a574a174a793a753a253a543a352a395a574a793a753a253a543a352a395a295a574a274a791a184a8914271a841a17498739273527321739073a7918471534192703270a19491738173975394535471537143717031)) = box27919_15_gram159_run0 := by decide +kernel

private def box27919_15_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram159_run0.bind (run row27919Orientation.signs 27 0x312021a9329792a5a574a174a79392739173a352a7212130972092a532a5a395a574a174a793a753a253a543a352a395a574a793a753))).map Grid.toRows)
private def box27919_15_gram159_run32 : Option (Grid 12) := box27919_15_gram159_run32Rows.map Grid.ofRows
private theorem box27919_15_gram159_run32_eq : (box27919_15_gram159_run0.bind (run row27919Orientation.signs 27 0x312021a9329792a5a574a174a79392739173a352a7212130972092a532a5a395a574a174a793a753a253a543a352a395a574a793a753)) = box27919_15_gram159_run32 := by decide +kernel

private theorem box27919_15_gram159_run : box27919_15_gram157_right.bind (run row27919Orientation.signs 59 0x312021a9329792a5a574a174a79392739173a352a7212130972092a532a5a395a574a174a793a753a253a543a352a395a574a793a753a253a543a352a395a295a574a274a791a184a8914271a841a17498739273527321739073a7918471534192703270a19491738173975394535471537143717031) = box27919_15_gram159_run32 :=
  run_from_eq row27919Orientation.signs 32 27 0x312021a9329792a5a574a174a79392739173a352a7212130972092a532a5a395a574a174a793a753a253a543a352a395a574a793a753a253a543a352a395a295a574a274a791a184a8914271a841a17498739273527321739073a7918471534192703270a19491738173975394535471537143717031 box27919_15_gram159_run0_eq (box27919_15_gram159_run32_eq)

def box27919_15_gram159 : Tree 12 := .close 59 0x312021a9329792a5a574a174a79392739173a352a7212130972092a532a5a395a574a174a793a753a253a543a352a395a574a793a753a253a543a352a395a295a574a274a791a184a8914271a841a17498739273527321739073a7918471534192703270a19491738173975394535471537143717031
private theorem box27919_15_gram159_checked : box27919_15_gram159.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram157_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram159_run (by decide +kernel)

def box27919_15_gram157 : Tree 12 := .split 1 0x9783 1 7 (-77415875224478) box27919_15_gram158 box27919_15_gram159
private theorem box27919_15_gram157_checked : box27919_15_gram157.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram156_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram157_run box27919_15_gram157_left_eq box27919_15_gram157_right_eq box27919_15_gram158_checked box27919_15_gram159_checked

private def box27919_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram156_right.bind (run row27919Orientation.signs 5 0x95739173978397535371))).map Grid.toRows)
private def box27919_15_gram160_run0 : Option (Grid 12) := box27919_15_gram160_run0Rows.map Grid.ofRows
private theorem box27919_15_gram160_run0_eq : (box27919_15_gram156_right.bind (run row27919Orientation.signs 5 0x95739173978397535371)) = box27919_15_gram160_run0 := by decide +kernel

private theorem box27919_15_gram160_run : box27919_15_gram156_right.bind (run row27919Orientation.signs 5 0x95739173978397535371) = box27919_15_gram160_run0 :=
  box27919_15_gram160_run0_eq

private def box27919_15_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram160_run0 0 0 1 7 (-77415875224478) false).map Grid.toRows)
private def box27919_15_gram160_left : Option (Grid 12) := box27919_15_gram160_leftRows.map Grid.ofRows
private theorem box27919_15_gram160_left_eq : splitChild? row27919Orientation.signs box27919_15_gram160_run0 0 0 1 7 (-77415875224478) false = box27919_15_gram160_left := by decide +kernel

private def box27919_15_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram160_run0 0 0 1 7 (-77415875224478) true).map Grid.toRows)
private def box27919_15_gram160_right : Option (Grid 12) := box27919_15_gram160_rightRows.map Grid.ofRows
private theorem box27919_15_gram160_right_eq : splitChild? row27919Orientation.signs box27919_15_gram160_run0 0 0 1 7 (-77415875224478) true = box27919_15_gram160_right := by decide +kernel

private def box27919_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram160_left.bind (run row27919Orientation.signs 32 0x9074709294a092a5a5749073a072a281974194a0a890a790a7409143a043a072a28194a0a890a790a740a395a543a043a062a352a281608161a8a395a184a543a352a842a891427121805287a395a295a1846184a574a274927382736152a891a791847182714271a841403132702130a394a19498738573917381739073807397539453947154715371437132717031))).map Grid.toRows)
private def box27919_15_gram161_run0 : Option (Grid 12) := box27919_15_gram161_run0Rows.map Grid.ofRows
private theorem box27919_15_gram161_run0_eq : (box27919_15_gram160_left.bind (run row27919Orientation.signs 32 0x9074709294a092a5a5749073a072a281974194a0a890a790a7409143a043a072a28194a0a890a790a740a395a543a043a062a352a281608161a8a395a184a543a352a842a891427121805287a395a295a1846184a574a274927382736152a891a791847182714271a841403132702130a394a19498738573917381739073807397539453947154715371437132717031)) = box27919_15_gram161_run0 := by decide +kernel

private def box27919_15_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram161_run0.bind (run row27919Orientation.signs 32 0x9074709294a092a5a5749073a072a281974194a0a890a790a7409143a043a072a28194a0a890a790a740a395a543a043a062a352a281608161a8a395a184a543a352a842a891427121805287a395a295))).map Grid.toRows)
private def box27919_15_gram161_run32 : Option (Grid 12) := box27919_15_gram161_run32Rows.map Grid.ofRows
private theorem box27919_15_gram161_run32_eq : (box27919_15_gram161_run0.bind (run row27919Orientation.signs 32 0x9074709294a092a5a5749073a072a281974194a0a890a790a7409143a043a072a28194a0a890a790a740a395a543a043a062a352a281608161a8a395a184a543a352a842a891427121805287a395a295)) = box27919_15_gram161_run32 := by decide +kernel

private def box27919_15_gram161_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram161_run32.bind (run row27919Orientation.signs 8 0x9074709294a092a5a5749073a072a281))).map Grid.toRows)
private def box27919_15_gram161_run64 : Option (Grid 12) := box27919_15_gram161_run64Rows.map Grid.ofRows
private theorem box27919_15_gram161_run64_eq : (box27919_15_gram161_run32.bind (run row27919Orientation.signs 8 0x9074709294a092a5a5749073a072a281)) = box27919_15_gram161_run64 := by decide +kernel

private theorem box27919_15_gram161_run : box27919_15_gram160_left.bind (run row27919Orientation.signs 72 0x9074709294a092a5a5749073a072a281974194a0a890a790a7409143a043a072a28194a0a890a790a740a395a543a043a062a352a281608161a8a395a184a543a352a842a891427121805287a395a295a1846184a574a274927382736152a891a791847182714271a841403132702130a394a19498738573917381739073807397539453947154715371437132717031) = box27919_15_gram161_run64 :=
  run_from_eq row27919Orientation.signs 32 40 0x9074709294a092a5a5749073a072a281974194a0a890a790a7409143a043a072a28194a0a890a790a740a395a543a043a062a352a281608161a8a395a184a543a352a842a891427121805287a395a295a1846184a574a274927382736152a891a791847182714271a841403132702130a394a19498738573917381739073807397539453947154715371437132717031 box27919_15_gram161_run0_eq (run_from_eq row27919Orientation.signs 32 8 0x9074709294a092a5a5749073a072a281974194a0a890a790a7409143a043a072a28194a0a890a790a740a395a543a043a062a352a281608161a8a395a184a543a352a842a891427121805287a395a295 box27919_15_gram161_run32_eq (box27919_15_gram161_run64_eq))

def box27919_15_gram161 : Tree 12 := .close 72 0x9074709294a092a5a5749073a072a281974194a0a890a790a7409143a043a072a28194a0a890a790a740a395a543a043a062a352a281608161a8a395a184a543a352a842a891427121805287a395a295a1846184a574a274927382736152a891a791847182714271a841403132702130a394a19498738573917381739073807397539453947154715371437132717031
private theorem box27919_15_gram161_checked : box27919_15_gram161.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram160_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram161_run (by decide +kernel)

private def box27919_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram160_right.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a174a79392739173a352a72121309720329792a5a395a574a174a793a753a253a543a352a395a574a253a543a352a7915287a395a574a274a174a79182715341218092703270a19485739173907380739753945394715471537143717031))).map Grid.toRows)
private def box27919_15_gram162_run0 : Option (Grid 12) := box27919_15_gram162_run0Rows.map Grid.ofRows
private theorem box27919_15_gram162_run0_eq : (box27919_15_gram160_right.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a174a79392739173a352a72121309720329792a5a395a574a174a793a753a253a543a352a395a574a253a543a352a7915287a395a574a274a174a79182715341218092703270a19485739173907380739753945394715471537143717031)) = box27919_15_gram162_run0 := by decide +kernel

private def box27919_15_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram162_run0.bind (run row27919Orientation.signs 20 0x321021a9329792a5a574a174a79392739173a352a72121309720329792a5a395a574a174a793a753))).map Grid.toRows)
private def box27919_15_gram162_run32 : Option (Grid 12) := box27919_15_gram162_run32Rows.map Grid.ofRows
private theorem box27919_15_gram162_run32_eq : (box27919_15_gram162_run0.bind (run row27919Orientation.signs 20 0x321021a9329792a5a574a174a79392739173a352a72121309720329792a5a395a574a174a793a753)) = box27919_15_gram162_run32 := by decide +kernel

private theorem box27919_15_gram162_run : box27919_15_gram160_right.bind (run row27919Orientation.signs 52 0x321021a9329792a5a574a174a79392739173a352a72121309720329792a5a395a574a174a793a753a253a543a352a395a574a253a543a352a7915287a395a574a274a174a79182715341218092703270a19485739173907380739753945394715471537143717031) = box27919_15_gram162_run32 :=
  run_from_eq row27919Orientation.signs 32 20 0x321021a9329792a5a574a174a79392739173a352a72121309720329792a5a395a574a174a793a753a253a543a352a395a574a253a543a352a7915287a395a574a274a174a79182715341218092703270a19485739173907380739753945394715471537143717031 box27919_15_gram162_run0_eq (box27919_15_gram162_run32_eq)

def box27919_15_gram162 : Tree 12 := .close 52 0x321021a9329792a5a574a174a79392739173a352a72121309720329792a5a395a574a174a793a753a253a543a352a395a574a253a543a352a7915287a395a574a274a174a79182715341218092703270a19485739173907380739753945394715471537143717031
private theorem box27919_15_gram162_checked : box27919_15_gram162.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram160_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram162_run (by decide +kernel)

def box27919_15_gram160 : Tree 12 := .split 5 0x95739173978397535371 1 7 (-77415875224478) box27919_15_gram161 box27919_15_gram162
private theorem box27919_15_gram160_checked : box27919_15_gram160.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram156_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram160_run box27919_15_gram160_left_eq box27919_15_gram160_right_eq box27919_15_gram161_checked box27919_15_gram162_checked

def box27919_15_gram156 : Tree 12 := .split 5 0x42533270547143717031 3 7 (79374127569073) box27919_15_gram157 box27919_15_gram160
theorem box27919_15_gram156_checked : box27919_15_gram156.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram156_run box27919_15_gram156_left_eq box27919_15_gram156_right_eq box27919_15_gram157_checked box27919_15_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
