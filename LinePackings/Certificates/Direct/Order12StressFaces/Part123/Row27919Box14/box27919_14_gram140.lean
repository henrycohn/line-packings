module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds

/-! # Gram checks for row 27919 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram139_left.bind (run row27919Orientation.signs 7 0x9875437597838573975398b15371))).map Grid.toRows)
private def box27919_14_gram140_run0 : Option (Grid 12) := box27919_14_gram140_run0Rows.map Grid.ofRows
private theorem box27919_14_gram140_run0_eq : (box27919_14_gram139_left.bind (run row27919Orientation.signs 7 0x9875437597838573975398b15371)) = box27919_14_gram140_run0 := by decide +kernel

private theorem box27919_14_gram140_run : box27919_14_gram139_left.bind (run row27919Orientation.signs 7 0x9875437597838573975398b15371) = box27919_14_gram140_run0 :=
  box27919_14_gram140_run0_eq

private def box27919_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram140_run0 0 0 1 7 (-82548382691981) false).map Grid.toRows)
private def box27919_14_gram140_left : Option (Grid 12) := box27919_14_gram140_leftRows.map Grid.ofRows
private theorem box27919_14_gram140_left_eq : splitChild? row27919Orientation.signs box27919_14_gram140_run0 0 0 1 7 (-82548382691981) false = box27919_14_gram140_left := by decide +kernel

private def box27919_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram140_run0 0 0 1 7 (-82548382691981) true).map Grid.toRows)
private def box27919_14_gram140_right : Option (Grid 12) := box27919_14_gram140_rightRows.map Grid.ofRows
private theorem box27919_14_gram140_right_eq : splitChild? row27919Orientation.signs box27919_14_gram140_run0 0 0 1 7 (-82548382691981) true = box27919_14_gram140_right := by decide +kernel

private def box27919_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram140_left.bind (run row27919Orientation.signs 8 0x42512130321052872173547182713271))).map Grid.toRows)
private def box27919_14_gram141_run0 : Option (Grid 12) := box27919_14_gram141_run0Rows.map Grid.ofRows
private theorem box27919_14_gram141_run0_eq : (box27919_14_gram140_left.bind (run row27919Orientation.signs 8 0x42512130321052872173547182713271)) = box27919_14_gram141_run0 := by decide +kernel

private theorem box27919_14_gram141_run : box27919_14_gram140_left.bind (run row27919Orientation.signs 8 0x42512130321052872173547182713271) = box27919_14_gram141_run0 :=
  box27919_14_gram141_run0_eq

private def box27919_14_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram141_run0 0 0 3 7 (78735693557175) false).map Grid.toRows)
private def box27919_14_gram141_left : Option (Grid 12) := box27919_14_gram141_leftRows.map Grid.ofRows
private theorem box27919_14_gram141_left_eq : splitChild? row27919Orientation.signs box27919_14_gram141_run0 0 0 3 7 (78735693557175) false = box27919_14_gram141_left := by decide +kernel

private def box27919_14_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram141_run0 0 0 3 7 (78735693557175) true).map Grid.toRows)
private def box27919_14_gram141_right : Option (Grid 12) := box27919_14_gram141_rightRows.map Grid.ofRows
private theorem box27919_14_gram141_right_eq : splitChild? row27919Orientation.signs box27919_14_gram141_run0 0 0 3 7 (78735693557175) true = box27919_14_gram141_right := by decide +kernel

private def box27919_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram141_left.bind (run row27919Orientation.signs 2 0x97838173))).map Grid.toRows)
private def box27919_14_gram142_run0 : Option (Grid 12) := box27919_14_gram142_run0Rows.map Grid.ofRows
private theorem box27919_14_gram142_run0_eq : (box27919_14_gram141_left.bind (run row27919Orientation.signs 2 0x97838173)) = box27919_14_gram142_run0 := by decide +kernel

private theorem box27919_14_gram142_run : box27919_14_gram141_left.bind (run row27919Orientation.signs 2 0x97838173) = box27919_14_gram142_run0 :=
  box27919_14_gram142_run0_eq

private def box27919_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram142_run0 0 0 1 7 (-87925384735308) false).map Grid.toRows)
private def box27919_14_gram142_left : Option (Grid 12) := box27919_14_gram142_leftRows.map Grid.ofRows
private theorem box27919_14_gram142_left_eq : splitChild? row27919Orientation.signs box27919_14_gram142_run0 0 0 1 7 (-87925384735308) false = box27919_14_gram142_left := by decide +kernel

private def box27919_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram142_run0 0 0 1 7 (-87925384735308) true).map Grid.toRows)
private def box27919_14_gram142_right : Option (Grid 12) := box27919_14_gram142_rightRows.map Grid.ofRows
private theorem box27919_14_gram142_right_eq : splitChild? row27919Orientation.signs box27919_14_gram142_run0 0 0 1 7 (-87925384735308) true = box27919_14_gram142_right := by decide +kernel

private def box27919_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram142_left.bind (run row27919Orientation.signs 32 0x92b6b2a696a5a574a793a593927395b265b2a372974194a0ba90a790ba40a740b2a692a5a395a253a5439143a043a062a352a28194a0ba90a890a590ba40a395a095a1846084a543a062a352a8916481a281608161a8a395a184a574a842a742a891a791a391a291a841a174a791b084a174a791b475a174a791b78142712130b1756184a174927382736152a79184714031327052875087b785a19498738573917381739073807397539453547153714371827132717031))).map Grid.toRows)
private def box27919_14_gram143_run0 : Option (Grid 12) := box27919_14_gram143_run0Rows.map Grid.ofRows
private theorem box27919_14_gram143_run0_eq : (box27919_14_gram142_left.bind (run row27919Orientation.signs 32 0x92b6b2a696a5a574a793a593927395b265b2a372974194a0ba90a790ba40a740b2a692a5a395a253a5439143a043a062a352a28194a0ba90a890a590ba40a395a095a1846084a543a062a352a8916481a281608161a8a395a184a574a842a742a891a791a391a291a841a174a791b084a174a791b475a174a791b78142712130b1756184a174927382736152a79184714031327052875087b785a19498738573917381739073807397539453547153714371827132717031)) = box27919_14_gram143_run0 := by decide +kernel

private def box27919_14_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram143_run0.bind (run row27919Orientation.signs 32 0x92b6b2a696a5a574a793a593927395b265b2a372974194a0ba90a790ba40a740b2a692a5a395a253a5439143a043a062a352a28194a0ba90a890a590ba40a395a095a1846084a543a062a352a8916481a281608161a8a395a184a574a842a742a891a791a391a291a841a174a791b084a174a791b475a174))).map Grid.toRows)
private def box27919_14_gram143_run32 : Option (Grid 12) := box27919_14_gram143_run32Rows.map Grid.ofRows
private theorem box27919_14_gram143_run32_eq : (box27919_14_gram143_run0.bind (run row27919Orientation.signs 32 0x92b6b2a696a5a574a793a593927395b265b2a372974194a0ba90a790ba40a740b2a692a5a395a253a5439143a043a062a352a28194a0ba90a890a590ba40a395a095a1846084a543a062a352a8916481a281608161a8a395a184a574a842a742a891a791a391a291a841a174a791b084a174a791b475a174)) = box27919_14_gram143_run32 := by decide +kernel

private def box27919_14_gram143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram143_run32.bind (run row27919Orientation.signs 28 0x92b6b2a696a5a574a793a593927395b265b2a372974194a0ba90a790ba40a740b2a692a5a395a253a5439143a043a062a352a28194a0ba90))).map Grid.toRows)
private def box27919_14_gram143_run64 : Option (Grid 12) := box27919_14_gram143_run64Rows.map Grid.ofRows
private theorem box27919_14_gram143_run64_eq : (box27919_14_gram143_run32.bind (run row27919Orientation.signs 28 0x92b6b2a696a5a574a793a593927395b265b2a372974194a0ba90a790ba40a740b2a692a5a395a253a5439143a043a062a352a28194a0ba90)) = box27919_14_gram143_run64 := by decide +kernel

private theorem box27919_14_gram143_run : box27919_14_gram142_left.bind (run row27919Orientation.signs 92 0x92b6b2a696a5a574a793a593927395b265b2a372974194a0ba90a790ba40a740b2a692a5a395a253a5439143a043a062a352a28194a0ba90a890a590ba40a395a095a1846084a543a062a352a8916481a281608161a8a395a184a574a842a742a891a791a391a291a841a174a791b084a174a791b475a174a791b78142712130b1756184a174927382736152a79184714031327052875087b785a19498738573917381739073807397539453547153714371827132717031) = box27919_14_gram143_run64 :=
  run_from_eq row27919Orientation.signs 32 60 0x92b6b2a696a5a574a793a593927395b265b2a372974194a0ba90a790ba40a740b2a692a5a395a253a5439143a043a062a352a28194a0ba90a890a590ba40a395a095a1846084a543a062a352a8916481a281608161a8a395a184a574a842a742a891a791a391a291a841a174a791b084a174a791b475a174a791b78142712130b1756184a174927382736152a79184714031327052875087b785a19498738573917381739073807397539453547153714371827132717031 box27919_14_gram143_run0_eq (run_from_eq row27919Orientation.signs 32 28 0x92b6b2a696a5a574a793a593927395b265b2a372974194a0ba90a790ba40a740b2a692a5a395a253a5439143a043a062a352a28194a0ba90a890a590ba40a395a095a1846084a543a062a352a8916481a281608161a8a395a184a574a842a742a891a791a391a291a841a174a791b084a174a791b475a174 box27919_14_gram143_run32_eq (box27919_14_gram143_run64_eq))

def box27919_14_gram143 : Tree 12 := .close 92 0x92b6b2a696a5a574a793a593927395b265b2a372974194a0ba90a790ba40a740b2a692a5a395a253a5439143a043a062a352a28194a0ba90a890a590ba40a395a095a1846084a543a062a352a8916481a281608161a8a395a184a574a842a742a891a791a391a291a841a174a791b084a174a791b475a174a791b78142712130b1756184a174927382736152a79184714031327052875087b785a19498738573917381739073807397539453547153714371827132717031
private theorem box27919_14_gram143_checked : box27919_14_gram143.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram143_run (by decide +kernel)

private def box27919_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram142_right.bind (run row27919Orientation.signs 32 0x9240942042a994b892a5a574a793a593987392739073a2539543a35294a0a590a740972092a5a395a574a793a593a062a352a2816081a590a74061a8a395a184a543a062a352a842a891a281608161a8a395a184a084a574a842a891a791a391a291a174a791a841b475a174a791b7814271a0412130b175a174927382736152a79184714031327052875087b785a194618498738573917381739073807397539453847154715371437182717031))).map Grid.toRows)
private def box27919_14_gram144_run0 : Option (Grid 12) := box27919_14_gram144_run0Rows.map Grid.ofRows
private theorem box27919_14_gram144_run0_eq : (box27919_14_gram142_right.bind (run row27919Orientation.signs 32 0x9240942042a994b892a5a574a793a593987392739073a2539543a35294a0a590a740972092a5a395a574a793a593a062a352a2816081a590a74061a8a395a184a543a062a352a842a891a281608161a8a395a184a084a574a842a891a791a391a291a174a791a841b475a174a791b7814271a0412130b175a174927382736152a79184714031327052875087b785a194618498738573917381739073807397539453847154715371437182717031)) = box27919_14_gram144_run0 := by decide +kernel

private def box27919_14_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram144_run0.bind (run row27919Orientation.signs 32 0x9240942042a994b892a5a574a793a593987392739073a2539543a35294a0a590a740972092a5a395a574a793a593a062a352a2816081a590a74061a8a395a184a543a062a352a842a891a281608161a8a395a184a084a574a842a891a791a391a291a174a791a841b475a174a791))).map Grid.toRows)
private def box27919_14_gram144_run32 : Option (Grid 12) := box27919_14_gram144_run32Rows.map Grid.ofRows
private theorem box27919_14_gram144_run32_eq : (box27919_14_gram144_run0.bind (run row27919Orientation.signs 32 0x9240942042a994b892a5a574a793a593987392739073a2539543a35294a0a590a740972092a5a395a574a793a593a062a352a2816081a590a74061a8a395a184a543a062a352a842a891a281608161a8a395a184a084a574a842a891a791a391a291a174a791a841b475a174a791)) = box27919_14_gram144_run32 := by decide +kernel

private def box27919_14_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram144_run32.bind (run row27919Orientation.signs 23 0x9240942042a994b892a5a574a793a593987392739073a2539543a35294a0a590a740972092a5a395a574a793a593))).map Grid.toRows)
private def box27919_14_gram144_run64 : Option (Grid 12) := box27919_14_gram144_run64Rows.map Grid.ofRows
private theorem box27919_14_gram144_run64_eq : (box27919_14_gram144_run32.bind (run row27919Orientation.signs 23 0x9240942042a994b892a5a574a793a593987392739073a2539543a35294a0a590a740972092a5a395a574a793a593)) = box27919_14_gram144_run64 := by decide +kernel

private theorem box27919_14_gram144_run : box27919_14_gram142_right.bind (run row27919Orientation.signs 87 0x9240942042a994b892a5a574a793a593987392739073a2539543a35294a0a590a740972092a5a395a574a793a593a062a352a2816081a590a74061a8a395a184a543a062a352a842a891a281608161a8a395a184a084a574a842a891a791a391a291a174a791a841b475a174a791b7814271a0412130b175a174927382736152a79184714031327052875087b785a194618498738573917381739073807397539453847154715371437182717031) = box27919_14_gram144_run64 :=
  run_from_eq row27919Orientation.signs 32 55 0x9240942042a994b892a5a574a793a593987392739073a2539543a35294a0a590a740972092a5a395a574a793a593a062a352a2816081a590a74061a8a395a184a543a062a352a842a891a281608161a8a395a184a084a574a842a891a791a391a291a174a791a841b475a174a791b7814271a0412130b175a174927382736152a79184714031327052875087b785a194618498738573917381739073807397539453847154715371437182717031 box27919_14_gram144_run0_eq (run_from_eq row27919Orientation.signs 32 23 0x9240942042a994b892a5a574a793a593987392739073a2539543a35294a0a590a740972092a5a395a574a793a593a062a352a2816081a590a74061a8a395a184a543a062a352a842a891a281608161a8a395a184a084a574a842a891a791a391a291a174a791a841b475a174a791 box27919_14_gram144_run32_eq (box27919_14_gram144_run64_eq))

def box27919_14_gram144 : Tree 12 := .close 87 0x9240942042a994b892a5a574a793a593987392739073a2539543a35294a0a590a740972092a5a395a574a793a593a062a352a2816081a590a74061a8a395a184a543a062a352a842a891a281608161a8a395a184a084a574a842a891a791a391a291a174a791a841b475a174a791b7814271a0412130b175a174927382736152a79184714031327052875087b785a194618498738573917381739073807397539453847154715371437182717031
private theorem box27919_14_gram144_checked : box27919_14_gram144.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram142_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram144_run (by decide +kernel)

def box27919_14_gram142 : Tree 12 := .split 2 0x97838173 1 7 (-87925384735308) box27919_14_gram143 box27919_14_gram144
private theorem box27919_14_gram142_checked : box27919_14_gram142.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram141_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram142_run box27919_14_gram142_left_eq box27919_14_gram142_right_eq box27919_14_gram143_checked box27919_14_gram144_checked

private def box27919_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram141_right.bind (run row27919Orientation.signs 7 0x3210213032109173978397533271))).map Grid.toRows)
private def box27919_14_gram145_run0 : Option (Grid 12) := box27919_14_gram145_run0Rows.map Grid.ofRows
private theorem box27919_14_gram145_run0_eq : (box27919_14_gram141_right.bind (run row27919Orientation.signs 7 0x3210213032109173978397533271)) = box27919_14_gram145_run0 := by decide +kernel

private theorem box27919_14_gram145_run : box27919_14_gram141_right.bind (run row27919Orientation.signs 7 0x3210213032109173978397533271) = box27919_14_gram145_run0 :=
  box27919_14_gram145_run0_eq

private def box27919_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram145_run0 0 0 1 7 (-87925384735308) false).map Grid.toRows)
private def box27919_14_gram145_left : Option (Grid 12) := box27919_14_gram145_leftRows.map Grid.ofRows
private theorem box27919_14_gram145_left_eq : splitChild? row27919Orientation.signs box27919_14_gram145_run0 0 0 1 7 (-87925384735308) false = box27919_14_gram145_left := by decide +kernel

private def box27919_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram145_run0 0 0 1 7 (-87925384735308) true).map Grid.toRows)
private def box27919_14_gram145_right : Option (Grid 12) := box27919_14_gram145_rightRows.map Grid.ofRows
private theorem box27919_14_gram145_right_eq : splitChild? row27919Orientation.signs box27919_14_gram145_run0 0 0 1 7 (-87925384735308) true = box27919_14_gram145_right := by decide +kernel

private def box27919_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram145_left.bind (run row27919Orientation.signs 32 0x21a992a5a574a1749174a793a593a1939273a372974194a0a790a7402130a395a095a253a543a062a352608161a8a395a295a574a17492736173a543a352a891a791a2913210a8b9ba86a395a394a574a1746152a842a742a791a2914271502194702130632032105287a194a1846052a842a29184714271943140312130a8b9a1949873857392738273917381739073807350739753945392539471547153714371827132717031))).map Grid.toRows)
private def box27919_14_gram146_run0 : Option (Grid 12) := box27919_14_gram146_run0Rows.map Grid.ofRows
private theorem box27919_14_gram146_run0_eq : (box27919_14_gram145_left.bind (run row27919Orientation.signs 32 0x21a992a5a574a1749174a793a593a1939273a372974194a0a790a7402130a395a095a253a543a062a352608161a8a395a295a574a17492736173a543a352a891a791a2913210a8b9ba86a395a394a574a1746152a842a742a791a2914271502194702130632032105287a194a1846052a842a29184714271943140312130a8b9a1949873857392738273917381739073807350739753945392539471547153714371827132717031)) = box27919_14_gram146_run0 := by decide +kernel

private def box27919_14_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram146_run0.bind (run row27919Orientation.signs 32 0x21a992a5a574a1749174a793a593a1939273a372974194a0a790a7402130a395a095a253a543a062a352608161a8a395a295a574a17492736173a543a352a891a791a2913210a8b9ba86a395a394a574a1746152a842a742a791a291427150219470213063203210))).map Grid.toRows)
private def box27919_14_gram146_run32 : Option (Grid 12) := box27919_14_gram146_run32Rows.map Grid.ofRows
private theorem box27919_14_gram146_run32_eq : (box27919_14_gram146_run0.bind (run row27919Orientation.signs 32 0x21a992a5a574a1749174a793a593a1939273a372974194a0a790a7402130a395a095a253a543a062a352608161a8a395a295a574a17492736173a543a352a891a791a2913210a8b9ba86a395a394a574a1746152a842a742a791a291427150219470213063203210)) = box27919_14_gram146_run32 := by decide +kernel

private def box27919_14_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram146_run32.bind (run row27919Orientation.signs 20 0x21a992a5a574a1749174a793a593a1939273a372974194a0a790a7402130a395a095a253a543a062))).map Grid.toRows)
private def box27919_14_gram146_run64 : Option (Grid 12) := box27919_14_gram146_run64Rows.map Grid.ofRows
private theorem box27919_14_gram146_run64_eq : (box27919_14_gram146_run32.bind (run row27919Orientation.signs 20 0x21a992a5a574a1749174a793a593a1939273a372974194a0a790a7402130a395a095a253a543a062)) = box27919_14_gram146_run64 := by decide +kernel

private theorem box27919_14_gram146_run : box27919_14_gram145_left.bind (run row27919Orientation.signs 84 0x21a992a5a574a1749174a793a593a1939273a372974194a0a790a7402130a395a095a253a543a062a352608161a8a395a295a574a17492736173a543a352a891a791a2913210a8b9ba86a395a394a574a1746152a842a742a791a2914271502194702130632032105287a194a1846052a842a29184714271943140312130a8b9a1949873857392738273917381739073807350739753945392539471547153714371827132717031) = box27919_14_gram146_run64 :=
  run_from_eq row27919Orientation.signs 32 52 0x21a992a5a574a1749174a793a593a1939273a372974194a0a790a7402130a395a095a253a543a062a352608161a8a395a295a574a17492736173a543a352a891a791a2913210a8b9ba86a395a394a574a1746152a842a742a791a2914271502194702130632032105287a194a1846052a842a29184714271943140312130a8b9a1949873857392738273917381739073807350739753945392539471547153714371827132717031 box27919_14_gram146_run0_eq (run_from_eq row27919Orientation.signs 32 20 0x21a992a5a574a1749174a793a593a1939273a372974194a0a790a7402130a395a095a253a543a062a352608161a8a395a295a574a17492736173a543a352a891a791a2913210a8b9ba86a395a394a574a1746152a842a742a791a291427150219470213063203210 box27919_14_gram146_run32_eq (box27919_14_gram146_run64_eq))

def box27919_14_gram146 : Tree 12 := .close 84 0x21a992a5a574a1749174a793a593a1939273a372974194a0a790a7402130a395a095a253a543a062a352608161a8a395a295a574a17492736173a543a352a891a791a2913210a8b9ba86a395a394a574a1746152a842a742a791a2914271502194702130632032105287a194a1846052a842a29184714271943140312130a8b9a1949873857392738273917381739073807350739753945392539471547153714371827132717031
private theorem box27919_14_gram146_checked : box27919_14_gram146.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram145_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram146_run (by decide +kernel)

private def box27919_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram145_right.bind (run row27919Orientation.signs 32 0x32103297219792a597a4a794a5749174a7939543a372a2819471974194a0a890a790a740a395a574a1749143a043a062a281608194a0a890a790a74061a8a395a184a084a543a062a352a891a281608161a8a395a184a574a842a742a891a791a391a2914271a8412130a174927382736152a79194718471403132705287a194618498738573917381739073807397539453947184715471537143717031))).map Grid.toRows)
private def box27919_14_gram147_run0 : Option (Grid 12) := box27919_14_gram147_run0Rows.map Grid.ofRows
private theorem box27919_14_gram147_run0_eq : (box27919_14_gram145_right.bind (run row27919Orientation.signs 32 0x32103297219792a597a4a794a5749174a7939543a372a2819471974194a0a890a790a740a395a574a1749143a043a062a281608194a0a890a790a74061a8a395a184a084a543a062a352a891a281608161a8a395a184a574a842a742a891a791a391a2914271a8412130a174927382736152a79194718471403132705287a194618498738573917381739073807397539453947184715471537143717031)) = box27919_14_gram147_run0 := by decide +kernel

private def box27919_14_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram147_run0.bind (run row27919Orientation.signs 32 0x32103297219792a597a4a794a5749174a7939543a372a2819471974194a0a890a790a740a395a574a1749143a043a062a281608194a0a890a790a74061a8a395a184a084a543a062a352a891a281608161a8a395a184a574a842a742a891))).map Grid.toRows)
private def box27919_14_gram147_run32 : Option (Grid 12) := box27919_14_gram147_run32Rows.map Grid.ofRows
private theorem box27919_14_gram147_run32_eq : (box27919_14_gram147_run0.bind (run row27919Orientation.signs 32 0x32103297219792a597a4a794a5749174a7939543a372a2819471974194a0a890a790a740a395a574a1749143a043a062a281608194a0a890a790a74061a8a395a184a084a543a062a352a891a281608161a8a395a184a574a842a742a891)) = box27919_14_gram147_run32 := by decide +kernel

private def box27919_14_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram147_run32.bind (run row27919Orientation.signs 15 0x32103297219792a597a4a794a5749174a7939543a372a2819471974194a0))).map Grid.toRows)
private def box27919_14_gram147_run64 : Option (Grid 12) := box27919_14_gram147_run64Rows.map Grid.ofRows
private theorem box27919_14_gram147_run64_eq : (box27919_14_gram147_run32.bind (run row27919Orientation.signs 15 0x32103297219792a597a4a794a5749174a7939543a372a2819471974194a0)) = box27919_14_gram147_run64 := by decide +kernel

private theorem box27919_14_gram147_run : box27919_14_gram145_right.bind (run row27919Orientation.signs 79 0x32103297219792a597a4a794a5749174a7939543a372a2819471974194a0a890a790a740a395a574a1749143a043a062a281608194a0a890a790a74061a8a395a184a084a543a062a352a891a281608161a8a395a184a574a842a742a891a791a391a2914271a8412130a174927382736152a79194718471403132705287a194618498738573917381739073807397539453947184715471537143717031) = box27919_14_gram147_run64 :=
  run_from_eq row27919Orientation.signs 32 47 0x32103297219792a597a4a794a5749174a7939543a372a2819471974194a0a890a790a740a395a574a1749143a043a062a281608194a0a890a790a74061a8a395a184a084a543a062a352a891a281608161a8a395a184a574a842a742a891a791a391a2914271a8412130a174927382736152a79194718471403132705287a194618498738573917381739073807397539453947184715471537143717031 box27919_14_gram147_run0_eq (run_from_eq row27919Orientation.signs 32 15 0x32103297219792a597a4a794a5749174a7939543a372a2819471974194a0a890a790a740a395a574a1749143a043a062a281608194a0a890a790a74061a8a395a184a084a543a062a352a891a281608161a8a395a184a574a842a742a891 box27919_14_gram147_run32_eq (box27919_14_gram147_run64_eq))

def box27919_14_gram147 : Tree 12 := .close 79 0x32103297219792a597a4a794a5749174a7939543a372a2819471974194a0a890a790a740a395a574a1749143a043a062a281608194a0a890a790a74061a8a395a184a084a543a062a352a891a281608161a8a395a184a574a842a742a891a791a391a2914271a8412130a174927382736152a79194718471403132705287a194618498738573917381739073807397539453947184715471537143717031
private theorem box27919_14_gram147_checked : box27919_14_gram147.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram145_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram147_run (by decide +kernel)

def box27919_14_gram145 : Tree 12 := .split 7 0x3210213032109173978397533271 1 7 (-87925384735308) box27919_14_gram146 box27919_14_gram147
private theorem box27919_14_gram145_checked : box27919_14_gram145.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram141_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram145_run box27919_14_gram145_left_eq box27919_14_gram145_right_eq box27919_14_gram146_checked box27919_14_gram147_checked

def box27919_14_gram141 : Tree 12 := .split 8 0x42512130321052872173547182713271 3 7 (78735693557175) box27919_14_gram142 box27919_14_gram145
private theorem box27919_14_gram141_checked : box27919_14_gram141.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram140_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram141_run box27919_14_gram141_left_eq box27919_14_gram141_right_eq box27919_14_gram142_checked box27919_14_gram145_checked

private def box27919_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram140_right.bind (run row27919Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27919_14_gram148_run0 : Option (Grid 12) := box27919_14_gram148_run0Rows.map Grid.ofRows
private theorem box27919_14_gram148_run0_eq : (box27919_14_gram140_right.bind (run row27919Orientation.signs 1 0x7031)) = box27919_14_gram148_run0 := by decide +kernel

private theorem box27919_14_gram148_run : box27919_14_gram140_right.bind (run row27919Orientation.signs 1 0x7031) = box27919_14_gram148_run0 :=
  box27919_14_gram148_run0_eq

private def box27919_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram148_run0 0 0 3 7 (78735693557175) false).map Grid.toRows)
private def box27919_14_gram148_left : Option (Grid 12) := box27919_14_gram148_leftRows.map Grid.ofRows
private theorem box27919_14_gram148_left_eq : splitChild? row27919Orientation.signs box27919_14_gram148_run0 0 0 3 7 (78735693557175) false = box27919_14_gram148_left := by decide +kernel

private def box27919_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram148_run0 0 0 3 7 (78735693557175) true).map Grid.toRows)
private def box27919_14_gram148_right : Option (Grid 12) := box27919_14_gram148_rightRows.map Grid.ofRows
private theorem box27919_14_gram148_right_eq : splitChild? row27919Orientation.signs box27919_14_gram148_run0 0 0 3 7 (78735693557175) true = box27919_14_gram148_right := by decide +kernel

private def box27919_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram148_left.bind (run row27919Orientation.signs 2 0x97833270))).map Grid.toRows)
private def box27919_14_gram149_run0 : Option (Grid 12) := box27919_14_gram149_run0Rows.map Grid.ofRows
private theorem box27919_14_gram149_run0_eq : (box27919_14_gram148_left.bind (run row27919Orientation.signs 2 0x97833270)) = box27919_14_gram149_run0 := by decide +kernel

private theorem box27919_14_gram149_run : box27919_14_gram148_left.bind (run row27919Orientation.signs 2 0x97833270) = box27919_14_gram149_run0 :=
  box27919_14_gram149_run0_eq

private def box27919_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram149_run0 0 0 1 7 (-77171380648654) false).map Grid.toRows)
private def box27919_14_gram149_left : Option (Grid 12) := box27919_14_gram149_leftRows.map Grid.ofRows
private theorem box27919_14_gram149_left_eq : splitChild? row27919Orientation.signs box27919_14_gram149_run0 0 0 1 7 (-77171380648654) false = box27919_14_gram149_left := by decide +kernel

private def box27919_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram149_run0 0 0 1 7 (-77171380648654) true).map Grid.toRows)
private def box27919_14_gram149_right : Option (Grid 12) := box27919_14_gram149_rightRows.map Grid.ofRows
private theorem box27919_14_gram149_right_eq : splitChild? row27919Orientation.signs box27919_14_gram149_run0 0 0 1 7 (-77171380648654) true = box27919_14_gram149_right := by decide +kernel

private def box27919_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram149_left.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a174a793a59392739143a352a28194a0a740972092a5a395a574a174a893a793a593a072a352a281a740a395a574a174a793a543a043a062a352a891a281608161a8a395a184a574a842a891a791a391a274a174a791a174a7914271a841218061b8a1946184827394718471423140312180927032705287987385738273917381739073807397539453547153714371827132717031))).map Grid.toRows)
private def box27919_14_gram150_run0 : Option (Grid 12) := box27919_14_gram150_run0Rows.map Grid.ofRows
private theorem box27919_14_gram150_run0_eq : (box27919_14_gram149_left.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a174a793a59392739143a352a28194a0a740972092a5a395a574a174a893a793a593a072a352a281a740a395a574a174a793a543a043a062a352a891a281608161a8a395a184a574a842a891a791a391a274a174a791a174a7914271a841218061b8a1946184827394718471423140312180927032705287987385738273917381739073807397539453547153714371827132717031)) = box27919_14_gram150_run0 := by decide +kernel

private def box27919_14_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram150_run0.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a174a793a59392739143a352a28194a0a740972092a5a395a574a174a893a793a593a072a352a281a740a395a574a174a793a543a043a062a352a891a281608161a8a395a184a574a842a891a791a391a274a174a791))).map Grid.toRows)
private def box27919_14_gram150_run32 : Option (Grid 12) := box27919_14_gram150_run32Rows.map Grid.ofRows
private theorem box27919_14_gram150_run32_eq : (box27919_14_gram150_run0.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a174a793a59392739143a352a28194a0a740972092a5a395a574a174a893a793a593a072a352a281a740a395a574a174a793a543a043a062a352a891a281608161a8a395a184a574a842a891a791a391a274a174a791)) = box27919_14_gram150_run32 := by decide +kernel

private def box27919_14_gram150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram150_run32.bind (run row27919Orientation.signs 16 0x321021a9329792a5a574a174a793a59392739143a352a28194a0a740972092a5))).map Grid.toRows)
private def box27919_14_gram150_run64 : Option (Grid 12) := box27919_14_gram150_run64Rows.map Grid.ofRows
private theorem box27919_14_gram150_run64_eq : (box27919_14_gram150_run32.bind (run row27919Orientation.signs 16 0x321021a9329792a5a574a174a793a59392739143a352a28194a0a740972092a5)) = box27919_14_gram150_run64 := by decide +kernel

private theorem box27919_14_gram150_run : box27919_14_gram149_left.bind (run row27919Orientation.signs 80 0x321021a9329792a5a574a174a793a59392739143a352a28194a0a740972092a5a395a574a174a893a793a593a072a352a281a740a395a574a174a793a543a043a062a352a891a281608161a8a395a184a574a842a891a791a391a274a174a791a174a7914271a841218061b8a1946184827394718471423140312180927032705287987385738273917381739073807397539453547153714371827132717031) = box27919_14_gram150_run64 :=
  run_from_eq row27919Orientation.signs 32 48 0x321021a9329792a5a574a174a793a59392739143a352a28194a0a740972092a5a395a574a174a893a793a593a072a352a281a740a395a574a174a793a543a043a062a352a891a281608161a8a395a184a574a842a891a791a391a274a174a791a174a7914271a841218061b8a1946184827394718471423140312180927032705287987385738273917381739073807397539453547153714371827132717031 box27919_14_gram150_run0_eq (run_from_eq row27919Orientation.signs 32 16 0x321021a9329792a5a574a174a793a59392739143a352a28194a0a740972092a5a395a574a174a893a793a593a072a352a281a740a395a574a174a793a543a043a062a352a891a281608161a8a395a184a574a842a891a791a391a274a174a791 box27919_14_gram150_run32_eq (box27919_14_gram150_run64_eq))

def box27919_14_gram150 : Tree 12 := .close 80 0x321021a9329792a5a574a174a793a59392739143a352a28194a0a740972092a5a395a574a174a893a793a593a072a352a281a740a395a574a174a793a543a043a062a352a891a281608161a8a395a184a574a842a891a791a391a274a174a791a174a7914271a841218061b8a1946184827394718471423140312180927032705287987385738273917381739073807397539453547153714371827132717031
private theorem box27919_14_gram150_checked : box27919_14_gram150.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram149_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram150_run (by decide +kernel)

private def box27919_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram149_right.bind (run row27919Orientation.signs 32 0x10939073907292a5a574a793a593a753a253a543a352a395a574a793a753a253a543a352a281a395a574a174a891a791a841a17498739273827352732173a79153413270a19491738173975394535471537143717031))).map Grid.toRows)
private def box27919_14_gram151_run0 : Option (Grid 12) := box27919_14_gram151_run0Rows.map Grid.ofRows
private theorem box27919_14_gram151_run0_eq : (box27919_14_gram149_right.bind (run row27919Orientation.signs 32 0x10939073907292a5a574a793a593a753a253a543a352a395a574a793a753a253a543a352a281a395a574a174a891a791a841a17498739273827352732173a79153413270a19491738173975394535471537143717031)) = box27919_14_gram151_run0 := by decide +kernel

private def box27919_14_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram151_run0.bind (run row27919Orientation.signs 11 0x10939073907292a5a574a793a593a753a253a543a352))).map Grid.toRows)
private def box27919_14_gram151_run32 : Option (Grid 12) := box27919_14_gram151_run32Rows.map Grid.ofRows
private theorem box27919_14_gram151_run32_eq : (box27919_14_gram151_run0.bind (run row27919Orientation.signs 11 0x10939073907292a5a574a793a593a753a253a543a352)) = box27919_14_gram151_run32 := by decide +kernel

private theorem box27919_14_gram151_run : box27919_14_gram149_right.bind (run row27919Orientation.signs 43 0x10939073907292a5a574a793a593a753a253a543a352a395a574a793a753a253a543a352a281a395a574a174a891a791a841a17498739273827352732173a79153413270a19491738173975394535471537143717031) = box27919_14_gram151_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0x10939073907292a5a574a793a593a753a253a543a352a395a574a793a753a253a543a352a281a395a574a174a891a791a841a17498739273827352732173a79153413270a19491738173975394535471537143717031 box27919_14_gram151_run0_eq (box27919_14_gram151_run32_eq)

def box27919_14_gram151 : Tree 12 := .close 43 0x10939073907292a5a574a793a593a753a253a543a352a395a574a793a753a253a543a352a281a395a574a174a891a791a841a17498739273827352732173a79153413270a19491738173975394535471537143717031
private theorem box27919_14_gram151_checked : box27919_14_gram151.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram149_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram151_run (by decide +kernel)

def box27919_14_gram149 : Tree 12 := .split 2 0x97833270 1 7 (-77171380648654) box27919_14_gram150 box27919_14_gram151
private theorem box27919_14_gram149_checked : box27919_14_gram149.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram148_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram149_run box27919_14_gram149_left_eq box27919_14_gram149_right_eq box27919_14_gram150_checked box27919_14_gram151_checked

private def box27919_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram148_right.bind (run row27919Orientation.signs 11 0x95739173428032709783827380739753537170313270))).map Grid.toRows)
private def box27919_14_gram152_run0 : Option (Grid 12) := box27919_14_gram152_run0Rows.map Grid.ofRows
private theorem box27919_14_gram152_run0_eq : (box27919_14_gram148_right.bind (run row27919Orientation.signs 11 0x95739173428032709783827380739753537170313270)) = box27919_14_gram152_run0 := by decide +kernel

private theorem box27919_14_gram152_run : box27919_14_gram148_right.bind (run row27919Orientation.signs 11 0x95739173428032709783827380739753537170313270) = box27919_14_gram152_run0 :=
  box27919_14_gram152_run0_eq

private def box27919_14_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram152_run0 0 0 1 7 (-77171380648654) false).map Grid.toRows)
private def box27919_14_gram152_left : Option (Grid 12) := box27919_14_gram152_leftRows.map Grid.ofRows
private theorem box27919_14_gram152_left_eq : splitChild? row27919Orientation.signs box27919_14_gram152_run0 0 0 1 7 (-77171380648654) false = box27919_14_gram152_left := by decide +kernel

private def box27919_14_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram152_run0 0 0 1 7 (-77171380648654) true).map Grid.toRows)
private def box27919_14_gram152_right : Option (Grid 12) := box27919_14_gram152_rightRows.map Grid.ofRows
private theorem box27919_14_gram152_right_eq : splitChild? row27919Orientation.signs box27919_14_gram152_run0 0 0 1 7 (-77171380648654) true = box27919_14_gram152_right := by decide +kernel

private def box27919_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram152_left.bind (run row27919Orientation.signs 32 0xa084a893849380737092a372a072a2818271a72194a0a890a7902130329792a5a395a084a574a174a893a793a072a352a281a890a790a590a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a842a891a7914271a841218061b852875087a395a295a394a1846184a574a17492738273a842a891a791a291857194718471827142714031218092703270a19498738273527391738173907380739753945392539471547153714371827132717031))).map Grid.toRows)
private def box27919_14_gram153_run0 : Option (Grid 12) := box27919_14_gram153_run0Rows.map Grid.ofRows
private theorem box27919_14_gram153_run0_eq : (box27919_14_gram152_left.bind (run row27919Orientation.signs 32 0xa084a893849380737092a372a072a2818271a72194a0a890a7902130329792a5a395a084a574a174a893a793a072a352a281a890a790a590a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a842a891a7914271a841218061b852875087a395a295a394a1846184a574a17492738273a842a891a791a291857194718471827142714031218092703270a19498738273527391738173907380739753945392539471547153714371827132717031)) = box27919_14_gram153_run0 := by decide +kernel

private def box27919_14_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram153_run0.bind (run row27919Orientation.signs 32 0xa084a893849380737092a372a072a2818271a72194a0a890a7902130329792a5a395a084a574a174a893a793a072a352a281a890a790a590a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a842a891a7914271a841218061b852875087a395a295a394a1846184a574a1749273))).map Grid.toRows)
private def box27919_14_gram153_run32 : Option (Grid 12) := box27919_14_gram153_run32Rows.map Grid.ofRows
private theorem box27919_14_gram153_run32_eq : (box27919_14_gram153_run0.bind (run row27919Orientation.signs 32 0xa084a893849380737092a372a072a2818271a72194a0a890a7902130329792a5a395a084a574a174a893a793a072a352a281a890a790a590a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a842a891a7914271a841218061b852875087a395a295a394a1846184a574a1749273)) = box27919_14_gram153_run32 := by decide +kernel

private def box27919_14_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram153_run32.bind (run row27919Orientation.signs 29 0xa084a893849380737092a372a072a2818271a72194a0a890a7902130329792a5a395a084a574a174a893a793a072a352a281a890a790a590a740))).map Grid.toRows)
private def box27919_14_gram153_run64 : Option (Grid 12) := box27919_14_gram153_run64Rows.map Grid.ofRows
private theorem box27919_14_gram153_run64_eq : (box27919_14_gram153_run32.bind (run row27919Orientation.signs 29 0xa084a893849380737092a372a072a2818271a72194a0a890a7902130329792a5a395a084a574a174a893a793a072a352a281a890a790a590a740)) = box27919_14_gram153_run64 := by decide +kernel

private theorem box27919_14_gram153_run : box27919_14_gram152_left.bind (run row27919Orientation.signs 93 0xa084a893849380737092a372a072a2818271a72194a0a890a7902130329792a5a395a084a574a174a893a793a072a352a281a890a790a590a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a842a891a7914271a841218061b852875087a395a295a394a1846184a574a17492738273a842a891a791a291857194718471827142714031218092703270a19498738273527391738173907380739753945392539471547153714371827132717031) = box27919_14_gram153_run64 :=
  run_from_eq row27919Orientation.signs 32 61 0xa084a893849380737092a372a072a2818271a72194a0a890a7902130329792a5a395a084a574a174a893a793a072a352a281a890a790a590a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a842a891a7914271a841218061b852875087a395a295a394a1846184a574a17492738273a842a891a791a291857194718471827142714031218092703270a19498738273527391738173907380739753945392539471547153714371827132717031 box27919_14_gram153_run0_eq (run_from_eq row27919Orientation.signs 32 29 0xa084a893849380737092a372a072a2818271a72194a0a890a7902130329792a5a395a084a574a174a893a793a072a352a281a890a790a590a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a842a891a7914271a841218061b852875087a395a295a394a1846184a574a1749273 box27919_14_gram153_run32_eq (box27919_14_gram153_run64_eq))

def box27919_14_gram153 : Tree 12 := .close 93 0xa084a893849380737092a372a072a2818271a72194a0a890a7902130329792a5a395a084a574a174a893a793a072a352a281a890a790a590a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a842a891a7914271a841218061b852875087a395a295a394a1846184a574a17492738273a842a891a791a291857194718471827142714031218092703270a19498738273527391738173907380739753945392539471547153714371827132717031
private theorem box27919_14_gram153_checked : box27919_14_gram153.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram152_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram153_run (by decide +kernel)

private def box27919_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram152_right.bind (run row27919Orientation.signs 32 0x109390739072972092a5a574a793a753a253a543a352a395a574a793a753a253a543a3525287a395a295a574a2749273a791857142715341218092703270a19452739173817390738073975394535471537143717031))).map Grid.toRows)
private def box27919_14_gram154_run0 : Option (Grid 12) := box27919_14_gram154_run0Rows.map Grid.ofRows
private theorem box27919_14_gram154_run0_eq : (box27919_14_gram152_right.bind (run row27919Orientation.signs 32 0x109390739072972092a5a574a793a753a253a543a352a395a574a793a753a253a543a3525287a395a295a574a2749273a791857142715341218092703270a19452739173817390738073975394535471537143717031)) = box27919_14_gram154_run0 := by decide +kernel

private def box27919_14_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram154_run0.bind (run row27919Orientation.signs 11 0x109390739072972092a5a574a793a753a253a543a352))).map Grid.toRows)
private def box27919_14_gram154_run32 : Option (Grid 12) := box27919_14_gram154_run32Rows.map Grid.ofRows
private theorem box27919_14_gram154_run32_eq : (box27919_14_gram154_run0.bind (run row27919Orientation.signs 11 0x109390739072972092a5a574a793a753a253a543a352)) = box27919_14_gram154_run32 := by decide +kernel

private theorem box27919_14_gram154_run : box27919_14_gram152_right.bind (run row27919Orientation.signs 43 0x109390739072972092a5a574a793a753a253a543a352a395a574a793a753a253a543a3525287a395a295a574a2749273a791857142715341218092703270a19452739173817390738073975394535471537143717031) = box27919_14_gram154_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0x109390739072972092a5a574a793a753a253a543a352a395a574a793a753a253a543a3525287a395a295a574a2749273a791857142715341218092703270a19452739173817390738073975394535471537143717031 box27919_14_gram154_run0_eq (box27919_14_gram154_run32_eq)

def box27919_14_gram154 : Tree 12 := .close 43 0x109390739072972092a5a574a793a753a253a543a352a395a574a793a753a253a543a3525287a395a295a574a2749273a791857142715341218092703270a19452739173817390738073975394535471537143717031
private theorem box27919_14_gram154_checked : box27919_14_gram154.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram152_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram154_run (by decide +kernel)

def box27919_14_gram152 : Tree 12 := .split 11 0x95739173428032709783827380739753537170313270 1 7 (-77171380648654) box27919_14_gram153 box27919_14_gram154
private theorem box27919_14_gram152_checked : box27919_14_gram152.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram148_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram152_run box27919_14_gram152_left_eq box27919_14_gram152_right_eq box27919_14_gram153_checked box27919_14_gram154_checked

def box27919_14_gram148 : Tree 12 := .split 1 0x7031 3 7 (78735693557175) box27919_14_gram149 box27919_14_gram152
private theorem box27919_14_gram148_checked : box27919_14_gram148.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram140_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram148_run box27919_14_gram148_left_eq box27919_14_gram148_right_eq box27919_14_gram149_checked box27919_14_gram152_checked

def box27919_14_gram140 : Tree 12 := .split 7 0x9875437597838573975398b15371 1 7 (-82548382691981) box27919_14_gram141 box27919_14_gram148
theorem box27919_14_gram140_checked : box27919_14_gram140.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram139_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram140_run box27919_14_gram140_left_eq box27919_14_gram140_right_eq box27919_14_gram141_checked box27919_14_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
