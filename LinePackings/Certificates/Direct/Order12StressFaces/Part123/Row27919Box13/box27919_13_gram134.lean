module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram133_left.bind (run row27919Orientation.signs 7 0x9875437597838573985397535371))).map Grid.toRows)
private def box27919_13_gram134_run0 : Option (Grid 12) := box27919_13_gram134_run0Rows.map Grid.ofRows
private theorem box27919_13_gram134_run0_eq : (box27919_13_gram133_left.bind (run row27919Orientation.signs 7 0x9875437597838573985397535371)) = box27919_13_gram134_run0 := by decide +kernel

private theorem box27919_13_gram134_run : box27919_13_gram133_left.bind (run row27919Orientation.signs 7 0x9875437597838573985397535371) = box27919_13_gram134_run0 :=
  box27919_13_gram134_run0_eq

private def box27919_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram134_run0 0 0 1 7 (-82387224324217) false).map Grid.toRows)
private def box27919_13_gram134_left : Option (Grid 12) := box27919_13_gram134_leftRows.map Grid.ofRows
private theorem box27919_13_gram134_left_eq : splitChild? row27919Orientation.signs box27919_13_gram134_run0 0 0 1 7 (-82387224324217) false = box27919_13_gram134_left := by decide +kernel

private def box27919_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram134_run0 0 0 1 7 (-82387224324217) true).map Grid.toRows)
private def box27919_13_gram134_right : Option (Grid 12) := box27919_13_gram134_rightRows.map Grid.ofRows
private theorem box27919_13_gram134_right_eq : splitChild? row27919Orientation.signs box27919_13_gram134_run0 0 0 1 7 (-82387224324217) true = box27919_13_gram134_right := by decide +kernel

private def box27919_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram134_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27919_13_gram135_run0 : Option (Grid 12) := box27919_13_gram135_run0Rows.map Grid.ofRows
private theorem box27919_13_gram135_run0_eq : (box27919_13_gram134_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_13_gram135_run0 := by decide +kernel

private theorem box27919_13_gram135_run : box27919_13_gram134_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_13_gram135_run0 :=
  box27919_13_gram135_run0_eq

private def box27919_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram135_run0 0 0 3 7 (78094443055644) false).map Grid.toRows)
private def box27919_13_gram135_left : Option (Grid 12) := box27919_13_gram135_leftRows.map Grid.ofRows
private theorem box27919_13_gram135_left_eq : splitChild? row27919Orientation.signs box27919_13_gram135_run0 0 0 3 7 (78094443055644) false = box27919_13_gram135_left := by decide +kernel

private def box27919_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram135_run0 0 0 3 7 (78094443055644) true).map Grid.toRows)
private def box27919_13_gram135_right : Option (Grid 12) := box27919_13_gram135_rightRows.map Grid.ofRows
private theorem box27919_13_gram135_right_eq : splitChild? row27919Orientation.signs box27919_13_gram135_run0 0 0 3 7 (78094443055644) true = box27919_13_gram135_right := by decide +kernel

private def box27919_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram135_left.bind (run row27919Orientation.signs 4 0x8273327097837031))).map Grid.toRows)
private def box27919_13_gram136_run0 : Option (Grid 12) := box27919_13_gram136_run0Rows.map Grid.ofRows
private theorem box27919_13_gram136_run0_eq : (box27919_13_gram135_left.bind (run row27919Orientation.signs 4 0x8273327097837031)) = box27919_13_gram136_run0 := by decide +kernel

private theorem box27919_13_gram136_run : box27919_13_gram135_left.bind (run row27919Orientation.signs 4 0x8273327097837031) = box27919_13_gram136_run0 :=
  box27919_13_gram136_run0_eq

private def box27919_13_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram136_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27919_13_gram136_left : Option (Grid 12) := box27919_13_gram136_leftRows.map Grid.ofRows
private theorem box27919_13_gram136_left_eq : splitChild? row27919Orientation.signs box27919_13_gram136_run0 0 0 1 7 (-87857717546406) false = box27919_13_gram136_left := by decide +kernel

private def box27919_13_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram136_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27919_13_gram136_right : Option (Grid 12) := box27919_13_gram136_rightRows.map Grid.ofRows
private theorem box27919_13_gram136_right_eq : splitChild? row27919Orientation.signs box27919_13_gram136_run0 0 0 1 7 (-87857717546406) true = box27919_13_gram136_right := by decide +kernel

private def box27919_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram136_left.bind (run row27919Orientation.signs 32 0x21b661a5b295a574a17495a365a3a793a59392736173a54365b2a3726371a790a7409720632061a8b2a692a5a395a184a893a253a543a043a062a3526081ba4061a8a395a295a095a184b084a593a543a062a352a891a291a841a840a395b475b175a574a174a543a062a852a352a891a791a391a291b781a574a17461526052a79121305287b7856184a174987385739273a79184715341a04140313270a19491738173907380735073975394539253547153714371827132717031))).map Grid.toRows)
private def box27919_13_gram137_run0 : Option (Grid 12) := box27919_13_gram137_run0Rows.map Grid.ofRows
private theorem box27919_13_gram137_run0_eq : (box27919_13_gram136_left.bind (run row27919Orientation.signs 32 0x21b661a5b295a574a17495a365a3a793a59392736173a54365b2a3726371a790a7409720632061a8b2a692a5a395a184a893a253a543a043a062a3526081ba4061a8a395a295a095a184b084a593a543a062a352a891a291a841a840a395b475b175a574a174a543a062a852a352a891a791a391a291b781a574a17461526052a79121305287b7856184a174987385739273a79184715341a04140313270a19491738173907380735073975394539253547153714371827132717031)) = box27919_13_gram137_run0 := by decide +kernel

private def box27919_13_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram137_run0.bind (run row27919Orientation.signs 32 0x21b661a5b295a574a17495a365a3a793a59392736173a54365b2a3726371a790a7409720632061a8b2a692a5a395a184a893a253a543a043a062a3526081ba4061a8a395a295a095a184b084a593a543a062a352a891a291a841a840a395b475b175a574a174a543a062a852a352a891a791a391a291b781a574a174))).map Grid.toRows)
private def box27919_13_gram137_run32 : Option (Grid 12) := box27919_13_gram137_run32Rows.map Grid.ofRows
private theorem box27919_13_gram137_run32_eq : (box27919_13_gram137_run0.bind (run row27919Orientation.signs 32 0x21b661a5b295a574a17495a365a3a793a59392736173a54365b2a3726371a790a7409720632061a8b2a692a5a395a184a893a253a543a043a062a3526081ba4061a8a395a295a095a184b084a593a543a062a352a891a291a841a840a395b475b175a574a174a543a062a852a352a891a791a391a291b781a574a174)) = box27919_13_gram137_run32 := by decide +kernel

private def box27919_13_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram137_run32.bind (run row27919Orientation.signs 30 0x21b661a5b295a574a17495a365a3a793a59392736173a54365b2a3726371a790a7409720632061a8b2a692a5a395a184a893a253a543a043a062a352))).map Grid.toRows)
private def box27919_13_gram137_run64 : Option (Grid 12) := box27919_13_gram137_run64Rows.map Grid.ofRows
private theorem box27919_13_gram137_run64_eq : (box27919_13_gram137_run32.bind (run row27919Orientation.signs 30 0x21b661a5b295a574a17495a365a3a793a59392736173a54365b2a3726371a790a7409720632061a8b2a692a5a395a184a893a253a543a043a062a352)) = box27919_13_gram137_run64 := by decide +kernel

private theorem box27919_13_gram137_run : box27919_13_gram136_left.bind (run row27919Orientation.signs 94 0x21b661a5b295a574a17495a365a3a793a59392736173a54365b2a3726371a790a7409720632061a8b2a692a5a395a184a893a253a543a043a062a3526081ba4061a8a395a295a095a184b084a593a543a062a352a891a291a841a840a395b475b175a574a174a543a062a852a352a891a791a391a291b781a574a17461526052a79121305287b7856184a174987385739273a79184715341a04140313270a19491738173907380735073975394539253547153714371827132717031) = box27919_13_gram137_run64 :=
  run_from_eq row27919Orientation.signs 32 62 0x21b661a5b295a574a17495a365a3a793a59392736173a54365b2a3726371a790a7409720632061a8b2a692a5a395a184a893a253a543a043a062a3526081ba4061a8a395a295a095a184b084a593a543a062a352a891a291a841a840a395b475b175a574a174a543a062a852a352a891a791a391a291b781a574a17461526052a79121305287b7856184a174987385739273a79184715341a04140313270a19491738173907380735073975394539253547153714371827132717031 box27919_13_gram137_run0_eq (run_from_eq row27919Orientation.signs 32 30 0x21b661a5b295a574a17495a365a3a793a59392736173a54365b2a3726371a790a7409720632061a8b2a692a5a395a184a893a253a543a043a062a3526081ba4061a8a395a295a095a184b084a593a543a062a352a891a291a841a840a395b475b175a574a174a543a062a852a352a891a791a391a291b781a574a174 box27919_13_gram137_run32_eq (box27919_13_gram137_run64_eq))

def box27919_13_gram137 : Tree 12 := .close 94 0x21b661a5b295a574a17495a365a3a793a59392736173a54365b2a3726371a790a7409720632061a8b2a692a5a395a184a893a253a543a043a062a3526081ba4061a8a395a295a095a184b084a593a543a062a352a891a291a841a840a395b475b175a574a174a543a062a852a352a891a791a391a291b781a574a17461526052a79121305287b7856184a174987385739273a79184715341a04140313270a19491738173907380735073975394539253547153714371827132717031
private theorem box27919_13_gram137_checked : box27919_13_gram137.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram136_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram137_run (by decide +kernel)

private def box27919_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram136_right.bind (run row27919Orientation.signs 32 0x312021a992a532a5a395a574a174a793a593a19392739143a35294a0a740972092a5a395a593a543a043a062a352a281608161a8a395a184a574a852a891a791a391a291a841a574a174a791218061b86184a17482739253a7918471403132705287a194987385739173817390738073975394535471537143717031))).map Grid.toRows)
private def box27919_13_gram138_run0 : Option (Grid 12) := box27919_13_gram138_run0Rows.map Grid.ofRows
private theorem box27919_13_gram138_run0_eq : (box27919_13_gram136_right.bind (run row27919Orientation.signs 32 0x312021a992a532a5a395a574a174a793a593a19392739143a35294a0a740972092a5a395a593a543a043a062a352a281608161a8a395a184a574a852a891a791a391a291a841a574a174a791218061b86184a17482739253a7918471403132705287a194987385739173817390738073975394535471537143717031)) = box27919_13_gram138_run0 := by decide +kernel

private def box27919_13_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram138_run0.bind (run row27919Orientation.signs 30 0x312021a992a532a5a395a574a174a793a593a19392739143a35294a0a740972092a5a395a593a543a043a062a352a281608161a8a395a184a574a852))).map Grid.toRows)
private def box27919_13_gram138_run32 : Option (Grid 12) := box27919_13_gram138_run32Rows.map Grid.ofRows
private theorem box27919_13_gram138_run32_eq : (box27919_13_gram138_run0.bind (run row27919Orientation.signs 30 0x312021a992a532a5a395a574a174a793a593a19392739143a35294a0a740972092a5a395a593a543a043a062a352a281608161a8a395a184a574a852)) = box27919_13_gram138_run32 := by decide +kernel

private theorem box27919_13_gram138_run : box27919_13_gram136_right.bind (run row27919Orientation.signs 62 0x312021a992a532a5a395a574a174a793a593a19392739143a35294a0a740972092a5a395a593a543a043a062a352a281608161a8a395a184a574a852a891a791a391a291a841a574a174a791218061b86184a17482739253a7918471403132705287a194987385739173817390738073975394535471537143717031) = box27919_13_gram138_run32 :=
  run_from_eq row27919Orientation.signs 32 30 0x312021a992a532a5a395a574a174a793a593a19392739143a35294a0a740972092a5a395a593a543a043a062a352a281608161a8a395a184a574a852a891a791a391a291a841a574a174a791218061b86184a17482739253a7918471403132705287a194987385739173817390738073975394535471537143717031 box27919_13_gram138_run0_eq (box27919_13_gram138_run32_eq)

def box27919_13_gram138 : Tree 12 := .close 62 0x312021a992a532a5a395a574a174a793a593a19392739143a35294a0a740972092a5a395a593a543a043a062a352a281608161a8a395a184a574a852a891a791a391a291a841a574a174a791218061b86184a17482739253a7918471403132705287a194987385739173817390738073975394535471537143717031
private theorem box27919_13_gram138_checked : box27919_13_gram138.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram136_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram138_run (by decide +kernel)

def box27919_13_gram136 : Tree 12 := .split 4 0x8273327097837031 1 7 (-87857717546406) box27919_13_gram137 box27919_13_gram138
private theorem box27919_13_gram136_checked : box27919_13_gram136.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram135_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram136_run box27919_13_gram136_left_eq box27919_13_gram136_right_eq box27919_13_gram137_checked box27919_13_gram138_checked

private def box27919_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram135_right.bind (run row27919Orientation.signs 9 0x827332109573917321309783975353713271))).map Grid.toRows)
private def box27919_13_gram139_run0 : Option (Grid 12) := box27919_13_gram139_run0Rows.map Grid.ofRows
private theorem box27919_13_gram139_run0_eq : (box27919_13_gram135_right.bind (run row27919Orientation.signs 9 0x827332109573917321309783975353713271)) = box27919_13_gram139_run0 := by decide +kernel

private theorem box27919_13_gram139_run : box27919_13_gram135_right.bind (run row27919Orientation.signs 9 0x827332109573917321309783975353713271) = box27919_13_gram139_run0 :=
  box27919_13_gram139_run0_eq

private def box27919_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram139_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27919_13_gram139_left : Option (Grid 12) := box27919_13_gram139_leftRows.map Grid.ofRows
private theorem box27919_13_gram139_left_eq : splitChild? row27919Orientation.signs box27919_13_gram139_run0 0 0 1 7 (-87857717546406) false = box27919_13_gram139_left := by decide +kernel

private def box27919_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram139_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27919_13_gram139_right : Option (Grid 12) := box27919_13_gram139_rightRows.map Grid.ofRows
private theorem box27919_13_gram139_right_eq : splitChild? row27919Orientation.signs box27919_13_gram139_run0 0 0 1 7 (-87857717546406) true = box27919_13_gram139_right := by decide +kernel

private def box27919_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram139_left.bind (run row27919Orientation.signs 32 0x917494a0a062608161a8a295a543a352a842a891a395a295a574a174927382736173a742a791a391a2914271a841213063203210a174927361526052a791213032105287a19442519431403121309873857391738173907380735073975394538471547153714371827132717031))).map Grid.toRows)
private def box27919_13_gram140_run0 : Option (Grid 12) := box27919_13_gram140_run0Rows.map Grid.ofRows
private theorem box27919_13_gram140_run0_eq : (box27919_13_gram139_left.bind (run row27919Orientation.signs 32 0x917494a0a062608161a8a295a543a352a842a891a395a295a574a174927382736173a742a791a391a2914271a841213063203210a174927361526052a791213032105287a19442519431403121309873857391738173907380735073975394538471547153714371827132717031)) = box27919_13_gram140_run0 := by decide +kernel

private def box27919_13_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram140_run0.bind (run row27919Orientation.signs 23 0x917494a0a062608161a8a295a543a352a842a891a395a295a574a174927382736173a742a791a391a2914271a841))).map Grid.toRows)
private def box27919_13_gram140_run32 : Option (Grid 12) := box27919_13_gram140_run32Rows.map Grid.ofRows
private theorem box27919_13_gram140_run32_eq : (box27919_13_gram140_run0.bind (run row27919Orientation.signs 23 0x917494a0a062608161a8a295a543a352a842a891a395a295a574a174927382736173a742a791a391a2914271a841)) = box27919_13_gram140_run32 := by decide +kernel

private theorem box27919_13_gram140_run : box27919_13_gram139_left.bind (run row27919Orientation.signs 55 0x917494a0a062608161a8a295a543a352a842a891a395a295a574a174927382736173a742a791a391a2914271a841213063203210a174927361526052a791213032105287a19442519431403121309873857391738173907380735073975394538471547153714371827132717031) = box27919_13_gram140_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0x917494a0a062608161a8a295a543a352a842a891a395a295a574a174927382736173a742a791a391a2914271a841213063203210a174927361526052a791213032105287a19442519431403121309873857391738173907380735073975394538471547153714371827132717031 box27919_13_gram140_run0_eq (box27919_13_gram140_run32_eq)

def box27919_13_gram140 : Tree 12 := .close 55 0x917494a0a062608161a8a295a543a352a842a891a395a295a574a174927382736173a742a791a391a2914271a841213063203210a174927361526052a791213032105287a19442519431403121309873857391738173907380735073975394538471547153714371827132717031
private theorem box27919_13_gram140_checked : box27919_13_gram140.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram139_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram140_run (by decide +kernel)

private def box27919_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram139_right.bind (run row27919Orientation.signs 32 0x209792a597a470a4a574a793a5939073a253a5439543a372a072a281974194a0a890a790a190a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a891a791a291a841a840a395a574a174a062a891a791a391a291a04121806184a1749273827361526052a79184719431403132705287a194987385739173817390738073507397539453925394715471537143717031))).map Grid.toRows)
private def box27919_13_gram141_run0 : Option (Grid 12) := box27919_13_gram141_run0Rows.map Grid.ofRows
private theorem box27919_13_gram141_run0_eq : (box27919_13_gram139_right.bind (run row27919Orientation.signs 32 0x209792a597a470a4a574a793a5939073a253a5439543a372a072a281974194a0a890a790a190a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a891a791a291a841a840a395a574a174a062a891a791a391a291a04121806184a1749273827361526052a79184719431403132705287a194987385739173817390738073507397539453925394715471537143717031)) = box27919_13_gram141_run0 := by decide +kernel

private def box27919_13_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram141_run0.bind (run row27919Orientation.signs 32 0x209792a597a470a4a574a793a5939073a253a5439543a372a072a281974194a0a890a790a190a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a891a791a291a841a840a395a574a174a062a891a791))).map Grid.toRows)
private def box27919_13_gram141_run32 : Option (Grid 12) := box27919_13_gram141_run32Rows.map Grid.ofRows
private theorem box27919_13_gram141_run32_eq : (box27919_13_gram141_run0.bind (run row27919Orientation.signs 32 0x209792a597a470a4a574a793a5939073a253a5439543a372a072a281974194a0a890a790a190a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a891a791a291a841a840a395a574a174a062a891a791)) = box27919_13_gram141_run32 := by decide +kernel

private def box27919_13_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram141_run32.bind (run row27919Orientation.signs 14 0x209792a597a470a4a574a793a5939073a253a5439543a372a072a281))).map Grid.toRows)
private def box27919_13_gram141_run64 : Option (Grid 12) := box27919_13_gram141_run64Rows.map Grid.ofRows
private theorem box27919_13_gram141_run64_eq : (box27919_13_gram141_run32.bind (run row27919Orientation.signs 14 0x209792a597a470a4a574a793a5939073a253a5439543a372a072a281)) = box27919_13_gram141_run64 := by decide +kernel

private theorem box27919_13_gram141_run : box27919_13_gram139_right.bind (run row27919Orientation.signs 78 0x209792a597a470a4a574a793a5939073a253a5439543a372a072a281974194a0a890a790a190a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a891a791a291a841a840a395a574a174a062a891a791a391a291a04121806184a1749273827361526052a79184719431403132705287a194987385739173817390738073507397539453925394715471537143717031) = box27919_13_gram141_run64 :=
  run_from_eq row27919Orientation.signs 32 46 0x209792a597a470a4a574a793a5939073a253a5439543a372a072a281974194a0a890a790a190a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a891a791a291a841a840a395a574a174a062a891a791a391a291a04121806184a1749273827361526052a79184719431403132705287a194987385739173817390738073507397539453925394715471537143717031 box27919_13_gram141_run0_eq (run_from_eq row27919Orientation.signs 32 14 0x209792a597a470a4a574a793a5939073a253a5439543a372a072a281974194a0a890a790a190a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a891a791a291a841a840a395a574a174a062a891a791 box27919_13_gram141_run32_eq (box27919_13_gram141_run64_eq))

def box27919_13_gram141 : Tree 12 := .close 78 0x209792a597a470a4a574a793a5939073a253a5439543a372a072a281974194a0a890a790a190a740a395a174a793a543a043a062a352a281608161a8a395a184a574a543a352a891a791a291a841a840a395a574a174a062a891a791a391a291a04121806184a1749273827361526052a79184719431403132705287a194987385739173817390738073507397539453925394715471537143717031
private theorem box27919_13_gram141_checked : box27919_13_gram141.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram139_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram141_run (by decide +kernel)

def box27919_13_gram139 : Tree 12 := .split 9 0x827332109573917321309783975353713271 1 7 (-87857717546406) box27919_13_gram140 box27919_13_gram141
private theorem box27919_13_gram139_checked : box27919_13_gram139.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram135_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram139_run box27919_13_gram139_left_eq box27919_13_gram139_right_eq box27919_13_gram140_checked box27919_13_gram141_checked

def box27919_13_gram135 : Tree 12 := .split 1 0x8271 3 7 (78094443055644) box27919_13_gram136 box27919_13_gram139
private theorem box27919_13_gram135_checked : box27919_13_gram135.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram134_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram135_run box27919_13_gram135_left_eq box27919_13_gram135_right_eq box27919_13_gram136_checked box27919_13_gram139_checked

private def box27919_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram134_right.bind (run row27919Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27919_13_gram142_run0 : Option (Grid 12) := box27919_13_gram142_run0Rows.map Grid.ofRows
private theorem box27919_13_gram142_run0_eq : (box27919_13_gram134_right.bind (run row27919Orientation.signs 1 0x7031)) = box27919_13_gram142_run0 := by decide +kernel

private theorem box27919_13_gram142_run : box27919_13_gram134_right.bind (run row27919Orientation.signs 1 0x7031) = box27919_13_gram142_run0 :=
  box27919_13_gram142_run0_eq

private def box27919_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram142_run0 0 0 3 7 (78094443055644) false).map Grid.toRows)
private def box27919_13_gram142_left : Option (Grid 12) := box27919_13_gram142_leftRows.map Grid.ofRows
private theorem box27919_13_gram142_left_eq : splitChild? row27919Orientation.signs box27919_13_gram142_run0 0 0 3 7 (78094443055644) false = box27919_13_gram142_left := by decide +kernel

private def box27919_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram142_run0 0 0 3 7 (78094443055644) true).map Grid.toRows)
private def box27919_13_gram142_right : Option (Grid 12) := box27919_13_gram142_rightRows.map Grid.ofRows
private theorem box27919_13_gram142_right_eq : splitChild? row27919Orientation.signs box27919_13_gram142_run0 0 0 3 7 (78094443055644) true = box27919_13_gram142_right := by decide +kernel

private def box27919_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram142_left.bind (run row27919Orientation.signs 2 0x97833270))).map Grid.toRows)
private def box27919_13_gram143_run0 : Option (Grid 12) := box27919_13_gram143_run0Rows.map Grid.ofRows
private theorem box27919_13_gram143_run0_eq : (box27919_13_gram142_left.bind (run row27919Orientation.signs 2 0x97833270)) = box27919_13_gram143_run0 := by decide +kernel

private theorem box27919_13_gram143_run : box27919_13_gram142_left.bind (run row27919Orientation.signs 2 0x97833270) = box27919_13_gram143_run0 :=
  box27919_13_gram143_run0_eq

private def box27919_13_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram143_run0 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27919_13_gram143_left : Option (Grid 12) := box27919_13_gram143_leftRows.map Grid.ofRows
private theorem box27919_13_gram143_left_eq : splitChild? row27919Orientation.signs box27919_13_gram143_run0 0 0 1 7 (-76916731102028) false = box27919_13_gram143_left := by decide +kernel

private def box27919_13_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram143_run0 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27919_13_gram143_right : Option (Grid 12) := box27919_13_gram143_rightRows.map Grid.ofRows
private theorem box27919_13_gram143_right_eq : splitChild? row27919Orientation.signs box27919_13_gram143_run0 0 0 1 7 (-76916731102028) true = box27919_13_gram143_right := by decide +kernel

private def box27919_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram143_left.bind (run row27919Orientation.signs 32 0x91a2a1929172213092a532a5a395a574a174a793a593a753a253a543a352a281a395a574a174a793a593a753a543a352a891a281a395a184a574a891a791a391a174a893a352a791a574a174a7912180a1949273827352739471847132709873917381738073975394539253547153714371827132717031))).map Grid.toRows)
private def box27919_13_gram144_run0 : Option (Grid 12) := box27919_13_gram144_run0Rows.map Grid.ofRows
private theorem box27919_13_gram144_run0_eq : (box27919_13_gram143_left.bind (run row27919Orientation.signs 32 0x91a2a1929172213092a532a5a395a574a174a793a593a753a253a543a352a281a395a574a174a793a593a753a543a352a891a281a395a184a574a891a791a391a174a893a352a791a574a174a7912180a1949273827352739471847132709873917381738073975394539253547153714371827132717031)) = box27919_13_gram144_run0 := by decide +kernel

private def box27919_13_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram144_run0.bind (run row27919Orientation.signs 28 0x91a2a1929172213092a532a5a395a574a174a793a593a753a253a543a352a281a395a574a174a793a593a753a543a352a891a281a395a184))).map Grid.toRows)
private def box27919_13_gram144_run32 : Option (Grid 12) := box27919_13_gram144_run32Rows.map Grid.ofRows
private theorem box27919_13_gram144_run32_eq : (box27919_13_gram144_run0.bind (run row27919Orientation.signs 28 0x91a2a1929172213092a532a5a395a574a174a793a593a753a253a543a352a281a395a574a174a793a593a753a543a352a891a281a395a184)) = box27919_13_gram144_run32 := by decide +kernel

private theorem box27919_13_gram144_run : box27919_13_gram143_left.bind (run row27919Orientation.signs 60 0x91a2a1929172213092a532a5a395a574a174a793a593a753a253a543a352a281a395a574a174a793a593a753a543a352a891a281a395a184a574a891a791a391a174a893a352a791a574a174a7912180a1949273827352739471847132709873917381738073975394539253547153714371827132717031) = box27919_13_gram144_run32 :=
  run_from_eq row27919Orientation.signs 32 28 0x91a2a1929172213092a532a5a395a574a174a793a593a753a253a543a352a281a395a574a174a793a593a753a543a352a891a281a395a184a574a891a791a391a174a893a352a791a574a174a7912180a1949273827352739471847132709873917381738073975394539253547153714371827132717031 box27919_13_gram144_run0_eq (box27919_13_gram144_run32_eq)

def box27919_13_gram144 : Tree 12 := .close 60 0x91a2a1929172213092a532a5a395a574a174a793a593a753a253a543a352a281a395a574a174a793a593a753a543a352a891a281a395a184a574a891a791a391a174a893a352a791a574a174a7912180a1949273827352739471847132709873917381738073975394539253547153714371827132717031
private theorem box27919_13_gram144_checked : box27919_13_gram144.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram143_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram144_run (by decide +kernel)

private def box27919_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram143_right.bind (run row27919Orientation.signs 32 0x90a490737092a072a7212130972092a532a5a395a574a174a793a753a253a543a352a281a395a574a174a891a791a841a1749083987392738273527321739453a791534140313270a1949173817380739753945392535471537143717031))).map Grid.toRows)
private def box27919_13_gram145_run0 : Option (Grid 12) := box27919_13_gram145_run0Rows.map Grid.ofRows
private theorem box27919_13_gram145_run0_eq : (box27919_13_gram143_right.bind (run row27919Orientation.signs 32 0x90a490737092a072a7212130972092a532a5a395a574a174a793a753a253a543a352a281a395a574a174a891a791a841a1749083987392738273527321739453a791534140313270a1949173817380739753945392535471537143717031)) = box27919_13_gram145_run0 := by decide +kernel

private def box27919_13_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram145_run0.bind (run row27919Orientation.signs 15 0x90a490737092a072a7212130972092a532a5a395a574a174a793a753a253))).map Grid.toRows)
private def box27919_13_gram145_run32 : Option (Grid 12) := box27919_13_gram145_run32Rows.map Grid.ofRows
private theorem box27919_13_gram145_run32_eq : (box27919_13_gram145_run0.bind (run row27919Orientation.signs 15 0x90a490737092a072a7212130972092a532a5a395a574a174a793a753a253)) = box27919_13_gram145_run32 := by decide +kernel

private theorem box27919_13_gram145_run : box27919_13_gram143_right.bind (run row27919Orientation.signs 47 0x90a490737092a072a7212130972092a532a5a395a574a174a793a753a253a543a352a281a395a574a174a891a791a841a1749083987392738273527321739453a791534140313270a1949173817380739753945392535471537143717031) = box27919_13_gram145_run32 :=
  run_from_eq row27919Orientation.signs 32 15 0x90a490737092a072a7212130972092a532a5a395a574a174a793a753a253a543a352a281a395a574a174a891a791a841a1749083987392738273527321739453a791534140313270a1949173817380739753945392535471537143717031 box27919_13_gram145_run0_eq (box27919_13_gram145_run32_eq)

def box27919_13_gram145 : Tree 12 := .close 47 0x90a490737092a072a7212130972092a532a5a395a574a174a793a753a253a543a352a281a395a574a174a891a791a841a1749083987392738273527321739453a791534140313270a1949173817380739753945392535471537143717031
private theorem box27919_13_gram145_checked : box27919_13_gram145.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram143_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram145_run (by decide +kernel)

def box27919_13_gram143 : Tree 12 := .split 2 0x97833270 1 7 (-76916731102028) box27919_13_gram144 box27919_13_gram145
private theorem box27919_13_gram143_checked : box27919_13_gram143.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram142_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram143_run box27919_13_gram143_left_eq box27919_13_gram143_right_eq box27919_13_gram144_checked box27919_13_gram145_checked

private def box27919_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram142_right.bind (run row27919Orientation.signs 10 0x9573917342809783827380739753537170313270))).map Grid.toRows)
private def box27919_13_gram146_run0 : Option (Grid 12) := box27919_13_gram146_run0Rows.map Grid.ofRows
private theorem box27919_13_gram146_run0_eq : (box27919_13_gram142_right.bind (run row27919Orientation.signs 10 0x9573917342809783827380739753537170313270)) = box27919_13_gram146_run0 := by decide +kernel

private theorem box27919_13_gram146_run : box27919_13_gram142_right.bind (run row27919Orientation.signs 10 0x9573917342809783827380739753537170313270) = box27919_13_gram146_run0 :=
  box27919_13_gram146_run0_eq

private def box27919_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram146_run0 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27919_13_gram146_left : Option (Grid 12) := box27919_13_gram146_leftRows.map Grid.ofRows
private theorem box27919_13_gram146_left_eq : splitChild? row27919Orientation.signs box27919_13_gram146_run0 0 0 1 7 (-76916731102028) false = box27919_13_gram146_left := by decide +kernel

private def box27919_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram146_run0 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27919_13_gram146_right : Option (Grid 12) := box27919_13_gram146_rightRows.map Grid.ofRows
private theorem box27919_13_gram146_right_eq : splitChild? row27919Orientation.signs box27919_13_gram146_run0 0 0 1 7 (-76916731102028) true = box27919_13_gram146_right := by decide +kernel

private def box27919_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram146_left.bind (run row27919Orientation.signs 32 0x321021a9329792a597a4a574a174a793a593a19392739143a352a281974194a0a890a590a740a395a543a043a062a352a281608161a8a395a184a574a842a742a891a791a2914271a841218061b8528750876184a17492738273a79185719471847140313270a194987391738173907380739753945392539471547153714371827132717031))).map Grid.toRows)
private def box27919_13_gram147_run0 : Option (Grid 12) := box27919_13_gram147_run0Rows.map Grid.ofRows
private theorem box27919_13_gram147_run0_eq : (box27919_13_gram146_left.bind (run row27919Orientation.signs 32 0x321021a9329792a597a4a574a174a793a593a19392739143a352a281974194a0a890a590a740a395a543a043a062a352a281608161a8a395a184a574a842a742a891a791a2914271a841218061b8528750876184a17492738273a79185719471847140313270a194987391738173907380739753945392539471547153714371827132717031)) = box27919_13_gram147_run0 := by decide +kernel

private def box27919_13_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram147_run0.bind (run row27919Orientation.signs 32 0x321021a9329792a597a4a574a174a793a593a19392739143a352a281974194a0a890a590a740a395a543a043a062a352a281608161a8a395a184a574a842a742a891a791a291))).map Grid.toRows)
private def box27919_13_gram147_run32 : Option (Grid 12) := box27919_13_gram147_run32Rows.map Grid.ofRows
private theorem box27919_13_gram147_run32_eq : (box27919_13_gram147_run0.bind (run row27919Orientation.signs 32 0x321021a9329792a597a4a574a174a793a593a19392739143a352a281974194a0a890a590a740a395a543a043a062a352a281608161a8a395a184a574a842a742a891a791a291)) = box27919_13_gram147_run32 := by decide +kernel

private def box27919_13_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram147_run32.bind (run row27919Orientation.signs 3 0x321021a93297))).map Grid.toRows)
private def box27919_13_gram147_run64 : Option (Grid 12) := box27919_13_gram147_run64Rows.map Grid.ofRows
private theorem box27919_13_gram147_run64_eq : (box27919_13_gram147_run32.bind (run row27919Orientation.signs 3 0x321021a93297)) = box27919_13_gram147_run64 := by decide +kernel

private theorem box27919_13_gram147_run : box27919_13_gram146_left.bind (run row27919Orientation.signs 67 0x321021a9329792a597a4a574a174a793a593a19392739143a352a281974194a0a890a590a740a395a543a043a062a352a281608161a8a395a184a574a842a742a891a791a2914271a841218061b8528750876184a17492738273a79185719471847140313270a194987391738173907380739753945392539471547153714371827132717031) = box27919_13_gram147_run64 :=
  run_from_eq row27919Orientation.signs 32 35 0x321021a9329792a597a4a574a174a793a593a19392739143a352a281974194a0a890a590a740a395a543a043a062a352a281608161a8a395a184a574a842a742a891a791a2914271a841218061b8528750876184a17492738273a79185719471847140313270a194987391738173907380739753945392539471547153714371827132717031 box27919_13_gram147_run0_eq (run_from_eq row27919Orientation.signs 32 3 0x321021a9329792a597a4a574a174a793a593a19392739143a352a281974194a0a890a590a740a395a543a043a062a352a281608161a8a395a184a574a842a742a891a791a291 box27919_13_gram147_run32_eq (box27919_13_gram147_run64_eq))

def box27919_13_gram147 : Tree 12 := .close 67 0x321021a9329792a597a4a574a174a793a593a19392739143a352a281974194a0a890a590a740a395a543a043a062a352a281608161a8a395a184a574a842a742a891a791a2914271a841218061b8528750876184a17492738273a79185719471847140313270a194987391738173907380739753945392539471547153714371827132717031
private theorem box27919_13_gram147_checked : box27919_13_gram147.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram146_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram147_run (by decide +kernel)

private def box27919_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram146_right.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a274a174a793a593927352739173a753a543a192a352a2819720329792a5a395a574a274a174a893a793a753a543a3522180a395a295a574a2749873927382735273a79142715341218092703270a19491738173907380739753945394715471537143717031))).map Grid.toRows)
private def box27919_13_gram148_run0 : Option (Grid 12) := box27919_13_gram148_run0Rows.map Grid.ofRows
private theorem box27919_13_gram148_run0_eq : (box27919_13_gram146_right.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a274a174a793a593927352739173a753a543a192a352a2819720329792a5a395a574a274a174a893a793a753a543a3522180a395a295a574a2749873927382735273a79142715341218092703270a19491738173907380739753945394715471537143717031)) = box27919_13_gram148_run0 := by decide +kernel

private def box27919_13_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram148_run0.bind (run row27919Orientation.signs 24 0x321021a9329792a5a574a274a174a793a593927352739173a753a543a192a352a2819720329792a5a395a574a274a174))).map Grid.toRows)
private def box27919_13_gram148_run32 : Option (Grid 12) := box27919_13_gram148_run32Rows.map Grid.ofRows
private theorem box27919_13_gram148_run32_eq : (box27919_13_gram148_run0.bind (run row27919Orientation.signs 24 0x321021a9329792a5a574a274a174a793a593927352739173a753a543a192a352a2819720329792a5a395a574a274a174)) = box27919_13_gram148_run32 := by decide +kernel

private theorem box27919_13_gram148_run : box27919_13_gram146_right.bind (run row27919Orientation.signs 56 0x321021a9329792a5a574a274a174a793a593927352739173a753a543a192a352a2819720329792a5a395a574a274a174a893a793a753a543a3522180a395a295a574a2749873927382735273a79142715341218092703270a19491738173907380739753945394715471537143717031) = box27919_13_gram148_run32 :=
  run_from_eq row27919Orientation.signs 32 24 0x321021a9329792a5a574a274a174a793a593927352739173a753a543a192a352a2819720329792a5a395a574a274a174a893a793a753a543a3522180a395a295a574a2749873927382735273a79142715341218092703270a19491738173907380739753945394715471537143717031 box27919_13_gram148_run0_eq (box27919_13_gram148_run32_eq)

def box27919_13_gram148 : Tree 12 := .close 56 0x321021a9329792a5a574a274a174a793a593927352739173a753a543a192a352a2819720329792a5a395a574a274a174a893a793a753a543a3522180a395a295a574a2749873927382735273a79142715341218092703270a19491738173907380739753945394715471537143717031
private theorem box27919_13_gram148_checked : box27919_13_gram148.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram146_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram148_run (by decide +kernel)

def box27919_13_gram146 : Tree 12 := .split 10 0x9573917342809783827380739753537170313270 1 7 (-76916731102028) box27919_13_gram147 box27919_13_gram148
private theorem box27919_13_gram146_checked : box27919_13_gram146.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram146_run box27919_13_gram146_left_eq box27919_13_gram146_right_eq box27919_13_gram147_checked box27919_13_gram148_checked

def box27919_13_gram142 : Tree 12 := .split 1 0x7031 3 7 (78094443055644) box27919_13_gram143 box27919_13_gram146
private theorem box27919_13_gram142_checked : box27919_13_gram142.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram134_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram142_run box27919_13_gram142_left_eq box27919_13_gram142_right_eq box27919_13_gram143_checked box27919_13_gram146_checked

def box27919_13_gram134 : Tree 12 := .split 7 0x9875437597838573985397535371 1 7 (-82387224324217) box27919_13_gram135 box27919_13_gram142
theorem box27919_13_gram134_checked : box27919_13_gram134.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram133_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram134_run box27919_13_gram134_left_eq box27919_13_gram134_right_eq box27919_13_gram135_checked box27919_13_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
