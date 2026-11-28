module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box17457_9_start : Option (Grid 12) := box17457_9_startRows.map Grid.ofRows
private theorem box17457_9_start_eq : (some (angleStart row17457Pattern row17457Cuts (207112806300908, 207482242207841))) = box17457_9_start := by decide +kernel

private def box17457_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_start.bind (run row17457Orientation.signs 2 0x21303280))).map Grid.toRows)
private def box17457_9_gram0_run0 : Option (Grid 12) := box17457_9_gram0_run0Rows.map Grid.ofRows
private theorem box17457_9_gram0_run0_eq : (box17457_9_start.bind (run row17457Orientation.signs 2 0x21303280)) = box17457_9_gram0_run0 := by decide +kernel

private theorem box17457_9_gram0_run : box17457_9_start.bind (run row17457Orientation.signs 2 0x21303280) = box17457_9_gram0_run0 :=
  box17457_9_gram0_run0_eq

private def box17457_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram0_run0 0 0 3 5 (-113200638728149) false).map Grid.toRows)
private def box17457_9_gram0_left : Option (Grid 12) := box17457_9_gram0_leftRows.map Grid.ofRows
private theorem box17457_9_gram0_left_eq : splitChild? row17457Orientation.signs box17457_9_gram0_run0 0 0 3 5 (-113200638728149) false = box17457_9_gram0_left := by decide +kernel

private def box17457_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram0_run0 0 0 3 5 (-113200638728149) true).map Grid.toRows)
private def box17457_9_gram0_right : Option (Grid 12) := box17457_9_gram0_rightRows.map Grid.ofRows
private theorem box17457_9_gram0_right_eq : splitChild? row17457Orientation.signs box17457_9_gram0_run0 0 0 3 5 (-113200638728149) true = box17457_9_gram0_right := by decide +kernel

private def box17457_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram0_left.bind (run row17457Orientation.signs 32 0x96b4b694b9839853b321b960642053b8b385b054b5435043b962b581b2414031b321402121304320321053b8b6a7b943b543b382ba42b6427642513242b1b241403121303210437521b4926442537352))).map Grid.toRows)
private def box17457_9_gram1_run0 : Option (Grid 12) := box17457_9_gram1_run0Rows.map Grid.ofRows
private theorem box17457_9_gram1_run0_eq : (box17457_9_gram0_left.bind (run row17457Orientation.signs 32 0x96b4b694b9839853b321b960642053b8b385b054b5435043b962b581b2414031b321402121304320321053b8b6a7b943b543b382ba42b6427642513242b1b241403121303210437521b4926442537352)) = box17457_9_gram1_run0 := by decide +kernel

private def box17457_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram1_run0.bind (run row17457Orientation.signs 8 0x96b4b694b9839853b321b960642053b8))).map Grid.toRows)
private def box17457_9_gram1_run32 : Option (Grid 12) := box17457_9_gram1_run32Rows.map Grid.ofRows
private theorem box17457_9_gram1_run32_eq : (box17457_9_gram1_run0.bind (run row17457Orientation.signs 8 0x96b4b694b9839853b321b960642053b8)) = box17457_9_gram1_run32 := by decide +kernel

private theorem box17457_9_gram1_run : box17457_9_gram0_left.bind (run row17457Orientation.signs 40 0x96b4b694b9839853b321b960642053b8b385b054b5435043b962b581b2414031b321402121304320321053b8b6a7b943b543b382ba42b6427642513242b1b241403121303210437521b4926442537352) = box17457_9_gram1_run32 :=
  run_from_eq row17457Orientation.signs 32 8 0x96b4b694b9839853b321b960642053b8b385b054b5435043b962b581b2414031b321402121304320321053b8b6a7b943b543b382ba42b6427642513242b1b241403121303210437521b4926442537352 box17457_9_gram1_run0_eq (box17457_9_gram1_run32_eq)

def box17457_9_gram1 : Tree 12 := .close 40 0x96b4b694b9839853b321b960642053b8b385b054b5435043b962b581b2414031b321402121304320321053b8b6a7b943b543b382ba42b6427642513242b1b241403121303210437521b4926442537352
private theorem box17457_9_gram1_checked : box17457_9_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box17457_9_gram1_run (by decide +kernel)

private theorem box17457_9_gram2_run : box17457_9_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_9_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_9_gram0_right

private def box17457_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram0_right 0 0 0 5 (112365221722461) false).map Grid.toRows)
private def box17457_9_gram2_left : Option (Grid 12) := box17457_9_gram2_leftRows.map Grid.ofRows
private theorem box17457_9_gram2_left_eq : splitChild? row17457Orientation.signs box17457_9_gram0_right 0 0 0 5 (112365221722461) false = box17457_9_gram2_left := by decide +kernel

private def box17457_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram0_right 0 0 0 5 (112365221722461) true).map Grid.toRows)
private def box17457_9_gram2_right : Option (Grid 12) := box17457_9_gram2_rightRows.map Grid.ofRows
private theorem box17457_9_gram2_right_eq : splitChild? row17457Orientation.signs box17457_9_gram0_right 0 0 0 5 (112365221722461) true = box17457_9_gram2_right := by decide +kernel

private def box17457_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram2_left.bind (run row17457Orientation.signs 1 0x7052))).map Grid.toRows)
private def box17457_9_gram3_run0 : Option (Grid 12) := box17457_9_gram3_run0Rows.map Grid.ofRows
private theorem box17457_9_gram3_run0_eq : (box17457_9_gram2_left.bind (run row17457Orientation.signs 1 0x7052)) = box17457_9_gram3_run0 := by decide +kernel

private theorem box17457_9_gram3_run : box17457_9_gram2_left.bind (run row17457Orientation.signs 1 0x7052) = box17457_9_gram3_run0 :=
  box17457_9_gram3_run0_eq

private def box17457_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram3_run0 0 0 3 5 (-68259022795032) false).map Grid.toRows)
private def box17457_9_gram3_left : Option (Grid 12) := box17457_9_gram3_leftRows.map Grid.ofRows
private theorem box17457_9_gram3_left_eq : splitChild? row17457Orientation.signs box17457_9_gram3_run0 0 0 3 5 (-68259022795032) false = box17457_9_gram3_left := by decide +kernel

private def box17457_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram3_run0 0 0 3 5 (-68259022795032) true).map Grid.toRows)
private def box17457_9_gram3_right : Option (Grid 12) := box17457_9_gram3_rightRows.map Grid.ofRows
private theorem box17457_9_gram3_right_eq : splitChild? row17457Orientation.signs box17457_9_gram3_run0 0 0 3 5 (-68259022795032) true = box17457_9_gram3_right := by decide +kernel

private def box17457_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram3_left.bind (run row17457Orientation.signs 2 0x98534253))).map Grid.toRows)
private def box17457_9_gram4_run0 : Option (Grid 12) := box17457_9_gram4_run0Rows.map Grid.ofRows
private theorem box17457_9_gram4_run0_eq : (box17457_9_gram3_left.bind (run row17457Orientation.signs 2 0x98534253)) = box17457_9_gram4_run0 := by decide +kernel

private theorem box17457_9_gram4_run : box17457_9_gram3_left.bind (run row17457Orientation.signs 2 0x98534253) = box17457_9_gram4_run0 :=
  box17457_9_gram4_run0_eq

private def box17457_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram4_run0 0 0 0 5 (69970058837278) false).map Grid.toRows)
private def box17457_9_gram4_left : Option (Grid 12) := box17457_9_gram4_leftRows.map Grid.ofRows
private theorem box17457_9_gram4_left_eq : splitChild? row17457Orientation.signs box17457_9_gram4_run0 0 0 0 5 (69970058837278) false = box17457_9_gram4_left := by decide +kernel

private def box17457_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram4_run0 0 0 0 5 (69970058837278) true).map Grid.toRows)
private def box17457_9_gram4_right : Option (Grid 12) := box17457_9_gram4_rightRows.map Grid.ofRows
private theorem box17457_9_gram4_right_eq : splitChild? row17457Orientation.signs box17457_9_gram4_run0 0 0 0 5 (69970058837278) true = box17457_9_gram4_right := by decide +kernel

private def box17457_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram4_left.bind (run row17457Orientation.signs 32 0x8093908398737382807297628762803287b186b1b681b67192503250715061506130513076207520652073203210b6a7869582959265906570625062705260526590765021506520))).map Grid.toRows)
private def box17457_9_gram5_run0 : Option (Grid 12) := box17457_9_gram5_run0Rows.map Grid.ofRows
private theorem box17457_9_gram5_run0_eq : (box17457_9_gram4_left.bind (run row17457Orientation.signs 32 0x8093908398737382807297628762803287b186b1b681b67192503250715061506130513076207520652073203210b6a7869582959265906570625062705260526590765021506520)) = box17457_9_gram5_run0 := by decide +kernel

private def box17457_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram5_run0.bind (run row17457Orientation.signs 4 0x8093908398737382))).map Grid.toRows)
private def box17457_9_gram5_run32 : Option (Grid 12) := box17457_9_gram5_run32Rows.map Grid.ofRows
private theorem box17457_9_gram5_run32_eq : (box17457_9_gram5_run0.bind (run row17457Orientation.signs 4 0x8093908398737382)) = box17457_9_gram5_run32 := by decide +kernel

private theorem box17457_9_gram5_run : box17457_9_gram4_left.bind (run row17457Orientation.signs 36 0x8093908398737382807297628762803287b186b1b681b67192503250715061506130513076207520652073203210b6a7869582959265906570625062705260526590765021506520) = box17457_9_gram5_run32 :=
  run_from_eq row17457Orientation.signs 32 4 0x8093908398737382807297628762803287b186b1b681b67192503250715061506130513076207520652073203210b6a7869582959265906570625062705260526590765021506520 box17457_9_gram5_run0_eq (box17457_9_gram5_run32_eq)

def box17457_9_gram5 : Tree 12 := .close 36 0x8093908398737382807297628762803287b186b1b681b67192503250715061506130513076207520652073203210b6a7869582959265906570625062705260526590765021506520
private theorem box17457_9_gram5_checked : box17457_9_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box17457_9_gram5_run (by decide +kernel)

private theorem box17457_9_gram6_run : box17457_9_gram4_right.bind (run row17457Orientation.signs 0 0x0) = box17457_9_gram4_right :=
  run_from_zero row17457Orientation.signs 0 box17457_9_gram4_right

private def box17457_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram4_right 0 0 3 5 (-90729830761591) false).map Grid.toRows)
private def box17457_9_gram6_left : Option (Grid 12) := box17457_9_gram6_leftRows.map Grid.ofRows
private theorem box17457_9_gram6_left_eq : splitChild? row17457Orientation.signs box17457_9_gram4_right 0 0 3 5 (-90729830761591) false = box17457_9_gram6_left := by decide +kernel

private def box17457_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram4_right 0 0 3 5 (-90729830761591) true).map Grid.toRows)
private def box17457_9_gram6_right : Option (Grid 12) := box17457_9_gram6_rightRows.map Grid.ofRows
private theorem box17457_9_gram6_right_eq : splitChild? row17457Orientation.signs box17457_9_gram4_right 0 0 3 5 (-90729830761591) true = box17457_9_gram6_right := by decide +kernel

private def box17457_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram6_left.bind (run row17457Orientation.signs 11 0x9143403143106194ba4240314310985342534053b543))).map Grid.toRows)
private def box17457_9_gram7_run0 : Option (Grid 12) := box17457_9_gram7_run0Rows.map Grid.ofRows
private theorem box17457_9_gram7_run0_eq : (box17457_9_gram6_left.bind (run row17457Orientation.signs 11 0x9143403143106194ba4240314310985342534053b543)) = box17457_9_gram7_run0 := by decide +kernel

private theorem box17457_9_gram7_run : box17457_9_gram6_left.bind (run row17457Orientation.signs 11 0x9143403143106194ba4240314310985342534053b543) = box17457_9_gram7_run0 :=
  box17457_9_gram7_run0_eq

private def box17457_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram7_run0 0 0 0 5 (91167640279869) false).map Grid.toRows)
private def box17457_9_gram7_left : Option (Grid 12) := box17457_9_gram7_leftRows.map Grid.ofRows
private theorem box17457_9_gram7_left_eq : splitChild? row17457Orientation.signs box17457_9_gram7_run0 0 0 0 5 (91167640279869) false = box17457_9_gram7_left := by decide +kernel

private def box17457_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram7_run0 0 0 0 5 (91167640279869) true).map Grid.toRows)
private def box17457_9_gram7_right : Option (Grid 12) := box17457_9_gram7_rightRows.map Grid.ofRows
private theorem box17457_9_gram7_right_eq : splitChild? row17457Orientation.signs box17457_9_gram7_run0 0 0 0 5 (91167640279869) true = box17457_9_gram7_right := by decide +kernel

private def box17457_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram7_left.bind (run row17457Orientation.signs 9 0xb6a78695b6428091765042506520b0546590))).map Grid.toRows)
private def box17457_9_gram8_run0 : Option (Grid 12) := box17457_9_gram8_run0Rows.map Grid.ofRows
private theorem box17457_9_gram8_run0_eq : (box17457_9_gram7_left.bind (run row17457Orientation.signs 9 0xb6a78695b6428091765042506520b0546590)) = box17457_9_gram8_run0 := by decide +kernel

private theorem box17457_9_gram8_run : box17457_9_gram7_left.bind (run row17457Orientation.signs 9 0xb6a78695b6428091765042506520b0546590) = box17457_9_gram8_run0 :=
  box17457_9_gram8_run0_eq

private def box17457_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram8_run0 0 0 3 5 (-101965234744870) false).map Grid.toRows)
private def box17457_9_gram8_left : Option (Grid 12) := box17457_9_gram8_leftRows.map Grid.ofRows
private theorem box17457_9_gram8_left_eq : splitChild? row17457Orientation.signs box17457_9_gram8_run0 0 0 3 5 (-101965234744870) false = box17457_9_gram8_left := by decide +kernel

private def box17457_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram8_run0 0 0 3 5 (-101965234744870) true).map Grid.toRows)
private def box17457_9_gram8_right : Option (Grid 12) := box17457_9_gram8_rightRows.map Grid.ofRows
private theorem box17457_9_gram8_right_eq : splitChild? row17457Orientation.signs box17457_9_gram8_run0 0 0 3 5 (-101965234744870) true = box17457_9_gram8_right := by decide +kernel

private def box17457_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram8_left.bind (run row17457Orientation.signs 11 0x80b6b0868695b054985380534053b541403143505130))).map Grid.toRows)
private def box17457_9_gram9_run0 : Option (Grid 12) := box17457_9_gram9_run0Rows.map Grid.ofRows
private theorem box17457_9_gram9_run0_eq : (box17457_9_gram8_left.bind (run row17457Orientation.signs 11 0x80b6b0868695b054985380534053b541403143505130)) = box17457_9_gram9_run0 := by decide +kernel

private theorem box17457_9_gram9_run : box17457_9_gram8_left.bind (run row17457Orientation.signs 11 0x80b6b0868695b054985380534053b541403143505130) = box17457_9_gram9_run0 :=
  box17457_9_gram9_run0_eq

def box17457_9_gram9 : Tree 12 := .close 11 0x80b6b0868695b054985380534053b541403143505130
private theorem box17457_9_gram9_checked : box17457_9_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box17457_9_gram9_run (by decide +kernel)

private def box17457_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram8_right.bind (run row17457Orientation.signs 18 0x9086869586b1b68186906590b6808130862061b886959083985380536182615021505130))).map Grid.toRows)
private def box17457_9_gram10_run0 : Option (Grid 12) := box17457_9_gram10_run0Rows.map Grid.ofRows
private theorem box17457_9_gram10_run0_eq : (box17457_9_gram8_right.bind (run row17457Orientation.signs 18 0x9086869586b1b68186906590b6808130862061b886959083985380536182615021505130)) = box17457_9_gram10_run0 := by decide +kernel

private theorem box17457_9_gram10_run : box17457_9_gram8_right.bind (run row17457Orientation.signs 18 0x9086869586b1b68186906590b6808130862061b886959083985380536182615021505130) = box17457_9_gram10_run0 :=
  box17457_9_gram10_run0_eq

def box17457_9_gram10 : Tree 12 := .close 18 0x9086869586b1b68186906590b6808130862061b886959083985380536182615021505130
private theorem box17457_9_gram10_checked : box17457_9_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box17457_9_gram10_run (by decide +kernel)

def box17457_9_gram8 : Tree 12 := .split 9 0xb6a78695b6428091765042506520b0546590 3 5 (-101965234744870) box17457_9_gram9 box17457_9_gram10
private theorem box17457_9_gram8_checked : box17457_9_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box17457_9_gram8_run box17457_9_gram8_left_eq box17457_9_gram8_right_eq box17457_9_gram9_checked box17457_9_gram10_checked

private def box17457_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram7_right.bind (run row17457Orientation.signs 32 0xa096a985a875a8b484939853845390438762ba51a041403186b0b6908690b680765053404310b6a786958295b9859485a154b05484939283845380534053b943b642764284328091b5819281b5413241403165904350425021505130))).map Grid.toRows)
private def box17457_9_gram11_run0 : Option (Grid 12) := box17457_9_gram11_run0Rows.map Grid.ofRows
private theorem box17457_9_gram11_run0_eq : (box17457_9_gram7_right.bind (run row17457Orientation.signs 32 0xa096a985a875a8b484939853845390438762ba51a041403186b0b6908690b680765053404310b6a786958295b9859485a154b05484939283845380534053b943b642764284328091b5819281b5413241403165904350425021505130)) = box17457_9_gram11_run0 := by decide +kernel

private def box17457_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram11_run0.bind (run row17457Orientation.signs 14 0xa096a985a875a8b484939853845390438762ba51a041403186b0b690))).map Grid.toRows)
private def box17457_9_gram11_run32 : Option (Grid 12) := box17457_9_gram11_run32Rows.map Grid.ofRows
private theorem box17457_9_gram11_run32_eq : (box17457_9_gram11_run0.bind (run row17457Orientation.signs 14 0xa096a985a875a8b484939853845390438762ba51a041403186b0b690)) = box17457_9_gram11_run32 := by decide +kernel

private theorem box17457_9_gram11_run : box17457_9_gram7_right.bind (run row17457Orientation.signs 46 0xa096a985a875a8b484939853845390438762ba51a041403186b0b6908690b680765053404310b6a786958295b9859485a154b05484939283845380534053b943b642764284328091b5819281b5413241403165904350425021505130) = box17457_9_gram11_run32 :=
  run_from_eq row17457Orientation.signs 32 14 0xa096a985a875a8b484939853845390438762ba51a041403186b0b6908690b680765053404310b6a786958295b9859485a154b05484939283845380534053b943b642764284328091b5819281b5413241403165904350425021505130 box17457_9_gram11_run0_eq (box17457_9_gram11_run32_eq)

def box17457_9_gram11 : Tree 12 := .close 46 0xa096a985a875a8b484939853845390438762ba51a041403186b0b6908690b680765053404310b6a786958295b9859485a154b05484939283845380534053b943b642764284328091b5819281b5413241403165904350425021505130
private theorem box17457_9_gram11_checked : box17457_9_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box17457_9_gram11_run (by decide +kernel)

def box17457_9_gram7 : Tree 12 := .split 11 0x9143403143106194ba4240314310985342534053b543 0 5 (91167640279869) box17457_9_gram8 box17457_9_gram11
private theorem box17457_9_gram7_checked : box17457_9_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box17457_9_gram7_run box17457_9_gram7_left_eq box17457_9_gram7_right_eq box17457_9_gram8_checked box17457_9_gram11_checked

private def box17457_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram6_right.bind (run row17457Orientation.signs 1 0x9853))).map Grid.toRows)
private def box17457_9_gram12_run0 : Option (Grid 12) := box17457_9_gram12_run0Rows.map Grid.ofRows
private theorem box17457_9_gram12_run0_eq : (box17457_9_gram6_right.bind (run row17457Orientation.signs 1 0x9853)) = box17457_9_gram12_run0 := by decide +kernel

private theorem box17457_9_gram12_run : box17457_9_gram6_right.bind (run row17457Orientation.signs 1 0x9853) = box17457_9_gram12_run0 :=
  box17457_9_gram12_run0_eq

private def box17457_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram12_run0 0 0 0 5 (91167640279869) false).map Grid.toRows)
private def box17457_9_gram12_left : Option (Grid 12) := box17457_9_gram12_leftRows.map Grid.ofRows
private theorem box17457_9_gram12_left_eq : splitChild? row17457Orientation.signs box17457_9_gram12_run0 0 0 0 5 (91167640279869) false = box17457_9_gram12_left := by decide +kernel

private def box17457_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram12_run0 0 0 0 5 (91167640279869) true).map Grid.toRows)
private def box17457_9_gram12_right : Option (Grid 12) := box17457_9_gram12_rightRows.map Grid.ofRows
private theorem box17457_9_gram12_right_eq : splitChild? row17457Orientation.signs box17457_9_gram12_run0 0 0 0 5 (91167640279869) true = box17457_9_gram12_right := by decide +kernel

private def box17457_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram12_left.bind (run row17457Orientation.signs 32 0xba97b98797a6a976a985978597628762756287b1b9819180a9607150512076a8a8b78795b9859785ba74925391438672976275627432803287b1b5714321a860765042507150213073205120321086958295a875a075a09487b275627062803240314321765092504250213065203210b287706592838762605240314321659076504350425032502130321086959053403165904350215051306520))).map Grid.toRows)
private def box17457_9_gram13_run0 : Option (Grid 12) := box17457_9_gram13_run0Rows.map Grid.ofRows
private theorem box17457_9_gram13_run0_eq : (box17457_9_gram12_left.bind (run row17457Orientation.signs 32 0xba97b98797a6a976a985978597628762756287b1b9819180a9607150512076a8a8b78795b9859785ba74925391438672976275627432803287b1b5714321a860765042507150213073205120321086958295a875a075a09487b275627062803240314321765092504250213065203210b287706592838762605240314321659076504350425032502130321086959053403165904350215051306520)) = box17457_9_gram13_run0 := by decide +kernel

private def box17457_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram13_run0.bind (run row17457Orientation.signs 32 0xba97b98797a6a976a985978597628762756287b1b9819180a9607150512076a8a8b78795b9859785ba74925391438672976275627432803287b1b5714321a860765042507150213073205120321086958295a875a075a09487b27562))).map Grid.toRows)
private def box17457_9_gram13_run32 : Option (Grid 12) := box17457_9_gram13_run32Rows.map Grid.ofRows
private theorem box17457_9_gram13_run32_eq : (box17457_9_gram13_run0.bind (run row17457Orientation.signs 32 0xba97b98797a6a976a985978597628762756287b1b9819180a9607150512076a8a8b78795b9859785ba74925391438672976275627432803287b1b5714321a860765042507150213073205120321086958295a875a075a09487b27562)) = box17457_9_gram13_run32 := by decide +kernel

private def box17457_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram13_run32.bind (run row17457Orientation.signs 14 0xba97b98797a6a976a985978597628762756287b1b9819180a9607150))).map Grid.toRows)
private def box17457_9_gram13_run64 : Option (Grid 12) := box17457_9_gram13_run64Rows.map Grid.ofRows
private theorem box17457_9_gram13_run64_eq : (box17457_9_gram13_run32.bind (run row17457Orientation.signs 14 0xba97b98797a6a976a985978597628762756287b1b9819180a9607150)) = box17457_9_gram13_run64 := by decide +kernel

private theorem box17457_9_gram13_run : box17457_9_gram12_left.bind (run row17457Orientation.signs 78 0xba97b98797a6a976a985978597628762756287b1b9819180a9607150512076a8a8b78795b9859785ba74925391438672976275627432803287b1b5714321a860765042507150213073205120321086958295a875a075a09487b275627062803240314321765092504250213065203210b287706592838762605240314321659076504350425032502130321086959053403165904350215051306520) = box17457_9_gram13_run64 :=
  run_from_eq row17457Orientation.signs 32 46 0xba97b98797a6a976a985978597628762756287b1b9819180a9607150512076a8a8b78795b9859785ba74925391438672976275627432803287b1b5714321a860765042507150213073205120321086958295a875a075a09487b275627062803240314321765092504250213065203210b287706592838762605240314321659076504350425032502130321086959053403165904350215051306520 box17457_9_gram13_run0_eq (run_from_eq row17457Orientation.signs 32 14 0xba97b98797a6a976a985978597628762756287b1b9819180a9607150512076a8a8b78795b9859785ba74925391438672976275627432803287b1b5714321a860765042507150213073205120321086958295a875a075a09487b27562 box17457_9_gram13_run32_eq (box17457_9_gram13_run64_eq))

def box17457_9_gram13 : Tree 12 := .close 78 0xba97b98797a6a976a985978597628762756287b1b9819180a9607150512076a8a8b78795b9859785ba74925391438672976275627432803287b1b5714321a860765042507150213073205120321086958295a875a075a09487b275627062803240314321765092504250213065203210b287706592838762605240314321659076504350425032502130321086959053403165904350215051306520
private theorem box17457_9_gram13_checked : box17457_9_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_9_gram13_run (by decide +kernel)

private def box17457_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram12_right.bind (run row17457Orientation.signs 16 0x4031431040314310403143104031431040317650712043104053403165904350))).map Grid.toRows)
private def box17457_9_gram14_run0 : Option (Grid 12) := box17457_9_gram14_run0Rows.map Grid.ofRows
private theorem box17457_9_gram14_run0_eq : (box17457_9_gram12_right.bind (run row17457Orientation.signs 16 0x4031431040314310403143104031431040317650712043104053403165904350)) = box17457_9_gram14_run0 := by decide +kernel

private theorem box17457_9_gram14_run : box17457_9_gram12_right.bind (run row17457Orientation.signs 16 0x4031431040314310403143104031431040317650712043104053403165904350) = box17457_9_gram14_run0 :=
  box17457_9_gram14_run0_eq

private def box17457_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram14_run0 0 0 3 5 (-79494426778312) false).map Grid.toRows)
private def box17457_9_gram14_left : Option (Grid 12) := box17457_9_gram14_leftRows.map Grid.ofRows
private theorem box17457_9_gram14_left_eq : splitChild? row17457Orientation.signs box17457_9_gram14_run0 0 0 3 5 (-79494426778312) false = box17457_9_gram14_left := by decide +kernel

private def box17457_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram14_run0 0 0 3 5 (-79494426778312) true).map Grid.toRows)
private def box17457_9_gram14_right : Option (Grid 12) := box17457_9_gram14_rightRows.map Grid.ofRows
private theorem box17457_9_gram14_right_eq : splitChild? row17457Orientation.signs box17457_9_gram14_run0 0 0 3 5 (-79494426778312) true = box17457_9_gram14_right := by decide +kernel

private def box17457_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram14_left.bind (run row17457Orientation.signs 32 0x72a6a296a9b4b9a49253b981ba90a96032409485a975b09481938453914390439762b981a0414031425043109485a09481939453845392539281403184909180215032404310b985a154b0549853425380534053b54391434031435042505130))).map Grid.toRows)
private def box17457_9_gram15_run0 : Option (Grid 12) := box17457_9_gram15_run0Rows.map Grid.ofRows
private theorem box17457_9_gram15_run0_eq : (box17457_9_gram14_left.bind (run row17457Orientation.signs 32 0x72a6a296a9b4b9a49253b981ba90a96032409485a975b09481938453914390439762b981a0414031425043109485a09481939453845392539281403184909180215032404310b985a154b0549853425380534053b54391434031435042505130)) = box17457_9_gram15_run0 := by decide +kernel

private def box17457_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram15_run0.bind (run row17457Orientation.signs 16 0x72a6a296a9b4b9a49253b981ba90a96032409485a975b0948193845391439043))).map Grid.toRows)
private def box17457_9_gram15_run32 : Option (Grid 12) := box17457_9_gram15_run32Rows.map Grid.ofRows
private theorem box17457_9_gram15_run32_eq : (box17457_9_gram15_run0.bind (run row17457Orientation.signs 16 0x72a6a296a9b4b9a49253b981ba90a96032409485a975b0948193845391439043)) = box17457_9_gram15_run32 := by decide +kernel

private theorem box17457_9_gram15_run : box17457_9_gram14_left.bind (run row17457Orientation.signs 48 0x72a6a296a9b4b9a49253b981ba90a96032409485a975b09481938453914390439762b981a0414031425043109485a09481939453845392539281403184909180215032404310b985a154b0549853425380534053b54391434031435042505130) = box17457_9_gram15_run32 :=
  run_from_eq row17457Orientation.signs 32 16 0x72a6a296a9b4b9a49253b981ba90a96032409485a975b09481938453914390439762b981a0414031425043109485a09481939453845392539281403184909180215032404310b985a154b0549853425380534053b54391434031435042505130 box17457_9_gram15_run0_eq (box17457_9_gram15_run32_eq)

def box17457_9_gram15 : Tree 12 := .close 48 0x72a6a296a9b4b9a49253b981ba90a96032409485a975b09481938453914390439762b981a0414031425043109485a09481939453845392539281403184909180215032404310b985a154b0549853425380534053b54391434031435042505130
private theorem box17457_9_gram15_checked : box17457_9_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_9_gram15_run (by decide +kernel)

private def box17457_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram14_right.bind (run row17457Orientation.signs 15 0xb28787628091869082959253925092403240869598539053805391434250))).map Grid.toRows)
private def box17457_9_gram16_run0 : Option (Grid 12) := box17457_9_gram16_run0Rows.map Grid.ofRows
private theorem box17457_9_gram16_run0_eq : (box17457_9_gram14_right.bind (run row17457Orientation.signs 15 0xb28787628091869082959253925092403240869598539053805391434250)) = box17457_9_gram16_run0 := by decide +kernel

private theorem box17457_9_gram16_run : box17457_9_gram14_right.bind (run row17457Orientation.signs 15 0xb28787628091869082959253925092403240869598539053805391434250) = box17457_9_gram16_run0 :=
  box17457_9_gram16_run0_eq

private def box17457_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram16_run0 0 0 0 5 (101766431001165) false).map Grid.toRows)
private def box17457_9_gram16_left : Option (Grid 12) := box17457_9_gram16_leftRows.map Grid.ofRows
private theorem box17457_9_gram16_left_eq : splitChild? row17457Orientation.signs box17457_9_gram16_run0 0 0 0 5 (101766431001165) false = box17457_9_gram16_left := by decide +kernel

private def box17457_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram16_run0 0 0 0 5 (101766431001165) true).map Grid.toRows)
private def box17457_9_gram16_right : Option (Grid 12) := box17457_9_gram16_rightRows.map Grid.ofRows
private theorem box17457_9_gram16_right_eq : splitChild? row17457Orientation.signs box17457_9_gram16_run0 0 0 0 5 (101766431001165) true = box17457_9_gram16_right := by decide +kernel

private def box17457_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram16_left.bind (run row17457Orientation.signs 18 0x86956582867287b1659071508130829570659053805387b2605265907650925051306520))).map Grid.toRows)
private def box17457_9_gram17_run0 : Option (Grid 12) := box17457_9_gram17_run0Rows.map Grid.ofRows
private theorem box17457_9_gram17_run0_eq : (box17457_9_gram16_left.bind (run row17457Orientation.signs 18 0x86956582867287b1659071508130829570659053805387b2605265907650925051306520)) = box17457_9_gram17_run0 := by decide +kernel

private theorem box17457_9_gram17_run : box17457_9_gram16_left.bind (run row17457Orientation.signs 18 0x86956582867287b1659071508130829570659053805387b2605265907650925051306520) = box17457_9_gram17_run0 :=
  box17457_9_gram17_run0_eq

def box17457_9_gram17 : Tree 12 := .close 18 0x86956582867287b1659071508130829570659053805387b2605265907650925051306520
private theorem box17457_9_gram17_checked : box17457_9_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box17457_9_gram17_run (by decide +kernel)

private def box17457_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram16_right.bind (run row17457Orientation.signs 13 0x82b78762b2818690765082959253805381326590325021505130))).map Grid.toRows)
private def box17457_9_gram18_run0 : Option (Grid 12) := box17457_9_gram18_run0Rows.map Grid.ofRows
private theorem box17457_9_gram18_run0_eq : (box17457_9_gram16_right.bind (run row17457Orientation.signs 13 0x82b78762b2818690765082959253805381326590325021505130)) = box17457_9_gram18_run0 := by decide +kernel

private theorem box17457_9_gram18_run : box17457_9_gram16_right.bind (run row17457Orientation.signs 13 0x82b78762b2818690765082959253805381326590325021505130) = box17457_9_gram18_run0 :=
  box17457_9_gram18_run0_eq

def box17457_9_gram18 : Tree 12 := .close 13 0x82b78762b2818690765082959253805381326590325021505130
private theorem box17457_9_gram18_checked : box17457_9_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box17457_9_gram18_run (by decide +kernel)

def box17457_9_gram16 : Tree 12 := .split 15 0xb28787628091869082959253925092403240869598539053805391434250 0 5 (101766431001165) box17457_9_gram17 box17457_9_gram18
private theorem box17457_9_gram16_checked : box17457_9_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box17457_9_gram16_run box17457_9_gram16_left_eq box17457_9_gram16_right_eq box17457_9_gram17_checked box17457_9_gram18_checked

def box17457_9_gram14 : Tree 12 := .split 16 0x4031431040314310403143104031431040317650712043104053403165904350 3 5 (-79494426778312) box17457_9_gram15 box17457_9_gram16
private theorem box17457_9_gram14_checked : box17457_9_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_9_gram14_run box17457_9_gram14_left_eq box17457_9_gram14_right_eq box17457_9_gram15_checked box17457_9_gram16_checked

def box17457_9_gram12 : Tree 12 := .split 1 0x9853 0 5 (91167640279869) box17457_9_gram13 box17457_9_gram14
private theorem box17457_9_gram12_checked : box17457_9_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_9_gram12_run box17457_9_gram12_left_eq box17457_9_gram12_right_eq box17457_9_gram13_checked box17457_9_gram14_checked

def box17457_9_gram6 : Tree 12 := .split 0 0x0 3 5 (-90729830761591) box17457_9_gram7 box17457_9_gram12
private theorem box17457_9_gram6_checked : box17457_9_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_9_gram6_run box17457_9_gram6_left_eq box17457_9_gram6_right_eq box17457_9_gram7_checked box17457_9_gram12_checked

def box17457_9_gram4 : Tree 12 := .split 2 0x98534253 0 5 (69970058837278) box17457_9_gram5 box17457_9_gram6
private theorem box17457_9_gram4_checked : box17457_9_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box17457_9_gram4_run box17457_9_gram4_left_eq box17457_9_gram4_right_eq box17457_9_gram5_checked box17457_9_gram6_checked

private def box17457_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram3_right.bind (run row17457Orientation.signs 5 0x98535398985353989853))).map Grid.toRows)
private def box17457_9_gram19_run0 : Option (Grid 12) := box17457_9_gram19_run0Rows.map Grid.ofRows
private theorem box17457_9_gram19_run0_eq : (box17457_9_gram3_right.bind (run row17457Orientation.signs 5 0x98535398985353989853)) = box17457_9_gram19_run0 := by decide +kernel

private theorem box17457_9_gram19_run : box17457_9_gram3_right.bind (run row17457Orientation.signs 5 0x98535398985353989853) = box17457_9_gram19_run0 :=
  box17457_9_gram19_run0_eq

def box17457_9_gram19 : Tree 12 := .close 5 0x98535398985353989853
private theorem box17457_9_gram19_checked : box17457_9_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box17457_9_gram19_run (by decide +kernel)

def box17457_9_gram3 : Tree 12 := .split 1 0x7052 3 5 (-68259022795032) box17457_9_gram4 box17457_9_gram19
private theorem box17457_9_gram3_checked : box17457_9_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box17457_9_gram3_run box17457_9_gram3_left_eq box17457_9_gram3_right_eq box17457_9_gram4_checked box17457_9_gram19_checked

private def box17457_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram2_right.bind (run row17457Orientation.signs 10 0x5082809140314310914340314310403143104095))).map Grid.toRows)
private def box17457_9_gram20_run0 : Option (Grid 12) := box17457_9_gram20_run0Rows.map Grid.ofRows
private theorem box17457_9_gram20_run0_eq : (box17457_9_gram2_right.bind (run row17457Orientation.signs 10 0x5082809140314310914340314310403143104095)) = box17457_9_gram20_run0 := by decide +kernel

private theorem box17457_9_gram20_run : box17457_9_gram2_right.bind (run row17457Orientation.signs 10 0x5082809140314310914340314310403143104095) = box17457_9_gram20_run0 :=
  box17457_9_gram20_run0_eq

private def box17457_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram20_run0 0 0 3 5 (-68259022795032) false).map Grid.toRows)
private def box17457_9_gram20_left : Option (Grid 12) := box17457_9_gram20_leftRows.map Grid.ofRows
private theorem box17457_9_gram20_left_eq : splitChild? row17457Orientation.signs box17457_9_gram20_run0 0 0 3 5 (-68259022795032) false = box17457_9_gram20_left := by decide +kernel

private def box17457_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_9_gram20_run0 0 0 3 5 (-68259022795032) true).map Grid.toRows)
private def box17457_9_gram20_right : Option (Grid 12) := box17457_9_gram20_rightRows.map Grid.ofRows
private theorem box17457_9_gram20_right_eq : splitChild? row17457Orientation.signs box17457_9_gram20_run0 0 0 3 5 (-68259022795032) true = box17457_9_gram20_right := by decide +kernel

private def box17457_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram20_left.bind (run row17457Orientation.signs 32 0xa432a32142502150a34032405140214051304310a296a096a985a8b4a394a0948453925390435043ba91b9814031a890b9809180a960a9504250a8405340924032404310a154b05481939853845380539143904350438091a0414031849042505340914051304310a154914390435043403151304310b985a09450949853425380534053b54340314350))).map Grid.toRows)
private def box17457_9_gram21_run0 : Option (Grid 12) := box17457_9_gram21_run0Rows.map Grid.ofRows
private theorem box17457_9_gram21_run0_eq : (box17457_9_gram20_left.bind (run row17457Orientation.signs 32 0xa432a32142502150a34032405140214051304310a296a096a985a8b4a394a0948453925390435043ba91b9814031a890b9809180a960a9504250a8405340924032404310a154b05481939853845380539143904350438091a0414031849042505340914051304310a154914390435043403151304310b985a09450949853425380534053b54340314350)) = box17457_9_gram21_run0 := by decide +kernel

private def box17457_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram21_run0.bind (run row17457Orientation.signs 32 0xa432a32142502150a34032405140214051304310a296a096a985a8b4a394a0948453925390435043ba91b9814031a890b9809180a960a9504250a8405340924032404310a154b0548193))).map Grid.toRows)
private def box17457_9_gram21_run32 : Option (Grid 12) := box17457_9_gram21_run32Rows.map Grid.ofRows
private theorem box17457_9_gram21_run32_eq : (box17457_9_gram21_run0.bind (run row17457Orientation.signs 32 0xa432a32142502150a34032405140214051304310a296a096a985a8b4a394a0948453925390435043ba91b9814031a890b9809180a960a9504250a8405340924032404310a154b0548193)) = box17457_9_gram21_run32 := by decide +kernel

private def box17457_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram21_run32.bind (run row17457Orientation.signs 5 0xa432a32142502150a340))).map Grid.toRows)
private def box17457_9_gram21_run64 : Option (Grid 12) := box17457_9_gram21_run64Rows.map Grid.ofRows
private theorem box17457_9_gram21_run64_eq : (box17457_9_gram21_run32.bind (run row17457Orientation.signs 5 0xa432a32142502150a340)) = box17457_9_gram21_run64 := by decide +kernel

private theorem box17457_9_gram21_run : box17457_9_gram20_left.bind (run row17457Orientation.signs 69 0xa432a32142502150a34032405140214051304310a296a096a985a8b4a394a0948453925390435043ba91b9814031a890b9809180a960a9504250a8405340924032404310a154b05481939853845380539143904350438091a0414031849042505340914051304310a154914390435043403151304310b985a09450949853425380534053b54340314350) = box17457_9_gram21_run64 :=
  run_from_eq row17457Orientation.signs 32 37 0xa432a32142502150a34032405140214051304310a296a096a985a8b4a394a0948453925390435043ba91b9814031a890b9809180a960a9504250a8405340924032404310a154b05481939853845380539143904350438091a0414031849042505340914051304310a154914390435043403151304310b985a09450949853425380534053b54340314350 box17457_9_gram21_run0_eq (run_from_eq row17457Orientation.signs 32 5 0xa432a32142502150a34032405140214051304310a296a096a985a8b4a394a0948453925390435043ba91b9814031a890b9809180a960a9504250a8405340924032404310a154b0548193 box17457_9_gram21_run32_eq (box17457_9_gram21_run64_eq))

def box17457_9_gram21 : Tree 12 := .close 69 0xa432a32142502150a34032405140214051304310a296a096a985a8b4a394a0948453925390435043ba91b9814031a890b9809180a960a9504250a8405340924032404310a154b05481939853845380539143904350438091a0414031849042505340914051304310a154914390435043403151304310b985a09450949853425380534053b54340314350
private theorem box17457_9_gram21_checked : box17457_9_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box17457_9_gram21_run (by decide +kernel)

private def box17457_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_9_gram20_right.bind (run row17457Orientation.signs 5 0x98535398985353989853))).map Grid.toRows)
private def box17457_9_gram22_run0 : Option (Grid 12) := box17457_9_gram22_run0Rows.map Grid.ofRows
private theorem box17457_9_gram22_run0_eq : (box17457_9_gram20_right.bind (run row17457Orientation.signs 5 0x98535398985353989853)) = box17457_9_gram22_run0 := by decide +kernel

private theorem box17457_9_gram22_run : box17457_9_gram20_right.bind (run row17457Orientation.signs 5 0x98535398985353989853) = box17457_9_gram22_run0 :=
  box17457_9_gram22_run0_eq

def box17457_9_gram22 : Tree 12 := .close 5 0x98535398985353989853
private theorem box17457_9_gram22_checked : box17457_9_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box17457_9_gram22_run (by decide +kernel)

def box17457_9_gram20 : Tree 12 := .split 10 0x5082809140314310914340314310403143104095 3 5 (-68259022795032) box17457_9_gram21 box17457_9_gram22
private theorem box17457_9_gram20_checked : box17457_9_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box17457_9_gram20_run box17457_9_gram20_left_eq box17457_9_gram20_right_eq box17457_9_gram21_checked box17457_9_gram22_checked

def box17457_9_gram2 : Tree 12 := .split 0 0x0 0 5 (112365221722461) box17457_9_gram3 box17457_9_gram20
private theorem box17457_9_gram2_checked : box17457_9_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_9_gram2_run box17457_9_gram2_left_eq box17457_9_gram2_right_eq box17457_9_gram3_checked box17457_9_gram20_checked

def box17457_9_gram0 : Tree 12 := .split 2 0x21303280 3 5 (-113200638728149) box17457_9_gram1 box17457_9_gram2
private theorem box17457_9_gram0_checked : box17457_9_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_9_start = true :=
  Tree.checkToFrom_split_eq box17457_9_gram0_run box17457_9_gram0_left_eq box17457_9_gram0_right_eq box17457_9_gram1_checked box17457_9_gram2_checked

def box17457_9 : CoherenceTree 12 := .box box17457_9_gram0

theorem box17457_9_checked : box17457_9.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17457_9_gram0)
    box17457_9_start_eq box17457_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
