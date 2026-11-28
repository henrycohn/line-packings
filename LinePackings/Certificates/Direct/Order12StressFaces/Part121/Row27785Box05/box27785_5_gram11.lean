module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box05.Bounds

/-! # Gram checks for row 27785 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram10_left.bind (run row27785Orientation.signs 1 0x5431))).map Grid.toRows)
private def box27785_5_gram11_run0 : Option (Grid 12) := box27785_5_gram11_run0Rows.map Grid.ofRows
private theorem box27785_5_gram11_run0_eq : (box27785_5_gram10_left.bind (run row27785Orientation.signs 1 0x5431)) = box27785_5_gram11_run0 := by decide +kernel

private theorem box27785_5_gram11_run : box27785_5_gram10_left.bind (run row27785Orientation.signs 1 0x5431) = box27785_5_gram11_run0 :=
  box27785_5_gram11_run0_eq

private def box27785_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram11_run0 0 0 4 8 (-63054691827539) false).map Grid.toRows)
private def box27785_5_gram11_left : Option (Grid 12) := box27785_5_gram11_leftRows.map Grid.ofRows
private theorem box27785_5_gram11_left_eq : splitChild? row27785Orientation.signs box27785_5_gram11_run0 0 0 4 8 (-63054691827539) false = box27785_5_gram11_left := by decide +kernel

private def box27785_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram11_run0 0 0 4 8 (-63054691827539) true).map Grid.toRows)
private def box27785_5_gram11_right : Option (Grid 12) := box27785_5_gram11_rightRows.map Grid.ofRows
private theorem box27785_5_gram11_right_eq : splitChild? row27785Orientation.signs box27785_5_gram11_run0 0 0 4 8 (-63054691827539) true = box27785_5_gram11_right := by decide +kernel

private theorem box27785_5_gram12_run : box27785_5_gram11_left.bind (run row27785Orientation.signs 0 0x0) = box27785_5_gram11_left :=
  run_from_zero row27785Orientation.signs 0 box27785_5_gram11_left

private def box27785_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram11_left 0 0 3 4 (84877869871878) false).map Grid.toRows)
private def box27785_5_gram12_left : Option (Grid 12) := box27785_5_gram12_leftRows.map Grid.ofRows
private theorem box27785_5_gram12_left_eq : splitChild? row27785Orientation.signs box27785_5_gram11_left 0 0 3 4 (84877869871878) false = box27785_5_gram12_left := by decide +kernel

private def box27785_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram11_left 0 0 3 4 (84877869871878) true).map Grid.toRows)
private def box27785_5_gram12_right : Option (Grid 12) := box27785_5_gram12_rightRows.map Grid.ofRows
private theorem box27785_5_gram12_right_eq : splitChild? row27785Orientation.signs box27785_5_gram11_left 0 0 3 4 (84877869871878) true = box27785_5_gram12_right := by decide +kernel

private def box27785_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram12_left.bind (run row27785Orientation.signs 18 0xa095a940b593b193a0439043a051405195415031b384914343515341a15454a350435431))).map Grid.toRows)
private def box27785_5_gram13_run0 : Option (Grid 12) := box27785_5_gram13_run0Rows.map Grid.ofRows
private theorem box27785_5_gram13_run0_eq : (box27785_5_gram12_left.bind (run row27785Orientation.signs 18 0xa095a940b593b193a0439043a051405195415031b384914343515341a15454a350435431)) = box27785_5_gram13_run0 := by decide +kernel

private theorem box27785_5_gram13_run : box27785_5_gram12_left.bind (run row27785Orientation.signs 18 0xa095a940b593b193a0439043a051405195415031b384914343515341a15454a350435431) = box27785_5_gram13_run0 :=
  box27785_5_gram13_run0_eq

private def box27785_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram13_run0 0 0 4 8 (-85090260622465) false).map Grid.toRows)
private def box27785_5_gram13_left : Option (Grid 12) := box27785_5_gram13_leftRows.map Grid.ofRows
private theorem box27785_5_gram13_left_eq : splitChild? row27785Orientation.signs box27785_5_gram13_run0 0 0 4 8 (-85090260622465) false = box27785_5_gram13_left := by decide +kernel

private def box27785_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram13_run0 0 0 4 8 (-85090260622465) true).map Grid.toRows)
private def box27785_5_gram13_right : Option (Grid 12) := box27785_5_gram13_rightRows.map Grid.ofRows
private theorem box27785_5_gram13_right_eq : splitChild? row27785Orientation.signs box27785_5_gram13_run0 0 0 4 8 (-85090260622465) true = box27785_5_gram13_right := by decide +kernel

private def box27785_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram13_left.bind (run row27785Orientation.signs 32 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593b1935483527398538053854391438143b04373514351a05140519541534150317621b4903270215052b6617585a475a471a470a4a154b5935483b08352737351a05140519541534150313270b39885a475a470a4b084a15454839853854391437351435140519541534161a5a685b48585a475a480a4548385a473a4a7848543))).map Grid.toRows)
private def box27785_5_gram14_run0 : Option (Grid 12) := box27785_5_gram14_run0Rows.map Grid.ofRows
private theorem box27785_5_gram14_run0_eq : (box27785_5_gram13_left.bind (run row27785Orientation.signs 32 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593b1935483527398538053854391438143b04373514351a05140519541534150317621b4903270215052b6617585a475a471a470a4a154b5935483b08352737351a05140519541534150313270b39885a475a470a4b084a15454839853854391437351435140519541534161a5a685b48585a475a480a4548385a473a4a7848543)) = box27785_5_gram14_run0 := by decide +kernel

private def box27785_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram14_run0.bind (run row27785Orientation.signs 32 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593b1935483527398538053854391438143b04373514351a05140519541534150317621b4903270215052b6617585a475a471a470a4a154b5935483b08352737351))).map Grid.toRows)
private def box27785_5_gram14_run32 : Option (Grid 12) := box27785_5_gram14_run32Rows.map Grid.ofRows
private theorem box27785_5_gram14_run32_eq : (box27785_5_gram14_run0.bind (run row27785Orientation.signs 32 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593b1935483527398538053854391438143b04373514351a05140519541534150317621b4903270215052b6617585a475a471a470a4a154b5935483b08352737351)) = box27785_5_gram14_run32 := by decide +kernel

private def box27785_5_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram14_run32.bind (run row27785Orientation.signs 32 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593))).map Grid.toRows)
private def box27785_5_gram14_run64 : Option (Grid 12) := box27785_5_gram14_run64Rows.map Grid.ofRows
private theorem box27785_5_gram14_run64_eq : (box27785_5_gram14_run32.bind (run row27785Orientation.signs 32 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593)) = box27785_5_gram14_run64 := by decide +kernel

private def box27785_5_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram14_run64.bind (run row27785Orientation.signs 14 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593))).map Grid.toRows)
private def box27785_5_gram14_run96 : Option (Grid 12) := box27785_5_gram14_run96Rows.map Grid.ofRows
private theorem box27785_5_gram14_run96_eq : (box27785_5_gram14_run64.bind (run row27785Orientation.signs 14 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593)) = box27785_5_gram14_run96 := by decide +kernel

private theorem box27785_5_gram14_run : box27785_5_gram13_left.bind (run row27785Orientation.signs 110 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593b1935483527398538053854391438143b04373514351a05140519541534150317621b4903270215052b6617585a475a471a470a4a154b5935483b08352737351a05140519541534150313270b39885a475a470a4b084a15454839853854391437351435140519541534161a5a685b48585a475a480a4548385a473a4a7848543) = box27785_5_gram14_run96 :=
  run_from_eq row27785Orientation.signs 32 78 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593b1935483527398538053854391438143b04373514351a05140519541534150317621b4903270215052b6617585a475a471a470a4a154b5935483b08352737351a05140519541534150313270b39885a475a470a4b084a15454839853854391437351435140519541534161a5a685b48585a475a480a4548385a473a4a7848543 box27785_5_gram14_run0_eq (run_from_eq row27785Orientation.signs 32 46 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593b1935483527398538053854391438143b04373514351a05140519541534150317621b4903270215052b6617585a475a471a470a4a154b5935483b08352737351 box27785_5_gram14_run32_eq (run_from_eq row27785Orientation.signs 32 14 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593 box27785_5_gram14_run64_eq (box27785_5_gram14_run96_eq)))

def box27785_5_gram14 : Tree 12 := .close 110 0x706276b1b7817051813075b6b586b176617560b475a471a4a154b593b1935483b08380538043b07286b1b7818671b261645143519541534140317621b4902150b39852b6b1766485617585a475a471a470a47584a184b084a154b593b1935483527398538053854391438143b04373514351a05140519541534150317621b4903270215052b6617585a475a471a470a4a154b5935483b08352737351a05140519541534150313270b39885a475a470a4b084a15454839853854391437351435140519541534161a5a685b48585a475a480a4548385a473a4a7848543
private theorem box27785_5_gram14_checked : box27785_5_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram14_run (by decide +kernel)

private def box27785_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram13_right.bind (run row27785Orientation.signs 32 0xb593958398439543b562b28182715271435153412180b398b19852b685a475a471a480a4a154a054819354839853b271827121808270984085a471a480a470a4a784a184a084854381438043))).map Grid.toRows)
private def box27785_5_gram15_run0 : Option (Grid 12) := box27785_5_gram15_run0Rows.map Grid.ofRows
private theorem box27785_5_gram15_run0_eq : (box27785_5_gram13_right.bind (run row27785Orientation.signs 32 0xb593958398439543b562b28182715271435153412180b398b19852b685a475a471a480a4a154a054819354839853b271827121808270984085a471a480a470a4a784a184a084854381438043)) = box27785_5_gram15_run0 := by decide +kernel

private def box27785_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram15_run0.bind (run row27785Orientation.signs 6 0xb593958398439543b562b281))).map Grid.toRows)
private def box27785_5_gram15_run32 : Option (Grid 12) := box27785_5_gram15_run32Rows.map Grid.ofRows
private theorem box27785_5_gram15_run32_eq : (box27785_5_gram15_run0.bind (run row27785Orientation.signs 6 0xb593958398439543b562b281)) = box27785_5_gram15_run32 := by decide +kernel

private theorem box27785_5_gram15_run : box27785_5_gram13_right.bind (run row27785Orientation.signs 38 0xb593958398439543b562b28182715271435153412180b398b19852b685a475a471a480a4a154a054819354839853b271827121808270984085a471a480a470a4a784a184a084854381438043) = box27785_5_gram15_run32 :=
  run_from_eq row27785Orientation.signs 32 6 0xb593958398439543b562b28182715271435153412180b398b19852b685a475a471a480a4a154a054819354839853b271827121808270984085a471a480a470a4a784a184a084854381438043 box27785_5_gram15_run0_eq (box27785_5_gram15_run32_eq)

def box27785_5_gram15 : Tree 12 := .close 38 0xb593958398439543b562b28182715271435153412180b398b19852b685a475a471a480a4a154a054819354839853b271827121808270984085a471a480a470a4a784a184a084854381438043
private theorem box27785_5_gram15_checked : box27785_5_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram15_run (by decide +kernel)

def box27785_5_gram13 : Tree 12 := .split 18 0xa095a940b593b193a0439043a051405195415031b384914343515341a15454a350435431 4 8 (-85090260622465) box27785_5_gram14 box27785_5_gram15
private theorem box27785_5_gram13_checked : box27785_5_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_5_gram13_run box27785_5_gram13_left_eq box27785_5_gram13_right_eq box27785_5_gram14_checked box27785_5_gram15_checked

private def box27785_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram12_right.bind (run row27785Orientation.signs 3 0xb493b3844031))).map Grid.toRows)
private def box27785_5_gram16_run0 : Option (Grid 12) := box27785_5_gram16_run0Rows.map Grid.ofRows
private theorem box27785_5_gram16_run0_eq : (box27785_5_gram12_right.bind (run row27785Orientation.signs 3 0xb493b3844031)) = box27785_5_gram16_run0 := by decide +kernel

private theorem box27785_5_gram16_run : box27785_5_gram12_right.bind (run row27785Orientation.signs 3 0xb493b3844031) = box27785_5_gram16_run0 :=
  box27785_5_gram16_run0_eq

private def box27785_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram16_run0 0 0 4 8 (-85090260622465) false).map Grid.toRows)
private def box27785_5_gram16_left : Option (Grid 12) := box27785_5_gram16_leftRows.map Grid.ofRows
private theorem box27785_5_gram16_left_eq : splitChild? row27785Orientation.signs box27785_5_gram16_run0 0 0 4 8 (-85090260622465) false = box27785_5_gram16_left := by decide +kernel

private def box27785_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram16_run0 0 0 4 8 (-85090260622465) true).map Grid.toRows)
private def box27785_5_gram16_right : Option (Grid 12) := box27785_5_gram16_rightRows.map Grid.ofRows
private theorem box27785_5_gram16_right_eq : splitChild? row27785Orientation.signs box27785_5_gram16_run0 0 0 4 8 (-85090260622465) true = box27785_5_gram16_right := by decide +kernel

private def box27785_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram16_left.bind (run row27785Orientation.signs 6 0xb490a784b384b084b0838043))).map Grid.toRows)
private def box27785_5_gram17_run0 : Option (Grid 12) := box27785_5_gram17_run0Rows.map Grid.ofRows
private theorem box27785_5_gram17_run0_eq : (box27785_5_gram16_left.bind (run row27785Orientation.signs 6 0xb490a784b384b084b0838043)) = box27785_5_gram17_run0 := by decide +kernel

private theorem box27785_5_gram17_run : box27785_5_gram16_left.bind (run row27785Orientation.signs 6 0xb490a784b384b084b0838043) = box27785_5_gram17_run0 :=
  box27785_5_gram17_run0_eq

private def box27785_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram17_run0 0 0 3 4 (105065641323250) false).map Grid.toRows)
private def box27785_5_gram17_left : Option (Grid 12) := box27785_5_gram17_leftRows.map Grid.ofRows
private theorem box27785_5_gram17_left_eq : splitChild? row27785Orientation.signs box27785_5_gram17_run0 0 0 3 4 (105065641323250) false = box27785_5_gram17_left := by decide +kernel

private def box27785_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram17_run0 0 0 3 4 (105065641323250) true).map Grid.toRows)
private def box27785_5_gram17_right : Option (Grid 12) := box27785_5_gram17_rightRows.map Grid.ofRows
private theorem box27785_5_gram17_right_eq : splitChild? row27785Orientation.signs box27785_5_gram17_run0 0 0 3 4 (105065641323250) true = box27785_5_gram17_right := by decide +kernel

private def box27785_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram17_left.bind (run row27785Orientation.signs 11 0xb043a0435043a041a18454a3b493a193914354314031))).map Grid.toRows)
private def box27785_5_gram18_run0 : Option (Grid 12) := box27785_5_gram18_run0Rows.map Grid.ofRows
private theorem box27785_5_gram18_run0_eq : (box27785_5_gram17_left.bind (run row27785Orientation.signs 11 0xb043a0435043a041a18454a3b493a193914354314031)) = box27785_5_gram18_run0 := by decide +kernel

private theorem box27785_5_gram18_run : box27785_5_gram17_left.bind (run row27785Orientation.signs 11 0xb043a0435043a041a18454a3b493a193914354314031) = box27785_5_gram18_run0 :=
  box27785_5_gram18_run0_eq

private def box27785_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram18_run0 0 0 4 8 (-96108045019928) false).map Grid.toRows)
private def box27785_5_gram18_left : Option (Grid 12) := box27785_5_gram18_leftRows.map Grid.ofRows
private theorem box27785_5_gram18_left_eq : splitChild? row27785Orientation.signs box27785_5_gram18_run0 0 0 4 8 (-96108045019928) false = box27785_5_gram18_left := by decide +kernel

private def box27785_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram18_run0 0 0 4 8 (-96108045019928) true).map Grid.toRows)
private def box27785_5_gram18_right : Option (Grid 12) := box27785_5_gram18_rightRows.map Grid.ofRows
private theorem box27785_5_gram18_right_eq : splitChild? row27785Orientation.signs box27785_5_gram18_run0 0 0 4 8 (-96108045019928) true = box27785_5_gram18_right := by decide +kernel

private def box27785_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram18_left.bind (run row27785Orientation.signs 32 0x21b6b176b2756175b26575a454a352a3b193a273a253b54376b2b56273527532b24032402130a3b842b752b6b27654a35273b54376b2534142b0b490b270ba403240a3b8b7a842b775a473a470a4ba7454a3a273a043b0723270a3b8b7a870a4ba84ba74a051b49071a4a784b3847384a184b0848043))).map Grid.toRows)
private def box27785_5_gram19_run0 : Option (Grid 12) := box27785_5_gram19_run0Rows.map Grid.ofRows
private theorem box27785_5_gram19_run0_eq : (box27785_5_gram18_left.bind (run row27785Orientation.signs 32 0x21b6b176b2756175b26575a454a352a3b193a273a253b54376b2b56273527532b24032402130a3b842b752b6b27654a35273b54376b2534142b0b490b270ba403240a3b8b7a842b775a473a470a4ba7454a3a273a043b0723270a3b8b7a870a4ba84ba74a051b49071a4a784b3847384a184b0848043)) = box27785_5_gram19_run0 := by decide +kernel

private def box27785_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram19_run0.bind (run row27785Orientation.signs 27 0x21b6b176b2756175b26575a454a352a3b193a273a253b54376b2b56273527532b24032402130a3b842b752b6b27654a35273b54376b2))).map Grid.toRows)
private def box27785_5_gram19_run32 : Option (Grid 12) := box27785_5_gram19_run32Rows.map Grid.ofRows
private theorem box27785_5_gram19_run32_eq : (box27785_5_gram19_run0.bind (run row27785Orientation.signs 27 0x21b6b176b2756175b26575a454a352a3b193a273a253b54376b2b56273527532b24032402130a3b842b752b6b27654a35273b54376b2)) = box27785_5_gram19_run32 := by decide +kernel

private theorem box27785_5_gram19_run : box27785_5_gram18_left.bind (run row27785Orientation.signs 59 0x21b6b176b2756175b26575a454a352a3b193a273a253b54376b2b56273527532b24032402130a3b842b752b6b27654a35273b54376b2534142b0b490b270ba403240a3b8b7a842b775a473a470a4ba7454a3a273a043b0723270a3b8b7a870a4ba84ba74a051b49071a4a784b3847384a184b0848043) = box27785_5_gram19_run32 :=
  run_from_eq row27785Orientation.signs 32 27 0x21b6b176b2756175b26575a454a352a3b193a273a253b54376b2b56273527532b24032402130a3b842b752b6b27654a35273b54376b2534142b0b490b270ba403240a3b8b7a842b775a473a470a4ba7454a3a273a043b0723270a3b8b7a870a4ba84ba74a051b49071a4a784b3847384a184b0848043 box27785_5_gram19_run0_eq (box27785_5_gram19_run32_eq)

def box27785_5_gram19 : Tree 12 := .close 59 0x21b6b176b2756175b26575a454a352a3b193a273a253b54376b2b56273527532b24032402130a3b842b752b6b27654a35273b54376b2534142b0b490b270ba403240a3b8b7a842b775a473a470a4ba7454a3a273a043b0723270a3b8b7a870a4ba84ba74a051b49071a4a784b3847384a184b0848043
private theorem box27785_5_gram19_checked : box27785_5_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram19_run (by decide +kernel)

private def box27785_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram18_right.bind (run row27785Orientation.signs 3 0x64b771a4a784))).map Grid.toRows)
private def box27785_5_gram20_run0 : Option (Grid 12) := box27785_5_gram20_run0Rows.map Grid.ofRows
private theorem box27785_5_gram20_run0_eq : (box27785_5_gram18_right.bind (run row27785Orientation.signs 3 0x64b771a4a784)) = box27785_5_gram20_run0 := by decide +kernel

private theorem box27785_5_gram20_run : box27785_5_gram18_right.bind (run row27785Orientation.signs 3 0x64b771a4a784) = box27785_5_gram20_run0 :=
  box27785_5_gram20_run0_eq

private def box27785_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram20_run0 0 0 3 4 (94971755597564) false).map Grid.toRows)
private def box27785_5_gram20_left : Option (Grid 12) := box27785_5_gram20_leftRows.map Grid.ofRows
private theorem box27785_5_gram20_left_eq : splitChild? row27785Orientation.signs box27785_5_gram20_run0 0 0 3 4 (94971755597564) false = box27785_5_gram20_left := by decide +kernel

private def box27785_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram20_run0 0 0 3 4 (94971755597564) true).map Grid.toRows)
private def box27785_5_gram20_right : Option (Grid 12) := box27785_5_gram20_rightRows.map Grid.ofRows
private theorem box27785_5_gram20_right_eq : splitChild? row27785Orientation.signs box27785_5_gram20_run0 0 0 3 4 (94971755597564) true = box27785_5_gram20_right := by decide +kernel

private def box27785_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram20_left.bind (run row27785Orientation.signs 19 0x21b6617575a471a454a376b2b781b28182712180827070a4a384a184b1939143814380435431))).map Grid.toRows)
private def box27785_5_gram21_run0 : Option (Grid 12) := box27785_5_gram21_run0Rows.map Grid.ofRows
private theorem box27785_5_gram21_run0_eq : (box27785_5_gram20_left.bind (run row27785Orientation.signs 19 0x21b6617575a471a454a376b2b781b28182712180827070a4a384a184b1939143814380435431)) = box27785_5_gram21_run0 := by decide +kernel

private theorem box27785_5_gram21_run : box27785_5_gram20_left.bind (run row27785Orientation.signs 19 0x21b6617575a471a454a376b2b781b28182712180827070a4a384a184b1939143814380435431) = box27785_5_gram21_run0 :=
  box27785_5_gram21_run0_eq

def box27785_5_gram21 : Tree 12 := .close 19 0x21b6617575a471a454a376b2b781b28182712180827070a4a384a184b1939143814380435431
private theorem box27785_5_gram21_checked : box27785_5_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram21_run (by decide +kernel)

private def box27785_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram20_right.bind (run row27785Orientation.signs 31 0x706276b1617575a454a37620a3b8b7a860b470a4ba84a084b193b0838043607264818031b490ba4061a570a4b384a184b08491438143a043904380434031))).map Grid.toRows)
private def box27785_5_gram22_run0 : Option (Grid 12) := box27785_5_gram22_run0Rows.map Grid.ofRows
private theorem box27785_5_gram22_run0_eq : (box27785_5_gram20_right.bind (run row27785Orientation.signs 31 0x706276b1617575a454a37620a3b8b7a860b470a4ba84a084b193b0838043607264818031b490ba4061a570a4b384a184b08491438143a043904380434031)) = box27785_5_gram22_run0 := by decide +kernel

private theorem box27785_5_gram22_run : box27785_5_gram20_right.bind (run row27785Orientation.signs 31 0x706276b1617575a454a37620a3b8b7a860b470a4ba84a084b193b0838043607264818031b490ba4061a570a4b384a184b08491438143a043904380434031) = box27785_5_gram22_run0 :=
  box27785_5_gram22_run0_eq

def box27785_5_gram22 : Tree 12 := .close 31 0x706276b1617575a454a37620a3b8b7a860b470a4ba84a084b193b0838043607264818031b490ba4061a570a4b384a184b08491438143a043904380434031
private theorem box27785_5_gram22_checked : box27785_5_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram22_run (by decide +kernel)

def box27785_5_gram20 : Tree 12 := .split 3 0x64b771a4a784 3 4 (94971755597564) box27785_5_gram21 box27785_5_gram22
private theorem box27785_5_gram20_checked : box27785_5_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram20_run box27785_5_gram20_left_eq box27785_5_gram20_right_eq box27785_5_gram21_checked box27785_5_gram22_checked

def box27785_5_gram18 : Tree 12 := .split 11 0xb043a0435043a041a18454a3b493a193914354314031 4 8 (-96108045019928) box27785_5_gram19 box27785_5_gram20
private theorem box27785_5_gram18_checked : box27785_5_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box27785_5_gram18_run box27785_5_gram18_left_eq box27785_5_gram18_right_eq box27785_5_gram19_checked box27785_5_gram20_checked

private def box27785_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram17_right.bind (run row27785Orientation.signs 15 0xb490b193b083ba73a041b3847384a184a1939143b043a043904380434031))).map Grid.toRows)
private def box27785_5_gram23_run0 : Option (Grid 12) := box27785_5_gram23_run0Rows.map Grid.ofRows
private theorem box27785_5_gram23_run0_eq : (box27785_5_gram17_right.bind (run row27785Orientation.signs 15 0xb490b193b083ba73a041b3847384a184a1939143b043a043904380434031)) = box27785_5_gram23_run0 := by decide +kernel

private theorem box27785_5_gram23_run : box27785_5_gram17_right.bind (run row27785Orientation.signs 15 0xb490b193b083ba73a041b3847384a184a1939143b043a043904380434031) = box27785_5_gram23_run0 :=
  box27785_5_gram23_run0_eq

private def box27785_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram23_run0 0 0 4 8 (-96108045019928) false).map Grid.toRows)
private def box27785_5_gram23_left : Option (Grid 12) := box27785_5_gram23_leftRows.map Grid.ofRows
private theorem box27785_5_gram23_left_eq : splitChild? row27785Orientation.signs box27785_5_gram23_run0 0 0 4 8 (-96108045019928) false = box27785_5_gram23_left := by decide +kernel

private def box27785_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram23_run0 0 0 4 8 (-96108045019928) true).map Grid.toRows)
private def box27785_5_gram23_right : Option (Grid 12) := box27785_5_gram23_rightRows.map Grid.ofRows
private theorem box27785_5_gram23_right_eq : splitChild? row27785Orientation.signs box27785_5_gram23_run0 0 0 4 8 (-96108045019928) true = box27785_5_gram23_right := by decide +kernel

private def box27785_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram23_left.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b5627532b571b27132402130a3b873b8b7a842b752b6ba7452a3b193a2737532b571b490b2703270b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043))).map Grid.toRows)
private def box27785_5_gram24_run0 : Option (Grid 12) := box27785_5_gram24_run0Rows.map Grid.ofRows
private theorem box27785_5_gram24_run0_eq : (box27785_5_gram23_left.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b5627532b571b27132402130a3b873b8b7a842b752b6ba7452a3b193a2737532b571b490b2703270b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043)) = box27785_5_gram24_run0 := by decide +kernel

private def box27785_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram24_run0.bind (run row27785Orientation.signs 7 0xb275b26575a352a3a273a253b562))).map Grid.toRows)
private def box27785_5_gram24_run32 : Option (Grid 12) := box27785_5_gram24_run32Rows.map Grid.ofRows
private theorem box27785_5_gram24_run32_eq : (box27785_5_gram24_run0.bind (run row27785Orientation.signs 7 0xb275b26575a352a3a273a253b562)) = box27785_5_gram24_run32 := by decide +kernel

private theorem box27785_5_gram24_run : box27785_5_gram23_left.bind (run row27785Orientation.signs 39 0xb275b26575a352a3a273a253b5627532b571b27132402130a3b873b8b7a842b752b6ba7452a3b193a2737532b571b490b2703270b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043) = box27785_5_gram24_run32 :=
  run_from_eq row27785Orientation.signs 32 7 0xb275b26575a352a3a273a253b5627532b571b27132402130a3b873b8b7a842b752b6ba7452a3b193a2737532b571b490b2703270b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043 box27785_5_gram24_run0_eq (box27785_5_gram24_run32_eq)

def box27785_5_gram24 : Tree 12 := .close 39 0xb275b26575a352a3a273a253b5627532b571b27132402130a3b873b8b7a842b752b6ba7452a3b193a2737532b571b490b2703270b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043
private theorem box27785_5_gram24_checked : box27785_5_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram24_run (by decide +kernel)

private def box27785_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram23_right.bind (run row27785Orientation.signs 32 0x52b652a3a27353a2b5627352b571b2713240213042b7428752b6b26552a3a273a2537532b571b271827132a0213052b652a3a273a2537532b2713240213042b7428752b6b27652a3a27376b2b571b27182713240213042b732a0a3b8b7a875a475a354a3a2733270ba40a3b8a28775a471a470a4ba84a7847384a184a084))).map Grid.toRows)
private def box27785_5_gram25_run0 : Option (Grid 12) := box27785_5_gram25_run0Rows.map Grid.ofRows
private theorem box27785_5_gram25_run0_eq : (box27785_5_gram23_right.bind (run row27785Orientation.signs 32 0x52b652a3a27353a2b5627352b571b2713240213042b7428752b6b26552a3a273a2537532b571b271827132a0213052b652a3a273a2537532b2713240213042b7428752b6b27652a3a27376b2b571b27182713240213042b732a0a3b8b7a875a475a354a3a2733270ba40a3b8a28775a471a470a4ba84a7847384a184a084)) = box27785_5_gram25_run0 := by decide +kernel

private def box27785_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram25_run0.bind (run row27785Orientation.signs 31 0x52b652a3a27353a2b5627352b571b2713240213042b7428752b6b26552a3a273a2537532b571b271827132a0213052b652a3a273a2537532b27132402130))).map Grid.toRows)
private def box27785_5_gram25_run32 : Option (Grid 12) := box27785_5_gram25_run32Rows.map Grid.ofRows
private theorem box27785_5_gram25_run32_eq : (box27785_5_gram25_run0.bind (run row27785Orientation.signs 31 0x52b652a3a27353a2b5627352b571b2713240213042b7428752b6b26552a3a273a2537532b571b271827132a0213052b652a3a273a2537532b27132402130)) = box27785_5_gram25_run32 := by decide +kernel

private theorem box27785_5_gram25_run : box27785_5_gram23_right.bind (run row27785Orientation.signs 63 0x52b652a3a27353a2b5627352b571b2713240213042b7428752b6b26552a3a273a2537532b571b271827132a0213052b652a3a273a2537532b2713240213042b7428752b6b27652a3a27376b2b571b27182713240213042b732a0a3b8b7a875a475a354a3a2733270ba40a3b8a28775a471a470a4ba84a7847384a184a084) = box27785_5_gram25_run32 :=
  run_from_eq row27785Orientation.signs 32 31 0x52b652a3a27353a2b5627352b571b2713240213042b7428752b6b26552a3a273a2537532b571b271827132a0213052b652a3a273a2537532b2713240213042b7428752b6b27652a3a27376b2b571b27182713240213042b732a0a3b8b7a875a475a354a3a2733270ba40a3b8a28775a471a470a4ba84a7847384a184a084 box27785_5_gram25_run0_eq (box27785_5_gram25_run32_eq)

def box27785_5_gram25 : Tree 12 := .close 63 0x52b652a3a27353a2b5627352b571b2713240213042b7428752b6b26552a3a273a2537532b571b271827132a0213052b652a3a273a2537532b2713240213042b7428752b6b27652a3a27376b2b571b27182713240213042b732a0a3b8b7a875a475a354a3a2733270ba40a3b8a28775a471a470a4ba84a7847384a184a084
private theorem box27785_5_gram25_checked : box27785_5_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram25_run (by decide +kernel)

def box27785_5_gram23 : Tree 12 := .split 15 0xb490b193b083ba73a041b3847384a184a1939143b043a043904380434031 4 8 (-96108045019928) box27785_5_gram24 box27785_5_gram25
private theorem box27785_5_gram23_checked : box27785_5_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram23_run box27785_5_gram23_left_eq box27785_5_gram23_right_eq box27785_5_gram24_checked box27785_5_gram25_checked

def box27785_5_gram17 : Tree 12 := .split 6 0xb490a784b384b084b0838043 3 4 (105065641323250) box27785_5_gram18 box27785_5_gram23
private theorem box27785_5_gram17_checked : box27785_5_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box27785_5_gram17_run box27785_5_gram17_left_eq box27785_5_gram17_right_eq box27785_5_gram18_checked box27785_5_gram23_checked

private def box27785_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram16_right.bind (run row27785Orientation.signs 4 0x71a4a184a187a784))).map Grid.toRows)
private def box27785_5_gram26_run0 : Option (Grid 12) := box27785_5_gram26_run0Rows.map Grid.ofRows
private theorem box27785_5_gram26_run0_eq : (box27785_5_gram16_right.bind (run row27785Orientation.signs 4 0x71a4a184a187a784)) = box27785_5_gram26_run0 := by decide +kernel

private theorem box27785_5_gram26_run : box27785_5_gram16_right.bind (run row27785Orientation.signs 4 0x71a4a184a187a784) = box27785_5_gram26_run0 :=
  box27785_5_gram26_run0_eq

private def box27785_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram26_run0 0 0 3 4 (105065641323250) false).map Grid.toRows)
private def box27785_5_gram26_left : Option (Grid 12) := box27785_5_gram26_leftRows.map Grid.ofRows
private theorem box27785_5_gram26_left_eq : splitChild? row27785Orientation.signs box27785_5_gram26_run0 0 0 3 4 (105065641323250) false = box27785_5_gram26_left := by decide +kernel

private def box27785_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram26_run0 0 0 3 4 (105065641323250) true).map Grid.toRows)
private def box27785_5_gram26_right : Option (Grid 12) := box27785_5_gram26_rightRows.map Grid.ofRows
private theorem box27785_5_gram26_right_eq : splitChild? row27785Orientation.signs box27785_5_gram26_run0 0 0 3 4 (105065641323250) true = box27785_5_gram26_right := by decide +kernel

private def box27785_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram26_left.bind (run row27785Orientation.signs 27 0x52a382712180a2878271218082719541218054a381939843827121808270984070a4a384a084b19391438143a0438043a04154314031))).map Grid.toRows)
private def box27785_5_gram27_run0 : Option (Grid 12) := box27785_5_gram27_run0Rows.map Grid.ofRows
private theorem box27785_5_gram27_run0_eq : (box27785_5_gram26_left.bind (run row27785Orientation.signs 27 0x52a382712180a2878271218082719541218054a381939843827121808270984070a4a384a084b19391438143a0438043a04154314031)) = box27785_5_gram27_run0 := by decide +kernel

private theorem box27785_5_gram27_run : box27785_5_gram26_left.bind (run row27785Orientation.signs 27 0x52a382712180a2878271218082719541218054a381939843827121808270984070a4a384a084b19391438143a0438043a04154314031) = box27785_5_gram27_run0 :=
  box27785_5_gram27_run0_eq

private def box27785_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram27_run0 0 0 4 8 (-74072476225002) false).map Grid.toRows)
private def box27785_5_gram27_left : Option (Grid 12) := box27785_5_gram27_leftRows.map Grid.ofRows
private theorem box27785_5_gram27_left_eq : splitChild? row27785Orientation.signs box27785_5_gram27_run0 0 0 4 8 (-74072476225002) false = box27785_5_gram27_left := by decide +kernel

private def box27785_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram27_run0 0 0 4 8 (-74072476225002) true).map Grid.toRows)
private def box27785_5_gram27_right : Option (Grid 12) := box27785_5_gram27_rightRows.map Grid.ofRows
private theorem box27785_5_gram27_right_eq : splitChild? row27785Orientation.signs box27785_5_gram27_run0 0 0 4 8 (-74072476225002) true = box27785_5_gram27_right := by decide +kernel

private def box27785_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram27_left.bind (run row27785Orientation.signs 32 0xb2818271b261214042a7b1766175a2534253762152b63275617576b26152b571752152b6b593753252b695a3b593b281827152719541534121803270a94075a480a470a4738495a354a3b19352818271a051a94085a473a471a450a4a784b384a384b184a184a08481939843))).map Grid.toRows)
private def box27785_5_gram28_run0 : Option (Grid 12) := box27785_5_gram28_run0Rows.map Grid.ofRows
private theorem box27785_5_gram28_run0_eq : (box27785_5_gram27_left.bind (run row27785Orientation.signs 32 0xb2818271b261214042a7b1766175a2534253762152b63275617576b26152b571752152b6b593753252b695a3b593b281827152719541534121803270a94075a480a470a4738495a354a3b19352818271a051a94085a473a471a450a4a784b384a384b184a184a08481939843)) = box27785_5_gram28_run0 := by decide +kernel

private def box27785_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram28_run0.bind (run row27785Orientation.signs 22 0xb2818271b261214042a7b1766175a2534253762152b63275617576b26152b571752152b6b593753252b695a3))).map Grid.toRows)
private def box27785_5_gram28_run32 : Option (Grid 12) := box27785_5_gram28_run32Rows.map Grid.ofRows
private theorem box27785_5_gram28_run32_eq : (box27785_5_gram28_run0.bind (run row27785Orientation.signs 22 0xb2818271b261214042a7b1766175a2534253762152b63275617576b26152b571752152b6b593753252b695a3)) = box27785_5_gram28_run32 := by decide +kernel

private theorem box27785_5_gram28_run : box27785_5_gram27_left.bind (run row27785Orientation.signs 54 0xb2818271b261214042a7b1766175a2534253762152b63275617576b26152b571752152b6b593753252b695a3b593b281827152719541534121803270a94075a480a470a4738495a354a3b19352818271a051a94085a473a471a450a4a784b384a384b184a184a08481939843) = box27785_5_gram28_run32 :=
  run_from_eq row27785Orientation.signs 32 22 0xb2818271b261214042a7b1766175a2534253762152b63275617576b26152b571752152b6b593753252b695a3b593b281827152719541534121803270a94075a480a470a4738495a354a3b19352818271a051a94085a473a471a450a4a784b384a384b184a184a08481939843 box27785_5_gram28_run0_eq (box27785_5_gram28_run32_eq)

def box27785_5_gram28 : Tree 12 := .close 54 0xb2818271b261214042a7b1766175a2534253762152b63275617576b26152b571752152b6b593753252b695a3b593b281827152719541534121803270a94075a480a470a4738495a354a3b19352818271a051a94085a473a471a450a4a784b384a384b184a184a08481939843
private theorem box27785_5_gram28_checked : box27785_5_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram28_run (by decide +kernel)

private def box27785_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram27_right.bind (run row27785Orientation.signs 30 0xb562b281b57182715271b261752152b621b6b176617575a454a3b193b281b571827176212180b39861a575a471a4a784a384b184a184819398438043))).map Grid.toRows)
private def box27785_5_gram29_run0 : Option (Grid 12) := box27785_5_gram29_run0Rows.map Grid.ofRows
private theorem box27785_5_gram29_run0_eq : (box27785_5_gram27_right.bind (run row27785Orientation.signs 30 0xb562b281b57182715271b261752152b621b6b176617575a454a3b193b281b571827176212180b39861a575a471a4a784a384b184a184819398438043)) = box27785_5_gram29_run0 := by decide +kernel

private theorem box27785_5_gram29_run : box27785_5_gram27_right.bind (run row27785Orientation.signs 30 0xb562b281b57182715271b261752152b621b6b176617575a454a3b193b281b571827176212180b39861a575a471a4a784a384b184a184819398438043) = box27785_5_gram29_run0 :=
  box27785_5_gram29_run0_eq

def box27785_5_gram29 : Tree 12 := .close 30 0xb562b281b57182715271b261752152b621b6b176617575a454a3b193b281b571827176212180b39861a575a471a4a784a384b184a184819398438043
private theorem box27785_5_gram29_checked : box27785_5_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram29_run (by decide +kernel)

def box27785_5_gram27 : Tree 12 := .split 27 0x52a382712180a2878271218082719541218054a381939843827121808270984070a4a384a084b19391438143a0438043a04154314031 4 8 (-74072476225002) box27785_5_gram28 box27785_5_gram29
private theorem box27785_5_gram27_checked : box27785_5_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box27785_5_gram27_run box27785_5_gram27_left_eq box27785_5_gram27_right_eq box27785_5_gram28_checked box27785_5_gram29_checked

private def box27785_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram26_right.bind (run row27785Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box27785_5_gram30_run0 : Option (Grid 12) := box27785_5_gram30_run0Rows.map Grid.ofRows
private theorem box27785_5_gram30_run0_eq : (box27785_5_gram26_right.bind (run row27785Orientation.signs 2 0xa0414031)) = box27785_5_gram30_run0 := by decide +kernel

private theorem box27785_5_gram30_run : box27785_5_gram26_right.bind (run row27785Orientation.signs 2 0xa0414031) = box27785_5_gram30_run0 :=
  box27785_5_gram30_run0_eq

private def box27785_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram30_run0 0 0 4 8 (-74072476225002) false).map Grid.toRows)
private def box27785_5_gram30_left : Option (Grid 12) := box27785_5_gram30_leftRows.map Grid.ofRows
private theorem box27785_5_gram30_left_eq : splitChild? row27785Orientation.signs box27785_5_gram30_run0 0 0 4 8 (-74072476225002) false = box27785_5_gram30_left := by decide +kernel

private def box27785_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram30_run0 0 0 4 8 (-74072476225002) true).map Grid.toRows)
private def box27785_5_gram30_right : Option (Grid 12) := box27785_5_gram30_rightRows.map Grid.ofRows
private theorem box27785_5_gram30_right_eq : splitChild? row27785Orientation.signs box27785_5_gram30_run0 0 0 4 8 (-74072476225002) true = box27785_5_gram30_right := by decide +kernel

private def box27785_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram30_left.bind (run row27785Orientation.signs 5 0xa287a784a184b0838043))).map Grid.toRows)
private def box27785_5_gram31_run0 : Option (Grid 12) := box27785_5_gram31_run0Rows.map Grid.ofRows
private theorem box27785_5_gram31_run0_eq : (box27785_5_gram30_left.bind (run row27785Orientation.signs 5 0xa287a784a184b0838043)) = box27785_5_gram31_run0 := by decide +kernel

private theorem box27785_5_gram31_run : box27785_5_gram30_left.bind (run row27785Orientation.signs 5 0xa287a784a184b0838043) = box27785_5_gram31_run0 :=
  box27785_5_gram31_run0_eq

private def box27785_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram31_run0 0 0 3 4 (115159527048936) false).map Grid.toRows)
private def box27785_5_gram31_left : Option (Grid 12) := box27785_5_gram31_leftRows.map Grid.ofRows
private theorem box27785_5_gram31_left_eq : splitChild? row27785Orientation.signs box27785_5_gram31_run0 0 0 3 4 (115159527048936) false = box27785_5_gram31_left := by decide +kernel

private def box27785_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram31_run0 0 0 3 4 (115159527048936) true).map Grid.toRows)
private def box27785_5_gram31_right : Option (Grid 12) := box27785_5_gram31_rightRows.map Grid.ofRows
private theorem box27785_5_gram31_right_eq : splitChild? row27785Orientation.signs box27785_5_gram31_run0 0 0 3 4 (115159527048936) true = box27785_5_gram31_right := by decide +kernel

private def box27785_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram31_left.bind (run row27785Orientation.signs 32 0x706276b16175762061a560b475a471a4b08475a354a3a193b49064b775a473a4a384b072b490a940a3b8b7a8ba84a184b08460729031ba90b490ba4070a47384b084a084b193b08391438143a0439043804354314031))).map Grid.toRows)
private def box27785_5_gram32_run0 : Option (Grid 12) := box27785_5_gram32_run0Rows.map Grid.ofRows
private theorem box27785_5_gram32_run0_eq : (box27785_5_gram31_left.bind (run row27785Orientation.signs 32 0x706276b16175762061a560b475a471a4b08475a354a3a193b49064b775a473a4a384b072b490a940a3b8b7a8ba84a184b08460729031ba90b490ba4070a47384b084a084b193b08391438143a0439043804354314031)) = box27785_5_gram32_run0 := by decide +kernel

private def box27785_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram32_run0.bind (run row27785Orientation.signs 11 0x706276b16175762061a560b475a471a4b08475a354a3))).map Grid.toRows)
private def box27785_5_gram32_run32 : Option (Grid 12) := box27785_5_gram32_run32Rows.map Grid.ofRows
private theorem box27785_5_gram32_run32_eq : (box27785_5_gram32_run0.bind (run row27785Orientation.signs 11 0x706276b16175762061a560b475a471a4b08475a354a3)) = box27785_5_gram32_run32 := by decide +kernel

private theorem box27785_5_gram32_run : box27785_5_gram31_left.bind (run row27785Orientation.signs 43 0x706276b16175762061a560b475a471a4b08475a354a3a193b49064b775a473a4a384b072b490a940a3b8b7a8ba84a184b08460729031ba90b490ba4070a47384b084a084b193b08391438143a0439043804354314031) = box27785_5_gram32_run32 :=
  run_from_eq row27785Orientation.signs 32 11 0x706276b16175762061a560b475a471a4b08475a354a3a193b49064b775a473a4a384b072b490a940a3b8b7a8ba84a184b08460729031ba90b490ba4070a47384b084a084b193b08391438143a0439043804354314031 box27785_5_gram32_run0_eq (box27785_5_gram32_run32_eq)

def box27785_5_gram32 : Tree 12 := .close 43 0x706276b16175762061a560b475a471a4b08475a354a3a193b49064b775a473a4a384b072b490a940a3b8b7a8ba84a184b08460729031ba90b490ba4070a47384b084a084b193b08391438143a0439043804354314031
private theorem box27785_5_gram32_checked : box27785_5_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram32_run (by decide +kernel)

private def box27785_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram31_right.bind (run row27785Orientation.signs 32 0xa152a251213052b652a3a273a253b571b27132a02130a3b8b7a852b671a4b394ba84b18475a352a3b193a1938193a273b57132a0b490a940a3b8b7a871a4b394b194ba84ba7475a3b193a193b083a2739031b490327075a470a4b3847384b084a08498439143b043a043904380434031))).map Grid.toRows)
private def box27785_5_gram33_run0 : Option (Grid 12) := box27785_5_gram33_run0Rows.map Grid.ofRows
private theorem box27785_5_gram33_run0_eq : (box27785_5_gram31_right.bind (run row27785Orientation.signs 32 0xa152a251213052b652a3a273a253b571b27132a02130a3b8b7a852b671a4b394ba84b18475a352a3b193a1938193a273b57132a0b490a940a3b8b7a871a4b394b194ba84ba7475a3b193a193b083a2739031b490327075a470a4b3847384b084a08498439143b043a043904380434031)) = box27785_5_gram33_run0 := by decide +kernel

private def box27785_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram33_run0.bind (run row27785Orientation.signs 24 0xa152a251213052b652a3a273a253b571b27132a02130a3b8b7a852b671a4b394ba84b18475a352a3b193a1938193a273))).map Grid.toRows)
private def box27785_5_gram33_run32 : Option (Grid 12) := box27785_5_gram33_run32Rows.map Grid.ofRows
private theorem box27785_5_gram33_run32_eq : (box27785_5_gram33_run0.bind (run row27785Orientation.signs 24 0xa152a251213052b652a3a273a253b571b27132a02130a3b8b7a852b671a4b394ba84b18475a352a3b193a1938193a273)) = box27785_5_gram33_run32 := by decide +kernel

private theorem box27785_5_gram33_run : box27785_5_gram31_right.bind (run row27785Orientation.signs 56 0xa152a251213052b652a3a273a253b571b27132a02130a3b8b7a852b671a4b394ba84b18475a352a3b193a1938193a273b57132a0b490a940a3b8b7a871a4b394b194ba84ba7475a3b193a193b083a2739031b490327075a470a4b3847384b084a08498439143b043a043904380434031) = box27785_5_gram33_run32 :=
  run_from_eq row27785Orientation.signs 32 24 0xa152a251213052b652a3a273a253b571b27132a02130a3b8b7a852b671a4b394ba84b18475a352a3b193a1938193a273b57132a0b490a940a3b8b7a871a4b394b194ba84ba7475a3b193a193b083a2739031b490327075a470a4b3847384b084a08498439143b043a043904380434031 box27785_5_gram33_run0_eq (box27785_5_gram33_run32_eq)

def box27785_5_gram33 : Tree 12 := .close 56 0xa152a251213052b652a3a273a253b571b27132a02130a3b8b7a852b671a4b394ba84b18475a352a3b193a1938193a273b57132a0b490a940a3b8b7a871a4b394b194ba84ba7475a3b193a193b083a2739031b490327075a470a4b3847384b084a08498439143b043a043904380434031
private theorem box27785_5_gram33_checked : box27785_5_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram33_run (by decide +kernel)

def box27785_5_gram31 : Tree 12 := .split 5 0xa287a784a184b0838043 3 4 (115159527048936) box27785_5_gram32 box27785_5_gram33
private theorem box27785_5_gram31_checked : box27785_5_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box27785_5_gram31_run box27785_5_gram31_left_eq box27785_5_gram31_right_eq box27785_5_gram32_checked box27785_5_gram33_checked

private def box27785_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram30_right.bind (run row27785Orientation.signs 10 0x75a3a9409840a28775a4a7847384b184a0848043))).map Grid.toRows)
private def box27785_5_gram34_run0 : Option (Grid 12) := box27785_5_gram34_run0Rows.map Grid.ofRows
private theorem box27785_5_gram34_run0_eq : (box27785_5_gram30_right.bind (run row27785Orientation.signs 10 0x75a3a9409840a28775a4a7847384b184a0848043)) = box27785_5_gram34_run0 := by decide +kernel

private theorem box27785_5_gram34_run : box27785_5_gram30_right.bind (run row27785Orientation.signs 10 0x75a3a9409840a28775a4a7847384b184a0848043) = box27785_5_gram34_run0 :=
  box27785_5_gram34_run0_eq

private def box27785_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram34_run0 0 0 3 4 (115159527048936) false).map Grid.toRows)
private def box27785_5_gram34_left : Option (Grid 12) := box27785_5_gram34_leftRows.map Grid.ofRows
private theorem box27785_5_gram34_left_eq : splitChild? row27785Orientation.signs box27785_5_gram34_run0 0 0 3 4 (115159527048936) false = box27785_5_gram34_left := by decide +kernel

private def box27785_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram34_run0 0 0 3 4 (115159527048936) true).map Grid.toRows)
private def box27785_5_gram34_right : Option (Grid 12) := box27785_5_gram34_rightRows.map Grid.ofRows
private theorem box27785_5_gram34_right_eq : splitChild? row27785Orientation.signs box27785_5_gram34_run0 0 0 3 4 (115159527048936) true = box27785_5_gram34_right := by decide +kernel

private def box27785_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram34_left.bind (run row27785Orientation.signs 25 0x52b652a3a273b281b5718271218082703270b19873a471a470a4a3847384a184a084b193a193819398439143a04380434031))).map Grid.toRows)
private def box27785_5_gram35_run0 : Option (Grid 12) := box27785_5_gram35_run0Rows.map Grid.ofRows
private theorem box27785_5_gram35_run0_eq : (box27785_5_gram34_left.bind (run row27785Orientation.signs 25 0x52b652a3a273b281b5718271218082703270b19873a471a470a4a3847384a184a084b193a193819398439143a04380434031)) = box27785_5_gram35_run0 := by decide +kernel

private theorem box27785_5_gram35_run : box27785_5_gram34_left.bind (run row27785Orientation.signs 25 0x52b652a3a273b281b5718271218082703270b19873a471a470a4a3847384a184a084b193a193819398439143a04380434031) = box27785_5_gram35_run0 :=
  box27785_5_gram35_run0_eq

def box27785_5_gram35 : Tree 12 := .close 25 0x52b652a3a273b281b5718271218082703270b19873a471a470a4a3847384a184a084b193a193819398439143a04380434031
private theorem box27785_5_gram35_checked : box27785_5_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram35_run (by decide +kernel)

private def box27785_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram34_right.bind (run row27785Orientation.signs 32 0xa152a251213052b652a3a273b571b27132a02130b7a873a471a4a38475a3b193a193a273534132a0ba40a3b8b384b084a27354a17381a341ba90b4903270ba40a94071a470a47384a184b084a084a1938193b08398439143a043904380434031))).map Grid.toRows)
private def box27785_5_gram36_run0 : Option (Grid 12) := box27785_5_gram36_run0Rows.map Grid.ofRows
private theorem box27785_5_gram36_run0_eq : (box27785_5_gram34_right.bind (run row27785Orientation.signs 32 0xa152a251213052b652a3a273b571b27132a02130b7a873a471a4a38475a3b193a193a273534132a0ba40a3b8b384b084a27354a17381a341ba90b4903270ba40a94071a470a47384a184b084a084a1938193b08398439143a043904380434031)) = box27785_5_gram36_run0 := by decide +kernel

private def box27785_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram36_run0.bind (run row27785Orientation.signs 16 0xa152a251213052b652a3a273b571b27132a02130b7a873a471a4a38475a3b193))).map Grid.toRows)
private def box27785_5_gram36_run32 : Option (Grid 12) := box27785_5_gram36_run32Rows.map Grid.ofRows
private theorem box27785_5_gram36_run32_eq : (box27785_5_gram36_run0.bind (run row27785Orientation.signs 16 0xa152a251213052b652a3a273b571b27132a02130b7a873a471a4a38475a3b193)) = box27785_5_gram36_run32 := by decide +kernel

private theorem box27785_5_gram36_run : box27785_5_gram34_right.bind (run row27785Orientation.signs 48 0xa152a251213052b652a3a273b571b27132a02130b7a873a471a4a38475a3b193a193a273534132a0ba40a3b8b384b084a27354a17381a341ba90b4903270ba40a94071a470a47384a184b084a084a1938193b08398439143a043904380434031) = box27785_5_gram36_run32 :=
  run_from_eq row27785Orientation.signs 32 16 0xa152a251213052b652a3a273b571b27132a02130b7a873a471a4a38475a3b193a193a273534132a0ba40a3b8b384b084a27354a17381a341ba90b4903270ba40a94071a470a47384a184b084a084a1938193b08398439143a043904380434031 box27785_5_gram36_run0_eq (box27785_5_gram36_run32_eq)

def box27785_5_gram36 : Tree 12 := .close 48 0xa152a251213052b652a3a273b571b27132a02130b7a873a471a4a38475a3b193a193a273534132a0ba40a3b8b384b084a27354a17381a341ba90b4903270ba40a94071a470a47384a184b084a084a1938193b08398439143a043904380434031
private theorem box27785_5_gram36_checked : box27785_5_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram36_run (by decide +kernel)

def box27785_5_gram34 : Tree 12 := .split 10 0x75a3a9409840a28775a4a7847384b184a0848043 3 4 (115159527048936) box27785_5_gram35 box27785_5_gram36
private theorem box27785_5_gram34_checked : box27785_5_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram34_run box27785_5_gram34_left_eq box27785_5_gram34_right_eq box27785_5_gram35_checked box27785_5_gram36_checked

def box27785_5_gram30 : Tree 12 := .split 2 0xa0414031 4 8 (-74072476225002) box27785_5_gram31 box27785_5_gram34
private theorem box27785_5_gram30_checked : box27785_5_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram30_run box27785_5_gram30_left_eq box27785_5_gram30_right_eq box27785_5_gram31_checked box27785_5_gram34_checked

def box27785_5_gram26 : Tree 12 := .split 4 0x71a4a184a187a784 3 4 (105065641323250) box27785_5_gram27 box27785_5_gram30
private theorem box27785_5_gram26_checked : box27785_5_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram26_run box27785_5_gram26_left_eq box27785_5_gram26_right_eq box27785_5_gram27_checked box27785_5_gram30_checked

def box27785_5_gram16 : Tree 12 := .split 3 0xb493b3844031 4 8 (-85090260622465) box27785_5_gram17 box27785_5_gram26
private theorem box27785_5_gram16_checked : box27785_5_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram16_run box27785_5_gram16_left_eq box27785_5_gram16_right_eq box27785_5_gram17_checked box27785_5_gram26_checked

def box27785_5_gram12 : Tree 12 := .split 0 0x0 3 4 (84877869871878) box27785_5_gram13 box27785_5_gram16
private theorem box27785_5_gram12_checked : box27785_5_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_5_gram12_run box27785_5_gram12_left_eq box27785_5_gram12_right_eq box27785_5_gram13_checked box27785_5_gram16_checked

private def box27785_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram11_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_5_gram37_run0 : Option (Grid 12) := box27785_5_gram37_run0Rows.map Grid.ofRows
private theorem box27785_5_gram37_run0_eq : (box27785_5_gram11_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_5_gram37_run0 := by decide +kernel

private theorem box27785_5_gram37_run : box27785_5_gram11_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_5_gram37_run0 :=
  box27785_5_gram37_run0_eq

def box27785_5_gram37 : Tree 12 := .close 2 0xa487a784
private theorem box27785_5_gram37_checked : box27785_5_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram37_run (by decide +kernel)

def box27785_5_gram11 : Tree 12 := .split 1 0x5431 4 8 (-63054691827539) box27785_5_gram12 box27785_5_gram37
theorem box27785_5_gram11_checked : box27785_5_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_5_gram11_run box27785_5_gram11_left_eq box27785_5_gram11_right_eq box27785_5_gram12_checked box27785_5_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
