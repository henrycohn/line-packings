module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1223_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_14_gram1224_run0 : Option (Grid 12) := box27686_14_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1224_run0_eq : (box27686_14_gram1223_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_14_gram1224_run0 := by decide +kernel

private theorem box27686_14_gram1224_run : box27686_14_gram1223_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_14_gram1224_run0 :=
  box27686_14_gram1224_run0_eq

private def box27686_14_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1224_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
private def box27686_14_gram1224_left : Option (Grid 12) := box27686_14_gram1224_leftRows.map Grid.ofRows
private theorem box27686_14_gram1224_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1224_run0 0 0 3 7 (98866445962621) false = box27686_14_gram1224_left := by decide +kernel

private def box27686_14_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1224_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
private def box27686_14_gram1224_right : Option (Grid 12) := box27686_14_gram1224_rightRows.map Grid.ofRows
private theorem box27686_14_gram1224_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1224_run0 0 0 3 7 (98866445962621) true = box27686_14_gram1224_right := by decide +kernel

private def box27686_14_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1224_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_14_gram1225_run0 : Option (Grid 12) := box27686_14_gram1225_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1225_run0_eq : (box27686_14_gram1224_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_14_gram1225_run0 := by decide +kernel

private theorem box27686_14_gram1225_run : box27686_14_gram1224_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_14_gram1225_run0 :=
  box27686_14_gram1225_run0_eq

private def box27686_14_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1225_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram1225_left : Option (Grid 12) := box27686_14_gram1225_leftRows.map Grid.ofRows
private theorem box27686_14_gram1225_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1225_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram1225_left := by decide +kernel

private def box27686_14_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1225_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram1225_right : Option (Grid 12) := box27686_14_gram1225_rightRows.map Grid.ofRows
private theorem box27686_14_gram1225_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1225_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram1225_right := by decide +kernel

private def box27686_14_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1225_left.bind (run row27686Orientation.signs 16 0x8193503198a084a0a9408073403184a787a3a0739143a471a371537143717031))).map Grid.toRows)
private def box27686_14_gram1226_run0 : Option (Grid 12) := box27686_14_gram1226_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1226_run0_eq : (box27686_14_gram1225_left.bind (run row27686Orientation.signs 16 0x8193503198a084a0a9408073403184a787a3a0739143a471a371537143717031)) = box27686_14_gram1226_run0 := by decide +kernel

private theorem box27686_14_gram1226_run : box27686_14_gram1225_left.bind (run row27686Orientation.signs 16 0x8193503198a084a0a9408073403184a787a3a0739143a471a371537143717031) = box27686_14_gram1226_run0 :=
  box27686_14_gram1226_run0_eq

private def box27686_14_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1226_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1226_left : Option (Grid 12) := box27686_14_gram1226_leftRows.map Grid.ofRows
private theorem box27686_14_gram1226_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1226_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1226_left := by decide +kernel

private def box27686_14_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1226_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1226_right : Option (Grid 12) := box27686_14_gram1226_rightRows.map Grid.ofRows
private theorem box27686_14_gram1226_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1226_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1226_right := by decide +kernel

private def box27686_14_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1226_left.bind (run row27686Orientation.signs 20 0x81a77194817497839183817387a187318490984081939173903184a08490984091749783807387a1))).map Grid.toRows)
private def box27686_14_gram1227_run0 : Option (Grid 12) := box27686_14_gram1227_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1227_run0_eq : (box27686_14_gram1226_left.bind (run row27686Orientation.signs 20 0x81a77194817497839183817387a187318490984081939173903184a08490984091749783807387a1)) = box27686_14_gram1227_run0 := by decide +kernel

private theorem box27686_14_gram1227_run : box27686_14_gram1226_left.bind (run row27686Orientation.signs 20 0x81a77194817497839183817387a187318490984081939173903184a08490984091749783807387a1) = box27686_14_gram1227_run0 :=
  box27686_14_gram1227_run0_eq

def box27686_14_gram1227 : Tree 12 := .close 20 0x81a77194817497839183817387a187318490984081939173903184a08490984091749783807387a1
private theorem box27686_14_gram1227_checked : box27686_14_gram1227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1226_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1227_run (by decide +kernel)

private def box27686_14_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1226_right.bind (run row27686Orientation.signs 19 0xb398984084a0807387a1a0516051503184938193914353717051403143a761a575a1a471a371))).map Grid.toRows)
private def box27686_14_gram1228_run0 : Option (Grid 12) := box27686_14_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1228_run0_eq : (box27686_14_gram1226_right.bind (run row27686Orientation.signs 19 0xb398984084a0807387a1a0516051503184938193914353717051403143a761a575a1a471a371)) = box27686_14_gram1228_run0 := by decide +kernel

private theorem box27686_14_gram1228_run : box27686_14_gram1226_right.bind (run row27686Orientation.signs 19 0xb398984084a0807387a1a0516051503184938193914353717051403143a761a575a1a471a371) = box27686_14_gram1228_run0 :=
  box27686_14_gram1228_run0_eq

private def box27686_14_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1228_run0 0 0 3 7 (92883545602738) false).map Grid.toRows)
private def box27686_14_gram1228_left : Option (Grid 12) := box27686_14_gram1228_leftRows.map Grid.ofRows
private theorem box27686_14_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1228_run0 0 0 3 7 (92883545602738) false = box27686_14_gram1228_left := by decide +kernel

private def box27686_14_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1228_run0 0 0 3 7 (92883545602738) true).map Grid.toRows)
private def box27686_14_gram1228_right : Option (Grid 12) := box27686_14_gram1228_rightRows.map Grid.ofRows
private theorem box27686_14_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1228_run0 0 0 3 7 (92883545602738) true = box27686_14_gram1228_right := by decide +kernel

private def box27686_14_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1228_left.bind (run row27686Orientation.signs 32 0x52b6b573b781b281874184a0b398b19882a7b1849174b2a3849381939783b183a27382735273217380739843914387a1874184a043a7b7938493819380739143a371437170313270))).map Grid.toRows)
private def box27686_14_gram1229_run0 : Option (Grid 12) := box27686_14_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1229_run0_eq : (box27686_14_gram1228_left.bind (run row27686Orientation.signs 32 0x52b6b573b781b281874184a0b398b19882a7b1849174b2a3849381939783b183a27382735273217380739843914387a1874184a043a7b7938493819380739143a371437170313270)) = box27686_14_gram1229_run0 := by decide +kernel

private def box27686_14_gram1229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1229_run0.bind (run row27686Orientation.signs 4 0x52b6b573b781b281))).map Grid.toRows)
private def box27686_14_gram1229_run32 : Option (Grid 12) := box27686_14_gram1229_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1229_run32_eq : (box27686_14_gram1229_run0.bind (run row27686Orientation.signs 4 0x52b6b573b781b281)) = box27686_14_gram1229_run32 := by decide +kernel

private theorem box27686_14_gram1229_run : box27686_14_gram1228_left.bind (run row27686Orientation.signs 36 0x52b6b573b781b281874184a0b398b19882a7b1849174b2a3849381939783b183a27382735273217380739843914387a1874184a043a7b7938493819380739143a371437170313270) = box27686_14_gram1229_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b573b781b281874184a0b398b19882a7b1849174b2a3849381939783b183a27382735273217380739843914387a1874184a043a7b7938493819380739143a371437170313270 box27686_14_gram1229_run0_eq (box27686_14_gram1229_run32_eq)

def box27686_14_gram1229 : Tree 12 := .close 36 0x52b6b573b781b281874184a0b398b19882a7b1849174b2a3849381939783b183a27382735273217380739843914387a1874184a043a7b7938493819380739143a371437170313270
private theorem box27686_14_gram1229_checked : box27686_14_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1228_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1229_run (by decide +kernel)

private def box27686_14_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1228_right.bind (run row27686Orientation.signs 32 0xb1766175b183b763b753b792b562b1626352b28182618621762192a082a0a9809740213086b996b8b39861a5b18496a3b793849381939783b183a27352738073a6537653984391439043635287a14031862184a082a03270a9402130632043a732a7a6758193a2735273a073807391436072a37163715371437132717051753170313270))).map Grid.toRows)
private def box27686_14_gram1230_run0 : Option (Grid 12) := box27686_14_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1230_run0_eq : (box27686_14_gram1228_right.bind (run row27686Orientation.signs 32 0xb1766175b183b763b753b792b562b1626352b28182618621762192a082a0a9809740213086b996b8b39861a5b18496a3b793849381939783b183a27352738073a6537653984391439043635287a14031862184a082a03270a9402130632043a732a7a6758193a2735273a073807391436072a37163715371437132717051753170313270)) = box27686_14_gram1230_run0 := by decide +kernel

private def box27686_14_gram1230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1230_run0.bind (run row27686Orientation.signs 32 0xb1766175b183b763b753b792b562b1626352b28182618621762192a082a0a9809740213086b996b8b39861a5b18496a3b793849381939783b183a27352738073a6537653))).map Grid.toRows)
private def box27686_14_gram1230_run32 : Option (Grid 12) := box27686_14_gram1230_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1230_run32_eq : (box27686_14_gram1230_run0.bind (run row27686Orientation.signs 32 0xb1766175b183b763b753b792b562b1626352b28182618621762192a082a0a9809740213086b996b8b39861a5b18496a3b793849381939783b183a27352738073a6537653)) = box27686_14_gram1230_run32 := by decide +kernel

private def box27686_14_gram1230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1230_run32.bind (run row27686Orientation.signs 2 0xb1766175))).map Grid.toRows)
private def box27686_14_gram1230_run64 : Option (Grid 12) := box27686_14_gram1230_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1230_run64_eq : (box27686_14_gram1230_run32.bind (run row27686Orientation.signs 2 0xb1766175)) = box27686_14_gram1230_run64 := by decide +kernel

private theorem box27686_14_gram1230_run : box27686_14_gram1228_right.bind (run row27686Orientation.signs 66 0xb1766175b183b763b753b792b562b1626352b28182618621762192a082a0a9809740213086b996b8b39861a5b18496a3b793849381939783b183a27352738073a6537653984391439043635287a14031862184a082a03270a9402130632043a732a7a6758193a2735273a073807391436072a37163715371437132717051753170313270) = box27686_14_gram1230_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb1766175b183b763b753b792b562b1626352b28182618621762192a082a0a9809740213086b996b8b39861a5b18496a3b793849381939783b183a27352738073a6537653984391439043635287a14031862184a082a03270a9402130632043a732a7a6758193a2735273a073807391436072a37163715371437132717051753170313270 box27686_14_gram1230_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb1766175b183b763b753b792b562b1626352b28182618621762192a082a0a9809740213086b996b8b39861a5b18496a3b793849381939783b183a27352738073a6537653 box27686_14_gram1230_run32_eq (box27686_14_gram1230_run64_eq))

def box27686_14_gram1230 : Tree 12 := .close 66 0xb1766175b183b763b753b792b562b1626352b28182618621762192a082a0a9809740213086b996b8b39861a5b18496a3b793849381939783b183a27352738073a6537653984391439043635287a14031862184a082a03270a9402130632043a732a7a6758193a2735273a073807391436072a37163715371437132717051753170313270
private theorem box27686_14_gram1230_checked : box27686_14_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1228_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1230_run (by decide +kernel)

def box27686_14_gram1228 : Tree 12 := .split 19 0xb398984084a0807387a1a0516051503184938193914353717051403143a761a575a1a471a371 3 7 (92883545602738) box27686_14_gram1229 box27686_14_gram1230
private theorem box27686_14_gram1228_checked : box27686_14_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1226_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1228_run box27686_14_gram1228_left_eq box27686_14_gram1228_right_eq box27686_14_gram1229_checked box27686_14_gram1230_checked

def box27686_14_gram1226 : Tree 12 := .split 16 0x8193503198a084a0a9408073403184a787a3a0739143a471a371537143717031 1 10 (125440880142127) box27686_14_gram1227 box27686_14_gram1228
private theorem box27686_14_gram1226_checked : box27686_14_gram1226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1225_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1226_run box27686_14_gram1226_left_eq box27686_14_gram1226_right_eq box27686_14_gram1227_checked box27686_14_gram1228_checked

private def box27686_14_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1225_right.bind (run row27686Orientation.signs 15 0x819398a0a940807391434031327043a787a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_14_gram1231_run0 : Option (Grid 12) := box27686_14_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1231_run0_eq : (box27686_14_gram1225_right.bind (run row27686Orientation.signs 15 0x819398a0a940807391434031327043a787a3a073a072a471a37143717031)) = box27686_14_gram1231_run0 := by decide +kernel

private theorem box27686_14_gram1231_run : box27686_14_gram1225_right.bind (run row27686Orientation.signs 15 0x819398a0a940807391434031327043a787a3a073a072a471a37143717031) = box27686_14_gram1231_run0 :=
  box27686_14_gram1231_run0_eq

private def box27686_14_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1231_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1231_left : Option (Grid 12) := box27686_14_gram1231_leftRows.map Grid.ofRows
private theorem box27686_14_gram1231_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1231_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1231_left := by decide +kernel

private def box27686_14_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1231_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1231_right : Option (Grid 12) := box27686_14_gram1231_rightRows.map Grid.ofRows
private theorem box27686_14_gram1231_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1231_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1231_right := by decide +kernel

private def box27686_14_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1231_left.bind (run row27686Orientation.signs 32 0xb398b198b597b18481939173b781957184719731903184909840b197b18491749783807387a1b78184718731b1848193b18391739174978387a1b7938193b3989174978387a198408193973184a091749783807387a181939174978387a1849381939174978387a175a1a471))).map Grid.toRows)
private def box27686_14_gram1232_run0 : Option (Grid 12) := box27686_14_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1232_run0_eq : (box27686_14_gram1231_left.bind (run row27686Orientation.signs 32 0xb398b198b597b18481939173b781957184719731903184909840b197b18491749783807387a1b78184718731b1848193b18391739174978387a1b7938193b3989174978387a198408193973184a091749783807387a181939174978387a1849381939174978387a175a1a471)) = box27686_14_gram1232_run0 := by decide +kernel

private def box27686_14_gram1232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1232_run0.bind (run row27686Orientation.signs 22 0xb398b198b597b18481939173b781957184719731903184909840b197b18491749783807387a1b78184718731))).map Grid.toRows)
private def box27686_14_gram1232_run32 : Option (Grid 12) := box27686_14_gram1232_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1232_run32_eq : (box27686_14_gram1232_run0.bind (run row27686Orientation.signs 22 0xb398b198b597b18481939173b781957184719731903184909840b197b18491749783807387a1b78184718731)) = box27686_14_gram1232_run32 := by decide +kernel

private theorem box27686_14_gram1232_run : box27686_14_gram1231_left.bind (run row27686Orientation.signs 54 0xb398b198b597b18481939173b781957184719731903184909840b197b18491749783807387a1b78184718731b1848193b18391739174978387a1b7938193b3989174978387a198408193973184a091749783807387a181939174978387a1849381939174978387a175a1a471) = box27686_14_gram1232_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb398b198b597b18481939173b781957184719731903184909840b197b18491749783807387a1b78184718731b1848193b18391739174978387a1b7938193b3989174978387a198408193973184a091749783807387a181939174978387a1849381939174978387a175a1a471 box27686_14_gram1232_run0_eq (box27686_14_gram1232_run32_eq)

private def box27686_14_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1232_run32 0 0 3 7 (92883545602738) false).map Grid.toRows)
private def box27686_14_gram1232_left : Option (Grid 12) := box27686_14_gram1232_leftRows.map Grid.ofRows
private theorem box27686_14_gram1232_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1232_run32 0 0 3 7 (92883545602738) false = box27686_14_gram1232_left := by decide +kernel

private def box27686_14_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1232_run32 0 0 3 7 (92883545602738) true).map Grid.toRows)
private def box27686_14_gram1232_right : Option (Grid 12) := box27686_14_gram1232_rightRows.map Grid.ofRows
private theorem box27686_14_gram1232_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1232_run32 0 0 3 7 (92883545602738) true = box27686_14_gram1232_right := by decide +kernel

private def box27686_14_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1232_left.bind (run row27686Orientation.signs 29 0x52b6b573b273b792b781973192a0a9803270a940b398b265b1849174b2a384939783a2735273a0738073a072a371537143719031703132709840))).map Grid.toRows)
private def box27686_14_gram1233_run0 : Option (Grid 12) := box27686_14_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1233_run0_eq : (box27686_14_gram1232_left.bind (run row27686Orientation.signs 29 0x52b6b573b273b792b781973192a0a9803270a940b398b265b1849174b2a384939783a2735273a0738073a072a371537143719031703132709840)) = box27686_14_gram1233_run0 := by decide +kernel

private theorem box27686_14_gram1233_run : box27686_14_gram1232_left.bind (run row27686Orientation.signs 29 0x52b6b573b273b792b781973192a0a9803270a940b398b265b1849174b2a384939783a2735273a0738073a072a371537143719031703132709840) = box27686_14_gram1233_run0 :=
  box27686_14_gram1233_run0_eq

def box27686_14_gram1233 : Tree 12 := .close 29 0x52b6b573b273b792b781973192a0a9803270a940b398b265b1849174b2a384939783a2735273a0738073a072a371537143719031703132709840
private theorem box27686_14_gram1233_checked : box27686_14_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1232_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1233_run (by decide +kernel)

private def box27686_14_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1232_right.bind (run row27686Orientation.signs 32 0xb265b2735273b753b792b562b281973192a0a9803270a9402130b398b19882a732a7b597b197b2659174b2a381939783a2738273527391738173a0738073a07287a1ba81b7819571a3715371973187319031703132709840))).map Grid.toRows)
private def box27686_14_gram1234_run0 : Option (Grid 12) := box27686_14_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1234_run0_eq : (box27686_14_gram1232_right.bind (run row27686Orientation.signs 32 0xb265b2735273b753b792b562b281973192a0a9803270a9402130b398b19882a732a7b597b197b2659174b2a381939783a2738273527391738173a0738073a07287a1ba81b7819571a3715371973187319031703132709840)) = box27686_14_gram1234_run0 := by decide +kernel

private def box27686_14_gram1234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1234_run0.bind (run row27686Orientation.signs 12 0xb265b2735273b753b792b562b281973192a0a9803270a940))).map Grid.toRows)
private def box27686_14_gram1234_run32 : Option (Grid 12) := box27686_14_gram1234_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1234_run32_eq : (box27686_14_gram1234_run0.bind (run row27686Orientation.signs 12 0xb265b2735273b753b792b562b281973192a0a9803270a940)) = box27686_14_gram1234_run32 := by decide +kernel

private theorem box27686_14_gram1234_run : box27686_14_gram1232_right.bind (run row27686Orientation.signs 44 0xb265b2735273b753b792b562b281973192a0a9803270a9402130b398b19882a732a7b597b197b2659174b2a381939783a2738273527391738173a0738073a07287a1ba81b7819571a3715371973187319031703132709840) = box27686_14_gram1234_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb265b2735273b753b792b562b281973192a0a9803270a9402130b398b19882a732a7b597b197b2659174b2a381939783a2738273527391738173a0738073a07287a1ba81b7819571a3715371973187319031703132709840 box27686_14_gram1234_run0_eq (box27686_14_gram1234_run32_eq)

def box27686_14_gram1234 : Tree 12 := .close 44 0xb265b2735273b753b792b562b281973192a0a9803270a9402130b398b19882a732a7b597b197b2659174b2a381939783a2738273527391738173a0738073a07287a1ba81b7819571a3715371973187319031703132709840
private theorem box27686_14_gram1234_checked : box27686_14_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1232_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1234_run (by decide +kernel)

def box27686_14_gram1232 : Tree 12 := .split 54 0xb398b198b597b18481939173b781957184719731903184909840b197b18491749783807387a1b78184718731b1848193b18391739174978387a1b7938193b3989174978387a198408193973184a091749783807387a181939174978387a1849381939174978387a175a1a471 3 7 (92883545602738) box27686_14_gram1233 box27686_14_gram1234
private theorem box27686_14_gram1232_checked : box27686_14_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1231_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1232_run box27686_14_gram1232_left_eq box27686_14_gram1232_right_eq box27686_14_gram1233_checked box27686_14_gram1234_checked

private def box27686_14_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1231_right.bind (run row27686Orientation.signs 5 0x76a2a27332a775a1a371))).map Grid.toRows)
private def box27686_14_gram1235_run0 : Option (Grid 12) := box27686_14_gram1235_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1235_run0_eq : (box27686_14_gram1231_right.bind (run row27686Orientation.signs 5 0x76a2a27332a775a1a371)) = box27686_14_gram1235_run0 := by decide +kernel

private theorem box27686_14_gram1235_run : box27686_14_gram1231_right.bind (run row27686Orientation.signs 5 0x76a2a27332a775a1a371) = box27686_14_gram1235_run0 :=
  box27686_14_gram1235_run0_eq

private def box27686_14_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1235_run0 0 0 3 7 (92883545602738) false).map Grid.toRows)
private def box27686_14_gram1235_left : Option (Grid 12) := box27686_14_gram1235_leftRows.map Grid.ofRows
private theorem box27686_14_gram1235_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1235_run0 0 0 3 7 (92883545602738) false = box27686_14_gram1235_left := by decide +kernel

private def box27686_14_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1235_run0 0 0 3 7 (92883545602738) true).map Grid.toRows)
private def box27686_14_gram1235_right : Option (Grid 12) := box27686_14_gram1235_rightRows.map Grid.ofRows
private theorem box27686_14_gram1235_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1235_run0 0 0 3 7 (92883545602738) true = box27686_14_gram1235_right := by decide +kernel

private def box27686_14_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1235_left.bind (run row27686Orientation.signs 32 0x409898b696758621762184a082a0213021a761a58493a27382738073a653635287a19571a051973150314031327032a781935273765391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_14_gram1236_run0 : Option (Grid 12) := box27686_14_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1236_run0_eq : (box27686_14_gram1235_left.bind (run row27686Orientation.signs 32 0x409898b696758621762184a082a0213021a761a58493a27382738073a653635287a19571a051973150314031327032a781935273765391436372a072a3715371437170313270)) = box27686_14_gram1236_run0 := by decide +kernel

private def box27686_14_gram1236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1236_run0.bind (run row27686Orientation.signs 3 0x409898b69675))).map Grid.toRows)
private def box27686_14_gram1236_run32 : Option (Grid 12) := box27686_14_gram1236_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1236_run32_eq : (box27686_14_gram1236_run0.bind (run row27686Orientation.signs 3 0x409898b69675)) = box27686_14_gram1236_run32 := by decide +kernel

private theorem box27686_14_gram1236_run : box27686_14_gram1235_left.bind (run row27686Orientation.signs 35 0x409898b696758621762184a082a0213021a761a58493a27382738073a653635287a19571a051973150314031327032a781935273765391436372a072a3715371437170313270) = box27686_14_gram1236_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x409898b696758621762184a082a0213021a761a58493a27382738073a653635287a19571a051973150314031327032a781935273765391436372a072a3715371437170313270 box27686_14_gram1236_run0_eq (box27686_14_gram1236_run32_eq)

def box27686_14_gram1236 : Tree 12 := .close 35 0x409898b696758621762184a082a0213021a761a58493a27382738073a653635287a19571a051973150314031327032a781935273765391436372a072a3715371437170313270
private theorem box27686_14_gram1236_checked : box27686_14_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1235_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1236_run (by decide +kernel)

private def box27686_14_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1235_right.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1957197418621762184a082a0213021a761a584938193a27382738073a6539143635252a13270213043a732a787a35273a0736372a072a37153717031))).map Grid.toRows)
private def box27686_14_gram1237_run0 : Option (Grid 12) := box27686_14_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1237_run0_eq : (box27686_14_gram1235_right.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1957197418621762184a082a0213021a761a584938193a27382738073a6539143635252a13270213043a732a787a35273a0736372a072a37153717031)) = box27686_14_gram1237_run0 := by decide +kernel

private def box27686_14_gram1237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1237_run0.bind (run row27686Orientation.signs 4 0x409898b696759783))).map Grid.toRows)
private def box27686_14_gram1237_run32 : Option (Grid 12) := box27686_14_gram1237_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1237_run32_eq : (box27686_14_gram1237_run0.bind (run row27686Orientation.signs 4 0x409898b696759783)) = box27686_14_gram1237_run32 := by decide +kernel

private theorem box27686_14_gram1237_run : box27686_14_gram1235_right.bind (run row27686Orientation.signs 36 0x409898b696759783807387a1957197418621762184a082a0213021a761a584938193a27382738073a6539143635252a13270213043a732a787a35273a0736372a072a37153717031) = box27686_14_gram1237_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x409898b696759783807387a1957197418621762184a082a0213021a761a584938193a27382738073a6539143635252a13270213043a732a787a35273a0736372a072a37153717031 box27686_14_gram1237_run0_eq (box27686_14_gram1237_run32_eq)

def box27686_14_gram1237 : Tree 12 := .close 36 0x409898b696759783807387a1957197418621762184a082a0213021a761a584938193a27382738073a6539143635252a13270213043a732a787a35273a0736372a072a37153717031
private theorem box27686_14_gram1237_checked : box27686_14_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1235_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1237_run (by decide +kernel)

def box27686_14_gram1235 : Tree 12 := .split 5 0x76a2a27332a775a1a371 3 7 (92883545602738) box27686_14_gram1236 box27686_14_gram1237
private theorem box27686_14_gram1235_checked : box27686_14_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1231_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1235_run box27686_14_gram1235_left_eq box27686_14_gram1235_right_eq box27686_14_gram1236_checked box27686_14_gram1237_checked

def box27686_14_gram1231 : Tree 12 := .split 15 0x819398a0a940807391434031327043a787a3a073a072a471a37143717031 1 10 (125440880142127) box27686_14_gram1232 box27686_14_gram1235
private theorem box27686_14_gram1231_checked : box27686_14_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1225_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1231_run box27686_14_gram1231_left_eq box27686_14_gram1231_right_eq box27686_14_gram1232_checked box27686_14_gram1235_checked

def box27686_14_gram1225 : Tree 12 := .split 3 0x923043a7a371 1 7 (-55911361029230) box27686_14_gram1226 box27686_14_gram1231
private theorem box27686_14_gram1225_checked : box27686_14_gram1225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1224_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1225_run box27686_14_gram1225_left_eq box27686_14_gram1225_right_eq box27686_14_gram1226_checked box27686_14_gram1231_checked

private def box27686_14_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1224_right.bind (run row27686Orientation.signs 3 0x954192309173))).map Grid.toRows)
private def box27686_14_gram1238_run0 : Option (Grid 12) := box27686_14_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1238_run0_eq : (box27686_14_gram1224_right.bind (run row27686Orientation.signs 3 0x954192309173)) = box27686_14_gram1238_run0 := by decide +kernel

private theorem box27686_14_gram1238_run : box27686_14_gram1224_right.bind (run row27686Orientation.signs 3 0x954192309173) = box27686_14_gram1238_run0 :=
  box27686_14_gram1238_run0_eq

private def box27686_14_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1238_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram1238_left : Option (Grid 12) := box27686_14_gram1238_leftRows.map Grid.ofRows
private theorem box27686_14_gram1238_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1238_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram1238_left := by decide +kernel

private def box27686_14_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1238_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram1238_right : Option (Grid 12) := box27686_14_gram1238_rightRows.map Grid.ofRows
private theorem box27686_14_gram1238_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1238_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram1238_right := by decide +kernel

private def box27686_14_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1238_left.bind (run row27686Orientation.signs 28 0x804384a0804384a0804384a02130804384a03270537170515431403184a743a7a273a073807375a1a471a371637143713271873175317031))).map Grid.toRows)
private def box27686_14_gram1239_run0 : Option (Grid 12) := box27686_14_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1239_run0_eq : (box27686_14_gram1238_left.bind (run row27686Orientation.signs 28 0x804384a0804384a0804384a02130804384a03270537170515431403184a743a7a273a073807375a1a471a371637143713271873175317031)) = box27686_14_gram1239_run0 := by decide +kernel

private theorem box27686_14_gram1239_run : box27686_14_gram1238_left.bind (run row27686Orientation.signs 28 0x804384a0804384a0804384a02130804384a03270537170515431403184a743a7a273a073807375a1a471a371637143713271873175317031) = box27686_14_gram1239_run0 :=
  box27686_14_gram1239_run0_eq

private def box27686_14_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1239_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1239_left : Option (Grid 12) := box27686_14_gram1239_leftRows.map Grid.ofRows
private theorem box27686_14_gram1239_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1239_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1239_left := by decide +kernel

private def box27686_14_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1239_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1239_right : Option (Grid 12) := box27686_14_gram1239_rightRows.map Grid.ofRows
private theorem box27686_14_gram1239_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1239_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1239_right := by decide +kernel

private def box27686_14_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1239_left.bind (run row27686Orientation.signs 32 0x21868675617581938573827387a18741762121a086b996b861a5a08491748193978380737692967287a1a621862184a092a082a08490a980a48098409740213082a7917481939783807391437692615287a14351a05187415031403184a092a084903270984043a7819352735471537143517051403184a0a4908490a980a94043a791749783a073807387a175a154a1a471a371a271a05187a09840))).map Grid.toRows)
private def box27686_14_gram1240_run0 : Option (Grid 12) := box27686_14_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1240_run0_eq : (box27686_14_gram1239_left.bind (run row27686Orientation.signs 32 0x21868675617581938573827387a18741762121a086b996b861a5a08491748193978380737692967287a1a621862184a092a082a08490a980a48098409740213082a7917481939783807391437692615287a14351a05187415031403184a092a084903270984043a7819352735471537143517051403184a0a4908490a980a94043a791749783a073807387a175a154a1a471a371a271a05187a09840)) = box27686_14_gram1240_run0 := by decide +kernel

private def box27686_14_gram1240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1240_run0.bind (run row27686Orientation.signs 32 0x21868675617581938573827387a18741762121a086b996b861a5a08491748193978380737692967287a1a621862184a092a082a08490a980a48098409740213082a7917481939783807391437692615287a14351a051874150314031))).map Grid.toRows)
private def box27686_14_gram1240_run32 : Option (Grid 12) := box27686_14_gram1240_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1240_run32_eq : (box27686_14_gram1240_run0.bind (run row27686Orientation.signs 32 0x21868675617581938573827387a18741762121a086b996b861a5a08491748193978380737692967287a1a621862184a092a082a08490a980a48098409740213082a7917481939783807391437692615287a14351a051874150314031)) = box27686_14_gram1240_run32 := by decide +kernel

private def box27686_14_gram1240_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1240_run32.bind (run row27686Orientation.signs 14 0x21868675617581938573827387a18741762121a086b996b861a5a084))).map Grid.toRows)
private def box27686_14_gram1240_run64 : Option (Grid 12) := box27686_14_gram1240_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1240_run64_eq : (box27686_14_gram1240_run32.bind (run row27686Orientation.signs 14 0x21868675617581938573827387a18741762121a086b996b861a5a084)) = box27686_14_gram1240_run64 := by decide +kernel

private theorem box27686_14_gram1240_run : box27686_14_gram1239_left.bind (run row27686Orientation.signs 78 0x21868675617581938573827387a18741762121a086b996b861a5a08491748193978380737692967287a1a621862184a092a082a08490a980a48098409740213082a7917481939783807391437692615287a14351a05187415031403184a092a084903270984043a7819352735471537143517051403184a0a4908490a980a94043a791749783a073807387a175a154a1a471a371a271a05187a09840) = box27686_14_gram1240_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x21868675617581938573827387a18741762121a086b996b861a5a08491748193978380737692967287a1a621862184a092a082a08490a980a48098409740213082a7917481939783807391437692615287a14351a05187415031403184a092a084903270984043a7819352735471537143517051403184a0a4908490a980a94043a791749783a073807387a175a154a1a471a371a271a05187a09840 box27686_14_gram1240_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x21868675617581938573827387a18741762121a086b996b861a5a08491748193978380737692967287a1a621862184a092a082a08490a980a48098409740213082a7917481939783807391437692615287a14351a051874150314031 box27686_14_gram1240_run32_eq (box27686_14_gram1240_run64_eq))

def box27686_14_gram1240 : Tree 12 := .close 78 0x21868675617581938573827387a18741762121a086b996b861a5a08491748193978380737692967287a1a621862184a092a082a08490a980a48098409740213082a7917481939783807391437692615287a14351a05187415031403184a092a084903270984043a7819352735471537143517051403184a0a4908490a980a94043a791749783a073807387a175a154a1a471a371a271a05187a09840
private theorem box27686_14_gram1240_checked : box27686_14_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1239_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1240_run (by decide +kernel)

private def box27686_14_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1239_right.bind (run row27686Orientation.signs 32 0x856282618541862182a05230213086b996b832a761a596a384938193a6539843914380436352a271a3514351a0515031a621862184a082a03270a9402130632043a781935273a07391438043615254715371a271a4514351705154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0))).map Grid.toRows)
private def box27686_14_gram1241_run0 : Option (Grid 12) := box27686_14_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1241_run0_eq : (box27686_14_gram1239_right.bind (run row27686Orientation.signs 32 0x856282618541862182a05230213086b996b832a761a596a384938193a6539843914380436352a271a3514351a0515031a621862184a082a03270a9402130632043a781935273a07391438043615254715371a271a4514351705154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0)) = box27686_14_gram1241_run0 := by decide +kernel

private def box27686_14_gram1241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1241_run0.bind (run row27686Orientation.signs 32 0x856282618541862182a05230213086b996b832a761a596a384938193a6539843914380436352a271a3514351a0515031a621862184a082a03270a9402130632043a781935273))).map Grid.toRows)
private def box27686_14_gram1241_run32 : Option (Grid 12) := box27686_14_gram1241_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1241_run32_eq : (box27686_14_gram1241_run0.bind (run row27686Orientation.signs 32 0x856282618541862182a05230213086b996b832a761a596a384938193a6539843914380436352a271a3514351a0515031a621862184a082a03270a9402130632043a781935273)) = box27686_14_gram1241_run32 := by decide +kernel

private def box27686_14_gram1241_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1241_run32.bind (run row27686Orientation.signs 3 0x856282618541))).map Grid.toRows)
private def box27686_14_gram1241_run64 : Option (Grid 12) := box27686_14_gram1241_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1241_run64_eq : (box27686_14_gram1241_run32.bind (run row27686Orientation.signs 3 0x856282618541)) = box27686_14_gram1241_run64 := by decide +kernel

private theorem box27686_14_gram1241_run : box27686_14_gram1239_right.bind (run row27686Orientation.signs 67 0x856282618541862182a05230213086b996b832a761a596a384938193a6539843914380436352a271a3514351a0515031a621862184a082a03270a9402130632043a781935273a07391438043615254715371a271a4514351705154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0) = box27686_14_gram1241_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x856282618541862182a05230213086b996b832a761a596a384938193a6539843914380436352a271a3514351a0515031a621862184a082a03270a9402130632043a781935273a07391438043615254715371a271a4514351705154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0 box27686_14_gram1241_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x856282618541862182a05230213086b996b832a761a596a384938193a6539843914380436352a271a3514351a0515031a621862184a082a03270a9402130632043a781935273 box27686_14_gram1241_run32_eq (box27686_14_gram1241_run64_eq))

def box27686_14_gram1241 : Tree 12 := .close 67 0x856282618541862182a05230213086b996b832a761a596a384938193a6539843914380436352a271a3514351a0515031a621862184a082a03270a9402130632043a781935273a07391438043615254715371a271a4514351705154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0
private theorem box27686_14_gram1241_checked : box27686_14_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1239_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1241_run (by decide +kernel)

def box27686_14_gram1239 : Tree 12 := .split 28 0x804384a0804384a0804384a02130804384a03270537170515431403184a743a7a273a073807375a1a471a371637143713271873175317031 1 10 (125440880142127) box27686_14_gram1240 box27686_14_gram1241
private theorem box27686_14_gram1239_checked : box27686_14_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1238_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1239_run box27686_14_gram1239_left_eq box27686_14_gram1239_right_eq box27686_14_gram1240_checked box27686_14_gram1241_checked

private def box27686_14_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1238_right.bind (run row27686Orientation.signs 8 0x4031327043a732a7a2738073a3717031))).map Grid.toRows)
private def box27686_14_gram1242_run0 : Option (Grid 12) := box27686_14_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1242_run0_eq : (box27686_14_gram1238_right.bind (run row27686Orientation.signs 8 0x4031327043a732a7a2738073a3717031)) = box27686_14_gram1242_run0 := by decide +kernel

private theorem box27686_14_gram1242_run : box27686_14_gram1238_right.bind (run row27686Orientation.signs 8 0x4031327043a732a7a2738073a3717031) = box27686_14_gram1242_run0 :=
  box27686_14_gram1242_run0_eq

private def box27686_14_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1242_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1242_left : Option (Grid 12) := box27686_14_gram1242_leftRows.map Grid.ofRows
private theorem box27686_14_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1242_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1242_left := by decide +kernel

private def box27686_14_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1242_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1242_right : Option (Grid 12) := box27686_14_gram1242_rightRows.map Grid.ofRows
private theorem box27686_14_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1242_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1242_right := by decide +kernel

private def box27686_14_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1242_left.bind (run row27686Orientation.signs 16 0xa271213087a1327081939143705198a0a94043a787a3a07375a154a1a471a051))).map Grid.toRows)
private def box27686_14_gram1243_run0 : Option (Grid 12) := box27686_14_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1243_run0_eq : (box27686_14_gram1242_left.bind (run row27686Orientation.signs 16 0xa271213087a1327081939143705198a0a94043a787a3a07375a154a1a471a051)) = box27686_14_gram1243_run0 := by decide +kernel

private theorem box27686_14_gram1243_run : box27686_14_gram1242_left.bind (run row27686Orientation.signs 16 0xa271213087a1327081939143705198a0a94043a787a3a07375a154a1a471a051) = box27686_14_gram1243_run0 :=
  box27686_14_gram1243_run0_eq

private def box27686_14_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1243_run0 0 0 3 7 (104849346322504) false).map Grid.toRows)
private def box27686_14_gram1243_left : Option (Grid 12) := box27686_14_gram1243_leftRows.map Grid.ofRows
private theorem box27686_14_gram1243_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1243_run0 0 0 3 7 (104849346322504) false = box27686_14_gram1243_left := by decide +kernel

private def box27686_14_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1243_run0 0 0 3 7 (104849346322504) true).map Grid.toRows)
private def box27686_14_gram1243_right : Option (Grid 12) := box27686_14_gram1243_rightRows.map Grid.ofRows
private theorem box27686_14_gram1243_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1243_run0 0 0 3 7 (104849346322504) true = box27686_14_gram1243_right := by decide +kernel

private def box27686_14_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1243_left.bind (run row27686Orientation.signs 32 0x218661758621762186b996b861a5827398437692967287a19741a621862184a092a082a0a980984021308193978382738073914390437692615287a152a1a2719741403184a092a03270213043a732a784938193a9835273a0739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_14_gram1244_run0 : Option (Grid 12) := box27686_14_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1244_run0_eq : (box27686_14_gram1243_left.bind (run row27686Orientation.signs 32 0x218661758621762186b996b861a5827398437692967287a19741a621862184a092a082a0a980984021308193978382738073914390437692615287a152a1a2719741403184a092a03270213043a732a784938193a9835273a0739143a072a3715371437170313270)) = box27686_14_gram1244_run0 := by decide +kernel

private def box27686_14_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1244_run0.bind (run row27686Orientation.signs 20 0x218661758621762186b996b861a5827398437692967287a19741a621862184a092a082a0a9809840))).map Grid.toRows)
private def box27686_14_gram1244_run32 : Option (Grid 12) := box27686_14_gram1244_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1244_run32_eq : (box27686_14_gram1244_run0.bind (run row27686Orientation.signs 20 0x218661758621762186b996b861a5827398437692967287a19741a621862184a092a082a0a9809840)) = box27686_14_gram1244_run32 := by decide +kernel

private theorem box27686_14_gram1244_run : box27686_14_gram1243_left.bind (run row27686Orientation.signs 52 0x218661758621762186b996b861a5827398437692967287a19741a621862184a092a082a0a980984021308193978382738073914390437692615287a152a1a2719741403184a092a03270213043a732a784938193a9835273a0739143a072a3715371437170313270) = box27686_14_gram1244_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x218661758621762186b996b861a5827398437692967287a19741a621862184a092a082a0a980984021308193978382738073914390437692615287a152a1a2719741403184a092a03270213043a732a784938193a9835273a0739143a072a3715371437170313270 box27686_14_gram1244_run0_eq (box27686_14_gram1244_run32_eq)

def box27686_14_gram1244 : Tree 12 := .close 52 0x218661758621762186b996b861a5827398437692967287a19741a621862184a092a082a0a980984021308193978382738073914390437692615287a152a1a2719741403184a092a03270213043a732a784938193a9835273a0739143a072a3715371437170313270
private theorem box27686_14_gram1244_checked : box27686_14_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1243_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1244_run (by decide +kernel)

private def box27686_14_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1243_right.bind (run row27686Orientation.signs 32 0x98b696758675978386738573984387a1762184a081939753954391438043769296726372615252a154319231403184a092a0a9803270213043a732a787a397835273a073807397537653954363729571a3716371537197317031))).map Grid.toRows)
private def box27686_14_gram1245_run0 : Option (Grid 12) := box27686_14_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1245_run0_eq : (box27686_14_gram1243_right.bind (run row27686Orientation.signs 32 0x98b696758675978386738573984387a1762184a081939753954391438043769296726372615252a154319231403184a092a0a9803270213043a732a787a397835273a073807397537653954363729571a3716371537197317031)) = box27686_14_gram1245_run0 := by decide +kernel

private def box27686_14_gram1245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1245_run0.bind (run row27686Orientation.signs 13 0x98b696758675978386738573984387a1762184a0819397539543))).map Grid.toRows)
private def box27686_14_gram1245_run32 : Option (Grid 12) := box27686_14_gram1245_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1245_run32_eq : (box27686_14_gram1245_run0.bind (run row27686Orientation.signs 13 0x98b696758675978386738573984387a1762184a0819397539543)) = box27686_14_gram1245_run32 := by decide +kernel

private theorem box27686_14_gram1245_run : box27686_14_gram1243_right.bind (run row27686Orientation.signs 45 0x98b696758675978386738573984387a1762184a081939753954391438043769296726372615252a154319231403184a092a0a9803270213043a732a787a397835273a073807397537653954363729571a3716371537197317031) = box27686_14_gram1245_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b696758675978386738573984387a1762184a081939753954391438043769296726372615252a154319231403184a092a0a9803270213043a732a787a397835273a073807397537653954363729571a3716371537197317031 box27686_14_gram1245_run0_eq (box27686_14_gram1245_run32_eq)

def box27686_14_gram1245 : Tree 12 := .close 45 0x98b696758675978386738573984387a1762184a081939753954391438043769296726372615252a154319231403184a092a0a9803270213043a732a787a397835273a073807397537653954363729571a3716371537197317031
private theorem box27686_14_gram1245_checked : box27686_14_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1243_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1245_run (by decide +kernel)

def box27686_14_gram1243 : Tree 12 := .split 16 0xa271213087a1327081939143705198a0a94043a787a3a07375a154a1a471a051 3 7 (104849346322504) box27686_14_gram1244 box27686_14_gram1245
private theorem box27686_14_gram1243_checked : box27686_14_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1242_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1243_run box27686_14_gram1243_left_eq box27686_14_gram1243_right_eq box27686_14_gram1244_checked box27686_14_gram1245_checked

private def box27686_14_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1242_right.bind (run row27686Orientation.signs 32 0x96b898b6967598a3a9839753a372a2718621762182a0a940984095402130321021a761a5807370a29571a271a0515031a62184a02130321021a78493807397539143a072615252a154715371a2715271705198a0a940213043a732a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_14_gram1246_run0 : Option (Grid 12) := box27686_14_gram1246_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1246_run0_eq : (box27686_14_gram1242_right.bind (run row27686Orientation.signs 32 0x96b898b6967598a3a9839753a372a2718621762182a0a940984095402130321021a761a5807370a29571a271a0515031a62184a02130321021a78493807397539143a072615252a154715371a2715271705198a0a940213043a732a787a3a07375a1a471a371)) = box27686_14_gram1246_run0 := by decide +kernel

private def box27686_14_gram1246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1246_run0.bind (run row27686Orientation.signs 19 0x96b898b6967598a3a9839753a372a2718621762182a0a940984095402130321021a761a58073))).map Grid.toRows)
private def box27686_14_gram1246_run32 : Option (Grid 12) := box27686_14_gram1246_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1246_run32_eq : (box27686_14_gram1246_run0.bind (run row27686Orientation.signs 19 0x96b898b6967598a3a9839753a372a2718621762182a0a940984095402130321021a761a58073)) = box27686_14_gram1246_run32 := by decide +kernel

private theorem box27686_14_gram1246_run : box27686_14_gram1242_right.bind (run row27686Orientation.signs 51 0x96b898b6967598a3a9839753a372a2718621762182a0a940984095402130321021a761a5807370a29571a271a0515031a62184a02130321021a78493807397539143a072615252a154715371a2715271705198a0a940213043a732a787a3a07375a1a471a371) = box27686_14_gram1246_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x96b898b6967598a3a9839753a372a2718621762182a0a940984095402130321021a761a5807370a29571a271a0515031a62184a02130321021a78493807397539143a072615252a154715371a2715271705198a0a940213043a732a787a3a07375a1a471a371 box27686_14_gram1246_run0_eq (box27686_14_gram1246_run32_eq)

def box27686_14_gram1246 : Tree 12 := .close 51 0x96b898b6967598a3a9839753a372a2718621762182a0a940984095402130321021a761a5807370a29571a271a0515031a62184a02130321021a78493807397539143a072615252a154715371a2715271705198a0a940213043a732a787a3a07375a1a471a371
private theorem box27686_14_gram1246_checked : box27686_14_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1242_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1246_run (by decide +kernel)

def box27686_14_gram1242 : Tree 12 := .split 8 0x4031327043a732a7a2738073a3717031 1 10 (125440880142127) box27686_14_gram1243 box27686_14_gram1246
private theorem box27686_14_gram1242_checked : box27686_14_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1238_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1242_run box27686_14_gram1242_left_eq box27686_14_gram1242_right_eq box27686_14_gram1243_checked box27686_14_gram1246_checked

def box27686_14_gram1238 : Tree 12 := .split 3 0x954192309173 1 7 (-55911361029230) box27686_14_gram1239 box27686_14_gram1242
private theorem box27686_14_gram1238_checked : box27686_14_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1224_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1238_run box27686_14_gram1238_left_eq box27686_14_gram1238_right_eq box27686_14_gram1239_checked box27686_14_gram1242_checked

def box27686_14_gram1224 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (98866445962621) box27686_14_gram1225 box27686_14_gram1238
theorem box27686_14_gram1224_checked : box27686_14_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1223_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1224_run box27686_14_gram1224_left_eq box27686_14_gram1224_right_eq box27686_14_gram1225_checked box27686_14_gram1238_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
