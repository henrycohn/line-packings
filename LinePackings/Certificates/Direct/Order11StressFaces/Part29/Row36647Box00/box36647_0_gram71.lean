module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_0_gram71_run : box36647_0_gram49_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram49_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram49_right

private def box36647_0_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram49_right 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram71_left : Option (Grid 11) := box36647_0_gram71_leftRows.map Grid.ofRows
private theorem box36647_0_gram71_left_eq : splitChild? row36647Orientation.signs box36647_0_gram49_right 0 0 4 6 (-142622073275568) false = box36647_0_gram71_left := by decide +kernel

private def box36647_0_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram49_right 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram71_right : Option (Grid 11) := box36647_0_gram71_rightRows.map Grid.ofRows
private theorem box36647_0_gram71_right_eq : splitChild? row36647Orientation.signs box36647_0_gram49_right 0 0 4 6 (-142622073275568) true = box36647_0_gram71_right := by decide +kernel

private def box36647_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram71_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_0_gram72_run0 : Option (Grid 11) := box36647_0_gram72_run0Rows.map Grid.ofRows
private theorem box36647_0_gram72_run0_eq : (box36647_0_gram71_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_0_gram72_run0 := by decide +kernel

private theorem box36647_0_gram72_run : box36647_0_gram71_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_0_gram72_run0 :=
  box36647_0_gram72_run0_eq

private def box36647_0_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram72_run0 0 0 4 5 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram72_left : Option (Grid 11) := box36647_0_gram72_leftRows.map Grid.ofRows
private theorem box36647_0_gram72_left_eq : splitChild? row36647Orientation.signs box36647_0_gram72_run0 0 0 4 5 (64583784694397) false = box36647_0_gram72_left := by decide +kernel

private def box36647_0_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram72_run0 0 0 4 5 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram72_right : Option (Grid 11) := box36647_0_gram72_rightRows.map Grid.ofRows
private theorem box36647_0_gram72_right_eq : splitChild? row36647Orientation.signs box36647_0_gram72_run0 0 0 4 5 (64583784694397) true = box36647_0_gram72_right := by decide +kernel

private theorem box36647_0_gram73_run : box36647_0_gram72_left.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram72_left :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram72_left

private def box36647_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram72_left 0 0 5 6 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram73_left : Option (Grid 11) := box36647_0_gram73_leftRows.map Grid.ofRows
private theorem box36647_0_gram73_left_eq : splitChild? row36647Orientation.signs box36647_0_gram72_left 0 0 5 6 (116609310415177) false = box36647_0_gram73_left := by decide +kernel

private def box36647_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram72_left 0 0 5 6 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram73_right : Option (Grid 11) := box36647_0_gram73_rightRows.map Grid.ofRows
private theorem box36647_0_gram73_right_eq : splitChild? row36647Orientation.signs box36647_0_gram72_left 0 0 5 6 (116609310415177) true = box36647_0_gram73_right := by decide +kernel

private def box36647_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram73_left.bind (run row36647Orientation.signs 2 0x9154a265))).map Grid.toRows)
private def box36647_0_gram74_run0 : Option (Grid 11) := box36647_0_gram74_run0Rows.map Grid.ofRows
private theorem box36647_0_gram74_run0_eq : (box36647_0_gram73_left.bind (run row36647Orientation.signs 2 0x9154a265)) = box36647_0_gram74_run0 := by decide +kernel

private theorem box36647_0_gram74_run : box36647_0_gram73_left.bind (run row36647Orientation.signs 2 0x9154a265) = box36647_0_gram74_run0 :=
  box36647_0_gram74_run0_eq

private def box36647_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram74_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram74_left : Option (Grid 11) := box36647_0_gram74_leftRows.map Grid.ofRows
private theorem box36647_0_gram74_left_eq : splitChild? row36647Orientation.signs box36647_0_gram74_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram74_left := by decide +kernel

private def box36647_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram74_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram74_right : Option (Grid 11) := box36647_0_gram74_rightRows.map Grid.ofRows
private theorem box36647_0_gram74_right_eq : splitChild? row36647Orientation.signs box36647_0_gram74_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram74_right := by decide +kernel

private def box36647_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram74_left.bind (run row36647Orientation.signs 8 0x546165416154546264526152654242a6a46521546452425142a621a6a46561949154a4969564))).map Grid.toRows)
private def box36647_0_gram75_run0 : Option (Grid 11) := box36647_0_gram75_run0Rows.map Grid.ofRows
private theorem box36647_0_gram75_run0_eq : (box36647_0_gram74_left.bind (run row36647Orientation.signs 8 0x546165416154546264526152654242a6a46521546452425142a621a6a46561949154a4969564)) = box36647_0_gram75_run0 := by decide +kernel

private def box36647_0_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram75_run0.bind (run row36647Orientation.signs 8 0x546165416154546264526152654242a6a46521546452))).map Grid.toRows)
private def box36647_0_gram75_run8 : Option (Grid 11) := box36647_0_gram75_run8Rows.map Grid.ofRows
private theorem box36647_0_gram75_run8_eq : (box36647_0_gram75_run0.bind (run row36647Orientation.signs 8 0x546165416154546264526152654242a6a46521546452)) = box36647_0_gram75_run8 := by decide +kernel

private def box36647_0_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram75_run8.bind (run row36647Orientation.signs 3 0x546165416154))).map Grid.toRows)
private def box36647_0_gram75_run16 : Option (Grid 11) := box36647_0_gram75_run16Rows.map Grid.ofRows
private theorem box36647_0_gram75_run16_eq : (box36647_0_gram75_run8.bind (run row36647Orientation.signs 3 0x546165416154)) = box36647_0_gram75_run16 := by decide +kernel

private theorem box36647_0_gram75_run : box36647_0_gram74_left.bind (run row36647Orientation.signs 19 0x546165416154546264526152654242a6a46521546452425142a621a6a46561949154a4969564) = box36647_0_gram75_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x546165416154546264526152654242a6a46521546452425142a621a6a46561949154a4969564 box36647_0_gram75_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x546165416154546264526152654242a6a46521546452 box36647_0_gram75_run8_eq (box36647_0_gram75_run16_eq))

def box36647_0_gram75 : Tree 11 := .close 19 0x546165416154546264526152654242a6a46521546452425142a621a6a46561949154a4969564
private theorem box36647_0_gram75_checked : box36647_0_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram74_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram75_run (by decide +kernel)

private def box36647_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram74_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194))).map Grid.toRows)
private def box36647_0_gram76_run0 : Option (Grid 11) := box36647_0_gram76_run0Rows.map Grid.ofRows
private theorem box36647_0_gram76_run0_eq : (box36647_0_gram74_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194)) = box36647_0_gram76_run0 := by decide +kernel

private theorem box36647_0_gram76_run : box36647_0_gram74_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194) = box36647_0_gram76_run0 :=
  box36647_0_gram76_run0_eq

def box36647_0_gram76 : Tree 11 := .close 6 0x6542425142a621a6a4656194
private theorem box36647_0_gram76_checked : box36647_0_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram74_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram76_run (by decide +kernel)

def box36647_0_gram74 : Tree 11 := .split 2 0x9154a265 4 6 (-168634836135958) box36647_0_gram75 box36647_0_gram76
private theorem box36647_0_gram74_checked : box36647_0_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram73_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram74_run box36647_0_gram74_left_eq box36647_0_gram74_right_eq box36647_0_gram75_checked box36647_0_gram76_checked

private def box36647_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram73_right.bind (run row36647Orientation.signs 7 0x6152a052927621a5a26550627652))).map Grid.toRows)
private def box36647_0_gram77_run0 : Option (Grid 11) := box36647_0_gram77_run0Rows.map Grid.ofRows
private theorem box36647_0_gram77_run0_eq : (box36647_0_gram73_right.bind (run row36647Orientation.signs 7 0x6152a052927621a5a26550627652)) = box36647_0_gram77_run0 := by decide +kernel

private theorem box36647_0_gram77_run : box36647_0_gram73_right.bind (run row36647Orientation.signs 7 0x6152a052927621a5a26550627652) = box36647_0_gram77_run0 :=
  box36647_0_gram77_run0_eq

private def box36647_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram77_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram77_left : Option (Grid 11) := box36647_0_gram77_leftRows.map Grid.ofRows
private theorem box36647_0_gram77_left_eq : splitChild? row36647Orientation.signs box36647_0_gram77_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram77_left := by decide +kernel

private def box36647_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram77_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram77_right : Option (Grid 11) := box36647_0_gram77_rightRows.map Grid.ofRows
private theorem box36647_0_gram77_right_eq : splitChild? row36647Orientation.signs box36647_0_gram77_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram77_right := by decide +kernel

private def box36647_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram77_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694))).map Grid.toRows)
private def box36647_0_gram78_run0 : Option (Grid 11) := box36647_0_gram78_run0Rows.map Grid.ofRows
private theorem box36647_0_gram78_run0_eq : (box36647_0_gram77_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694)) = box36647_0_gram78_run0 := by decide +kernel

private theorem box36647_0_gram78_run : box36647_0_gram77_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694) = box36647_0_gram78_run0 :=
  box36647_0_gram78_run0_eq

private def box36647_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram78_run0 0 0 4 5 (51577403264202) false).map Grid.toRows)
private def box36647_0_gram78_left : Option (Grid 11) := box36647_0_gram78_leftRows.map Grid.ofRows
private theorem box36647_0_gram78_left_eq : splitChild? row36647Orientation.signs box36647_0_gram78_run0 0 0 4 5 (51577403264202) false = box36647_0_gram78_left := by decide +kernel

private def box36647_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram78_run0 0 0 4 5 (51577403264202) true).map Grid.toRows)
private def box36647_0_gram78_right : Option (Grid 11) := box36647_0_gram78_rightRows.map Grid.ofRows
private theorem box36647_0_gram78_right_eq : splitChild? row36647Orientation.signs box36647_0_gram78_run0 0 0 4 5 (51577403264202) true = box36647_0_gram78_right := by decide +kernel

private def box36647_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram78_left.bind (run row36647Orientation.signs 8 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541502185a681a686942154a45264526152425121a642656194915442a6a4659564))).map Grid.toRows)
private def box36647_0_gram79_run0 : Option (Grid 11) := box36647_0_gram79_run0Rows.map Grid.ofRows
private theorem box36647_0_gram79_run0_eq : (box36647_0_gram78_left.bind (run row36647Orientation.signs 8 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541502185a681a686942154a45264526152425121a642656194915442a6a4659564)) = box36647_0_gram79_run0 := by decide +kernel

private def box36647_0_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram79_run0.bind (run row36647Orientation.signs 8 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541502185a681a686942154a45264526152))).map Grid.toRows)
private def box36647_0_gram79_run8 : Option (Grid 11) := box36647_0_gram79_run8Rows.map Grid.ofRows
private theorem box36647_0_gram79_run8_eq : (box36647_0_gram79_run0.bind (run row36647Orientation.signs 8 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541502185a681a686942154a45264526152)) = box36647_0_gram79_run8 := by decide +kernel

private def box36647_0_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram79_run8.bind (run row36647Orientation.signs 8 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541))).map Grid.toRows)
private def box36647_0_gram79_run16 : Option (Grid 11) := box36647_0_gram79_run16Rows.map Grid.ofRows
private theorem box36647_0_gram79_run16_eq : (box36647_0_gram79_run8.bind (run row36647Orientation.signs 8 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541)) = box36647_0_gram79_run16 := by decide +kernel

private def box36647_0_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram79_run16.bind (run row36647Orientation.signs 8 0x5042504140a84085a084508440818041a02185a686a58154))).map Grid.toRows)
private def box36647_0_gram79_run24 : Option (Grid 11) := box36647_0_gram79_run24Rows.map Grid.ofRows
private theorem box36647_0_gram79_run24_eq : (box36647_0_gram79_run16.bind (run row36647Orientation.signs 8 0x5042504140a84085a084508440818041a02185a686a58154)) = box36647_0_gram79_run24 := by decide +kernel

private def box36647_0_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram79_run24.bind (run row36647Orientation.signs 4 0x5042504140a84085))).map Grid.toRows)
private def box36647_0_gram79_run32 : Option (Grid 11) := box36647_0_gram79_run32Rows.map Grid.ofRows
private theorem box36647_0_gram79_run32_eq : (box36647_0_gram79_run24.bind (run row36647Orientation.signs 4 0x5042504140a84085)) = box36647_0_gram79_run32 := by decide +kernel

private theorem box36647_0_gram79_run : box36647_0_gram78_left.bind (run row36647Orientation.signs 36 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541502185a681a686942154a45264526152425121a642656194915442a6a4659564) = box36647_0_gram79_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541502185a681a686942154a45264526152425121a642656194915442a6a4659564 box36647_0_gram79_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541502185a681a686942154a45264526152 box36647_0_gram79_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541 box36647_0_gram79_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x5042504140a84085a084508440818041a02185a686a58154 box36647_0_gram79_run24_eq (box36647_0_gram79_run32_eq))))

def box36647_0_gram79 : Tree 11 := .close 36 0x5042504140a84085a084508440818041a02185a686a58154854185a681a686a5a465615240518541502185a681a686942154a45264526152425121a642656194915442a6a4659564
private theorem box36647_0_gram79_checked : box36647_0_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram78_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram79_run (by decide +kernel)

private def box36647_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram78_right.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251854181a921a985a642656152a96121a94296615292a1a96121a6619491549564))).map Grid.toRows)
private def box36647_0_gram80_run0 : Option (Grid 11) := box36647_0_gram80_run0Rows.map Grid.ofRows
private theorem box36647_0_gram80_run0_eq : (box36647_0_gram78_right.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251854181a921a985a642656152a96121a94296615292a1a96121a6619491549564)) = box36647_0_gram80_run0 := by decide +kernel

private def box36647_0_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run0.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251854181a921a985a642656152a96121a9))).map Grid.toRows)
private def box36647_0_gram80_run8 : Option (Grid 11) := box36647_0_gram80_run8Rows.map Grid.ofRows
private theorem box36647_0_gram80_run8_eq : (box36647_0_gram80_run0.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251854181a921a985a642656152a96121a9)) = box36647_0_gram80_run8 := by decide +kernel

private def box36647_0_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run8.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251))).map Grid.toRows)
private def box36647_0_gram80_run16 : Option (Grid 11) := box36647_0_gram80_run16Rows.map Grid.ofRows
private theorem box36647_0_gram80_run16_eq : (box36647_0_gram80_run8.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251)) = box36647_0_gram80_run16 := by decide +kernel

private def box36647_0_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run16.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a586948154645261524251))).map Grid.toRows)
private def box36647_0_gram80_run24 : Option (Grid 11) := box36647_0_gram80_run24Rows.map Grid.ofRows
private theorem box36647_0_gram80_run24_eq : (box36647_0_gram80_run16.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a586948154645261524251)) = box36647_0_gram80_run24 := by decide +kernel

private def box36647_0_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run24.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961))).map Grid.toRows)
private def box36647_0_gram80_run32 : Option (Grid 11) := box36647_0_gram80_run32Rows.map Grid.ofRows
private theorem box36647_0_gram80_run32_eq : (box36647_0_gram80_run24.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961)) = box36647_0_gram80_run32 := by decide +kernel

private def box36647_0_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run32.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a9615061))).map Grid.toRows)
private def box36647_0_gram80_run40 : Option (Grid 11) := box36647_0_gram80_run40Rows.map Grid.ofRows
private theorem box36647_0_gram80_run40_eq : (box36647_0_gram80_run32.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a9615061)) = box36647_0_gram80_run40 := by decide +kernel

private def box36647_0_gram80_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run40.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a58065))).map Grid.toRows)
private def box36647_0_gram80_run48 : Option (Grid 11) := box36647_0_gram80_run48Rows.map Grid.ofRows
private theorem box36647_0_gram80_run48_eq : (box36647_0_gram80_run40.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a58065)) = box36647_0_gram80_run48 := by decide +kernel

private def box36647_0_gram80_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run48.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a56184))).map Grid.toRows)
private def box36647_0_gram80_run56 : Option (Grid 11) := box36647_0_gram80_run56Rows.map Grid.ofRows
private theorem box36647_0_gram80_run56_eq : (box36647_0_gram80_run48.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a56184)) = box36647_0_gram80_run56 := by decide +kernel

private def box36647_0_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run56.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a58694618491548154))).map Grid.toRows)
private def box36647_0_gram80_run64 : Option (Grid 11) := box36647_0_gram80_run64Rows.map Grid.ofRows
private theorem box36647_0_gram80_run64_eq : (box36647_0_gram80_run56.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a58694618491548154)) = box36647_0_gram80_run64 := by decide +kernel

private def box36647_0_gram80_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run64.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961))).map Grid.toRows)
private def box36647_0_gram80_run72 : Option (Grid 11) := box36647_0_gram80_run72Rows.map Grid.ofRows
private theorem box36647_0_gram80_run72_eq : (box36647_0_gram80_run64.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961)) = box36647_0_gram80_run72 := by decide +kernel

private def box36647_0_gram80_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run72.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a586946184))).map Grid.toRows)
private def box36647_0_gram80_run80 : Option (Grid 11) := box36647_0_gram80_run80Rows.map Grid.ofRows
private theorem box36647_0_gram80_run80_eq : (box36647_0_gram80_run72.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a586946184)) = box36647_0_gram80_run80 := by decide +kernel

private def box36647_0_gram80_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run80.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452))).map Grid.toRows)
private def box36647_0_gram80_run88 : Option (Grid 11) := box36647_0_gram80_run88Rows.map Grid.ofRows
private theorem box36647_0_gram80_run88_eq : (box36647_0_gram80_run80.bind (run row36647Orientation.signs 8 0x85a6429686a58694618491548154215495626452)) = box36647_0_gram80_run88 := by decide +kernel

private def box36647_0_gram80_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_run88.bind (run row36647Orientation.signs 2 0x85a64296))).map Grid.toRows)
private def box36647_0_gram80_run96 : Option (Grid 11) := box36647_0_gram80_run96Rows.map Grid.ofRows
private theorem box36647_0_gram80_run96_eq : (box36647_0_gram80_run88.bind (run row36647Orientation.signs 2 0x85a64296)) = box36647_0_gram80_run96 := by decide +kernel

private theorem box36647_0_gram80_run : box36647_0_gram78_right.bind (run row36647Orientation.signs 98 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251854181a921a985a642656152a96121a94296615292a1a96121a6619491549564) = box36647_0_gram80_run96 :=
  run_from_eq row36647Orientation.signs 8 90 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251854181a921a985a642656152a96121a94296615292a1a96121a6619491549564 box36647_0_gram80_run0_eq (run_from_eq row36647Orientation.signs 8 82 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251854181a921a985a642656152a96121a9 box36647_0_gram80_run8_eq (run_from_eq row36647Orientation.signs 8 74 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251 box36647_0_gram80_run16_eq (run_from_eq row36647Orientation.signs 8 66 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a586948154645261524251 box36647_0_gram80_run24_eq (run_from_eq row36647Orientation.signs 8 58 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961 box36647_0_gram80_run32_eq (run_from_eq row36647Orientation.signs 8 50 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a9615061 box36647_0_gram80_run40_eq (run_from_eq row36647Orientation.signs 8 42 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a58065 box36647_0_gram80_run48_eq (run_from_eq row36647Orientation.signs 8 34 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a56184 box36647_0_gram80_run56_eq (run_from_eq row36647Orientation.signs 8 26 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a58694618491548154 box36647_0_gram80_run64_eq (run_from_eq row36647Orientation.signs 8 18 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961 box36647_0_gram80_run72_eq (run_from_eq row36647Orientation.signs 8 10 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a586946184 box36647_0_gram80_run80_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6429686a58694618491548154215495626452 box36647_0_gram80_run88_eq (box36647_0_gram80_run96_eq))))))))))))

private def box36647_0_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram80_run96 0 0 5 6 (129615691845372) false).map Grid.toRows)
private def box36647_0_gram80_left : Option (Grid 11) := box36647_0_gram80_leftRows.map Grid.ofRows
private theorem box36647_0_gram80_left_eq : splitChild? row36647Orientation.signs box36647_0_gram80_run96 0 0 5 6 (129615691845372) false = box36647_0_gram80_left := by decide +kernel

private def box36647_0_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram80_run96 0 0 5 6 (129615691845372) true).map Grid.toRows)
private def box36647_0_gram80_right : Option (Grid 11) := box36647_0_gram80_rightRows.map Grid.ofRows
private theorem box36647_0_gram80_right_eq : splitChild? row36647Orientation.signs box36647_0_gram80_run96 0 0 5 6 (129615691845372) true = box36647_0_gram80_right := by decide +kernel

private def box36647_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_left.bind (run row36647Orientation.signs 8 0x86418610819686a59164615464526152))).map Grid.toRows)
private def box36647_0_gram81_run0 : Option (Grid 11) := box36647_0_gram81_run0Rows.map Grid.ofRows
private theorem box36647_0_gram81_run0_eq : (box36647_0_gram80_left.bind (run row36647Orientation.signs 8 0x86418610819686a59164615464526152)) = box36647_0_gram81_run0 := by decide +kernel

private theorem box36647_0_gram81_run : box36647_0_gram80_left.bind (run row36647Orientation.signs 8 0x86418610819686a59164615464526152) = box36647_0_gram81_run0 :=
  box36647_0_gram81_run0_eq

def box36647_0_gram81 : Tree 11 := .close 8 0x86418610819686a59164615464526152
private theorem box36647_0_gram81_checked : box36647_0_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram80_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram81_run (by decide +kernel)

private def box36647_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram80_right.bind (run row36647Orientation.signs 8 0x542040a842969286508686a56085a465a065806598649254956286526452605292a14081a9615061405150218210))).map Grid.toRows)
private def box36647_0_gram82_run0 : Option (Grid 11) := box36647_0_gram82_run0Rows.map Grid.ofRows
private theorem box36647_0_gram82_run0_eq : (box36647_0_gram80_right.bind (run row36647Orientation.signs 8 0x542040a842969286508686a56085a465a065806598649254956286526452605292a14081a9615061405150218210)) = box36647_0_gram82_run0 := by decide +kernel

private def box36647_0_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram82_run0.bind (run row36647Orientation.signs 8 0x542040a842969286508686a56085a465a065806598649254956286526452))).map Grid.toRows)
private def box36647_0_gram82_run8 : Option (Grid 11) := box36647_0_gram82_run8Rows.map Grid.ofRows
private theorem box36647_0_gram82_run8_eq : (box36647_0_gram82_run0.bind (run row36647Orientation.signs 8 0x542040a842969286508686a56085a465a065806598649254956286526452)) = box36647_0_gram82_run8 := by decide +kernel

private def box36647_0_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram82_run8.bind (run row36647Orientation.signs 7 0x542040a842969286508686a56085))).map Grid.toRows)
private def box36647_0_gram82_run16 : Option (Grid 11) := box36647_0_gram82_run16Rows.map Grid.ofRows
private theorem box36647_0_gram82_run16_eq : (box36647_0_gram82_run8.bind (run row36647Orientation.signs 7 0x542040a842969286508686a56085)) = box36647_0_gram82_run16 := by decide +kernel

private theorem box36647_0_gram82_run : box36647_0_gram80_right.bind (run row36647Orientation.signs 23 0x542040a842969286508686a56085a465a065806598649254956286526452605292a14081a9615061405150218210) = box36647_0_gram82_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x542040a842969286508686a56085a465a065806598649254956286526452605292a14081a9615061405150218210 box36647_0_gram82_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x542040a842969286508686a56085a465a065806598649254956286526452 box36647_0_gram82_run8_eq (box36647_0_gram82_run16_eq))

def box36647_0_gram82 : Tree 11 := .close 23 0x542040a842969286508686a56085a465a065806598649254956286526452605292a14081a9615061405150218210
private theorem box36647_0_gram82_checked : box36647_0_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram80_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram82_run (by decide +kernel)

def box36647_0_gram80 : Tree 11 := .split 98 0x85a6429686a58694618491548154215495626452615292a1806185a6429686a58694618491548154215495626452605292a1a961506185a6429686a586946184915481549562645292a1a96185a6429686a5618491548154956292a1a96185a686a580656184915481549562605292a1a961506185a686a5618491548154956292a1a961854185a686a5869481546452615242518541502181a985a686a52154a9614251854181a921a985a642656152a96121a94296615292a1a96121a6619491549564 5 6 (129615691845372) box36647_0_gram81 box36647_0_gram82
private theorem box36647_0_gram80_checked : box36647_0_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram78_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram80_run box36647_0_gram80_left_eq box36647_0_gram80_right_eq box36647_0_gram81_checked box36647_0_gram82_checked

def box36647_0_gram78 : Tree 11 := .split 4 0xa9649864a4968694 4 5 (51577403264202) box36647_0_gram79 box36647_0_gram80
private theorem box36647_0_gram78_checked : box36647_0_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram77_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram78_run box36647_0_gram78_left_eq box36647_0_gram78_right_eq box36647_0_gram79_checked box36647_0_gram80_checked

private def box36647_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram77_right.bind (run row36647Orientation.signs 4 0x65424251426542a6))).map Grid.toRows)
private def box36647_0_gram83_run0 : Option (Grid 11) := box36647_0_gram83_run0Rows.map Grid.ofRows
private theorem box36647_0_gram83_run0_eq : (box36647_0_gram77_right.bind (run row36647Orientation.signs 4 0x65424251426542a6)) = box36647_0_gram83_run0 := by decide +kernel

private theorem box36647_0_gram83_run : box36647_0_gram77_right.bind (run row36647Orientation.signs 4 0x65424251426542a6) = box36647_0_gram83_run0 :=
  box36647_0_gram83_run0_eq

def box36647_0_gram83 : Tree 11 := .close 4 0x65424251426542a6
private theorem box36647_0_gram83_checked : box36647_0_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram77_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram83_run (by decide +kernel)

def box36647_0_gram77 : Tree 11 := .split 7 0x6152a052927621a5a26550627652 4 6 (-168634836135958) box36647_0_gram78 box36647_0_gram83
private theorem box36647_0_gram77_checked : box36647_0_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram73_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram77_run box36647_0_gram77_left_eq box36647_0_gram77_right_eq box36647_0_gram78_checked box36647_0_gram83_checked

def box36647_0_gram73 : Tree 11 := .split 0 0x0 5 6 (116609310415177) box36647_0_gram74 box36647_0_gram77
private theorem box36647_0_gram73_checked : box36647_0_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram72_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram73_run box36647_0_gram73_left_eq box36647_0_gram73_right_eq box36647_0_gram74_checked box36647_0_gram77_checked

private theorem box36647_0_gram84_run : box36647_0_gram72_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram72_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram72_right

private def box36647_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram72_right 0 0 5 6 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram84_left : Option (Grid 11) := box36647_0_gram84_leftRows.map Grid.ofRows
private theorem box36647_0_gram84_left_eq : splitChild? row36647Orientation.signs box36647_0_gram72_right 0 0 5 6 (116609310415177) false = box36647_0_gram84_left := by decide +kernel

private def box36647_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram72_right 0 0 5 6 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram84_right : Option (Grid 11) := box36647_0_gram84_rightRows.map Grid.ofRows
private theorem box36647_0_gram84_right_eq : splitChild? row36647Orientation.signs box36647_0_gram72_right 0 0 5 6 (116609310415177) true = box36647_0_gram84_right := by decide +kernel

private def box36647_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram84_left.bind (run row36647Orientation.signs 3 0x425121a5a265))).map Grid.toRows)
private def box36647_0_gram85_run0 : Option (Grid 11) := box36647_0_gram85_run0Rows.map Grid.ofRows
private theorem box36647_0_gram85_run0_eq : (box36647_0_gram84_left.bind (run row36647Orientation.signs 3 0x425121a5a265)) = box36647_0_gram85_run0 := by decide +kernel

private theorem box36647_0_gram85_run : box36647_0_gram84_left.bind (run row36647Orientation.signs 3 0x425121a5a265) = box36647_0_gram85_run0 :=
  box36647_0_gram85_run0_eq

private def box36647_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram85_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram85_left : Option (Grid 11) := box36647_0_gram85_leftRows.map Grid.ofRows
private theorem box36647_0_gram85_left_eq : splitChild? row36647Orientation.signs box36647_0_gram85_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram85_left := by decide +kernel

private def box36647_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram85_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram85_right : Option (Grid 11) := box36647_0_gram85_rightRows.map Grid.ofRows
private theorem box36647_0_gram85_right_eq : splitChild? row36647Orientation.signs box36647_0_gram85_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram85_right := by decide +kernel

private def box36647_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram85_left.bind (run row36647Orientation.signs 6 0x986485a642a6a49686949564))).map Grid.toRows)
private def box36647_0_gram86_run0 : Option (Grid 11) := box36647_0_gram86_run0Rows.map Grid.ofRows
private theorem box36647_0_gram86_run0_eq : (box36647_0_gram85_left.bind (run row36647Orientation.signs 6 0x986485a642a6a49686949564)) = box36647_0_gram86_run0 := by decide +kernel

private theorem box36647_0_gram86_run : box36647_0_gram85_left.bind (run row36647Orientation.signs 6 0x986485a642a6a49686949564) = box36647_0_gram86_run0 :=
  box36647_0_gram86_run0_eq

private def box36647_0_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram86_run0 0 0 4 5 (77590166124592) false).map Grid.toRows)
private def box36647_0_gram86_left : Option (Grid 11) := box36647_0_gram86_leftRows.map Grid.ofRows
private theorem box36647_0_gram86_left_eq : splitChild? row36647Orientation.signs box36647_0_gram86_run0 0 0 4 5 (77590166124592) false = box36647_0_gram86_left := by decide +kernel

private def box36647_0_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram86_run0 0 0 4 5 (77590166124592) true).map Grid.toRows)
private def box36647_0_gram86_right : Option (Grid 11) := box36647_0_gram86_rightRows.map Grid.ofRows
private theorem box36647_0_gram86_right_eq : splitChild? row36647Orientation.signs box36647_0_gram86_run0 0 0 4 5 (77590166124592) true = box36647_0_gram86_right := by decide +kernel

private def box36647_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram86_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a62154a452425121a6a465426561949154))).map Grid.toRows)
private def box36647_0_gram87_run0 : Option (Grid 11) := box36647_0_gram87_run0Rows.map Grid.ofRows
private theorem box36647_0_gram87_run0_eq : (box36647_0_gram86_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a62154a452425121a6a465426561949154)) = box36647_0_gram87_run0 := by decide +kernel

private def box36647_0_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram87_run0.bind (run row36647Orientation.signs 7 0x61545462645261526542425142a6))).map Grid.toRows)
private def box36647_0_gram87_run8 : Option (Grid 11) := box36647_0_gram87_run8Rows.map Grid.ofRows
private theorem box36647_0_gram87_run8_eq : (box36647_0_gram87_run0.bind (run row36647Orientation.signs 7 0x61545462645261526542425142a6)) = box36647_0_gram87_run8 := by decide +kernel

private theorem box36647_0_gram87_run : box36647_0_gram86_left.bind (run row36647Orientation.signs 15 0x61545462645261526542425142a62154a452425121a6a465426561949154) = box36647_0_gram87_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x61545462645261526542425142a62154a452425121a6a465426561949154 box36647_0_gram87_run0_eq (box36647_0_gram87_run8_eq)

def box36647_0_gram87 : Tree 11 := .close 15 0x61545462645261526542425142a62154a452425121a6a465426561949154
private theorem box36647_0_gram87_checked : box36647_0_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram86_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram87_run (by decide +kernel)

private def box36647_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram86_right.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a96142518541312081a9716521546152a961425121a66194a9649154615221a66194956491547154))).map Grid.toRows)
private def box36647_0_gram88_run0 : Option (Grid 11) := box36647_0_gram88_run0Rows.map Grid.ofRows
private theorem box36647_0_gram88_run0_eq : (box36647_0_gram86_right.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a96142518541312081a9716521546152a961425121a66194a9649154615221a66194956491547154)) = box36647_0_gram88_run0 := by decide +kernel

private def box36647_0_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram88_run0.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a96142518541312081a9716521546152a961425121a66194))).map Grid.toRows)
private def box36647_0_gram88_run8 : Option (Grid 11) := box36647_0_gram88_run8Rows.map Grid.ofRows
private theorem box36647_0_gram88_run8_eq : (box36647_0_gram88_run0.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a96142518541312081a9716521546152a961425121a66194)) = box36647_0_gram88_run8 := by decide +kernel

private def box36647_0_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram88_run8.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a961425185413120))).map Grid.toRows)
private def box36647_0_gram88_run16 : Option (Grid 11) := box36647_0_gram88_run16Rows.map Grid.ofRows
private theorem box36647_0_gram88_run16_eq : (box36647_0_gram88_run8.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a961425185413120)) = box36647_0_gram88_run16 := by decide +kernel

private def box36647_0_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram88_run16.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a561848542854131203210))).map Grid.toRows)
private def box36647_0_gram88_run24 : Option (Grid 11) := box36647_0_gram88_run24Rows.map Grid.ofRows
private theorem box36647_0_gram88_run24_eq : (box36647_0_gram88_run16.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a561848542854131203210)) = box36647_0_gram88_run24 := by decide +kernel

private def box36647_0_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram88_run24.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542))).map Grid.toRows)
private def box36647_0_gram88_run32 : Option (Grid 11) := box36647_0_gram88_run32Rows.map Grid.ofRows
private theorem box36647_0_gram88_run32_eq : (box36647_0_gram88_run24.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542)) = box36647_0_gram88_run32 := by decide +kernel

private def box36647_0_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram88_run32.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a1659154615485429561))).map Grid.toRows)
private def box36647_0_gram88_run40 : Option (Grid 11) := box36647_0_gram88_run40Rows.map Grid.ofRows
private theorem box36647_0_gram88_run40_eq : (box36647_0_gram88_run32.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a1659154615485429561)) = box36647_0_gram88_run40 := by decide +kernel

private def box36647_0_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram88_run40.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120))).map Grid.toRows)
private def box36647_0_gram88_run48 : Option (Grid 11) := box36647_0_gram88_run48Rows.map Grid.ofRows
private theorem box36647_0_gram88_run48_eq : (box36647_0_gram88_run40.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120)) = box36647_0_gram88_run48 := by decide +kernel

private def box36647_0_gram88_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram88_run48.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a5))).map Grid.toRows)
private def box36647_0_gram88_run56 : Option (Grid 11) := box36647_0_gram88_run56Rows.map Grid.ofRows
private theorem box36647_0_gram88_run56_eq : (box36647_0_gram88_run48.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a5)) = box36647_0_gram88_run56 := by decide +kernel

private def box36647_0_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram88_run56.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861))).map Grid.toRows)
private def box36647_0_gram88_run64 : Option (Grid 11) := box36647_0_gram88_run64Rows.map Grid.ofRows
private theorem box36647_0_gram88_run64_eq : (box36647_0_gram88_run56.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861)) = box36647_0_gram88_run64 := by decide +kernel

private def box36647_0_gram88_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram88_run64.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154))).map Grid.toRows)
private def box36647_0_gram88_run72 : Option (Grid 11) := box36647_0_gram88_run72Rows.map Grid.ofRows
private theorem box36647_0_gram88_run72_eq : (box36647_0_gram88_run64.bind (run row36647Orientation.signs 8 0x5231312032105397329731979186927686a576a57195216561849154)) = box36647_0_gram88_run72 := by decide +kernel

private def box36647_0_gram88_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram88_run72.bind (run row36647Orientation.signs 6 0x523131203210539732973197))).map Grid.toRows)
private def box36647_0_gram88_run80 : Option (Grid 11) := box36647_0_gram88_run80Rows.map Grid.ofRows
private theorem box36647_0_gram88_run80_eq : (box36647_0_gram88_run72.bind (run row36647Orientation.signs 6 0x523131203210539732973197)) = box36647_0_gram88_run80 := by decide +kernel

private theorem box36647_0_gram88_run : box36647_0_gram86_right.bind (run row36647Orientation.signs 86 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a96142518541312081a9716521546152a961425121a66194a9649154615221a66194956491547154) = box36647_0_gram88_run80 :=
  run_from_eq row36647Orientation.signs 8 78 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a96142518541312081a9716521546152a961425121a66194a9649154615221a66194956491547154 box36647_0_gram88_run0_eq (run_from_eq row36647Orientation.signs 8 70 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a96142518541312081a9716521546152a961425121a66194 box36647_0_gram88_run8_eq (run_from_eq row36647Orientation.signs 8 62 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a961425185413120 box36647_0_gram88_run16_eq (run_from_eq row36647Orientation.signs 8 54 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a561848542854131203210 box36647_0_gram88_run24_eq (run_from_eq row36647Orientation.signs 8 46 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542 box36647_0_gram88_run32_eq (run_from_eq row36647Orientation.signs 8 38 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a1659154615485429561 box36647_0_gram88_run40_eq (run_from_eq row36647Orientation.signs 8 30 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120 box36647_0_gram88_run48_eq (run_from_eq row36647Orientation.signs 8 22 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a5 box36647_0_gram88_run56_eq (run_from_eq row36647Orientation.signs 8 14 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861 box36647_0_gram88_run64_eq (run_from_eq row36647Orientation.signs 8 6 0x5231312032105397329731979186927686a576a57195216561849154 box36647_0_gram88_run72_eq (box36647_0_gram88_run80_eq))))))))))

def box36647_0_gram88 : Tree 11 := .close 86 0x5231312032105397329731979186927686a576a57195216561849154956293a192a1a79186917691a9619861956185413120321081a99186927686a59864916491548542a961956176513120321086a582a5a16591546154854295613120321082a521656184915481548542956182a686a56184854285413120321081a982a686a56152a96142518541312081a9716521546152a961425121a66194a9649154615221a66194956491547154
private theorem box36647_0_gram88_checked : box36647_0_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram86_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram88_run (by decide +kernel)

def box36647_0_gram86 : Tree 11 := .split 6 0x986485a642a6a49686949564 4 5 (77590166124592) box36647_0_gram87 box36647_0_gram88
private theorem box36647_0_gram86_checked : box36647_0_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram85_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram86_run box36647_0_gram86_left_eq box36647_0_gram86_right_eq box36647_0_gram87_checked box36647_0_gram88_checked

private def box36647_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram85_right.bind (run row36647Orientation.signs 8 0x425142a621a661949154a45242a6a4659564))).map Grid.toRows)
private def box36647_0_gram89_run0 : Option (Grid 11) := box36647_0_gram89_run0Rows.map Grid.ofRows
private theorem box36647_0_gram89_run0_eq : (box36647_0_gram85_right.bind (run row36647Orientation.signs 8 0x425142a621a661949154a45242a6a4659564)) = box36647_0_gram89_run0 := by decide +kernel

private def box36647_0_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram89_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_0_gram89_run8 : Option (Grid 11) := box36647_0_gram89_run8Rows.map Grid.ofRows
private theorem box36647_0_gram89_run8_eq : (box36647_0_gram89_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_0_gram89_run8 := by decide +kernel

private theorem box36647_0_gram89_run : box36647_0_gram85_right.bind (run row36647Orientation.signs 9 0x425142a621a661949154a45242a6a4659564) = box36647_0_gram89_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425142a621a661949154a45242a6a4659564 box36647_0_gram89_run0_eq (box36647_0_gram89_run8_eq)

def box36647_0_gram89 : Tree 11 := .close 9 0x425142a621a661949154a45242a6a4659564
private theorem box36647_0_gram89_checked : box36647_0_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram85_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram89_run (by decide +kernel)

def box36647_0_gram85 : Tree 11 := .split 3 0x425121a5a265 4 6 (-168634836135958) box36647_0_gram86 box36647_0_gram89
private theorem box36647_0_gram85_checked : box36647_0_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram84_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram85_run box36647_0_gram85_left_eq box36647_0_gram85_right_eq box36647_0_gram86_checked box36647_0_gram89_checked

private def box36647_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram84_right.bind (run row36647Orientation.signs 5 0x4251927621a5a2657652))).map Grid.toRows)
private def box36647_0_gram90_run0 : Option (Grid 11) := box36647_0_gram90_run0Rows.map Grid.ofRows
private theorem box36647_0_gram90_run0_eq : (box36647_0_gram84_right.bind (run row36647Orientation.signs 5 0x4251927621a5a2657652)) = box36647_0_gram90_run0 := by decide +kernel

private theorem box36647_0_gram90_run : box36647_0_gram84_right.bind (run row36647Orientation.signs 5 0x4251927621a5a2657652) = box36647_0_gram90_run0 :=
  box36647_0_gram90_run0_eq

private def box36647_0_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram90_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram90_left : Option (Grid 11) := box36647_0_gram90_leftRows.map Grid.ofRows
private theorem box36647_0_gram90_left_eq : splitChild? row36647Orientation.signs box36647_0_gram90_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram90_left := by decide +kernel

private def box36647_0_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram90_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram90_right : Option (Grid 11) := box36647_0_gram90_rightRows.map Grid.ofRows
private theorem box36647_0_gram90_right_eq : splitChild? row36647Orientation.signs box36647_0_gram90_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram90_right := by decide +kernel

private def box36647_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram90_left.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1a9649864915482a6a49686949564))).map Grid.toRows)
private def box36647_0_gram91_run0 : Option (Grid 11) := box36647_0_gram91_run0Rows.map Grid.ofRows
private theorem box36647_0_gram91_run0_eq : (box36647_0_gram90_left.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1a9649864915482a6a49686949564)) = box36647_0_gram91_run0 := by decide +kernel

private def box36647_0_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram91_run0.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a4524296))).map Grid.toRows)
private def box36647_0_gram91_run8 : Option (Grid 11) := box36647_0_gram91_run8Rows.map Grid.ofRows
private theorem box36647_0_gram91_run8_eq : (box36647_0_gram91_run0.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a4524296)) = box36647_0_gram91_run8 := by decide +kernel

private def box36647_0_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram91_run8.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296))).map Grid.toRows)
private def box36647_0_gram91_run16 : Option (Grid 11) := box36647_0_gram91_run16Rows.map Grid.ofRows
private theorem box36647_0_gram91_run16_eq : (box36647_0_gram91_run8.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296)) = box36647_0_gram91_run16 := by decide +kernel

private def box36647_0_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram91_run16.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a14251))).map Grid.toRows)
private def box36647_0_gram91_run24 : Option (Grid 11) := box36647_0_gram91_run24Rows.map Grid.ofRows
private theorem box36647_0_gram91_run24_eq : (box36647_0_gram91_run16.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a14251)) = box36647_0_gram91_run24 := by decide +kernel

private def box36647_0_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram91_run24.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a14251))).map Grid.toRows)
private def box36647_0_gram91_run32 : Option (Grid 11) := box36647_0_gram91_run32Rows.map Grid.ofRows
private theorem box36647_0_gram91_run32_eq : (box36647_0_gram91_run24.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a14251)) = box36647_0_gram91_run32 := by decide +kernel

private def box36647_0_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram91_run32.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1))).map Grid.toRows)
private def box36647_0_gram91_run40 : Option (Grid 11) := box36647_0_gram91_run40Rows.map Grid.ofRows
private theorem box36647_0_gram91_run40_eq : (box36647_0_gram91_run32.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1)) = box36647_0_gram91_run40 := by decide +kernel

private def box36647_0_gram91_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram91_run40.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1))).map Grid.toRows)
private def box36647_0_gram91_run48 : Option (Grid 11) := box36647_0_gram91_run48Rows.map Grid.ofRows
private theorem box36647_0_gram91_run48_eq : (box36647_0_gram91_run40.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1)) = box36647_0_gram91_run48 := by decide +kernel

private def box36647_0_gram91_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram91_run48.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1))).map Grid.toRows)
private def box36647_0_gram91_run56 : Option (Grid 11) := box36647_0_gram91_run56Rows.map Grid.ofRows
private theorem box36647_0_gram91_run56_eq : (box36647_0_gram91_run48.bind (run row36647Orientation.signs 8 0x81a921a94296a96491549562a45292a19154956292a1)) = box36647_0_gram91_run56 := by decide +kernel

private def box36647_0_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram91_run56.bind (run row36647Orientation.signs 3 0x81a921a94296))).map Grid.toRows)
private def box36647_0_gram91_run64 : Option (Grid 11) := box36647_0_gram91_run64Rows.map Grid.ofRows
private theorem box36647_0_gram91_run64_eq : (box36647_0_gram91_run56.bind (run row36647Orientation.signs 3 0x81a921a94296)) = box36647_0_gram91_run64 := by decide +kernel

private theorem box36647_0_gram91_run : box36647_0_gram90_left.bind (run row36647Orientation.signs 67 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1a9649864915482a6a49686949564) = box36647_0_gram91_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1a9649864915482a6a49686949564 box36647_0_gram91_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a4524296 box36647_0_gram91_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296 box36647_0_gram91_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a14251 box36647_0_gram91_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a14251 box36647_0_gram91_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1 box36647_0_gram91_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1 box36647_0_gram91_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x81a921a94296a96491549562a45292a19154956292a1 box36647_0_gram91_run56_eq (box36647_0_gram91_run64_eq))))))))

private def box36647_0_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram91_run64 0 0 4 5 (77590166124592) false).map Grid.toRows)
private def box36647_0_gram91_left : Option (Grid 11) := box36647_0_gram91_leftRows.map Grid.ofRows
private theorem box36647_0_gram91_left_eq : splitChild? row36647Orientation.signs box36647_0_gram91_run64 0 0 4 5 (77590166124592) false = box36647_0_gram91_left := by decide +kernel

private def box36647_0_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram91_run64 0 0 4 5 (77590166124592) true).map Grid.toRows)
private def box36647_0_gram91_right : Option (Grid 11) := box36647_0_gram91_rightRows.map Grid.ofRows
private theorem box36647_0_gram91_right_eq : splitChild? row36647Orientation.signs box36647_0_gram91_run64 0 0 4 5 (77590166124592) true = box36647_0_gram91_right := by decide +kernel

private def box36647_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram91_left.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a6915421549562615292a1a961425121a9429661849154615292a181a921a9a96495649154a4524251))).map Grid.toRows)
private def box36647_0_gram92_run0 : Option (Grid 11) := box36647_0_gram92_run0Rows.map Grid.ofRows
private theorem box36647_0_gram92_run0_eq : (box36647_0_gram91_left.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a6915421549562615292a1a961425121a9429661849154615292a181a921a9a96495649154a4524251)) = box36647_0_gram92_run0 := by decide +kernel

private def box36647_0_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram92_run0.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a6915421549562615292a1a961425121a94296618491546152))).map Grid.toRows)
private def box36647_0_gram92_run8 : Option (Grid 11) := box36647_0_gram92_run8Rows.map Grid.ofRows
private theorem box36647_0_gram92_run8_eq : (box36647_0_gram92_run0.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a6915421549562615292a1a961425121a94296618491546152)) = box36647_0_gram92_run8 := by decide +kernel

private def box36647_0_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram92_run8.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a69154215495626152))).map Grid.toRows)
private def box36647_0_gram92_run16 : Option (Grid 11) := box36647_0_gram92_run16Rows.map Grid.ofRows
private theorem box36647_0_gram92_run16_eq : (box36647_0_gram92_run8.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a69154215495626152)) = box36647_0_gram92_run16 := by decide +kernel

private def box36647_0_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram92_run16.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a961))).map Grid.toRows)
private def box36647_0_gram92_run24 : Option (Grid 11) := box36647_0_gram92_run24Rows.map Grid.ofRows
private theorem box36647_0_gram92_run24_eq : (box36647_0_gram92_run16.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a961)) = box36647_0_gram92_run24 := by decide +kernel

private def box36647_0_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram92_run24.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6))).map Grid.toRows)
private def box36647_0_gram92_run32 : Option (Grid 11) := box36647_0_gram92_run32Rows.map Grid.ofRows
private theorem box36647_0_gram92_run32_eq : (box36647_0_gram92_run24.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6)) = box36647_0_gram92_run32 := by decide +kernel

private def box36647_0_gram92_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram92_run32.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154))).map Grid.toRows)
private def box36647_0_gram92_run40 : Option (Grid 11) := box36647_0_gram92_run40Rows.map Grid.ofRows
private theorem box36647_0_gram92_run40_eq : (box36647_0_gram92_run32.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154)) = box36647_0_gram92_run40 := by decide +kernel

private def box36647_0_gram92_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram92_run40.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051))).map Grid.toRows)
private def box36647_0_gram92_run48 : Option (Grid 11) := box36647_0_gram92_run48Rows.map Grid.ofRows
private theorem box36647_0_gram92_run48_eq : (box36647_0_gram92_run40.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051)) = box36647_0_gram92_run48 := by decide +kernel

private def box36647_0_gram92_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram92_run48.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a58065926491649854915476929562))).map Grid.toRows)
private def box36647_0_gram92_run56 : Option (Grid 11) := box36647_0_gram92_run56Rows.map Grid.ofRows
private theorem box36647_0_gram92_run56_eq : (box36647_0_gram92_run48.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a982964296927686a58065926491649854915476929562)) = box36647_0_gram92_run56 := by decide +kernel

private def box36647_0_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram92_run56.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a9829642969276))).map Grid.toRows)
private def box36647_0_gram92_run64 : Option (Grid 11) := box36647_0_gram92_run64Rows.map Grid.ofRows
private theorem box36647_0_gram92_run64_eq : (box36647_0_gram92_run56.bind (run row36647Orientation.signs 8 0x84626452864265428691821081a9829642969276)) = box36647_0_gram92_run64 := by decide +kernel

private def box36647_0_gram92_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram92_run64.bind (run row36647Orientation.signs 2 0x84626452))).map Grid.toRows)
private def box36647_0_gram92_run72 : Option (Grid 11) := box36647_0_gram92_run72Rows.map Grid.ofRows
private theorem box36647_0_gram92_run72_eq : (box36647_0_gram92_run64.bind (run row36647Orientation.signs 2 0x84626452)) = box36647_0_gram92_run72 := by decide +kernel

private theorem box36647_0_gram92_run : box36647_0_gram91_left.bind (run row36647Orientation.signs 74 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a6915421549562615292a1a961425121a9429661849154615292a181a921a9a96495649154a4524251) = box36647_0_gram92_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a6915421549562615292a1a961425121a9429661849154615292a181a921a9a96495649154a4524251 box36647_0_gram92_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a6915421549562615292a1a961425121a94296618491546152 box36647_0_gram92_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a69154215495626152 box36647_0_gram92_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a961 box36647_0_gram92_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6 box36647_0_gram92_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154 box36647_0_gram92_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051 box36647_0_gram92_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x84626452864265428691821081a982964296927686a58065926491649854915476929562 box36647_0_gram92_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x84626452864265428691821081a9829642969276 box36647_0_gram92_run64_eq (box36647_0_gram92_run72_eq)))))))))

def box36647_0_gram92 : Tree 11 := .close 74 0x84626452864265428691821081a982964296927686a580659264916498549154769295626452615260529542504292a1a9614051502185a9429686a56184985491548154215495629542854292a1a961854182a6429686a5915481549562615292a1a9614251854181a985a6915421549562615292a1a961425121a9429661849154615292a181a921a9a96495649154a4524251
private theorem box36647_0_gram92_checked : box36647_0_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram91_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram92_run (by decide +kernel)

private def box36647_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram91_right.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152854292a1a9614251854181a921a942966184a96491549562a452615292a14251))).map Grid.toRows)
private def box36647_0_gram93_run0 : Option (Grid 11) := box36647_0_gram93_run0Rows.map Grid.ofRows
private theorem box36647_0_gram93_run0_eq : (box36647_0_gram91_right.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152854292a1a9614251854181a921a942966184a96491549562a452615292a14251)) = box36647_0_gram93_run0 := by decide +kernel

private def box36647_0_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram93_run0.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152854292a1a9614251854181a921a94296))).map Grid.toRows)
private def box36647_0_gram93_run8 : Option (Grid 11) := box36647_0_gram93_run8Rows.map Grid.ofRows
private theorem box36647_0_gram93_run8_eq : (box36647_0_gram93_run0.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152854292a1a9614251854181a921a94296)) = box36647_0_gram93_run8 := by decide +kernel

private def box36647_0_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram93_run8.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152))).map Grid.toRows)
private def box36647_0_gram93_run16 : Option (Grid 11) := box36647_0_gram93_run16Rows.map Grid.ofRows
private theorem box36647_0_gram93_run16_eq : (box36647_0_gram93_run8.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152)) = box36647_0_gram93_run16 := by decide +kernel

private def box36647_0_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram93_run16.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a4))).map Grid.toRows)
private def box36647_0_gram93_run24 : Option (Grid 11) := box36647_0_gram93_run24Rows.map Grid.ofRows
private theorem box36647_0_gram93_run24_eq : (box36647_0_gram93_run16.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a4)) = box36647_0_gram93_run24 := by decide +kernel

private def box36647_0_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram93_run24.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a96142514051))).map Grid.toRows)
private def box36647_0_gram93_run32 : Option (Grid 11) := box36647_0_gram93_run32Rows.map Grid.ofRows
private theorem box36647_0_gram93_run32_eq : (box36647_0_gram93_run24.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a96142514051)) = box36647_0_gram93_run32 := by decide +kernel

private def box36647_0_gram93_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram93_run32.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152))).map Grid.toRows)
private def box36647_0_gram93_run40 : Option (Grid 11) := box36647_0_gram93_run40Rows.map Grid.ofRows
private theorem box36647_0_gram93_run40_eq : (box36647_0_gram93_run32.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152)) = box36647_0_gram93_run40 := by decide +kernel

private def box36647_0_gram93_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram93_run40.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a580656184))).map Grid.toRows)
private def box36647_0_gram93_run48 : Option (Grid 11) := box36647_0_gram93_run48Rows.map Grid.ofRows
private theorem box36647_0_gram93_run48_eq : (box36647_0_gram93_run40.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a580656184)) = box36647_0_gram93_run48 := by decide +kernel

private def box36647_0_gram93_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram93_run48.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a961))).map Grid.toRows)
private def box36647_0_gram93_run56 : Option (Grid 11) := box36647_0_gram93_run56Rows.map Grid.ofRows
private theorem box36647_0_gram93_run56_eq : (box36647_0_gram93_run48.bind (run row36647Orientation.signs 8 0xa08380738792a392809270929382908290629842a04260814081a961)) = box36647_0_gram93_run56 := by decide +kernel

private def box36647_0_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram93_run56.bind (run row36647Orientation.signs 6 0xa08380738792a39280927092))).map Grid.toRows)
private def box36647_0_gram93_run64 : Option (Grid 11) := box36647_0_gram93_run64Rows.map Grid.ofRows
private theorem box36647_0_gram93_run64_eq : (box36647_0_gram93_run56.bind (run row36647Orientation.signs 6 0xa08380738792a39280927092)) = box36647_0_gram93_run64 := by decide +kernel

private theorem box36647_0_gram93_run : box36647_0_gram91_right.bind (run row36647Orientation.signs 70 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152854292a1a9614251854181a921a942966184a96491549562a452615292a14251) = box36647_0_gram93_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152854292a1a9614251854181a921a942966184a96491549562a452615292a14251 box36647_0_gram93_run0_eq (run_from_eq row36647Orientation.signs 8 54 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152854292a1a9614251854181a921a94296 box36647_0_gram93_run8_eq (run_from_eq row36647Orientation.signs 8 46 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152 box36647_0_gram93_run16_eq (run_from_eq row36647Orientation.signs 8 38 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a4 box36647_0_gram93_run24_eq (run_from_eq row36647Orientation.signs 8 30 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a96142514051 box36647_0_gram93_run32_eq (run_from_eq row36647Orientation.signs 8 22 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152 box36647_0_gram93_run40_eq (run_from_eq row36647Orientation.signs 8 14 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a580656184 box36647_0_gram93_run48_eq (run_from_eq row36647Orientation.signs 8 6 0xa08380738792a392809270929382908290629842a04260814081a961 box36647_0_gram93_run56_eq (box36647_0_gram93_run64_eq))))))))

def box36647_0_gram93 : Tree 11 := .close 70 0xa08380738792a392809270929382908290629842a04260814081a9613210829642968196928686a58065618492649854865482549154815495626152a05260528542504292a1a9614251405185415021312081a982a6429686a592a46184a9648654915421549562a4526152854292a1a9614251854181a921a942966184a96491549562a452615292a14251
private theorem box36647_0_gram93_checked : box36647_0_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram91_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram93_run (by decide +kernel)

def box36647_0_gram91 : Tree 11 := .split 67 0x81a921a94296a96491549562a45292a19154956292a1425121a94296a96491549562a45292a1425121a94296a96491549562a45292a1425121a9a96491549562a45292a1425121a94296a96491549562a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1a9649864915482a6a49686949564 4 5 (77590166124592) box36647_0_gram92 box36647_0_gram93
private theorem box36647_0_gram91_checked : box36647_0_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram90_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram91_run box36647_0_gram91_left_eq box36647_0_gram91_right_eq box36647_0_gram92_checked box36647_0_gram93_checked

private def box36647_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram90_right.bind (run row36647Orientation.signs 8 0xa964a452429692a1a964a452429692a19154a9649564))).map Grid.toRows)
private def box36647_0_gram94_run0 : Option (Grid 11) := box36647_0_gram94_run0Rows.map Grid.ofRows
private theorem box36647_0_gram94_run0_eq : (box36647_0_gram90_right.bind (run row36647Orientation.signs 8 0xa964a452429692a1a964a452429692a19154a9649564)) = box36647_0_gram94_run0 := by decide +kernel

private def box36647_0_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram94_run0.bind (run row36647Orientation.signs 3 0xa964a4524296))).map Grid.toRows)
private def box36647_0_gram94_run8 : Option (Grid 11) := box36647_0_gram94_run8Rows.map Grid.ofRows
private theorem box36647_0_gram94_run8_eq : (box36647_0_gram94_run0.bind (run row36647Orientation.signs 3 0xa964a4524296)) = box36647_0_gram94_run8 := by decide +kernel

private theorem box36647_0_gram94_run : box36647_0_gram90_right.bind (run row36647Orientation.signs 11 0xa964a452429692a1a964a452429692a19154a9649564) = box36647_0_gram94_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa964a452429692a1a964a452429692a19154a9649564 box36647_0_gram94_run0_eq (box36647_0_gram94_run8_eq)

private def box36647_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram94_run8 0 0 4 5 (77590166124592) false).map Grid.toRows)
private def box36647_0_gram94_left : Option (Grid 11) := box36647_0_gram94_leftRows.map Grid.ofRows
private theorem box36647_0_gram94_left_eq : splitChild? row36647Orientation.signs box36647_0_gram94_run8 0 0 4 5 (77590166124592) false = box36647_0_gram94_left := by decide +kernel

private def box36647_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram94_run8 0 0 4 5 (77590166124592) true).map Grid.toRows)
private def box36647_0_gram94_right : Option (Grid 11) := box36647_0_gram94_rightRows.map Grid.ofRows
private theorem box36647_0_gram94_right_eq : splitChild? row36647Orientation.signs box36647_0_gram94_run8 0 0 4 5 (77590166124592) true = box36647_0_gram94_right := by decide +kernel

private def box36647_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram94_left.bind (run row36647Orientation.signs 3 0x654242514265))).map Grid.toRows)
private def box36647_0_gram95_run0 : Option (Grid 11) := box36647_0_gram95_run0Rows.map Grid.ofRows
private theorem box36647_0_gram95_run0_eq : (box36647_0_gram94_left.bind (run row36647Orientation.signs 3 0x654242514265)) = box36647_0_gram95_run0 := by decide +kernel

private theorem box36647_0_gram95_run : box36647_0_gram94_left.bind (run row36647Orientation.signs 3 0x654242514265) = box36647_0_gram95_run0 :=
  box36647_0_gram95_run0_eq

def box36647_0_gram95 : Tree 11 := .close 3 0x654242514265
private theorem box36647_0_gram95_checked : box36647_0_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram94_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram95_run (by decide +kernel)

private def box36647_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram94_right.bind (run row36647Orientation.signs 8 0x4296927692a47694a96474a2a462425121a94296a9649154a45292a14251))).map Grid.toRows)
private def box36647_0_gram96_run0 : Option (Grid 11) := box36647_0_gram96_run0Rows.map Grid.ofRows
private theorem box36647_0_gram96_run0_eq : (box36647_0_gram94_right.bind (run row36647Orientation.signs 8 0x4296927692a47694a96474a2a462425121a94296a9649154a45292a14251)) = box36647_0_gram96_run0 := by decide +kernel

private def box36647_0_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram96_run0.bind (run row36647Orientation.signs 7 0x4296927692a47694a96474a2a462))).map Grid.toRows)
private def box36647_0_gram96_run8 : Option (Grid 11) := box36647_0_gram96_run8Rows.map Grid.ofRows
private theorem box36647_0_gram96_run8_eq : (box36647_0_gram96_run0.bind (run row36647Orientation.signs 7 0x4296927692a47694a96474a2a462)) = box36647_0_gram96_run8 := by decide +kernel

private theorem box36647_0_gram96_run : box36647_0_gram94_right.bind (run row36647Orientation.signs 15 0x4296927692a47694a96474a2a462425121a94296a9649154a45292a14251) = box36647_0_gram96_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x4296927692a47694a96474a2a462425121a94296a9649154a45292a14251 box36647_0_gram96_run0_eq (box36647_0_gram96_run8_eq)

def box36647_0_gram96 : Tree 11 := .close 15 0x4296927692a47694a96474a2a462425121a94296a9649154a45292a14251
private theorem box36647_0_gram96_checked : box36647_0_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram94_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram96_run (by decide +kernel)

def box36647_0_gram94 : Tree 11 := .split 11 0xa964a452429692a1a964a452429692a19154a9649564 4 5 (77590166124592) box36647_0_gram95 box36647_0_gram96
private theorem box36647_0_gram94_checked : box36647_0_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram90_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram94_run box36647_0_gram94_left_eq box36647_0_gram94_right_eq box36647_0_gram95_checked box36647_0_gram96_checked

def box36647_0_gram90 : Tree 11 := .split 5 0x4251927621a5a2657652 4 6 (-168634836135958) box36647_0_gram91 box36647_0_gram94
private theorem box36647_0_gram90_checked : box36647_0_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram84_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram90_run box36647_0_gram90_left_eq box36647_0_gram90_right_eq box36647_0_gram91_checked box36647_0_gram94_checked

def box36647_0_gram84 : Tree 11 := .split 0 0x0 5 6 (116609310415177) box36647_0_gram85 box36647_0_gram90
private theorem box36647_0_gram84_checked : box36647_0_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram72_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram84_run box36647_0_gram84_left_eq box36647_0_gram84_right_eq box36647_0_gram85_checked box36647_0_gram90_checked

def box36647_0_gram72 : Tree 11 := .split 1 0xa496 4 5 (64583784694397) box36647_0_gram73 box36647_0_gram84
private theorem box36647_0_gram72_checked : box36647_0_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram71_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram72_run box36647_0_gram72_left_eq box36647_0_gram72_right_eq box36647_0_gram73_checked box36647_0_gram84_checked

private def box36647_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram71_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_0_gram97_run0 : Option (Grid 11) := box36647_0_gram97_run0Rows.map Grid.ofRows
private theorem box36647_0_gram97_run0_eq : (box36647_0_gram71_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_0_gram97_run0 := by decide +kernel

private theorem box36647_0_gram97_run : box36647_0_gram71_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_0_gram97_run0 :=
  box36647_0_gram97_run0_eq

private def box36647_0_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram97_run0 0 0 4 5 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram97_left : Option (Grid 11) := box36647_0_gram97_leftRows.map Grid.ofRows
private theorem box36647_0_gram97_left_eq : splitChild? row36647Orientation.signs box36647_0_gram97_run0 0 0 4 5 (64583784694397) false = box36647_0_gram97_left := by decide +kernel

private def box36647_0_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram97_run0 0 0 4 5 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram97_right : Option (Grid 11) := box36647_0_gram97_rightRows.map Grid.ofRows
private theorem box36647_0_gram97_right_eq : splitChild? row36647Orientation.signs box36647_0_gram97_run0 0 0 4 5 (64583784694397) true = box36647_0_gram97_right := by decide +kernel

private def box36647_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram97_left.bind (run row36647Orientation.signs 8 0x54626542425142a621a661949154956464524251))).map Grid.toRows)
private def box36647_0_gram98_run0 : Option (Grid 11) := box36647_0_gram98_run0Rows.map Grid.ofRows
private theorem box36647_0_gram98_run0_eq : (box36647_0_gram97_left.bind (run row36647Orientation.signs 8 0x54626542425142a621a661949154956464524251)) = box36647_0_gram98_run0 := by decide +kernel

private def box36647_0_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram98_run0.bind (run row36647Orientation.signs 2 0x54626542))).map Grid.toRows)
private def box36647_0_gram98_run8 : Option (Grid 11) := box36647_0_gram98_run8Rows.map Grid.ofRows
private theorem box36647_0_gram98_run8_eq : (box36647_0_gram98_run0.bind (run row36647Orientation.signs 2 0x54626542)) = box36647_0_gram98_run8 := by decide +kernel

private theorem box36647_0_gram98_run : box36647_0_gram97_left.bind (run row36647Orientation.signs 10 0x54626542425142a621a661949154956464524251) = box36647_0_gram98_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x54626542425142a621a661949154956464524251 box36647_0_gram98_run0_eq (box36647_0_gram98_run8_eq)

def box36647_0_gram98 : Tree 11 := .close 10 0x54626542425142a621a661949154956464524251
private theorem box36647_0_gram98_checked : box36647_0_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram97_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram98_run (by decide +kernel)

private theorem box36647_0_gram99_run : box36647_0_gram97_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram97_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram97_right

private def box36647_0_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram97_right 0 0 4 6 (-116609310415178) false).map Grid.toRows)
private def box36647_0_gram99_left : Option (Grid 11) := box36647_0_gram99_leftRows.map Grid.ofRows
private theorem box36647_0_gram99_left_eq : splitChild? row36647Orientation.signs box36647_0_gram97_right 0 0 4 6 (-116609310415178) false = box36647_0_gram99_left := by decide +kernel

private def box36647_0_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram97_right 0 0 4 6 (-116609310415178) true).map Grid.toRows)
private def box36647_0_gram99_right : Option (Grid 11) := box36647_0_gram99_rightRows.map Grid.ofRows
private theorem box36647_0_gram99_right_eq : splitChild? row36647Orientation.signs box36647_0_gram97_right 0 0 4 6 (-116609310415178) true = box36647_0_gram99_right := by decide +kernel

private def box36647_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram99_left.bind (run row36647Orientation.signs 8 0x918498649164816461545462645261526542425121a66194915442a69564))).map Grid.toRows)
private def box36647_0_gram100_run0 : Option (Grid 11) := box36647_0_gram100_run0Rows.map Grid.ofRows
private theorem box36647_0_gram100_run0_eq : (box36647_0_gram99_left.bind (run row36647Orientation.signs 8 0x918498649164816461545462645261526542425121a66194915442a69564)) = box36647_0_gram100_run0 := by decide +kernel

private def box36647_0_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram100_run0.bind (run row36647Orientation.signs 7 0x9184986491648164615454626452))).map Grid.toRows)
private def box36647_0_gram100_run8 : Option (Grid 11) := box36647_0_gram100_run8Rows.map Grid.ofRows
private theorem box36647_0_gram100_run8_eq : (box36647_0_gram100_run0.bind (run row36647Orientation.signs 7 0x9184986491648164615454626452)) = box36647_0_gram100_run8 := by decide +kernel

private theorem box36647_0_gram100_run : box36647_0_gram99_left.bind (run row36647Orientation.signs 15 0x918498649164816461545462645261526542425121a66194915442a69564) = box36647_0_gram100_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x918498649164816461545462645261526542425121a66194915442a69564 box36647_0_gram100_run0_eq (box36647_0_gram100_run8_eq)

def box36647_0_gram100 : Tree 11 := .close 15 0x918498649164816461545462645261526542425121a66194915442a69564
private theorem box36647_0_gram100_checked : box36647_0_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram99_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram100_run (by decide +kernel)

private def box36647_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram99_right.bind (run row36647Orientation.signs 4 0x6542425142a6a465))).map Grid.toRows)
private def box36647_0_gram101_run0 : Option (Grid 11) := box36647_0_gram101_run0Rows.map Grid.ofRows
private theorem box36647_0_gram101_run0_eq : (box36647_0_gram99_right.bind (run row36647Orientation.signs 4 0x6542425142a6a465)) = box36647_0_gram101_run0 := by decide +kernel

private theorem box36647_0_gram101_run : box36647_0_gram99_right.bind (run row36647Orientation.signs 4 0x6542425142a6a465) = box36647_0_gram101_run0 :=
  box36647_0_gram101_run0_eq

def box36647_0_gram101 : Tree 11 := .close 4 0x6542425142a6a465
private theorem box36647_0_gram101_checked : box36647_0_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram99_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram101_run (by decide +kernel)

def box36647_0_gram99 : Tree 11 := .split 0 0x0 4 6 (-116609310415178) box36647_0_gram100 box36647_0_gram101
private theorem box36647_0_gram99_checked : box36647_0_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram97_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram99_run box36647_0_gram99_left_eq box36647_0_gram99_right_eq box36647_0_gram100_checked box36647_0_gram101_checked

def box36647_0_gram97 : Tree 11 := .split 1 0x42a6 4 5 (64583784694397) box36647_0_gram98 box36647_0_gram99
private theorem box36647_0_gram97_checked : box36647_0_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram71_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram97_run box36647_0_gram97_left_eq box36647_0_gram97_right_eq box36647_0_gram98_checked box36647_0_gram99_checked

def box36647_0_gram71 : Tree 11 := .split 0 0x0 4 6 (-142622073275568) box36647_0_gram72 box36647_0_gram97
theorem box36647_0_gram71_checked : box36647_0_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram49_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram71_run box36647_0_gram71_left_eq box36647_0_gram71_right_eq box36647_0_gram72_checked box36647_0_gram97_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
