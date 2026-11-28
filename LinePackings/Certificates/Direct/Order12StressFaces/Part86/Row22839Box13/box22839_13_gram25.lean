module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

/-! # Gram checks for row 22839 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram13_right.bind (run row22839Orientation.signs 3 0xa58764904051))).map Grid.toRows)
private def box22839_13_gram25_run0 : Option (Grid 12) := box22839_13_gram25_run0Rows.map Grid.ofRows
private theorem box22839_13_gram25_run0_eq : (box22839_13_gram13_right.bind (run row22839Orientation.signs 3 0xa58764904051)) = box22839_13_gram25_run0 := by decide +kernel

private theorem box22839_13_gram25_run : box22839_13_gram13_right.bind (run row22839Orientation.signs 3 0xa58764904051) = box22839_13_gram25_run0 :=
  box22839_13_gram25_run0_eq

private def box22839_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram25_run0 0 0 0 5 (192879518630087) false).map Grid.toRows)
private def box22839_13_gram25_left : Option (Grid 12) := box22839_13_gram25_leftRows.map Grid.ofRows
private theorem box22839_13_gram25_left_eq : splitChild? row22839Orientation.signs box22839_13_gram25_run0 0 0 0 5 (192879518630087) false = box22839_13_gram25_left := by decide +kernel

private def box22839_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram25_run0 0 0 0 5 (192879518630087) true).map Grid.toRows)
private def box22839_13_gram25_right : Option (Grid 12) := box22839_13_gram25_rightRows.map Grid.ofRows
private theorem box22839_13_gram25_right_eq : splitChild? row22839Orientation.signs box22839_13_gram25_run0 0 0 0 5 (192879518630087) true = box22839_13_gram25_right := by decide +kernel

private def box22839_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram25_left.bind (run row22839Orientation.signs 15 0xb0627532b265654032106490a743a0436052735143514051215065405310))).map Grid.toRows)
private def box22839_13_gram26_run0 : Option (Grid 12) := box22839_13_gram26_run0Rows.map Grid.ofRows
private theorem box22839_13_gram26_run0_eq : (box22839_13_gram25_left.bind (run row22839Orientation.signs 15 0xb0627532b265654032106490a743a0436052735143514051215065405310)) = box22839_13_gram26_run0 := by decide +kernel

private theorem box22839_13_gram26_run : box22839_13_gram25_left.bind (run row22839Orientation.signs 15 0xb0627532b265654032106490a743a0436052735143514051215065405310) = box22839_13_gram26_run0 :=
  box22839_13_gram26_run0_eq

private def box22839_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram26_run0 0 0 4 5 (102952311494152) false).map Grid.toRows)
private def box22839_13_gram26_left : Option (Grid 12) := box22839_13_gram26_leftRows.map Grid.ofRows
private theorem box22839_13_gram26_left_eq : splitChild? row22839Orientation.signs box22839_13_gram26_run0 0 0 4 5 (102952311494152) false = box22839_13_gram26_left := by decide +kernel

private def box22839_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram26_run0 0 0 4 5 (102952311494152) true).map Grid.toRows)
private def box22839_13_gram26_right : Option (Grid 12) := box22839_13_gram26_rightRows.map Grid.ofRows
private theorem box22839_13_gram26_right_eq : splitChild? row22839Orientation.signs box22839_13_gram26_run0 0 0 4 5 (102952311494152) true = box22839_13_gram26_right := by decide +kernel

private def box22839_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram26_left.bind (run row22839Orientation.signs 5 0xb460b054b460b054b460))).map Grid.toRows)
private def box22839_13_gram27_run0 : Option (Grid 12) := box22839_13_gram27_run0Rows.map Grid.ofRows
private theorem box22839_13_gram27_run0_eq : (box22839_13_gram26_left.bind (run row22839Orientation.signs 5 0xb460b054b460b054b460)) = box22839_13_gram27_run0 := by decide +kernel

private theorem box22839_13_gram27_run : box22839_13_gram26_left.bind (run row22839Orientation.signs 5 0xb460b054b460b054b460) = box22839_13_gram27_run0 :=
  box22839_13_gram27_run0_eq

private def box22839_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram27_run0 0 0 0 5 (184839285027344) false).map Grid.toRows)
private def box22839_13_gram27_left : Option (Grid 12) := box22839_13_gram27_leftRows.map Grid.ofRows
private theorem box22839_13_gram27_left_eq : splitChild? row22839Orientation.signs box22839_13_gram27_run0 0 0 0 5 (184839285027344) false = box22839_13_gram27_left := by decide +kernel

private def box22839_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram27_run0 0 0 0 5 (184839285027344) true).map Grid.toRows)
private def box22839_13_gram27_right : Option (Grid 12) := box22839_13_gram27_rightRows.map Grid.ofRows
private theorem box22839_13_gram27_right_eq : splitChild? row22839Orientation.signs box22839_13_gram27_run0 0 0 0 5 (184839285027344) true = box22839_13_gram27_right := by decide +kernel

private def box22839_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram27_left.bind (run row22839Orientation.signs 10 0x54baa574b4606052753273514051325065405310))).map Grid.toRows)
private def box22839_13_gram28_run0 : Option (Grid 12) := box22839_13_gram28_run0Rows.map Grid.ofRows
private theorem box22839_13_gram28_run0_eq : (box22839_13_gram27_left.bind (run row22839Orientation.signs 10 0x54baa574b4606052753273514051325065405310)) = box22839_13_gram28_run0 := by decide +kernel

private theorem box22839_13_gram28_run : box22839_13_gram27_left.bind (run row22839Orientation.signs 10 0x54baa574b4606052753273514051325065405310) = box22839_13_gram28_run0 :=
  box22839_13_gram28_run0_eq

def box22839_13_gram28 : Tree 12 := .close 10 0x54baa574b4606052753273514051325065405310
private theorem box22839_13_gram28_checked : box22839_13_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram28_run (by decide +kernel)

private def box22839_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram27_right.bind (run row22839Orientation.signs 10 0x54baa5747532b4603210b0547351405121505310))).map Grid.toRows)
private def box22839_13_gram29_run0 : Option (Grid 12) := box22839_13_gram29_run0Rows.map Grid.ofRows
private theorem box22839_13_gram29_run0_eq : (box22839_13_gram27_right.bind (run row22839Orientation.signs 10 0x54baa5747532b4603210b0547351405121505310)) = box22839_13_gram29_run0 := by decide +kernel

private theorem box22839_13_gram29_run : box22839_13_gram27_right.bind (run row22839Orientation.signs 10 0x54baa5747532b4603210b0547351405121505310) = box22839_13_gram29_run0 :=
  box22839_13_gram29_run0_eq

def box22839_13_gram29 : Tree 12 := .close 10 0x54baa5747532b4603210b0547351405121505310
private theorem box22839_13_gram29_checked : box22839_13_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram29_run (by decide +kernel)

def box22839_13_gram27 : Tree 12 := .split 5 0xb460b054b460b054b460 0 5 (184839285027344) box22839_13_gram28 box22839_13_gram29
private theorem box22839_13_gram27_checked : box22839_13_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram27_run box22839_13_gram27_left_eq box22839_13_gram27_right_eq box22839_13_gram28_checked box22839_13_gram29_checked

private def box22839_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram26_right.bind (run row22839Orientation.signs 11 0xb960b460b054b460b054b460b054b460b9a6a5744051))).map Grid.toRows)
private def box22839_13_gram30_run0 : Option (Grid 12) := box22839_13_gram30_run0Rows.map Grid.ofRows
private theorem box22839_13_gram30_run0_eq : (box22839_13_gram26_right.bind (run row22839Orientation.signs 11 0xb960b460b054b460b054b460b054b460b9a6a5744051)) = box22839_13_gram30_run0 := by decide +kernel

private theorem box22839_13_gram30_run : box22839_13_gram26_right.bind (run row22839Orientation.signs 11 0xb960b460b054b460b054b460b054b460b9a6a5744051) = box22839_13_gram30_run0 :=
  box22839_13_gram30_run0_eq

private def box22839_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram30_run0 0 0 0 5 (184839285027344) false).map Grid.toRows)
private def box22839_13_gram30_left : Option (Grid 12) := box22839_13_gram30_leftRows.map Grid.ofRows
private theorem box22839_13_gram30_left_eq : splitChild? row22839Orientation.signs box22839_13_gram30_run0 0 0 0 5 (184839285027344) false = box22839_13_gram30_left := by decide +kernel

private def box22839_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram30_run0 0 0 0 5 (184839285027344) true).map Grid.toRows)
private def box22839_13_gram30_right : Option (Grid 12) := box22839_13_gram30_rightRows.map Grid.ofRows
private theorem box22839_13_gram30_right_eq : splitChild? row22839Orientation.signs box22839_13_gram30_run0 0 0 0 5 (184839285027344) true = box22839_13_gram30_right := by decide +kernel

private def box22839_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram30_left.bind (run row22839Orientation.signs 26 0xb48585b4b8a4b4a0b46084bab854b054a054b4a06490b46084bab8958475a574b054a05498536052753273514051853195405310))).map Grid.toRows)
private def box22839_13_gram31_run0 : Option (Grid 12) := box22839_13_gram31_run0Rows.map Grid.ofRows
private theorem box22839_13_gram31_run0_eq : (box22839_13_gram30_left.bind (run row22839Orientation.signs 26 0xb48585b4b8a4b4a0b46084bab854b054a054b4a06490b46084bab8958475a574b054a05498536052753273514051853195405310)) = box22839_13_gram31_run0 := by decide +kernel

private theorem box22839_13_gram31_run : box22839_13_gram30_left.bind (run row22839Orientation.signs 26 0xb48585b4b8a4b4a0b46084bab854b054a054b4a06490b46084bab8958475a574b054a05498536052753273514051853195405310) = box22839_13_gram31_run0 :=
  box22839_13_gram31_run0_eq

def box22839_13_gram31 : Tree 12 := .close 26 0xb48585b4b8a4b4a0b46084bab854b054a054b4a06490b46084bab8958475a574b054a05498536052753273514051853195405310
private theorem box22839_13_gram31_checked : box22839_13_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram31_run (by decide +kernel)

private def box22839_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram30_right.bind (run row22839Orientation.signs 32 0x854384514351854185ba84ba54baa5b9a5b4b8a4a974b8549753b4a0b960b46084ba7385a574b854a7549754b054a0547532b4a06490b460321084bab8958475a574b054a05498536052753273514051853132502150954065405310))).map Grid.toRows)
private def box22839_13_gram32_run0 : Option (Grid 12) := box22839_13_gram32_run0Rows.map Grid.ofRows
private theorem box22839_13_gram32_run0_eq : (box22839_13_gram30_right.bind (run row22839Orientation.signs 32 0x854384514351854185ba84ba54baa5b9a5b4b8a4a974b8549753b4a0b960b46084ba7385a574b854a7549754b054a0547532b4a06490b460321084bab8958475a574b054a05498536052753273514051853132502150954065405310)) = box22839_13_gram32_run0 := by decide +kernel

private def box22839_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram32_run0.bind (run row22839Orientation.signs 14 0x854384514351854185ba84ba54baa5b9a5b4b8a4a974b8549753b4a0))).map Grid.toRows)
private def box22839_13_gram32_run32 : Option (Grid 12) := box22839_13_gram32_run32Rows.map Grid.ofRows
private theorem box22839_13_gram32_run32_eq : (box22839_13_gram32_run0.bind (run row22839Orientation.signs 14 0x854384514351854185ba84ba54baa5b9a5b4b8a4a974b8549753b4a0)) = box22839_13_gram32_run32 := by decide +kernel

private theorem box22839_13_gram32_run : box22839_13_gram30_right.bind (run row22839Orientation.signs 46 0x854384514351854185ba84ba54baa5b9a5b4b8a4a974b8549753b4a0b960b46084ba7385a574b854a7549754b054a0547532b4a06490b460321084bab8958475a574b054a05498536052753273514051853132502150954065405310) = box22839_13_gram32_run32 :=
  run_from_eq row22839Orientation.signs 32 14 0x854384514351854185ba84ba54baa5b9a5b4b8a4a974b8549753b4a0b960b46084ba7385a574b854a7549754b054a0547532b4a06490b460321084bab8958475a574b054a05498536052753273514051853132502150954065405310 box22839_13_gram32_run0_eq (box22839_13_gram32_run32_eq)

def box22839_13_gram32 : Tree 12 := .close 46 0x854384514351854185ba84ba54baa5b9a5b4b8a4a974b8549753b4a0b960b46084ba7385a574b854a7549754b054a0547532b4a06490b460321084bab8958475a574b054a05498536052753273514051853132502150954065405310
private theorem box22839_13_gram32_checked : box22839_13_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram32_run (by decide +kernel)

def box22839_13_gram30 : Tree 12 := .split 11 0xb960b460b054b460b054b460b054b460b9a6a5744051 0 5 (184839285027344) box22839_13_gram31 box22839_13_gram32
private theorem box22839_13_gram30_checked : box22839_13_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram30_run box22839_13_gram30_left_eq box22839_13_gram30_right_eq box22839_13_gram31_checked box22839_13_gram32_checked

def box22839_13_gram26 : Tree 12 := .split 15 0xb0627532b265654032106490a743a0436052735143514051215065405310 4 5 (102952311494152) box22839_13_gram27 box22839_13_gram30
private theorem box22839_13_gram26_checked : box22839_13_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram26_run box22839_13_gram26_left_eq box22839_13_gram26_right_eq box22839_13_gram27_checked box22839_13_gram30_checked

private def box22839_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram25_right.bind (run row22839Orientation.signs 2 0x75323210))).map Grid.toRows)
private def box22839_13_gram33_run0 : Option (Grid 12) := box22839_13_gram33_run0Rows.map Grid.ofRows
private theorem box22839_13_gram33_run0_eq : (box22839_13_gram25_right.bind (run row22839Orientation.signs 2 0x75323210)) = box22839_13_gram33_run0 := by decide +kernel

private theorem box22839_13_gram33_run : box22839_13_gram25_right.bind (run row22839Orientation.signs 2 0x75323210) = box22839_13_gram33_run0 :=
  box22839_13_gram33_run0_eq

private def box22839_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram33_run0 0 0 4 5 (102952311494152) false).map Grid.toRows)
private def box22839_13_gram33_left : Option (Grid 12) := box22839_13_gram33_leftRows.map Grid.ofRows
private theorem box22839_13_gram33_left_eq : splitChild? row22839Orientation.signs box22839_13_gram33_run0 0 0 4 5 (102952311494152) false = box22839_13_gram33_left := by decide +kernel

private def box22839_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram33_run0 0 0 4 5 (102952311494152) true).map Grid.toRows)
private def box22839_13_gram33_right : Option (Grid 12) := box22839_13_gram33_rightRows.map Grid.ofRows
private theorem box22839_13_gram33_right_eq : splitChild? row22839Orientation.signs box22839_13_gram33_run0 0 0 4 5 (102952311494152) true = box22839_13_gram33_right := by decide +kernel

private theorem box22839_13_gram34_run : box22839_13_gram33_left.bind (run row22839Orientation.signs 0 0x0) = box22839_13_gram33_left :=
  run_from_zero row22839Orientation.signs 0 box22839_13_gram33_left

private def box22839_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram33_left 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22839_13_gram34_left : Option (Grid 12) := box22839_13_gram34_leftRows.map Grid.ofRows
private theorem box22839_13_gram34_left_eq : splitChild? row22839Orientation.signs box22839_13_gram33_left 0 0 0 5 (200919752232830) false = box22839_13_gram34_left := by decide +kernel

private def box22839_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram33_left 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22839_13_gram34_right : Option (Grid 12) := box22839_13_gram34_rightRows.map Grid.ofRows
private theorem box22839_13_gram34_right_eq : splitChild? row22839Orientation.signs box22839_13_gram33_left 0 0 0 5 (200919752232830) true = box22839_13_gram34_right := by decide +kernel

private def box22839_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram34_left.bind (run row22839Orientation.signs 32 0x54baa5b4b460b054b4a06490b054a054b460b095b054b0626052b460b9a6a6b5b265b0626540b265a574a7547532649095403210a574a043605275327351435140513250215065405310))).map Grid.toRows)
private def box22839_13_gram35_run0 : Option (Grid 12) := box22839_13_gram35_run0Rows.map Grid.ofRows
private theorem box22839_13_gram35_run0_eq : (box22839_13_gram34_left.bind (run row22839Orientation.signs 32 0x54baa5b4b460b054b4a06490b054a054b460b095b054b0626052b460b9a6a6b5b265b0626540b265a574a7547532649095403210a574a043605275327351435140513250215065405310)) = box22839_13_gram35_run0 := by decide +kernel

private def box22839_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram35_run0.bind (run row22839Orientation.signs 5 0x54baa5b4b460b054b4a0))).map Grid.toRows)
private def box22839_13_gram35_run32 : Option (Grid 12) := box22839_13_gram35_run32Rows.map Grid.ofRows
private theorem box22839_13_gram35_run32_eq : (box22839_13_gram35_run0.bind (run row22839Orientation.signs 5 0x54baa5b4b460b054b4a0)) = box22839_13_gram35_run32 := by decide +kernel

private theorem box22839_13_gram35_run : box22839_13_gram34_left.bind (run row22839Orientation.signs 37 0x54baa5b4b460b054b4a06490b054a054b460b095b054b0626052b460b9a6a6b5b265b0626540b265a574a7547532649095403210a574a043605275327351435140513250215065405310) = box22839_13_gram35_run32 :=
  run_from_eq row22839Orientation.signs 32 5 0x54baa5b4b460b054b4a06490b054a054b460b095b054b0626052b460b9a6a6b5b265b0626540b265a574a7547532649095403210a574a043605275327351435140513250215065405310 box22839_13_gram35_run0_eq (box22839_13_gram35_run32_eq)

def box22839_13_gram35 : Tree 12 := .close 37 0x54baa5b4b460b054b4a06490b054a054b460b095b054b0626052b460b9a6a6b5b265b0626540b265a574a7547532649095403210a574a043605275327351435140513250215065405310
private theorem box22839_13_gram35_checked : box22839_13_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram35_run (by decide +kernel)

private def box22839_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram34_right.bind (run row22839Orientation.signs 10 0x75323210a5742153321075324051325021505310))).map Grid.toRows)
private def box22839_13_gram36_run0 : Option (Grid 12) := box22839_13_gram36_run0Rows.map Grid.ofRows
private theorem box22839_13_gram36_run0_eq : (box22839_13_gram34_right.bind (run row22839Orientation.signs 10 0x75323210a5742153321075324051325021505310)) = box22839_13_gram36_run0 := by decide +kernel

private theorem box22839_13_gram36_run : box22839_13_gram34_right.bind (run row22839Orientation.signs 10 0x75323210a5742153321075324051325021505310) = box22839_13_gram36_run0 :=
  box22839_13_gram36_run0_eq

private def box22839_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram36_run0 0 0 4 5 (97861700826146) false).map Grid.toRows)
private def box22839_13_gram36_left : Option (Grid 12) := box22839_13_gram36_leftRows.map Grid.ofRows
private theorem box22839_13_gram36_left_eq : splitChild? row22839Orientation.signs box22839_13_gram36_run0 0 0 4 5 (97861700826146) false = box22839_13_gram36_left := by decide +kernel

private def box22839_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram36_run0 0 0 4 5 (97861700826146) true).map Grid.toRows)
private def box22839_13_gram36_right : Option (Grid 12) := box22839_13_gram36_rightRows.map Grid.ofRows
private theorem box22839_13_gram36_right_eq : splitChild? row22839Orientation.signs box22839_13_gram36_run0 0 0 4 5 (97861700826146) true = box22839_13_gram36_right := by decide +kernel

private def box22839_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram36_left.bind (run row22839Orientation.signs 20 0x65baa5b6a6b5654065baa5b6a6b56052a6406540a054605264906540a574a754a043904343514051))).map Grid.toRows)
private def box22839_13_gram37_run0 : Option (Grid 12) := box22839_13_gram37_run0Rows.map Grid.ofRows
private theorem box22839_13_gram37_run0_eq : (box22839_13_gram36_left.bind (run row22839Orientation.signs 20 0x65baa5b6a6b5654065baa5b6a6b56052a6406540a054605264906540a574a754a043904343514051)) = box22839_13_gram37_run0 := by decide +kernel

private theorem box22839_13_gram37_run : box22839_13_gram36_left.bind (run row22839Orientation.signs 20 0x65baa5b6a6b5654065baa5b6a6b56052a6406540a054605264906540a574a754a043904343514051) = box22839_13_gram37_run0 :=
  box22839_13_gram37_run0_eq

def box22839_13_gram37 : Tree 12 := .close 20 0x65baa5b6a6b5654065baa5b6a6b56052a6406540a054605264906540a574a754a043904343514051
private theorem box22839_13_gram37_checked : box22839_13_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram37_run (by decide +kernel)

private def box22839_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram36_right.bind (run row22839Orientation.signs 32 0xa4b5b4a5a5b4b4a0b460b0a4b054b4a06490b460b054b04360526490b4a5a5b6a6b56540a5b6a6b560526490a6406540a5b6a6b5b35460526490a6406540a054605264906540b495a574a7549543a04390436052435140516540))).map Grid.toRows)
private def box22839_13_gram38_run0 : Option (Grid 12) := box22839_13_gram38_run0Rows.map Grid.ofRows
private theorem box22839_13_gram38_run0_eq : (box22839_13_gram36_right.bind (run row22839Orientation.signs 32 0xa4b5b4a5a5b4b4a0b460b0a4b054b4a06490b460b054b04360526490b4a5a5b6a6b56540a5b6a6b560526490a6406540a5b6a6b5b35460526490a6406540a054605264906540b495a574a7549543a04390436052435140516540)) = box22839_13_gram38_run0 := by decide +kernel

private def box22839_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram38_run0.bind (run row22839Orientation.signs 13 0xa4b5b4a5a5b4b4a0b460b0a4b054b4a06490b460b054b0436052))).map Grid.toRows)
private def box22839_13_gram38_run32 : Option (Grid 12) := box22839_13_gram38_run32Rows.map Grid.ofRows
private theorem box22839_13_gram38_run32_eq : (box22839_13_gram38_run0.bind (run row22839Orientation.signs 13 0xa4b5b4a5a5b4b4a0b460b0a4b054b4a06490b460b054b0436052)) = box22839_13_gram38_run32 := by decide +kernel

private theorem box22839_13_gram38_run : box22839_13_gram36_right.bind (run row22839Orientation.signs 45 0xa4b5b4a5a5b4b4a0b460b0a4b054b4a06490b460b054b04360526490b4a5a5b6a6b56540a5b6a6b560526490a6406540a5b6a6b5b35460526490a6406540a054605264906540b495a574a7549543a04390436052435140516540) = box22839_13_gram38_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0xa4b5b4a5a5b4b4a0b460b0a4b054b4a06490b460b054b04360526490b4a5a5b6a6b56540a5b6a6b560526490a6406540a5b6a6b5b35460526490a6406540a054605264906540b495a574a7549543a04390436052435140516540 box22839_13_gram38_run0_eq (box22839_13_gram38_run32_eq)

def box22839_13_gram38 : Tree 12 := .close 45 0xa4b5b4a5a5b4b4a0b460b0a4b054b4a06490b460b054b04360526490b4a5a5b6a6b56540a5b6a6b560526490a6406540a5b6a6b5b35460526490a6406540a054605264906540b495a574a7549543a04390436052435140516540
private theorem box22839_13_gram38_checked : box22839_13_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram38_run (by decide +kernel)

def box22839_13_gram36 : Tree 12 := .split 10 0x75323210a5742153321075324051325021505310 4 5 (97861700826146) box22839_13_gram37 box22839_13_gram38
private theorem box22839_13_gram36_checked : box22839_13_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram36_run box22839_13_gram36_left_eq box22839_13_gram36_right_eq box22839_13_gram37_checked box22839_13_gram38_checked

def box22839_13_gram34 : Tree 12 := .split 0 0x0 0 5 (200919752232830) box22839_13_gram35 box22839_13_gram36
private theorem box22839_13_gram34_checked : box22839_13_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram34_run box22839_13_gram34_left_eq box22839_13_gram34_right_eq box22839_13_gram35_checked box22839_13_gram36_checked

private def box22839_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram33_right.bind (run row22839Orientation.signs 5 0xa58785717154a0434351))).map Grid.toRows)
private def box22839_13_gram39_run0 : Option (Grid 12) := box22839_13_gram39_run0Rows.map Grid.ofRows
private theorem box22839_13_gram39_run0_eq : (box22839_13_gram33_right.bind (run row22839Orientation.signs 5 0xa58785717154a0434351)) = box22839_13_gram39_run0 := by decide +kernel

private theorem box22839_13_gram39_run : box22839_13_gram33_right.bind (run row22839Orientation.signs 5 0xa58785717154a0434351) = box22839_13_gram39_run0 :=
  box22839_13_gram39_run0_eq

private def box22839_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram39_run0 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22839_13_gram39_left : Option (Grid 12) := box22839_13_gram39_leftRows.map Grid.ofRows
private theorem box22839_13_gram39_left_eq : splitChild? row22839Orientation.signs box22839_13_gram39_run0 0 0 0 5 (200919752232830) false = box22839_13_gram39_left := by decide +kernel

private def box22839_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram39_run0 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22839_13_gram39_right : Option (Grid 12) := box22839_13_gram39_rightRows.map Grid.ofRows
private theorem box22839_13_gram39_right_eq : splitChild? row22839Orientation.signs box22839_13_gram39_run0 0 0 0 5 (200919752232830) true = box22839_13_gram39_right := by decide +kernel

private def box22839_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram39_left.bind (run row22839Orientation.signs 15 0xb26560526540a574753264903210a7436052735143514051215065405310))).map Grid.toRows)
private def box22839_13_gram40_run0 : Option (Grid 12) := box22839_13_gram40_run0Rows.map Grid.ofRows
private theorem box22839_13_gram40_run0_eq : (box22839_13_gram39_left.bind (run row22839Orientation.signs 15 0xb26560526540a574753264903210a7436052735143514051215065405310)) = box22839_13_gram40_run0 := by decide +kernel

private theorem box22839_13_gram40_run : box22839_13_gram39_left.bind (run row22839Orientation.signs 15 0xb26560526540a574753264903210a7436052735143514051215065405310) = box22839_13_gram40_run0 :=
  box22839_13_gram40_run0_eq

private def box22839_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram40_run0 0 0 4 5 (108042922162158) false).map Grid.toRows)
private def box22839_13_gram40_left : Option (Grid 12) := box22839_13_gram40_leftRows.map Grid.ofRows
private theorem box22839_13_gram40_left_eq : splitChild? row22839Orientation.signs box22839_13_gram40_run0 0 0 4 5 (108042922162158) false = box22839_13_gram40_left := by decide +kernel

private def box22839_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram40_run0 0 0 4 5 (108042922162158) true).map Grid.toRows)
private def box22839_13_gram40_right : Option (Grid 12) := box22839_13_gram40_rightRows.map Grid.ofRows
private theorem box22839_13_gram40_right_eq : splitChild? row22839Orientation.signs box22839_13_gram40_run0 0 0 4 5 (108042922162158) true = box22839_13_gram40_right := by decide +kernel

private def box22839_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram40_left.bind (run row22839Orientation.signs 29 0x409664b5b4a5a5b46052b4a0b46065baa6b5a5b4b054b4a0b460a6406540b054b460b054a054b0626490b460b265a574a754b062605240516540))).map Grid.toRows)
private def box22839_13_gram41_run0 : Option (Grid 12) := box22839_13_gram41_run0Rows.map Grid.ofRows
private theorem box22839_13_gram41_run0_eq : (box22839_13_gram40_left.bind (run row22839Orientation.signs 29 0x409664b5b4a5a5b46052b4a0b46065baa6b5a5b4b054b4a0b460a6406540b054b460b054a054b0626490b460b265a574a754b062605240516540)) = box22839_13_gram41_run0 := by decide +kernel

private theorem box22839_13_gram41_run : box22839_13_gram40_left.bind (run row22839Orientation.signs 29 0x409664b5b4a5a5b46052b4a0b46065baa6b5a5b4b054b4a0b460a6406540b054b460b054a054b0626490b460b265a574a754b062605240516540) = box22839_13_gram41_run0 :=
  box22839_13_gram41_run0_eq

def box22839_13_gram41 : Tree 12 := .close 29 0x409664b5b4a5a5b46052b4a0b46065baa6b5a5b4b054b4a0b460a6406540b054b460b054a054b0626490b460b265a574a754b062605240516540
private theorem box22839_13_gram41_checked : box22839_13_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram41_run (by decide +kernel)

private def box22839_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram40_right.bind (run row22839Orientation.signs 11 0xb9a6a6b5b354a640b495a0549540a574a75443514051))).map Grid.toRows)
private def box22839_13_gram42_run0 : Option (Grid 12) := box22839_13_gram42_run0Rows.map Grid.ofRows
private theorem box22839_13_gram42_run0_eq : (box22839_13_gram40_right.bind (run row22839Orientation.signs 11 0xb9a6a6b5b354a640b495a0549540a574a75443514051)) = box22839_13_gram42_run0 := by decide +kernel

private theorem box22839_13_gram42_run : box22839_13_gram40_right.bind (run row22839Orientation.signs 11 0xb9a6a6b5b354a640b495a0549540a574a75443514051) = box22839_13_gram42_run0 :=
  box22839_13_gram42_run0_eq

private def box22839_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram42_run0 0 0 0 5 (196899635431458) false).map Grid.toRows)
private def box22839_13_gram42_left : Option (Grid 12) := box22839_13_gram42_leftRows.map Grid.ofRows
private theorem box22839_13_gram42_left_eq : splitChild? row22839Orientation.signs box22839_13_gram42_run0 0 0 0 5 (196899635431458) false = box22839_13_gram42_left := by decide +kernel

private def box22839_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram42_run0 0 0 0 5 (196899635431458) true).map Grid.toRows)
private def box22839_13_gram42_right : Option (Grid 12) := box22839_13_gram42_rightRows.map Grid.ofRows
private theorem box22839_13_gram42_right_eq : splitChild? row22839Orientation.signs box22839_13_gram42_run0 0 0 0 5 (196899635431458) true = box22839_13_gram42_right := by decide +kernel

private def box22839_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram42_left.bind (run row22839Orientation.signs 32 0x906460546493635264b0b4a0654065baa5b9a5b6b0a4a974a674a574a7549754b054a05476427532a6b0b4a06490b960b460425095403210b095a574b054a0549543b04390436052753273514351405132502150954065405310))).map Grid.toRows)
private def box22839_13_gram43_run0 : Option (Grid 12) := box22839_13_gram43_run0Rows.map Grid.ofRows
private theorem box22839_13_gram43_run0_eq : (box22839_13_gram42_left.bind (run row22839Orientation.signs 32 0x906460546493635264b0b4a0654065baa5b9a5b6b0a4a974a674a574a7549754b054a05476427532a6b0b4a06490b960b460425095403210b095a574b054a0549543b04390436052753273514351405132502150954065405310)) = box22839_13_gram43_run0 := by decide +kernel

private def box22839_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram43_run0.bind (run row22839Orientation.signs 13 0x906460546493635264b0b4a0654065baa5b9a5b6b0a4a974a674))).map Grid.toRows)
private def box22839_13_gram43_run32 : Option (Grid 12) := box22839_13_gram43_run32Rows.map Grid.ofRows
private theorem box22839_13_gram43_run32_eq : (box22839_13_gram43_run0.bind (run row22839Orientation.signs 13 0x906460546493635264b0b4a0654065baa5b9a5b6b0a4a974a674)) = box22839_13_gram43_run32 := by decide +kernel

private theorem box22839_13_gram43_run : box22839_13_gram42_left.bind (run row22839Orientation.signs 45 0x906460546493635264b0b4a0654065baa5b9a5b6b0a4a974a674a574a7549754b054a05476427532a6b0b4a06490b960b460425095403210b095a574b054a0549543b04390436052753273514351405132502150954065405310) = box22839_13_gram43_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x906460546493635264b0b4a0654065baa5b9a5b6b0a4a974a674a574a7549754b054a05476427532a6b0b4a06490b960b460425095403210b095a574b054a0549543b04390436052753273514351405132502150954065405310 box22839_13_gram43_run0_eq (box22839_13_gram43_run32_eq)

def box22839_13_gram43 : Tree 12 := .close 45 0x906460546493635264b0b4a0654065baa5b9a5b6b0a4a974a674a574a7549754b054a05476427532a6b0b4a06490b960b460425095403210b095a574b054a0549543b04390436052753273514351405132502150954065405310
private theorem box22839_13_gram43_checked : box22839_13_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram43_run (by decide +kernel)

private def box22839_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram42_right.bind (run row22839Orientation.signs 32 0x87a5a785a5b485b4b8a48541b4a0b46084bab895b054a054985360528532753282719541b4a06490b960b460954065403210b0958475a5747154b054a05495439143b04390436052753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_13_gram44_run0 : Option (Grid 12) := box22839_13_gram44_run0Rows.map Grid.ofRows
private theorem box22839_13_gram44_run0_eq : (box22839_13_gram42_right.bind (run row22839Orientation.signs 32 0x87a5a785a5b485b4b8a48541b4a0b46084bab895b054a054985360528532753282719541b4a06490b960b460954065403210b0958475a5747154b054a05495439143b04390436052753273514351405185313250215065405310)) = box22839_13_gram44_run0 := by decide +kernel

private def box22839_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram44_run0.bind (run row22839Orientation.signs 13 0x87a5a785a5b485b4b8a48541b4a0b46084bab895b054a0549853))).map Grid.toRows)
private def box22839_13_gram44_run32 : Option (Grid 12) := box22839_13_gram44_run32Rows.map Grid.ofRows
private theorem box22839_13_gram44_run32_eq : (box22839_13_gram44_run0.bind (run row22839Orientation.signs 13 0x87a5a785a5b485b4b8a48541b4a0b46084bab895b054a0549853)) = box22839_13_gram44_run32 := by decide +kernel

private theorem box22839_13_gram44_run : box22839_13_gram42_right.bind (run row22839Orientation.signs 45 0x87a5a785a5b485b4b8a48541b4a0b46084bab895b054a054985360528532753282719541b4a06490b960b460954065403210b0958475a5747154b054a05495439143b04390436052753273514351405185313250215065405310) = box22839_13_gram44_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x87a5a785a5b485b4b8a48541b4a0b46084bab895b054a054985360528532753282719541b4a06490b960b460954065403210b0958475a5747154b054a05495439143b04390436052753273514351405185313250215065405310 box22839_13_gram44_run0_eq (box22839_13_gram44_run32_eq)

def box22839_13_gram44 : Tree 12 := .close 45 0x87a5a785a5b485b4b8a48541b4a0b46084bab895b054a054985360528532753282719541b4a06490b960b460954065403210b0958475a5747154b054a05495439143b04390436052753273514351405185313250215065405310
private theorem box22839_13_gram44_checked : box22839_13_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram44_run (by decide +kernel)

def box22839_13_gram42 : Tree 12 := .split 11 0xb9a6a6b5b354a640b495a0549540a574a75443514051 0 5 (196899635431458) box22839_13_gram43 box22839_13_gram44
private theorem box22839_13_gram42_checked : box22839_13_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram42_run box22839_13_gram42_left_eq box22839_13_gram42_right_eq box22839_13_gram43_checked box22839_13_gram44_checked

def box22839_13_gram40 : Tree 12 := .split 15 0xb26560526540a574753264903210a7436052735143514051215065405310 4 5 (108042922162158) box22839_13_gram41 box22839_13_gram42
private theorem box22839_13_gram40_checked : box22839_13_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram40_run box22839_13_gram40_left_eq box22839_13_gram40_right_eq box22839_13_gram41_checked box22839_13_gram42_checked

private def box22839_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram39_right.bind (run row22839Orientation.signs 5 0x7532a640321021505310))).map Grid.toRows)
private def box22839_13_gram45_run0 : Option (Grid 12) := box22839_13_gram45_run0Rows.map Grid.ofRows
private theorem box22839_13_gram45_run0_eq : (box22839_13_gram39_right.bind (run row22839Orientation.signs 5 0x7532a640321021505310)) = box22839_13_gram45_run0 := by decide +kernel

private theorem box22839_13_gram45_run : box22839_13_gram39_right.bind (run row22839Orientation.signs 5 0x7532a640321021505310) = box22839_13_gram45_run0 :=
  box22839_13_gram45_run0_eq

private def box22839_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram45_run0 0 0 4 5 (108042922162158) false).map Grid.toRows)
private def box22839_13_gram45_left : Option (Grid 12) := box22839_13_gram45_leftRows.map Grid.ofRows
private theorem box22839_13_gram45_left_eq : splitChild? row22839Orientation.signs box22839_13_gram45_run0 0 0 4 5 (108042922162158) false = box22839_13_gram45_left := by decide +kernel

private def box22839_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram45_run0 0 0 4 5 (108042922162158) true).map Grid.toRows)
private def box22839_13_gram45_right : Option (Grid 12) := box22839_13_gram45_rightRows.map Grid.ofRows
private theorem box22839_13_gram45_right_eq : splitChild? row22839Orientation.signs box22839_13_gram45_run0 0 0 4 5 (108042922162158) true = box22839_13_gram45_right := by decide +kernel

private def box22839_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram45_left.bind (run row22839Orientation.signs 12 0xb9a6a640a6b5b354a054b495a574a7439543435140516540))).map Grid.toRows)
private def box22839_13_gram46_run0 : Option (Grid 12) := box22839_13_gram46_run0Rows.map Grid.ofRows
private theorem box22839_13_gram46_run0_eq : (box22839_13_gram45_left.bind (run row22839Orientation.signs 12 0xb9a6a640a6b5b354a054b495a574a7439543435140516540)) = box22839_13_gram46_run0 := by decide +kernel

private theorem box22839_13_gram46_run : box22839_13_gram45_left.bind (run row22839Orientation.signs 12 0xb9a6a640a6b5b354a054b495a574a7439543435140516540) = box22839_13_gram46_run0 :=
  box22839_13_gram46_run0_eq

private def box22839_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram46_run0 0 0 0 5 (204939869034201) false).map Grid.toRows)
private def box22839_13_gram46_left : Option (Grid 12) := box22839_13_gram46_leftRows.map Grid.ofRows
private theorem box22839_13_gram46_left_eq : splitChild? row22839Orientation.signs box22839_13_gram46_run0 0 0 0 5 (204939869034201) false = box22839_13_gram46_left := by decide +kernel

private def box22839_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram46_run0 0 0 0 5 (204939869034201) true).map Grid.toRows)
private def box22839_13_gram46_right : Option (Grid 12) := box22839_13_gram46_rightRows.map Grid.ofRows
private theorem box22839_13_gram46_right_eq : splitChild? row22839Orientation.signs box22839_13_gram46_run0 0 0 0 5 (204939869034201) true = box22839_13_gram46_right := by decide +kernel

private def box22839_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram46_left.bind (run row22839Orientation.signs 25 0xa4b5b4a5a5b4b4a0b460a574b0547532b4a06490b4603210b095b054a0549543b04390436052735143514051215065405310))).map Grid.toRows)
private def box22839_13_gram47_run0 : Option (Grid 12) := box22839_13_gram47_run0Rows.map Grid.ofRows
private theorem box22839_13_gram47_run0_eq : (box22839_13_gram46_left.bind (run row22839Orientation.signs 25 0xa4b5b4a5a5b4b4a0b460a574b0547532b4a06490b4603210b095b054a0549543b04390436052735143514051215065405310)) = box22839_13_gram47_run0 := by decide +kernel

private theorem box22839_13_gram47_run : box22839_13_gram46_left.bind (run row22839Orientation.signs 25 0xa4b5b4a5a5b4b4a0b460a574b0547532b4a06490b4603210b095b054a0549543b04390436052735143514051215065405310) = box22839_13_gram47_run0 :=
  box22839_13_gram47_run0_eq

def box22839_13_gram47 : Tree 12 := .close 25 0xa4b5b4a5a5b4b4a0b460a574b0547532b4a06490b4603210b095b054a0549543b04390436052735143514051215065405310
private theorem box22839_13_gram47_checked : box22839_13_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram47_run (by decide +kernel)

private def box22839_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram46_right.bind (run row22839Orientation.signs 21 0xa4b5b4a5a5b4a574b4a0b460b0547532b4a06490b460b095b054a0549543b04390434351405132505310))).map Grid.toRows)
private def box22839_13_gram48_run0 : Option (Grid 12) := box22839_13_gram48_run0Rows.map Grid.ofRows
private theorem box22839_13_gram48_run0_eq : (box22839_13_gram46_right.bind (run row22839Orientation.signs 21 0xa4b5b4a5a5b4a574b4a0b460b0547532b4a06490b460b095b054a0549543b04390434351405132505310)) = box22839_13_gram48_run0 := by decide +kernel

private theorem box22839_13_gram48_run : box22839_13_gram46_right.bind (run row22839Orientation.signs 21 0xa4b5b4a5a5b4a574b4a0b460b0547532b4a06490b460b095b054a0549543b04390434351405132505310) = box22839_13_gram48_run0 :=
  box22839_13_gram48_run0_eq

def box22839_13_gram48 : Tree 12 := .close 21 0xa4b5b4a5a5b4a574b4a0b460b0547532b4a06490b460b095b054a0549543b04390434351405132505310
private theorem box22839_13_gram48_checked : box22839_13_gram48.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram48_run (by decide +kernel)

def box22839_13_gram46 : Tree 12 := .split 12 0xb9a6a640a6b5b354a054b495a574a7439543435140516540 0 5 (204939869034201) box22839_13_gram47 box22839_13_gram48
private theorem box22839_13_gram46_checked : box22839_13_gram46.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram46_run box22839_13_gram46_left_eq box22839_13_gram46_right_eq box22839_13_gram47_checked box22839_13_gram48_checked

private def box22839_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram45_right.bind (run row22839Orientation.signs 32 0x5483854384bab8a48574b8548541b4a0b46084bab854b054b4a0b46084bab054b4a0a0b9b895a974b054a054b960b460b095a784a574b054b960b46084bab895b095a784b054b960b46084bab895b095b054b960b460b095b054b043b9a6b3549853857195416490b49584759754715495439143904343514051))).map Grid.toRows)
private def box22839_13_gram49_run0 : Option (Grid 12) := box22839_13_gram49_run0Rows.map Grid.ofRows
private theorem box22839_13_gram49_run0_eq : (box22839_13_gram45_right.bind (run row22839Orientation.signs 32 0x5483854384bab8a48574b8548541b4a0b46084bab854b054b4a0b46084bab054b4a0a0b9b895a974b054a054b960b460b095a784a574b054b960b46084bab895b095a784b054b960b46084bab895b095b054b960b460b095b054b043b9a6b3549853857195416490b49584759754715495439143904343514051)) = box22839_13_gram49_run0 := by decide +kernel

private def box22839_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram49_run0.bind (run row22839Orientation.signs 29 0x5483854384bab8a48574b8548541b4a0b46084bab854b054b4a0b46084bab054b4a0a0b9b895a974b054a054b960b460b095a784a574b054b960))).map Grid.toRows)
private def box22839_13_gram49_run32 : Option (Grid 12) := box22839_13_gram49_run32Rows.map Grid.ofRows
private theorem box22839_13_gram49_run32_eq : (box22839_13_gram49_run0.bind (run row22839Orientation.signs 29 0x5483854384bab8a48574b8548541b4a0b46084bab854b054b4a0b46084bab054b4a0a0b9b895a974b054a054b960b460b095a784a574b054b960)) = box22839_13_gram49_run32 := by decide +kernel

private theorem box22839_13_gram49_run : box22839_13_gram45_right.bind (run row22839Orientation.signs 61 0x5483854384bab8a48574b8548541b4a0b46084bab854b054b4a0b46084bab054b4a0a0b9b895a974b054a054b960b460b095a784a574b054b960b46084bab895b095a784b054b960b46084bab895b095b054b960b460b095b054b043b9a6b3549853857195416490b49584759754715495439143904343514051) = box22839_13_gram49_run32 :=
  run_from_eq row22839Orientation.signs 32 29 0x5483854384bab8a48574b8548541b4a0b46084bab854b054b4a0b46084bab054b4a0a0b9b895a974b054a054b960b460b095a784a574b054b960b46084bab895b095a784b054b960b46084bab895b095b054b960b460b095b054b043b9a6b3549853857195416490b49584759754715495439143904343514051 box22839_13_gram49_run0_eq (box22839_13_gram49_run32_eq)

def box22839_13_gram49 : Tree 12 := .close 61 0x5483854384bab8a48574b8548541b4a0b46084bab854b054b4a0b46084bab054b4a0a0b9b895a974b054a054b960b460b095a784a574b054b960b46084bab895b095a784b054b960b46084bab895b095b054b960b460b095b054b043b9a6b3549853857195416490b49584759754715495439143904343514051
private theorem box22839_13_gram49_checked : box22839_13_gram49.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram49_run (by decide +kernel)

def box22839_13_gram45 : Tree 12 := .split 5 0x7532a640321021505310 4 5 (108042922162158) box22839_13_gram46 box22839_13_gram49
private theorem box22839_13_gram45_checked : box22839_13_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram45_run box22839_13_gram45_left_eq box22839_13_gram45_right_eq box22839_13_gram46_checked box22839_13_gram49_checked

def box22839_13_gram39 : Tree 12 := .split 5 0xa58785717154a0434351 0 5 (200919752232830) box22839_13_gram40 box22839_13_gram45
private theorem box22839_13_gram39_checked : box22839_13_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram39_run box22839_13_gram39_left_eq box22839_13_gram39_right_eq box22839_13_gram40_checked box22839_13_gram45_checked

def box22839_13_gram33 : Tree 12 := .split 2 0x75323210 4 5 (102952311494152) box22839_13_gram34 box22839_13_gram39
private theorem box22839_13_gram33_checked : box22839_13_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram33_run box22839_13_gram33_left_eq box22839_13_gram33_right_eq box22839_13_gram34_checked box22839_13_gram39_checked

def box22839_13_gram25 : Tree 12 := .split 3 0xa58764904051 0 5 (192879518630087) box22839_13_gram26 box22839_13_gram33
theorem box22839_13_gram25_checked : box22839_13_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram25_run box22839_13_gram25_left_eq box22839_13_gram25_right_eq box22839_13_gram26_checked box22839_13_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
