module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27639_3_start : Option (Grid 12) := box27639_3_startRows.map Grid.ofRows
private theorem box27639_3_start_eq : (some (angleStart row27639Pattern row27639Cuts (204896190859312, 205265626766245))) = box27639_3_start := by decide +kernel

private def box27639_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_start.bind (run row27639Orientation.signs 2 0x86b19140))).map Grid.toRows)
private def box27639_3_gram0_run0 : Option (Grid 12) := box27639_3_gram0_run0Rows.map Grid.ofRows
private theorem box27639_3_gram0_run0_eq : (box27639_3_start.bind (run row27639Orientation.signs 2 0x86b19140)) = box27639_3_gram0_run0 := by decide +kernel

private theorem box27639_3_gram0_run : box27639_3_start.bind (run row27639Orientation.signs 2 0x86b19140) = box27639_3_gram0_run0 :=
  box27639_3_gram0_run0_eq

private def box27639_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram0_run0 0 0 1 9 (124132867808171) false).map Grid.toRows)
private def box27639_3_gram0_left : Option (Grid 12) := box27639_3_gram0_leftRows.map Grid.ofRows
private theorem box27639_3_gram0_left_eq : splitChild? row27639Orientation.signs box27639_3_gram0_run0 0 0 1 9 (124132867808171) false = box27639_3_gram0_left := by decide +kernel

private def box27639_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram0_run0 0 0 1 9 (124132867808171) true).map Grid.toRows)
private def box27639_3_gram0_right : Option (Grid 12) := box27639_3_gram0_rightRows.map Grid.ofRows
private theorem box27639_3_gram0_right_eq : splitChild? row27639Orientation.signs box27639_3_gram0_run0 0 0 1 9 (124132867808171) true = box27639_3_gram0_right := by decide +kernel

private def box27639_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861))).map Grid.toRows)
private def box27639_3_gram1_run0 : Option (Grid 12) := box27639_3_gram1_run0Rows.map Grid.ofRows
private theorem box27639_3_gram1_run0_eq : (box27639_3_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861)) = box27639_3_gram1_run0 := by decide +kernel

private theorem box27639_3_gram1_run : box27639_3_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861) = box27639_3_gram1_run0 :=
  box27639_3_gram1_run0_eq

private def box27639_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram1_run0 0 0 1 11 (59607258269574) false).map Grid.toRows)
private def box27639_3_gram1_left : Option (Grid 12) := box27639_3_gram1_leftRows.map Grid.ofRows
private theorem box27639_3_gram1_left_eq : splitChild? row27639Orientation.signs box27639_3_gram1_run0 0 0 1 11 (59607258269574) false = box27639_3_gram1_left := by decide +kernel

private def box27639_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram1_run0 0 0 1 11 (59607258269574) true).map Grid.toRows)
private def box27639_3_gram1_right : Option (Grid 12) := box27639_3_gram1_rightRows.map Grid.ofRows
private theorem box27639_3_gram1_right_eq : splitChild? row27639Orientation.signs box27639_3_gram1_run0 0 0 1 11 (59607258269574) true = box27639_3_gram1_right := by decide +kernel

private def box27639_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram1_left.bind (run row27639Orientation.signs 10 0x918698b196b16194819391b661949681986191b6))).map Grid.toRows)
private def box27639_3_gram2_run0 : Option (Grid 12) := box27639_3_gram2_run0Rows.map Grid.ofRows
private theorem box27639_3_gram2_run0_eq : (box27639_3_gram1_left.bind (run row27639Orientation.signs 10 0x918698b196b16194819391b661949681986191b6)) = box27639_3_gram2_run0 := by decide +kernel

private theorem box27639_3_gram2_run : box27639_3_gram1_left.bind (run row27639Orientation.signs 10 0x918698b196b16194819391b661949681986191b6) = box27639_3_gram2_run0 :=
  box27639_3_gram2_run0_eq

def box27639_3_gram2 : Tree 12 := .close 10 0x918698b196b16194819391b661949681986191b6
private theorem box27639_3_gram2_checked : box27639_3_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_3_gram2_run (by decide +kernel)

private def box27639_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram1_right.bind (run row27639Orientation.signs 12 0x6194819365b19186619496b898b6918696b898b6b18686b1))).map Grid.toRows)
private def box27639_3_gram3_run0 : Option (Grid 12) := box27639_3_gram3_run0Rows.map Grid.ofRows
private theorem box27639_3_gram3_run0_eq : (box27639_3_gram1_right.bind (run row27639Orientation.signs 12 0x6194819365b19186619496b898b6918696b898b6b18686b1)) = box27639_3_gram3_run0 := by decide +kernel

private theorem box27639_3_gram3_run : box27639_3_gram1_right.bind (run row27639Orientation.signs 12 0x6194819365b19186619496b898b6918696b898b6b18686b1) = box27639_3_gram3_run0 :=
  box27639_3_gram3_run0_eq

private def box27639_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram3_run0 0 0 1 9 (92183066883581) false).map Grid.toRows)
private def box27639_3_gram3_left : Option (Grid 12) := box27639_3_gram3_leftRows.map Grid.ofRows
private theorem box27639_3_gram3_left_eq : splitChild? row27639Orientation.signs box27639_3_gram3_run0 0 0 1 9 (92183066883581) false = box27639_3_gram3_left := by decide +kernel

private def box27639_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram3_run0 0 0 1 9 (92183066883581) true).map Grid.toRows)
private def box27639_3_gram3_right : Option (Grid 12) := box27639_3_gram3_rightRows.map Grid.ofRows
private theorem box27639_3_gram3_right_eq : splitChild? row27639Orientation.signs box27639_3_gram3_run0 0 0 1 9 (92183066883581) true = box27639_3_gram3_right := by decide +kernel

private def box27639_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram3_left.bind (run row27639Orientation.signs 12 0x916561848493819398b196b1869165914391968198619561))).map Grid.toRows)
private def box27639_3_gram4_run0 : Option (Grid 12) := box27639_3_gram4_run0Rows.map Grid.ofRows
private theorem box27639_3_gram4_run0_eq : (box27639_3_gram3_left.bind (run row27639Orientation.signs 12 0x916561848493819398b196b1869165914391968198619561)) = box27639_3_gram4_run0 := by decide +kernel

private theorem box27639_3_gram4_run : box27639_3_gram3_left.bind (run row27639Orientation.signs 12 0x916561848493819398b196b1869165914391968198619561) = box27639_3_gram4_run0 :=
  box27639_3_gram4_run0_eq

def box27639_3_gram4 : Tree 12 := .close 12 0x916561848493819398b196b1869165914391968198619561
private theorem box27639_3_gram4_checked : box27639_3_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_3_gram4_run (by decide +kernel)

private def box27639_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram3_right.bind (run row27639Orientation.signs 31 0xa920a287a295a09550919261826152615061a051a8419231602121906120321092b660948493819396819861b26150614031216061946094819343919031))).map Grid.toRows)
private def box27639_3_gram5_run0 : Option (Grid 12) := box27639_3_gram5_run0Rows.map Grid.ofRows
private theorem box27639_3_gram5_run0_eq : (box27639_3_gram3_right.bind (run row27639Orientation.signs 31 0xa920a287a295a09550919261826152615061a051a8419231602121906120321092b660948493819396819861b26150614031216061946094819343919031)) = box27639_3_gram5_run0 := by decide +kernel

private theorem box27639_3_gram5_run : box27639_3_gram3_right.bind (run row27639Orientation.signs 31 0xa920a287a295a09550919261826152615061a051a8419231602121906120321092b660948493819396819861b26150614031216061946094819343919031) = box27639_3_gram5_run0 :=
  box27639_3_gram5_run0_eq

def box27639_3_gram5 : Tree 12 := .close 31 0xa920a287a295a09550919261826152615061a051a8419231602121906120321092b660948493819396819861b26150614031216061946094819343919031
private theorem box27639_3_gram5_checked : box27639_3_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_3_gram5_run (by decide +kernel)

def box27639_3_gram3 : Tree 12 := .split 12 0x6194819365b19186619496b898b6918696b898b6b18686b1 1 9 (92183066883581) box27639_3_gram4 box27639_3_gram5
private theorem box27639_3_gram3_checked : box27639_3_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_3_gram3_run box27639_3_gram3_left_eq box27639_3_gram3_right_eq box27639_3_gram4_checked box27639_3_gram5_checked

def box27639_3_gram1 : Tree 12 := .split 3 0xa19496819861 1 11 (59607258269574) box27639_3_gram2 box27639_3_gram3
private theorem box27639_3_gram1_checked : box27639_3_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_3_gram1_run box27639_3_gram1_left_eq box27639_3_gram1_right_eq box27639_3_gram2_checked box27639_3_gram3_checked

private def box27639_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_3_gram6_run0 : Option (Grid 12) := box27639_3_gram6_run0Rows.map Grid.ofRows
private theorem box27639_3_gram6_run0_eq : (box27639_3_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_3_gram6_run0 := by decide +kernel

private theorem box27639_3_gram6_run : box27639_3_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_3_gram6_run0 :=
  box27639_3_gram6_run0_eq

private def box27639_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram6_run0 0 0 1 11 (59607258269574) false).map Grid.toRows)
private def box27639_3_gram6_left : Option (Grid 12) := box27639_3_gram6_leftRows.map Grid.ofRows
private theorem box27639_3_gram6_left_eq : splitChild? row27639Orientation.signs box27639_3_gram6_run0 0 0 1 11 (59607258269574) false = box27639_3_gram6_left := by decide +kernel

private def box27639_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram6_run0 0 0 1 11 (59607258269574) true).map Grid.toRows)
private def box27639_3_gram6_right : Option (Grid 12) := box27639_3_gram6_rightRows.map Grid.ofRows
private theorem box27639_3_gram6_right_eq : splitChild? row27639Orientation.signs box27639_3_gram6_run0 0 0 1 11 (59607258269574) true = box27639_3_gram6_right := by decide +kernel

private theorem box27639_3_gram7_run : box27639_3_gram6_left.bind (run row27639Orientation.signs 0 0x0) = box27639_3_gram6_left :=
  run_from_zero row27639Orientation.signs 0 box27639_3_gram6_left

private def box27639_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram6_left 0 0 1 9 (164699247287208) false).map Grid.toRows)
private def box27639_3_gram7_left : Option (Grid 12) := box27639_3_gram7_leftRows.map Grid.ofRows
private theorem box27639_3_gram7_left_eq : splitChild? row27639Orientation.signs box27639_3_gram6_left 0 0 1 9 (164699247287208) false = box27639_3_gram7_left := by decide +kernel

private def box27639_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram6_left 0 0 1 9 (164699247287208) true).map Grid.toRows)
private def box27639_3_gram7_right : Option (Grid 12) := box27639_3_gram7_rightRows.map Grid.ofRows
private theorem box27639_3_gram7_right_eq : splitChild? row27639Orientation.signs box27639_3_gram6_left 0 0 1 9 (164699247287208) true = box27639_3_gram7_right := by decide +kernel

private def box27639_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram7_left.bind (run row27639Orientation.signs 12 0x60212160b06160212160a395619460949681819398619031))).map Grid.toRows)
private def box27639_3_gram8_run0 : Option (Grid 12) := box27639_3_gram8_run0Rows.map Grid.ofRows
private theorem box27639_3_gram8_run0_eq : (box27639_3_gram7_left.bind (run row27639Orientation.signs 12 0x60212160b06160212160a395619460949681819398619031)) = box27639_3_gram8_run0 := by decide +kernel

private theorem box27639_3_gram8_run : box27639_3_gram7_left.bind (run row27639Orientation.signs 12 0x60212160b06160212160a395619460949681819398619031) = box27639_3_gram8_run0 :=
  box27639_3_gram8_run0_eq

private def box27639_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram8_run0 0 0 1 11 (38217761713108) false).map Grid.toRows)
private def box27639_3_gram8_left : Option (Grid 12) := box27639_3_gram8_leftRows.map Grid.ofRows
private theorem box27639_3_gram8_left_eq : splitChild? row27639Orientation.signs box27639_3_gram8_run0 0 0 1 11 (38217761713108) false = box27639_3_gram8_left := by decide +kernel

private def box27639_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram8_run0 0 0 1 11 (38217761713108) true).map Grid.toRows)
private def box27639_3_gram8_right : Option (Grid 12) := box27639_3_gram8_rightRows.map Grid.ofRows
private theorem box27639_3_gram8_right_eq : splitChild? row27639Orientation.signs box27639_3_gram8_run0 0 0 1 11 (38217761713108) true = box27639_3_gram8_right := by decide +kernel

private def box27639_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram8_left.bind (run row27639Orientation.signs 6 0x8461a05186b150b1b4613210))).map Grid.toRows)
private def box27639_3_gram9_run0 : Option (Grid 12) := box27639_3_gram9_run0Rows.map Grid.ofRows
private theorem box27639_3_gram9_run0_eq : (box27639_3_gram8_left.bind (run row27639Orientation.signs 6 0x8461a05186b150b1b4613210)) = box27639_3_gram9_run0 := by decide +kernel

private theorem box27639_3_gram9_run : box27639_3_gram8_left.bind (run row27639Orientation.signs 6 0x8461a05186b150b1b4613210) = box27639_3_gram9_run0 :=
  box27639_3_gram9_run0_eq

private def box27639_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram9_run0 0 0 1 9 (144416057547689) false).map Grid.toRows)
private def box27639_3_gram9_left : Option (Grid 12) := box27639_3_gram9_leftRows.map Grid.ofRows
private theorem box27639_3_gram9_left_eq : splitChild? row27639Orientation.signs box27639_3_gram9_run0 0 0 1 9 (144416057547689) false = box27639_3_gram9_left := by decide +kernel

private def box27639_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram9_run0 0 0 1 9 (144416057547689) true).map Grid.toRows)
private def box27639_3_gram9_right : Option (Grid 12) := box27639_3_gram9_rightRows.map Grid.ofRows
private theorem box27639_3_gram9_right_eq : splitChild? row27639Orientation.signs box27639_3_gram9_run0 0 0 1 9 (144416057547689) true = box27639_3_gram9_right := by decide +kernel

private def box27639_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram9_left.bind (run row27639Orientation.signs 2 0x96b19681))).map Grid.toRows)
private def box27639_3_gram10_run0 : Option (Grid 12) := box27639_3_gram10_run0Rows.map Grid.ofRows
private theorem box27639_3_gram10_run0_eq : (box27639_3_gram9_left.bind (run row27639Orientation.signs 2 0x96b19681)) = box27639_3_gram10_run0 := by decide +kernel

private theorem box27639_3_gram10_run : box27639_3_gram9_left.bind (run row27639Orientation.signs 2 0x96b19681) = box27639_3_gram10_run0 :=
  box27639_3_gram10_run0_eq

def box27639_3_gram10 : Tree 12 := .close 2 0x96b19681
private theorem box27639_3_gram10_checked : box27639_3_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27639_3_gram10_run (by decide +kernel)

private def box27639_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram9_right.bind (run row27639Orientation.signs 32 0x52a3a2635263a6b2a3b2ba92ba626352a63265b132b1b361b26192615261a6419641634196319231a290216092306120b210321052a9a28792b6a095b094609465b152b150b16381b461b2618261a841a341b4314031602121609230a19563946194b094609484938193439140919031))).map Grid.toRows)
private def box27639_3_gram11_run0 : Option (Grid 12) := box27639_3_gram11_run0Rows.map Grid.ofRows
private theorem box27639_3_gram11_run0_eq : (box27639_3_gram9_right.bind (run row27639Orientation.signs 32 0x52a3a2635263a6b2a3b2ba92ba626352a63265b132b1b361b26192615261a6419641634196319231a290216092306120b210321052a9a28792b6a095b094609465b152b150b16381b461b2618261a841a341b4314031602121609230a19563946194b094609484938193439140919031)) = box27639_3_gram11_run0 := by decide +kernel

private def box27639_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram11_run0.bind (run row27639Orientation.signs 24 0x52a3a2635263a6b2a3b2ba92ba626352a63265b132b1b361b26192615261a6419641634196319231a290216092306120))).map Grid.toRows)
private def box27639_3_gram11_run32 : Option (Grid 12) := box27639_3_gram11_run32Rows.map Grid.ofRows
private theorem box27639_3_gram11_run32_eq : (box27639_3_gram11_run0.bind (run row27639Orientation.signs 24 0x52a3a2635263a6b2a3b2ba92ba626352a63265b132b1b361b26192615261a6419641634196319231a290216092306120)) = box27639_3_gram11_run32 := by decide +kernel

private theorem box27639_3_gram11_run : box27639_3_gram9_right.bind (run row27639Orientation.signs 56 0x52a3a2635263a6b2a3b2ba92ba626352a63265b132b1b361b26192615261a6419641634196319231a290216092306120b210321052a9a28792b6a095b094609465b152b150b16381b461b2618261a841a341b4314031602121609230a19563946194b094609484938193439140919031) = box27639_3_gram11_run32 :=
  run_from_eq row27639Orientation.signs 32 24 0x52a3a2635263a6b2a3b2ba92ba626352a63265b132b1b361b26192615261a6419641634196319231a290216092306120b210321052a9a28792b6a095b094609465b152b150b16381b461b2618261a841a341b4314031602121609230a19563946194b094609484938193439140919031 box27639_3_gram11_run0_eq (box27639_3_gram11_run32_eq)

def box27639_3_gram11 : Tree 12 := .close 56 0x52a3a2635263a6b2a3b2ba92ba626352a63265b132b1b361b26192615261a6419641634196319231a290216092306120b210321052a9a28792b6a095b094609465b152b150b16381b461b2618261a841a341b4314031602121609230a19563946194b094609484938193439140919031
private theorem box27639_3_gram11_checked : box27639_3_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27639_3_gram11_run (by decide +kernel)

def box27639_3_gram9 : Tree 12 := .split 6 0x8461a05186b150b1b4613210 1 9 (144416057547689) box27639_3_gram10 box27639_3_gram11
private theorem box27639_3_gram9_checked : box27639_3_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27639_3_gram9_run box27639_3_gram9_left_eq box27639_3_gram9_right_eq box27639_3_gram10_checked box27639_3_gram11_checked

private def box27639_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram8_right.bind (run row27639Orientation.signs 4 0x8461526165b13210))).map Grid.toRows)
private def box27639_3_gram12_run0 : Option (Grid 12) := box27639_3_gram12_run0Rows.map Grid.ofRows
private theorem box27639_3_gram12_run0_eq : (box27639_3_gram8_right.bind (run row27639Orientation.signs 4 0x8461526165b13210)) = box27639_3_gram12_run0 := by decide +kernel

private theorem box27639_3_gram12_run : box27639_3_gram8_right.bind (run row27639Orientation.signs 4 0x8461526165b13210) = box27639_3_gram12_run0 :=
  box27639_3_gram12_run0_eq

private def box27639_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram12_run0 0 0 1 9 (144416057547689) false).map Grid.toRows)
private def box27639_3_gram12_left : Option (Grid 12) := box27639_3_gram12_leftRows.map Grid.ofRows
private theorem box27639_3_gram12_left_eq : splitChild? row27639Orientation.signs box27639_3_gram12_run0 0 0 1 9 (144416057547689) false = box27639_3_gram12_left := by decide +kernel

private def box27639_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram12_run0 0 0 1 9 (144416057547689) true).map Grid.toRows)
private def box27639_3_gram12_right : Option (Grid 12) := box27639_3_gram12_rightRows.map Grid.ofRows
private theorem box27639_3_gram12_right_eq : splitChild? row27639Orientation.signs box27639_3_gram12_run0 0 0 1 9 (144416057547689) true = box27639_3_gram12_right := by decide +kernel

private def box27639_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram12_left.bind (run row27639Orientation.signs 5 0x61206094403143919031))).map Grid.toRows)
private def box27639_3_gram13_run0 : Option (Grid 12) := box27639_3_gram13_run0Rows.map Grid.ofRows
private theorem box27639_3_gram13_run0_eq : (box27639_3_gram12_left.bind (run row27639Orientation.signs 5 0x61206094403143919031)) = box27639_3_gram13_run0 := by decide +kernel

private theorem box27639_3_gram13_run : box27639_3_gram12_left.bind (run row27639Orientation.signs 5 0x61206094403143919031) = box27639_3_gram13_run0 :=
  box27639_3_gram13_run0_eq

def box27639_3_gram13 : Tree 12 := .close 5 0x61206094403143919031
private theorem box27639_3_gram13_checked : box27639_3_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27639_3_gram13_run (by decide +kernel)

private def box27639_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram12_right.bind (run row27639Orientation.signs 32 0x10535362526150616341602121306120321052a9a28792b63265609465b16381b2618261a8414031216092305210a195639461946094849381934391509140919031))).map Grid.toRows)
private def box27639_3_gram14_run0 : Option (Grid 12) := box27639_3_gram14_run0Rows.map Grid.ofRows
private theorem box27639_3_gram14_run0_eq : (box27639_3_gram12_right.bind (run row27639Orientation.signs 32 0x10535362526150616341602121306120321052a9a28792b63265609465b16381b2618261a8414031216092305210a195639461946094849381934391509140919031)) = box27639_3_gram14_run0 := by decide +kernel

private def box27639_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram14_run0.bind (run row27639Orientation.signs 1 0x1053))).map Grid.toRows)
private def box27639_3_gram14_run32 : Option (Grid 12) := box27639_3_gram14_run32Rows.map Grid.ofRows
private theorem box27639_3_gram14_run32_eq : (box27639_3_gram14_run0.bind (run row27639Orientation.signs 1 0x1053)) = box27639_3_gram14_run32 := by decide +kernel

private theorem box27639_3_gram14_run : box27639_3_gram12_right.bind (run row27639Orientation.signs 33 0x10535362526150616341602121306120321052a9a28792b63265609465b16381b2618261a8414031216092305210a195639461946094849381934391509140919031) = box27639_3_gram14_run32 :=
  run_from_eq row27639Orientation.signs 32 1 0x10535362526150616341602121306120321052a9a28792b63265609465b16381b2618261a8414031216092305210a195639461946094849381934391509140919031 box27639_3_gram14_run0_eq (box27639_3_gram14_run32_eq)

def box27639_3_gram14 : Tree 12 := .close 33 0x10535362526150616341602121306120321052a9a28792b63265609465b16381b2618261a8414031216092305210a195639461946094849381934391509140919031
private theorem box27639_3_gram14_checked : box27639_3_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27639_3_gram14_run (by decide +kernel)

def box27639_3_gram12 : Tree 12 := .split 4 0x8461526165b13210 1 9 (144416057547689) box27639_3_gram13 box27639_3_gram14
private theorem box27639_3_gram12_checked : box27639_3_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27639_3_gram12_run box27639_3_gram12_left_eq box27639_3_gram12_right_eq box27639_3_gram13_checked box27639_3_gram14_checked

def box27639_3_gram8 : Tree 12 := .split 12 0x60212160b06160212160a395619460949681819398619031 1 11 (38217761713108) box27639_3_gram9 box27639_3_gram12
private theorem box27639_3_gram8_checked : box27639_3_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_3_gram8_run box27639_3_gram8_left_eq box27639_3_gram8_right_eq box27639_3_gram9_checked box27639_3_gram12_checked

private def box27639_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram7_right.bind (run row27639Orientation.signs 2 0x98b196b1))).map Grid.toRows)
private def box27639_3_gram15_run0 : Option (Grid 12) := box27639_3_gram15_run0Rows.map Grid.ofRows
private theorem box27639_3_gram15_run0_eq : (box27639_3_gram7_right.bind (run row27639Orientation.signs 2 0x98b196b1)) = box27639_3_gram15_run0 := by decide +kernel

private theorem box27639_3_gram15_run : box27639_3_gram7_right.bind (run row27639Orientation.signs 2 0x98b196b1) = box27639_3_gram15_run0 :=
  box27639_3_gram15_run0_eq

private def box27639_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram15_run0 0 0 1 11 (38217761713108) false).map Grid.toRows)
private def box27639_3_gram15_left : Option (Grid 12) := box27639_3_gram15_leftRows.map Grid.ofRows
private theorem box27639_3_gram15_left_eq : splitChild? row27639Orientation.signs box27639_3_gram15_run0 0 0 1 11 (38217761713108) false = box27639_3_gram15_left := by decide +kernel

private def box27639_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram15_run0 0 0 1 11 (38217761713108) true).map Grid.toRows)
private def box27639_3_gram15_right : Option (Grid 12) := box27639_3_gram15_rightRows.map Grid.ofRows
private theorem box27639_3_gram15_right_eq : splitChild? row27639Orientation.signs box27639_3_gram15_run0 0 0 1 11 (38217761713108) true = box27639_3_gram15_right := by decide +kernel

private theorem box27639_3_gram16_run : box27639_3_gram15_left.bind (run row27639Orientation.signs 0 0x0) = box27639_3_gram15_left :=
  run_from_zero row27639Orientation.signs 0 box27639_3_gram15_left

private def box27639_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram15_left 0 0 1 9 (184982437026726) false).map Grid.toRows)
private def box27639_3_gram16_left : Option (Grid 12) := box27639_3_gram16_leftRows.map Grid.ofRows
private theorem box27639_3_gram16_left_eq : splitChild? row27639Orientation.signs box27639_3_gram15_left 0 0 1 9 (184982437026726) false = box27639_3_gram16_left := by decide +kernel

private def box27639_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram15_left 0 0 1 9 (184982437026726) true).map Grid.toRows)
private def box27639_3_gram16_right : Option (Grid 12) := box27639_3_gram16_rightRows.map Grid.ofRows
private theorem box27639_3_gram16_right_eq : splitChild? row27639Orientation.signs box27639_3_gram15_left 0 0 1 9 (184982437026726) true = box27639_3_gram16_right := by decide +kernel

private def box27639_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram16_left.bind (run row27639Orientation.signs 25 0x60212160a84160212160804365b1846163416021216061206094a051543140315210a1958493819380b14391b09150919031))).map Grid.toRows)
private def box27639_3_gram17_run0 : Option (Grid 12) := box27639_3_gram17_run0Rows.map Grid.ofRows
private theorem box27639_3_gram17_run0_eq : (box27639_3_gram16_left.bind (run row27639Orientation.signs 25 0x60212160a84160212160804365b1846163416021216061206094a051543140315210a1958493819380b14391b09150919031)) = box27639_3_gram17_run0 := by decide +kernel

private theorem box27639_3_gram17_run : box27639_3_gram16_left.bind (run row27639Orientation.signs 25 0x60212160a84160212160804365b1846163416021216061206094a051543140315210a1958493819380b14391b09150919031) = box27639_3_gram17_run0 :=
  box27639_3_gram17_run0_eq

private def box27639_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram17_run0 0 0 1 11 (27523013434875) false).map Grid.toRows)
private def box27639_3_gram17_left : Option (Grid 12) := box27639_3_gram17_leftRows.map Grid.ofRows
private theorem box27639_3_gram17_left_eq : splitChild? row27639Orientation.signs box27639_3_gram17_run0 0 0 1 11 (27523013434875) false = box27639_3_gram17_left := by decide +kernel

private def box27639_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram17_run0 0 0 1 11 (27523013434875) true).map Grid.toRows)
private def box27639_3_gram17_right : Option (Grid 12) := box27639_3_gram17_rightRows.map Grid.ofRows
private theorem box27639_3_gram17_right_eq : splitChild? row27639Orientation.signs box27639_3_gram17_run0 0 0 1 11 (27523013434875) true = box27639_3_gram17_right := by decide +kernel

private def box27639_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram17_left.bind (run row27639Orientation.signs 32 0xa87282b1b261a821a2902130321082a7a28792b63295a095b261826152619231a290a9402130b21092b6b0949283a06282b132b1b261a651b341b43121b0b2103210a287a095b09486b195b165b182b1b461b261b451b351b051))).map Grid.toRows)
private def box27639_3_gram18_run0 : Option (Grid 12) := box27639_3_gram18_run0Rows.map Grid.ofRows
private theorem box27639_3_gram18_run0_eq : (box27639_3_gram17_left.bind (run row27639Orientation.signs 32 0xa87282b1b261a821a2902130321082a7a28792b63295a095b261826152619231a290a9402130b21092b6b0949283a06282b132b1b261a651b341b43121b0b2103210a287a095b09486b195b165b182b1b461b261b451b351b051)) = box27639_3_gram18_run0 := by decide +kernel

private def box27639_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram18_run0.bind (run row27639Orientation.signs 13 0xa87282b1b261a821a2902130321082a7a28792b63295a095b261))).map Grid.toRows)
private def box27639_3_gram18_run32 : Option (Grid 12) := box27639_3_gram18_run32Rows.map Grid.ofRows
private theorem box27639_3_gram18_run32_eq : (box27639_3_gram18_run0.bind (run row27639Orientation.signs 13 0xa87282b1b261a821a2902130321082a7a28792b63295a095b261)) = box27639_3_gram18_run32 := by decide +kernel

private theorem box27639_3_gram18_run : box27639_3_gram17_left.bind (run row27639Orientation.signs 45 0xa87282b1b261a821a2902130321082a7a28792b63295a095b261826152619231a290a9402130b21092b6b0949283a06282b132b1b261a651b341b43121b0b2103210a287a095b09486b195b165b182b1b461b261b451b351b051) = box27639_3_gram18_run32 :=
  run_from_eq row27639Orientation.signs 32 13 0xa87282b1b261a821a2902130321082a7a28792b63295a095b261826152619231a290a9402130b21092b6b0949283a06282b132b1b261a651b341b43121b0b2103210a287a095b09486b195b165b182b1b461b261b451b351b051 box27639_3_gram18_run0_eq (box27639_3_gram18_run32_eq)

def box27639_3_gram18 : Tree 12 := .close 45 0xa87282b1b261a821a2902130321082a7a28792b63295a095b261826152619231a290a9402130b21092b6b0949283a06282b132b1b261a651b341b43121b0b2103210a287a095b09486b195b165b182b1b461b261b451b351b051
private theorem box27639_3_gram18_checked : box27639_3_gram18.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box27639_3_gram18_run (by decide +kernel)

private def box27639_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram17_right.bind (run row27639Orientation.signs 32 0x652152902130321052a9a28792b6a295926532659253b26182615261a841923184902130b210321092b66395a19592653265809398b196b186b195b165b163b1b091b381b26152612160))).map Grid.toRows)
private def box27639_3_gram19_run0 : Option (Grid 12) := box27639_3_gram19_run0Rows.map Grid.ofRows
private theorem box27639_3_gram19_run0_eq : (box27639_3_gram17_right.bind (run row27639Orientation.signs 32 0x652152902130321052a9a28792b6a295926532659253b26182615261a841923184902130b210321092b66395a19592653265809398b196b186b195b165b163b1b091b381b26152612160)) = box27639_3_gram19_run0 := by decide +kernel

private def box27639_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram19_run0.bind (run row27639Orientation.signs 5 0x652152902130321052a9))).map Grid.toRows)
private def box27639_3_gram19_run32 : Option (Grid 12) := box27639_3_gram19_run32Rows.map Grid.ofRows
private theorem box27639_3_gram19_run32_eq : (box27639_3_gram19_run0.bind (run row27639Orientation.signs 5 0x652152902130321052a9)) = box27639_3_gram19_run32 := by decide +kernel

private theorem box27639_3_gram19_run : box27639_3_gram17_right.bind (run row27639Orientation.signs 37 0x652152902130321052a9a28792b6a295926532659253b26182615261a841923184902130b210321092b66395a19592653265809398b196b186b195b165b163b1b091b381b26152612160) = box27639_3_gram19_run32 :=
  run_from_eq row27639Orientation.signs 32 5 0x652152902130321052a9a28792b6a295926532659253b26182615261a841923184902130b210321092b66395a19592653265809398b196b186b195b165b163b1b091b381b26152612160 box27639_3_gram19_run0_eq (box27639_3_gram19_run32_eq)

def box27639_3_gram19 : Tree 12 := .close 37 0x652152902130321052a9a28792b6a295926532659253b26182615261a841923184902130b210321092b66395a19592653265809398b196b186b195b165b163b1b091b381b26152612160
private theorem box27639_3_gram19_checked : box27639_3_gram19.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box27639_3_gram19_run (by decide +kernel)

def box27639_3_gram17 : Tree 12 := .split 25 0x60212160a84160212160804365b1846163416021216061206094a051543140315210a1958493819380b14391b09150919031 1 11 (27523013434875) box27639_3_gram18 box27639_3_gram19
private theorem box27639_3_gram17_checked : box27639_3_gram17.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box27639_3_gram17_run box27639_3_gram17_left_eq box27639_3_gram17_right_eq box27639_3_gram18_checked box27639_3_gram19_checked

private def box27639_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram16_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_3_gram20_run0 : Option (Grid 12) := box27639_3_gram20_run0Rows.map Grid.ofRows
private theorem box27639_3_gram20_run0_eq : (box27639_3_gram16_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_3_gram20_run0 := by decide +kernel

private theorem box27639_3_gram20_run : box27639_3_gram16_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_3_gram20_run0 :=
  box27639_3_gram20_run0_eq

def box27639_3_gram20 : Tree 12 := .close 1 0x9051
private theorem box27639_3_gram20_checked : box27639_3_gram20.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27639_3_gram20_run (by decide +kernel)

def box27639_3_gram16 : Tree 12 := .split 0 0x0 1 9 (184982437026726) box27639_3_gram17 box27639_3_gram20
private theorem box27639_3_gram16_checked : box27639_3_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box27639_3_gram16_run box27639_3_gram16_left_eq box27639_3_gram16_right_eq box27639_3_gram17_checked box27639_3_gram20_checked

private def box27639_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram15_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_3_gram21_run0 : Option (Grid 12) := box27639_3_gram21_run0Rows.map Grid.ofRows
private theorem box27639_3_gram21_run0_eq : (box27639_3_gram15_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_3_gram21_run0 := by decide +kernel

private theorem box27639_3_gram21_run : box27639_3_gram15_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_3_gram21_run0 :=
  box27639_3_gram21_run0_eq

def box27639_3_gram21 : Tree 12 := .close 1 0xb091
private theorem box27639_3_gram21_checked : box27639_3_gram21.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27639_3_gram21_run (by decide +kernel)

def box27639_3_gram15 : Tree 12 := .split 2 0x98b196b1 1 11 (38217761713108) box27639_3_gram16 box27639_3_gram21
private theorem box27639_3_gram15_checked : box27639_3_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_3_gram15_run box27639_3_gram15_left_eq box27639_3_gram15_right_eq box27639_3_gram16_checked box27639_3_gram21_checked

def box27639_3_gram7 : Tree 12 := .split 0 0x0 1 9 (164699247287208) box27639_3_gram8 box27639_3_gram15
private theorem box27639_3_gram7_checked : box27639_3_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_3_gram7_run box27639_3_gram7_left_eq box27639_3_gram7_right_eq box27639_3_gram8_checked box27639_3_gram15_checked

private def box27639_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram6_right.bind (run row27639Orientation.signs 6 0x96b898b6609498b196b186b1))).map Grid.toRows)
private def box27639_3_gram22_run0 : Option (Grid 12) := box27639_3_gram22_run0Rows.map Grid.ofRows
private theorem box27639_3_gram22_run0_eq : (box27639_3_gram6_right.bind (run row27639Orientation.signs 6 0x96b898b6609498b196b186b1)) = box27639_3_gram22_run0 := by decide +kernel

private theorem box27639_3_gram22_run : box27639_3_gram6_right.bind (run row27639Orientation.signs 6 0x96b898b6609498b196b186b1) = box27639_3_gram22_run0 :=
  box27639_3_gram22_run0_eq

private def box27639_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram22_run0 0 0 1 9 (155117015891068) false).map Grid.toRows)
private def box27639_3_gram22_left : Option (Grid 12) := box27639_3_gram22_leftRows.map Grid.ofRows
private theorem box27639_3_gram22_left_eq : splitChild? row27639Orientation.signs box27639_3_gram22_run0 0 0 1 9 (155117015891068) false = box27639_3_gram22_left := by decide +kernel

private def box27639_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_3_gram22_run0 0 0 1 9 (155117015891068) true).map Grid.toRows)
private def box27639_3_gram22_right : Option (Grid 12) := box27639_3_gram22_rightRows.map Grid.ofRows
private theorem box27639_3_gram22_right_eq : splitChild? row27639Orientation.signs box27639_3_gram22_run0 0 0 1 9 (155117015891068) true = box27639_3_gram22_right := by decide +kernel

private def box27639_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram22_left.bind (run row27639Orientation.signs 32 0x3210326521655261219052a9a28792b6925365b182615261a8412160612032106094928365b1849163918461b26182614031602121603210b186639461946094849381934391903160212160))).map Grid.toRows)
private def box27639_3_gram23_run0 : Option (Grid 12) := box27639_3_gram23_run0Rows.map Grid.ofRows
private theorem box27639_3_gram23_run0_eq : (box27639_3_gram22_left.bind (run row27639Orientation.signs 32 0x3210326521655261219052a9a28792b6925365b182615261a8412160612032106094928365b1849163918461b26182614031602121603210b186639461946094849381934391903160212160)) = box27639_3_gram23_run0 := by decide +kernel

private def box27639_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram23_run0.bind (run row27639Orientation.signs 6 0x3210326521655261219052a9))).map Grid.toRows)
private def box27639_3_gram23_run32 : Option (Grid 12) := box27639_3_gram23_run32Rows.map Grid.ofRows
private theorem box27639_3_gram23_run32_eq : (box27639_3_gram23_run0.bind (run row27639Orientation.signs 6 0x3210326521655261219052a9)) = box27639_3_gram23_run32 := by decide +kernel

private theorem box27639_3_gram23_run : box27639_3_gram22_left.bind (run row27639Orientation.signs 38 0x3210326521655261219052a9a28792b6925365b182615261a8412160612032106094928365b1849163918461b26182614031602121603210b186639461946094849381934391903160212160) = box27639_3_gram23_run32 :=
  run_from_eq row27639Orientation.signs 32 6 0x3210326521655261219052a9a28792b6925365b182615261a8412160612032106094928365b1849163918461b26182614031602121603210b186639461946094849381934391903160212160 box27639_3_gram23_run0_eq (box27639_3_gram23_run32_eq)

def box27639_3_gram23 : Tree 12 := .close 38 0x3210326521655261219052a9a28792b6925365b182615261a8412160612032106094928365b1849163918461b26182614031602121603210b186639461946094849381934391903160212160
private theorem box27639_3_gram23_checked : box27639_3_gram23.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box27639_3_gram23_run (by decide +kernel)

private def box27639_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_3_gram22_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_3_gram24_run0 : Option (Grid 12) := box27639_3_gram24_run0Rows.map Grid.ofRows
private theorem box27639_3_gram24_run0_eq : (box27639_3_gram22_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_3_gram24_run0 := by decide +kernel

private theorem box27639_3_gram24_run : box27639_3_gram22_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_3_gram24_run0 :=
  box27639_3_gram24_run0_eq

def box27639_3_gram24 : Tree 12 := .close 1 0xb091
private theorem box27639_3_gram24_checked : box27639_3_gram24.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box27639_3_gram24_run (by decide +kernel)

def box27639_3_gram22 : Tree 12 := .split 6 0x96b898b6609498b196b186b1 1 9 (155117015891068) box27639_3_gram23 box27639_3_gram24
private theorem box27639_3_gram22_checked : box27639_3_gram22.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_3_gram22_run box27639_3_gram22_left_eq box27639_3_gram22_right_eq box27639_3_gram23_checked box27639_3_gram24_checked

def box27639_3_gram6 : Tree 12 := .split 1 0xa195 1 11 (59607258269574) box27639_3_gram7 box27639_3_gram22
private theorem box27639_3_gram6_checked : box27639_3_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_3_gram6_run box27639_3_gram6_left_eq box27639_3_gram6_right_eq box27639_3_gram7_checked box27639_3_gram22_checked

def box27639_3_gram0 : Tree 12 := .split 2 0x86b19140 1 9 (124132867808171) box27639_3_gram1 box27639_3_gram6
private theorem box27639_3_gram0_checked : box27639_3_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_3_start = true :=
  Tree.checkToFrom_split_eq box27639_3_gram0_run box27639_3_gram0_left_eq box27639_3_gram0_right_eq box27639_3_gram1_checked box27639_3_gram6_checked

def box27639_3 : CoherenceTree 12 := .box box27639_3_gram0

theorem box27639_3_checked : box27639_3.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27639_3_gram0)
    box27639_3_start_eq box27639_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
