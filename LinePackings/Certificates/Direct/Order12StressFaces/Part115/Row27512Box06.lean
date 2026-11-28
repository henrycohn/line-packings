module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27512 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27512_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27512Pattern row27512Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27512_6_start : Option (Grid 12) := box27512_6_startRows.map Grid.ofRows
private theorem box27512_6_start_eq : (some (angleStart row27512Pattern row27512Cuts (206004498580110, 206373934487043))) = box27512_6_start := by decide +kernel

private def box27512_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_start.bind (run row27512Orientation.signs 4 0xb18696b186b19140))).map Grid.toRows)
private def box27512_6_gram0_run0 : Option (Grid 12) := box27512_6_gram0_run0Rows.map Grid.ofRows
private theorem box27512_6_gram0_run0_eq : (box27512_6_start.bind (run row27512Orientation.signs 4 0xb18696b186b19140)) = box27512_6_gram0_run0 := by decide +kernel

private theorem box27512_6_gram0_run : box27512_6_start.bind (run row27512Orientation.signs 4 0xb18696b186b19140) = box27512_6_gram0_run0 :=
  box27512_6_gram0_run0_eq

private def box27512_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram0_run0 0 0 3 11 (-113219021286511) false).map Grid.toRows)
private def box27512_6_gram0_left : Option (Grid 12) := box27512_6_gram0_leftRows.map Grid.ofRows
private theorem box27512_6_gram0_left_eq : splitChild? row27512Orientation.signs box27512_6_gram0_run0 0 0 3 11 (-113219021286511) false = box27512_6_gram0_left := by decide +kernel

private def box27512_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram0_run0 0 0 3 11 (-113219021286511) true).map Grid.toRows)
private def box27512_6_gram0_right : Option (Grid 12) := box27512_6_gram0_rightRows.map Grid.ofRows
private theorem box27512_6_gram0_right_eq : splitChild? row27512Orientation.signs box27512_6_gram0_run0 0 0 3 11 (-113219021286511) true = box27512_6_gram0_right := by decide +kernel

private def box27512_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram0_left.bind (run row27512Orientation.signs 1 0x63b1))).map Grid.toRows)
private def box27512_6_gram1_run0 : Option (Grid 12) := box27512_6_gram1_run0Rows.map Grid.ofRows
private theorem box27512_6_gram1_run0_eq : (box27512_6_gram0_left.bind (run row27512Orientation.signs 1 0x63b1)) = box27512_6_gram1_run0 := by decide +kernel

private theorem box27512_6_gram1_run : box27512_6_gram0_left.bind (run row27512Orientation.signs 1 0x63b1) = box27512_6_gram1_run0 :=
  box27512_6_gram1_run0_eq

private def box27512_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram1_run0 0 0 3 11 (-159796477886777) false).map Grid.toRows)
private def box27512_6_gram1_left : Option (Grid 12) := box27512_6_gram1_leftRows.map Grid.ofRows
private theorem box27512_6_gram1_left_eq : splitChild? row27512Orientation.signs box27512_6_gram1_run0 0 0 3 11 (-159796477886777) false = box27512_6_gram1_left := by decide +kernel

private def box27512_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram1_run0 0 0 3 11 (-159796477886777) true).map Grid.toRows)
private def box27512_6_gram1_right : Option (Grid 12) := box27512_6_gram1_rightRows.map Grid.ofRows
private theorem box27512_6_gram1_right_eq : splitChild? row27512Orientation.signs box27512_6_gram1_run0 0 0 3 11 (-159796477886777) true = box27512_6_gram1_right := by decide +kernel

private def box27512_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram1_left.bind (run row27512Orientation.signs 7 0x63b9b3a896b4b493ba5363b143b1))).map Grid.toRows)
private def box27512_6_gram2_run0 : Option (Grid 12) := box27512_6_gram2_run0Rows.map Grid.ofRows
private theorem box27512_6_gram2_run0_eq : (box27512_6_gram1_left.bind (run row27512Orientation.signs 7 0x63b9b3a896b4b493ba5363b143b1)) = box27512_6_gram2_run0 := by decide +kernel

private theorem box27512_6_gram2_run : box27512_6_gram1_left.bind (run row27512Orientation.signs 7 0x63b9b3a896b4b493ba5363b143b1) = box27512_6_gram2_run0 :=
  box27512_6_gram2_run0_eq

def box27512_6_gram2 : Tree 12 := .close 7 0x63b9b3a896b4b493ba5363b143b1
private theorem box27512_6_gram2_checked : box27512_6_gram2.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27512_6_gram2_run (by decide +kernel)

private def box27512_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram1_right.bind (run row27512Orientation.signs 15 0x61206031612063b9b3616031612063b9b163b361603163b9968363b998b3))).map Grid.toRows)
private def box27512_6_gram3_run0 : Option (Grid 12) := box27512_6_gram3_run0Rows.map Grid.ofRows
private theorem box27512_6_gram3_run0_eq : (box27512_6_gram1_right.bind (run row27512Orientation.signs 15 0x61206031612063b9b3616031612063b9b163b361603163b9968363b998b3)) = box27512_6_gram3_run0 := by decide +kernel

private theorem box27512_6_gram3_run : box27512_6_gram1_right.bind (run row27512Orientation.signs 15 0x61206031612063b9b3616031612063b9b163b361603163b9968363b998b3) = box27512_6_gram3_run0 :=
  box27512_6_gram3_run0_eq

def box27512_6_gram3 : Tree 12 := .close 15 0x61206031612063b9b3616031612063b9b163b361603163b9968363b998b3
private theorem box27512_6_gram3_checked : box27512_6_gram3.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27512_6_gram3_run (by decide +kernel)

def box27512_6_gram1 : Tree 12 := .split 1 0x63b1 3 11 (-159796477886777) box27512_6_gram2 box27512_6_gram3
private theorem box27512_6_gram1_checked : box27512_6_gram1.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27512_6_gram1_run box27512_6_gram1_left_eq box27512_6_gram1_right_eq box27512_6_gram2_checked box27512_6_gram3_checked

private theorem box27512_6_gram4_run : box27512_6_gram0_right.bind (run row27512Orientation.signs 0 0x0) = box27512_6_gram0_right :=
  run_from_zero row27512Orientation.signs 0 box27512_6_gram0_right

private def box27512_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram0_right 0 0 3 11 (-66641564686245) false).map Grid.toRows)
private def box27512_6_gram4_left : Option (Grid 12) := box27512_6_gram4_leftRows.map Grid.ofRows
private theorem box27512_6_gram4_left_eq : splitChild? row27512Orientation.signs box27512_6_gram0_right 0 0 3 11 (-66641564686245) false = box27512_6_gram4_left := by decide +kernel

private def box27512_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram0_right 0 0 3 11 (-66641564686245) true).map Grid.toRows)
private def box27512_6_gram4_right : Option (Grid 12) := box27512_6_gram4_rightRows.map Grid.ofRows
private theorem box27512_6_gram4_right_eq : splitChild? row27512Orientation.signs box27512_6_gram0_right 0 0 3 11 (-66641564686245) true = box27512_6_gram4_right := by decide +kernel

private def box27512_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1))).map Grid.toRows)
private def box27512_6_gram5_run0 : Option (Grid 12) := box27512_6_gram5_run0Rows.map Grid.ofRows
private theorem box27512_6_gram5_run0_eq : (box27512_6_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1)) = box27512_6_gram5_run0 := by decide +kernel

private theorem box27512_6_gram5_run : box27512_6_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1) = box27512_6_gram5_run0 :=
  box27512_6_gram5_run0_eq

private def box27512_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram5_run0 0 0 1 11 (58497554159164) false).map Grid.toRows)
private def box27512_6_gram5_left : Option (Grid 12) := box27512_6_gram5_leftRows.map Grid.ofRows
private theorem box27512_6_gram5_left_eq : splitChild? row27512Orientation.signs box27512_6_gram5_run0 0 0 1 11 (58497554159164) false = box27512_6_gram5_left := by decide +kernel

private def box27512_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram5_run0 0 0 1 11 (58497554159164) true).map Grid.toRows)
private def box27512_6_gram5_right : Option (Grid 12) := box27512_6_gram5_rightRows.map Grid.ofRows
private theorem box27512_6_gram5_right_eq : splitChild? row27512Orientation.signs box27512_6_gram5_run0 0 0 1 11 (58497554159164) true = box27512_6_gram5_right := by decide +kernel

private def box27512_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram5_left.bind (run row27512Orientation.signs 1 0x2160))).map Grid.toRows)
private def box27512_6_gram6_run0 : Option (Grid 12) := box27512_6_gram6_run0Rows.map Grid.ofRows
private theorem box27512_6_gram6_run0_eq : (box27512_6_gram5_left.bind (run row27512Orientation.signs 1 0x2160)) = box27512_6_gram6_run0 := by decide +kernel

private theorem box27512_6_gram6_run : box27512_6_gram5_left.bind (run row27512Orientation.signs 1 0x2160) = box27512_6_gram6_run0 :=
  box27512_6_gram6_run0_eq

private def box27512_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram6_run0 0 0 3 11 (-89930292986378) false).map Grid.toRows)
private def box27512_6_gram6_left : Option (Grid 12) := box27512_6_gram6_leftRows.map Grid.ofRows
private theorem box27512_6_gram6_left_eq : splitChild? row27512Orientation.signs box27512_6_gram6_run0 0 0 3 11 (-89930292986378) false = box27512_6_gram6_left := by decide +kernel

private def box27512_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram6_run0 0 0 3 11 (-89930292986378) true).map Grid.toRows)
private def box27512_6_gram6_right : Option (Grid 12) := box27512_6_gram6_rightRows.map Grid.ofRows
private theorem box27512_6_gram6_right_eq : splitChild? row27512Orientation.signs box27512_6_gram6_run0 0 0 3 11 (-89930292986378) true = box27512_6_gram6_right := by decide +kernel

private def box27512_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram6_left.bind (run row27512Orientation.signs 13 0x612060316120603161206031619491b363b9918698b3968363b1))).map Grid.toRows)
private def box27512_6_gram7_run0 : Option (Grid 12) := box27512_6_gram7_run0Rows.map Grid.ofRows
private theorem box27512_6_gram7_run0_eq : (box27512_6_gram6_left.bind (run row27512Orientation.signs 13 0x612060316120603161206031619491b363b9918698b3968363b1)) = box27512_6_gram7_run0 := by decide +kernel

private theorem box27512_6_gram7_run : box27512_6_gram6_left.bind (run row27512Orientation.signs 13 0x612060316120603161206031619491b363b9918698b3968363b1) = box27512_6_gram7_run0 :=
  box27512_6_gram7_run0_eq

def box27512_6_gram7 : Tree 12 := .close 13 0x612060316120603161206031619491b363b9918698b3968363b1
private theorem box27512_6_gram7_checked : box27512_6_gram7.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27512_6_gram7_run (by decide +kernel)

private def box27512_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram6_right.bind (run row27512Orientation.signs 13 0x60212160602121606031619491b39683b21063b991b898b3b031))).map Grid.toRows)
private def box27512_6_gram8_run0 : Option (Grid 12) := box27512_6_gram8_run0Rows.map Grid.ofRows
private theorem box27512_6_gram8_run0_eq : (box27512_6_gram6_right.bind (run row27512Orientation.signs 13 0x60212160602121606031619491b39683b21063b991b898b3b031)) = box27512_6_gram8_run0 := by decide +kernel

private theorem box27512_6_gram8_run : box27512_6_gram6_right.bind (run row27512Orientation.signs 13 0x60212160602121606031619491b39683b21063b991b898b3b031) = box27512_6_gram8_run0 :=
  box27512_6_gram8_run0_eq

private def box27512_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram8_run0 0 0 1 11 (39280831122571) false).map Grid.toRows)
private def box27512_6_gram8_left : Option (Grid 12) := box27512_6_gram8_leftRows.map Grid.ofRows
private theorem box27512_6_gram8_left_eq : splitChild? row27512Orientation.signs box27512_6_gram8_run0 0 0 1 11 (39280831122571) false = box27512_6_gram8_left := by decide +kernel

private def box27512_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_6_gram8_run0 0 0 1 11 (39280831122571) true).map Grid.toRows)
private def box27512_6_gram8_right : Option (Grid 12) := box27512_6_gram8_rightRows.map Grid.ofRows
private theorem box27512_6_gram8_right_eq : splitChild? row27512Orientation.signs box27512_6_gram8_run0 0 0 1 11 (39280831122571) true = box27512_6_gram8_right := by decide +kernel

private def box27512_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram8_left.bind (run row27512Orientation.signs 13 0xb36232b1b26163212130b210321032b663b1b261b0312160b210))).map Grid.toRows)
private def box27512_6_gram9_run0 : Option (Grid 12) := box27512_6_gram9_run0Rows.map Grid.ofRows
private theorem box27512_6_gram9_run0_eq : (box27512_6_gram8_left.bind (run row27512Orientation.signs 13 0xb36232b1b26163212130b210321032b663b1b261b0312160b210)) = box27512_6_gram9_run0 := by decide +kernel

private theorem box27512_6_gram9_run : box27512_6_gram8_left.bind (run row27512Orientation.signs 13 0xb36232b1b26163212130b210321032b663b1b261b0312160b210) = box27512_6_gram9_run0 :=
  box27512_6_gram9_run0_eq

def box27512_6_gram9 : Tree 12 := .close 13 0xb36232b1b26163212130b210321032b663b1b261b0312160b210
private theorem box27512_6_gram9_checked : box27512_6_gram9.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27512_6_gram9_run (by decide +kernel)

private def box27512_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram8_right.bind (run row27512Orientation.signs 13 0x321032b621b6619491b3b2612130b210321032b663b1b261b031))).map Grid.toRows)
private def box27512_6_gram10_run0 : Option (Grid 12) := box27512_6_gram10_run0Rows.map Grid.ofRows
private theorem box27512_6_gram10_run0_eq : (box27512_6_gram8_right.bind (run row27512Orientation.signs 13 0x321032b621b6619491b3b2612130b210321032b663b1b261b031)) = box27512_6_gram10_run0 := by decide +kernel

private theorem box27512_6_gram10_run : box27512_6_gram8_right.bind (run row27512Orientation.signs 13 0x321032b621b6619491b3b2612130b210321032b663b1b261b031) = box27512_6_gram10_run0 :=
  box27512_6_gram10_run0_eq

def box27512_6_gram10 : Tree 12 := .close 13 0x321032b621b6619491b3b2612130b210321032b663b1b261b031
private theorem box27512_6_gram10_checked : box27512_6_gram10.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27512_6_gram10_run (by decide +kernel)

def box27512_6_gram8 : Tree 12 := .split 13 0x60212160602121606031619491b39683b21063b991b898b3b031 1 11 (39280831122571) box27512_6_gram9 box27512_6_gram10
private theorem box27512_6_gram8_checked : box27512_6_gram8.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27512_6_gram8_run box27512_6_gram8_left_eq box27512_6_gram8_right_eq box27512_6_gram9_checked box27512_6_gram10_checked

def box27512_6_gram6 : Tree 12 := .split 1 0x2160 3 11 (-89930292986378) box27512_6_gram7 box27512_6_gram8
private theorem box27512_6_gram6_checked : box27512_6_gram6.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27512_6_gram6_run box27512_6_gram6_left_eq box27512_6_gram6_right_eq box27512_6_gram7_checked box27512_6_gram8_checked

private def box27512_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram5_right.bind (run row27512Orientation.signs 13 0x6120603161206031612060316120603163b961b89683816363b1))).map Grid.toRows)
private def box27512_6_gram11_run0 : Option (Grid 12) := box27512_6_gram11_run0Rows.map Grid.ofRows
private theorem box27512_6_gram11_run0_eq : (box27512_6_gram5_right.bind (run row27512Orientation.signs 13 0x6120603161206031612060316120603163b961b89683816363b1)) = box27512_6_gram11_run0 := by decide +kernel

private theorem box27512_6_gram11_run : box27512_6_gram5_right.bind (run row27512Orientation.signs 13 0x6120603161206031612060316120603163b961b89683816363b1) = box27512_6_gram11_run0 :=
  box27512_6_gram11_run0_eq

def box27512_6_gram11 : Tree 12 := .close 13 0x6120603161206031612060316120603163b961b89683816363b1
private theorem box27512_6_gram11_checked : box27512_6_gram11.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27512_6_gram11_run (by decide +kernel)

def box27512_6_gram5 : Tree 12 := .split 6 0x63b99683b06163b998b363b1 1 11 (58497554159164) box27512_6_gram6 box27512_6_gram11
private theorem box27512_6_gram5_checked : box27512_6_gram5.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27512_6_gram5_run box27512_6_gram5_left_eq box27512_6_gram5_right_eq box27512_6_gram6_checked box27512_6_gram11_checked

private def box27512_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram4_right.bind (run row27512Orientation.signs 32 0x632121306120321021b3b263b16332b1b2616031213061203210b39898b3b16363b132b1b2616031216061206031602121606120b3986031619498b391b3b16363b191b8b398609498b3b16396b8b39898b3968363b1b39898b363b8b39898b3))).map Grid.toRows)
private def box27512_6_gram12_run0 : Option (Grid 12) := box27512_6_gram12_run0Rows.map Grid.ofRows
private theorem box27512_6_gram12_run0_eq : (box27512_6_gram4_right.bind (run row27512Orientation.signs 32 0x632121306120321021b3b263b16332b1b2616031213061203210b39898b3b16363b132b1b2616031216061206031602121606120b3986031619498b391b3b16363b191b8b398609498b3b16396b8b39898b3968363b1b39898b363b8b39898b3)) = box27512_6_gram12_run0 := by decide +kernel

private def box27512_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_6_gram12_run0.bind (run row27512Orientation.signs 16 0x632121306120321021b3b263b16332b1b2616031213061203210b39898b3b163))).map Grid.toRows)
private def box27512_6_gram12_run32 : Option (Grid 12) := box27512_6_gram12_run32Rows.map Grid.ofRows
private theorem box27512_6_gram12_run32_eq : (box27512_6_gram12_run0.bind (run row27512Orientation.signs 16 0x632121306120321021b3b263b16332b1b2616031213061203210b39898b3b163)) = box27512_6_gram12_run32 := by decide +kernel

private theorem box27512_6_gram12_run : box27512_6_gram4_right.bind (run row27512Orientation.signs 48 0x632121306120321021b3b263b16332b1b2616031213061203210b39898b3b16363b132b1b2616031216061206031602121606120b3986031619498b391b3b16363b191b8b398609498b3b16396b8b39898b3968363b1b39898b363b8b39898b3) = box27512_6_gram12_run32 :=
  run_from_eq row27512Orientation.signs 32 16 0x632121306120321021b3b263b16332b1b2616031213061203210b39898b3b16363b132b1b2616031216061206031602121606120b3986031619498b391b3b16363b191b8b398609498b3b16396b8b39898b3968363b1b39898b363b8b39898b3 box27512_6_gram12_run0_eq (box27512_6_gram12_run32_eq)

def box27512_6_gram12 : Tree 12 := .close 48 0x632121306120321021b3b263b16332b1b2616031213061203210b39898b3b16363b132b1b2616031216061206031602121606120b3986031619498b391b3b16363b191b8b398609498b3b16396b8b39898b3968363b1b39898b363b8b39898b3
private theorem box27512_6_gram12_checked : box27512_6_gram12.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27512_6_gram12_run (by decide +kernel)

def box27512_6_gram4 : Tree 12 := .split 0 0x0 3 11 (-66641564686245) box27512_6_gram5 box27512_6_gram12
private theorem box27512_6_gram4_checked : box27512_6_gram4.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27512_6_gram4_run box27512_6_gram4_left_eq box27512_6_gram4_right_eq box27512_6_gram5_checked box27512_6_gram12_checked

def box27512_6_gram0 : Tree 12 := .split 4 0xb18696b186b19140 3 11 (-113219021286511) box27512_6_gram1 box27512_6_gram4
private theorem box27512_6_gram0_checked : box27512_6_gram0.checkToFrom row27512Orientation.signs (fun _ => false) box27512_6_start = true :=
  Tree.checkToFrom_split_eq box27512_6_gram0_run box27512_6_gram0_left_eq box27512_6_gram0_right_eq box27512_6_gram1_checked box27512_6_gram4_checked

def box27512_6 : CoherenceTree 12 := .box box27512_6_gram0

theorem box27512_6_checked : box27512_6.withAngles row27512Pattern row27512Orientation.signs row27512Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27512Pattern) (s := row27512Orientation.signs) (cuts := row27512Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27512_6_gram0)
    box27512_6_start_eq box27512_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
