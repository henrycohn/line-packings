module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27512 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27512_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27512Pattern row27512Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27512_5_start : Option (Grid 12) := box27512_5_startRows.map Grid.ofRows
private theorem box27512_5_start_eq : (some (angleStart row27512Pattern row27512Cuts (205635062673177, 206004498580110))) = box27512_5_start := by decide +kernel

private def box27512_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_start.bind (run row27512Orientation.signs 2 0xb18696b1))).map Grid.toRows)
private def box27512_5_gram0_run0 : Option (Grid 12) := box27512_5_gram0_run0Rows.map Grid.ofRows
private theorem box27512_5_gram0_run0_eq : (box27512_5_start.bind (run row27512Orientation.signs 2 0xb18696b1)) = box27512_5_gram0_run0 := by decide +kernel

private theorem box27512_5_gram0_run : box27512_5_start.bind (run row27512Orientation.signs 2 0xb18696b1) = box27512_5_gram0_run0 :=
  box27512_5_gram0_run0_eq

private def box27512_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram0_run0 0 0 3 11 (-112494026408898) false).map Grid.toRows)
private def box27512_5_gram0_left : Option (Grid 12) := box27512_5_gram0_leftRows.map Grid.ofRows
private theorem box27512_5_gram0_left_eq : splitChild? row27512Orientation.signs box27512_5_gram0_run0 0 0 3 11 (-112494026408898) false = box27512_5_gram0_left := by decide +kernel

private def box27512_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram0_run0 0 0 3 11 (-112494026408898) true).map Grid.toRows)
private def box27512_5_gram0_right : Option (Grid 12) := box27512_5_gram0_rightRows.map Grid.ofRows
private theorem box27512_5_gram0_right_eq : splitChild? row27512Orientation.signs box27512_5_gram0_run0 0 0 3 11 (-112494026408898) true = box27512_5_gram0_right := by decide +kernel

private def box27512_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram0_left.bind (run row27512Orientation.signs 1 0x63b1))).map Grid.toRows)
private def box27512_5_gram1_run0 : Option (Grid 12) := box27512_5_gram1_run0Rows.map Grid.ofRows
private theorem box27512_5_gram1_run0_eq : (box27512_5_gram0_left.bind (run row27512Orientation.signs 1 0x63b1)) = box27512_5_gram1_run0 := by decide +kernel

private theorem box27512_5_gram1_run : box27512_5_gram0_left.bind (run row27512Orientation.signs 1 0x63b1) = box27512_5_gram1_run0 :=
  box27512_5_gram1_run0_eq

private def box27512_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram1_run0 0 0 3 11 (-159249262494504) false).map Grid.toRows)
private def box27512_5_gram1_left : Option (Grid 12) := box27512_5_gram1_leftRows.map Grid.ofRows
private theorem box27512_5_gram1_left_eq : splitChild? row27512Orientation.signs box27512_5_gram1_run0 0 0 3 11 (-159249262494504) false = box27512_5_gram1_left := by decide +kernel

private def box27512_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram1_run0 0 0 3 11 (-159249262494504) true).map Grid.toRows)
private def box27512_5_gram1_right : Option (Grid 12) := box27512_5_gram1_rightRows.map Grid.ofRows
private theorem box27512_5_gram1_right_eq : splitChild? row27512Orientation.signs box27512_5_gram1_run0 0 0 3 11 (-159249262494504) true = box27512_5_gram1_right := by decide +kernel

private def box27512_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram1_left.bind (run row27512Orientation.signs 7 0x63b9b3a896b4b493ba5363b143b1))).map Grid.toRows)
private def box27512_5_gram2_run0 : Option (Grid 12) := box27512_5_gram2_run0Rows.map Grid.ofRows
private theorem box27512_5_gram2_run0_eq : (box27512_5_gram1_left.bind (run row27512Orientation.signs 7 0x63b9b3a896b4b493ba5363b143b1)) = box27512_5_gram2_run0 := by decide +kernel

private theorem box27512_5_gram2_run : box27512_5_gram1_left.bind (run row27512Orientation.signs 7 0x63b9b3a896b4b493ba5363b143b1) = box27512_5_gram2_run0 :=
  box27512_5_gram2_run0_eq

def box27512_5_gram2 : Tree 12 := .close 7 0x63b9b3a896b4b493ba5363b143b1
private theorem box27512_5_gram2_checked : box27512_5_gram2.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27512_5_gram2_run (by decide +kernel)

private def box27512_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram1_right.bind (run row27512Orientation.signs 22 0x6031602121b0612063b9b261b061b031603121606120b163b3616031612063b9b361603163b9968363b998b3))).map Grid.toRows)
private def box27512_5_gram3_run0 : Option (Grid 12) := box27512_5_gram3_run0Rows.map Grid.ofRows
private theorem box27512_5_gram3_run0_eq : (box27512_5_gram1_right.bind (run row27512Orientation.signs 22 0x6031602121b0612063b9b261b061b031603121606120b163b3616031612063b9b361603163b9968363b998b3)) = box27512_5_gram3_run0 := by decide +kernel

private theorem box27512_5_gram3_run : box27512_5_gram1_right.bind (run row27512Orientation.signs 22 0x6031602121b0612063b9b261b061b031603121606120b163b3616031612063b9b361603163b9968363b998b3) = box27512_5_gram3_run0 :=
  box27512_5_gram3_run0_eq

def box27512_5_gram3 : Tree 12 := .close 22 0x6031602121b0612063b9b261b061b031603121606120b163b3616031612063b9b361603163b9968363b998b3
private theorem box27512_5_gram3_checked : box27512_5_gram3.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27512_5_gram3_run (by decide +kernel)

def box27512_5_gram1 : Tree 12 := .split 1 0x63b1 3 11 (-159249262494504) box27512_5_gram2 box27512_5_gram3
private theorem box27512_5_gram1_checked : box27512_5_gram1.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27512_5_gram1_run box27512_5_gram1_left_eq box27512_5_gram1_right_eq box27512_5_gram2_checked box27512_5_gram3_checked

private theorem box27512_5_gram4_run : box27512_5_gram0_right.bind (run row27512Orientation.signs 0 0x0) = box27512_5_gram0_right :=
  run_from_zero row27512Orientation.signs 0 box27512_5_gram0_right

private def box27512_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram0_right 0 0 3 11 (-65738790323292) false).map Grid.toRows)
private def box27512_5_gram4_left : Option (Grid 12) := box27512_5_gram4_leftRows.map Grid.ofRows
private theorem box27512_5_gram4_left_eq : splitChild? row27512Orientation.signs box27512_5_gram0_right 0 0 3 11 (-65738790323292) false = box27512_5_gram4_left := by decide +kernel

private def box27512_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram0_right 0 0 3 11 (-65738790323292) true).map Grid.toRows)
private def box27512_5_gram4_right : Option (Grid 12) := box27512_5_gram4_rightRows.map Grid.ofRows
private theorem box27512_5_gram4_right_eq : splitChild? row27512Orientation.signs box27512_5_gram0_right 0 0 3 11 (-65738790323292) true = box27512_5_gram4_right := by decide +kernel

private def box27512_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1))).map Grid.toRows)
private def box27512_5_gram5_run0 : Option (Grid 12) := box27512_5_gram5_run0Rows.map Grid.ofRows
private theorem box27512_5_gram5_run0_eq : (box27512_5_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1)) = box27512_5_gram5_run0 := by decide +kernel

private theorem box27512_5_gram5_run : box27512_5_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1) = box27512_5_gram5_run0 :=
  box27512_5_gram5_run0_eq

private def box27512_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram5_run0 0 0 1 11 (59335173510043) false).map Grid.toRows)
private def box27512_5_gram5_left : Option (Grid 12) := box27512_5_gram5_leftRows.map Grid.ofRows
private theorem box27512_5_gram5_left_eq : splitChild? row27512Orientation.signs box27512_5_gram5_run0 0 0 1 11 (59335173510043) false = box27512_5_gram5_left := by decide +kernel

private def box27512_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram5_run0 0 0 1 11 (59335173510043) true).map Grid.toRows)
private def box27512_5_gram5_right : Option (Grid 12) := box27512_5_gram5_rightRows.map Grid.ofRows
private theorem box27512_5_gram5_right_eq : splitChild? row27512Orientation.signs box27512_5_gram5_run0 0 0 1 11 (59335173510043) true = box27512_5_gram5_right := by decide +kernel

private def box27512_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram5_left.bind (run row27512Orientation.signs 2 0x216063b1))).map Grid.toRows)
private def box27512_5_gram6_run0 : Option (Grid 12) := box27512_5_gram6_run0Rows.map Grid.ofRows
private theorem box27512_5_gram6_run0_eq : (box27512_5_gram5_left.bind (run row27512Orientation.signs 2 0x216063b1)) = box27512_5_gram6_run0 := by decide +kernel

private theorem box27512_5_gram6_run : box27512_5_gram5_left.bind (run row27512Orientation.signs 2 0x216063b1) = box27512_5_gram6_run0 :=
  box27512_5_gram6_run0_eq

private def box27512_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram6_run0 0 0 3 11 (-89116408366095) false).map Grid.toRows)
private def box27512_5_gram6_left : Option (Grid 12) := box27512_5_gram6_leftRows.map Grid.ofRows
private theorem box27512_5_gram6_left_eq : splitChild? row27512Orientation.signs box27512_5_gram6_run0 0 0 3 11 (-89116408366095) false = box27512_5_gram6_left := by decide +kernel

private def box27512_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram6_run0 0 0 3 11 (-89116408366095) true).map Grid.toRows)
private def box27512_5_gram6_right : Option (Grid 12) := box27512_5_gram6_rightRows.map Grid.ofRows
private theorem box27512_5_gram6_right_eq : splitChild? row27512Orientation.signs box27512_5_gram6_run0 0 0 3 11 (-89116408366095) true = box27512_5_gram6_right := by decide +kernel

private def box27512_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram6_left.bind (run row27512Orientation.signs 11 0x6120603161206031612060316120603163b9968363b1))).map Grid.toRows)
private def box27512_5_gram7_run0 : Option (Grid 12) := box27512_5_gram7_run0Rows.map Grid.ofRows
private theorem box27512_5_gram7_run0_eq : (box27512_5_gram6_left.bind (run row27512Orientation.signs 11 0x6120603161206031612060316120603163b9968363b1)) = box27512_5_gram7_run0 := by decide +kernel

private theorem box27512_5_gram7_run : box27512_5_gram6_left.bind (run row27512Orientation.signs 11 0x6120603161206031612060316120603163b9968363b1) = box27512_5_gram7_run0 :=
  box27512_5_gram7_run0_eq

def box27512_5_gram7 : Tree 12 := .close 11 0x6120603161206031612060316120603163b9968363b1
private theorem box27512_5_gram7_checked : box27512_5_gram7.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27512_5_gram7_run (by decide +kernel)

private def box27512_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram6_right.bind (run row27512Orientation.signs 14 0x6021216060316021216063b96194609491b39683b21091b898b3b031))).map Grid.toRows)
private def box27512_5_gram8_run0 : Option (Grid 12) := box27512_5_gram8_run0Rows.map Grid.ofRows
private theorem box27512_5_gram8_run0_eq : (box27512_5_gram6_right.bind (run row27512Orientation.signs 14 0x6021216060316021216063b96194609491b39683b21091b898b3b031)) = box27512_5_gram8_run0 := by decide +kernel

private theorem box27512_5_gram8_run : box27512_5_gram6_right.bind (run row27512Orientation.signs 14 0x6021216060316021216063b96194609491b39683b21091b898b3b031) = box27512_5_gram8_run0 :=
  box27512_5_gram8_run0_eq

private def box27512_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram8_run0 0 0 1 11 (39159363873864) false).map Grid.toRows)
private def box27512_5_gram8_left : Option (Grid 12) := box27512_5_gram8_leftRows.map Grid.ofRows
private theorem box27512_5_gram8_left_eq : splitChild? row27512Orientation.signs box27512_5_gram8_run0 0 0 1 11 (39159363873864) false = box27512_5_gram8_left := by decide +kernel

private def box27512_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_5_gram8_run0 0 0 1 11 (39159363873864) true).map Grid.toRows)
private def box27512_5_gram8_right : Option (Grid 12) := box27512_5_gram8_rightRows.map Grid.ofRows
private theorem box27512_5_gram8_right_eq : splitChild? row27512Orientation.signs box27512_5_gram8_run0 0 0 1 11 (39159363873864) true = box27512_5_gram8_right := by decide +kernel

private def box27512_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram8_left.bind (run row27512Orientation.signs 12 0xb36232b1b26163212130b21032b663b1b261b031b2103210))).map Grid.toRows)
private def box27512_5_gram9_run0 : Option (Grid 12) := box27512_5_gram9_run0Rows.map Grid.ofRows
private theorem box27512_5_gram9_run0_eq : (box27512_5_gram8_left.bind (run row27512Orientation.signs 12 0xb36232b1b26163212130b21032b663b1b261b031b2103210)) = box27512_5_gram9_run0 := by decide +kernel

private theorem box27512_5_gram9_run : box27512_5_gram8_left.bind (run row27512Orientation.signs 12 0xb36232b1b26163212130b21032b663b1b261b031b2103210) = box27512_5_gram9_run0 :=
  box27512_5_gram9_run0_eq

def box27512_5_gram9 : Tree 12 := .close 12 0xb36232b1b26163212130b21032b663b1b261b031b2103210
private theorem box27512_5_gram9_checked : box27512_5_gram9.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27512_5_gram9_run (by decide +kernel)

private def box27512_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram8_right.bind (run row27512Orientation.signs 20 0x21b6619491b321b3b26363b2b362b261326163212130b210321032b6619491b363b1b261b0312160))).map Grid.toRows)
private def box27512_5_gram10_run0 : Option (Grid 12) := box27512_5_gram10_run0Rows.map Grid.ofRows
private theorem box27512_5_gram10_run0_eq : (box27512_5_gram8_right.bind (run row27512Orientation.signs 20 0x21b6619491b321b3b26363b2b362b261326163212130b210321032b6619491b363b1b261b0312160)) = box27512_5_gram10_run0 := by decide +kernel

private theorem box27512_5_gram10_run : box27512_5_gram8_right.bind (run row27512Orientation.signs 20 0x21b6619491b321b3b26363b2b362b261326163212130b210321032b6619491b363b1b261b0312160) = box27512_5_gram10_run0 :=
  box27512_5_gram10_run0_eq

def box27512_5_gram10 : Tree 12 := .close 20 0x21b6619491b321b3b26363b2b362b261326163212130b210321032b6619491b363b1b261b0312160
private theorem box27512_5_gram10_checked : box27512_5_gram10.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27512_5_gram10_run (by decide +kernel)

def box27512_5_gram8 : Tree 12 := .split 14 0x6021216060316021216063b96194609491b39683b21091b898b3b031 1 11 (39159363873864) box27512_5_gram9 box27512_5_gram10
private theorem box27512_5_gram8_checked : box27512_5_gram8.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27512_5_gram8_run box27512_5_gram8_left_eq box27512_5_gram8_right_eq box27512_5_gram9_checked box27512_5_gram10_checked

def box27512_5_gram6 : Tree 12 := .split 2 0x216063b1 3 11 (-89116408366095) box27512_5_gram7 box27512_5_gram8
private theorem box27512_5_gram6_checked : box27512_5_gram6.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27512_5_gram6_run box27512_5_gram6_left_eq box27512_5_gram6_right_eq box27512_5_gram7_checked box27512_5_gram8_checked

private def box27512_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram5_right.bind (run row27512Orientation.signs 14 0x6120603161206031612060316120603163b961b88163965365b163b1))).map Grid.toRows)
private def box27512_5_gram11_run0 : Option (Grid 12) := box27512_5_gram11_run0Rows.map Grid.ofRows
private theorem box27512_5_gram11_run0_eq : (box27512_5_gram5_right.bind (run row27512Orientation.signs 14 0x6120603161206031612060316120603163b961b88163965365b163b1)) = box27512_5_gram11_run0 := by decide +kernel

private theorem box27512_5_gram11_run : box27512_5_gram5_right.bind (run row27512Orientation.signs 14 0x6120603161206031612060316120603163b961b88163965365b163b1) = box27512_5_gram11_run0 :=
  box27512_5_gram11_run0_eq

def box27512_5_gram11 : Tree 12 := .close 14 0x6120603161206031612060316120603163b961b88163965365b163b1
private theorem box27512_5_gram11_checked : box27512_5_gram11.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27512_5_gram11_run (by decide +kernel)

def box27512_5_gram5 : Tree 12 := .split 6 0x63b99683b06163b998b363b1 1 11 (59335173510043) box27512_5_gram6 box27512_5_gram11
private theorem box27512_5_gram5_checked : box27512_5_gram5.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27512_5_gram5_run box27512_5_gram5_left_eq box27512_5_gram5_right_eq box27512_5_gram6_checked box27512_5_gram11_checked

private def box27512_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram4_right.bind (run row27512Orientation.signs 32 0x536265325261326163212130521032105097326595b365b3706263525261603121306120521050977695706232b1b26160317590216076406120321075a9a9b875a86031602187902160612080b3b163ba53706263b1b0316031602121607640a3b8b398ba85619498b385b365b391b3b16363b1603160212160b398619498b396b391b3b16363b191b8b39898b3b398609498b3b0939683b16363b1b39898b3b16363b1b39898b3859363b8b39898b3))).map Grid.toRows)
private def box27512_5_gram12_run0 : Option (Grid 12) := box27512_5_gram12_run0Rows.map Grid.ofRows
private theorem box27512_5_gram12_run0_eq : (box27512_5_gram4_right.bind (run row27512Orientation.signs 32 0x536265325261326163212130521032105097326595b365b3706263525261603121306120521050977695706232b1b26160317590216076406120321075a9a9b875a86031602187902160612080b3b163ba53706263b1b0316031602121607640a3b8b398ba85619498b385b365b391b3b16363b1603160212160b398619498b396b391b3b16363b191b8b39898b3b398609498b3b0939683b16363b1b39898b3b16363b1b39898b3859363b8b39898b3)) = box27512_5_gram12_run0 := by decide +kernel

private def box27512_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram12_run0.bind (run row27512Orientation.signs 32 0x536265325261326163212130521032105097326595b365b3706263525261603121306120521050977695706232b1b26160317590216076406120321075a9a9b875a86031602187902160612080b3b163ba53706263b1b0316031602121607640a3b8b398ba85619498b385b365b391b3))).map Grid.toRows)
private def box27512_5_gram12_run32 : Option (Grid 12) := box27512_5_gram12_run32Rows.map Grid.ofRows
private theorem box27512_5_gram12_run32_eq : (box27512_5_gram12_run0.bind (run row27512Orientation.signs 32 0x536265325261326163212130521032105097326595b365b3706263525261603121306120521050977695706232b1b26160317590216076406120321075a9a9b875a86031602187902160612080b3b163ba53706263b1b0316031602121607640a3b8b398ba85619498b385b365b391b3)) = box27512_5_gram12_run32 := by decide +kernel

private def box27512_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_5_gram12_run32.bind (run row27512Orientation.signs 24 0x536265325261326163212130521032105097326595b365b3706263525261603121306120521050977695706232b1b261))).map Grid.toRows)
private def box27512_5_gram12_run64 : Option (Grid 12) := box27512_5_gram12_run64Rows.map Grid.ofRows
private theorem box27512_5_gram12_run64_eq : (box27512_5_gram12_run32.bind (run row27512Orientation.signs 24 0x536265325261326163212130521032105097326595b365b3706263525261603121306120521050977695706232b1b261)) = box27512_5_gram12_run64 := by decide +kernel

private theorem box27512_5_gram12_run : box27512_5_gram4_right.bind (run row27512Orientation.signs 88 0x536265325261326163212130521032105097326595b365b3706263525261603121306120521050977695706232b1b26160317590216076406120321075a9a9b875a86031602187902160612080b3b163ba53706263b1b0316031602121607640a3b8b398ba85619498b385b365b391b3b16363b1603160212160b398619498b396b391b3b16363b191b8b39898b3b398609498b3b0939683b16363b1b39898b3b16363b1b39898b3859363b8b39898b3) = box27512_5_gram12_run64 :=
  run_from_eq row27512Orientation.signs 32 56 0x536265325261326163212130521032105097326595b365b3706263525261603121306120521050977695706232b1b26160317590216076406120321075a9a9b875a86031602187902160612080b3b163ba53706263b1b0316031602121607640a3b8b398ba85619498b385b365b391b3b16363b1603160212160b398619498b396b391b3b16363b191b8b39898b3b398609498b3b0939683b16363b1b39898b3b16363b1b39898b3859363b8b39898b3 box27512_5_gram12_run0_eq (run_from_eq row27512Orientation.signs 32 24 0x536265325261326163212130521032105097326595b365b3706263525261603121306120521050977695706232b1b26160317590216076406120321075a9a9b875a86031602187902160612080b3b163ba53706263b1b0316031602121607640a3b8b398ba85619498b385b365b391b3 box27512_5_gram12_run32_eq (box27512_5_gram12_run64_eq))

def box27512_5_gram12 : Tree 12 := .close 88 0x536265325261326163212130521032105097326595b365b3706263525261603121306120521050977695706232b1b26160317590216076406120321075a9a9b875a86031602187902160612080b3b163ba53706263b1b0316031602121607640a3b8b398ba85619498b385b365b391b3b16363b1603160212160b398619498b396b391b3b16363b191b8b39898b3b398609498b3b0939683b16363b1b39898b3b16363b1b39898b3859363b8b39898b3
private theorem box27512_5_gram12_checked : box27512_5_gram12.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27512_5_gram12_run (by decide +kernel)

def box27512_5_gram4 : Tree 12 := .split 0 0x0 3 11 (-65738790323292) box27512_5_gram5 box27512_5_gram12
private theorem box27512_5_gram4_checked : box27512_5_gram4.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27512_5_gram4_run box27512_5_gram4_left_eq box27512_5_gram4_right_eq box27512_5_gram5_checked box27512_5_gram12_checked

def box27512_5_gram0 : Tree 12 := .split 2 0xb18696b1 3 11 (-112494026408898) box27512_5_gram1 box27512_5_gram4
private theorem box27512_5_gram0_checked : box27512_5_gram0.checkToFrom row27512Orientation.signs (fun _ => false) box27512_5_start = true :=
  Tree.checkToFrom_split_eq box27512_5_gram0_run box27512_5_gram0_left_eq box27512_5_gram0_right_eq box27512_5_gram1_checked box27512_5_gram4_checked

def box27512_5 : CoherenceTree 12 := .box box27512_5_gram0

theorem box27512_5_checked : box27512_5.withAngles row27512Pattern row27512Orientation.signs row27512Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27512Pattern) (s := row27512Orientation.signs) (cuts := row27512Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27512_5_gram0)
    box27512_5_start_eq box27512_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
