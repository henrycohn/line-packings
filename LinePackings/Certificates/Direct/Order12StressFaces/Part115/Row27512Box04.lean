module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27512 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27512_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27512Pattern row27512Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27512_4_start : Option (Grid 12) := box27512_4_startRows.map Grid.ofRows
private theorem box27512_4_start_eq : (some (angleStart row27512Pattern row27512Cuts (205265626766245, 205635062673177))) = box27512_4_start := by decide +kernel

private def box27512_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_start.bind (run row27512Orientation.signs 3 0xb18696b186b1))).map Grid.toRows)
private def box27512_4_gram0_run0 : Option (Grid 12) := box27512_4_gram0_run0Rows.map Grid.ofRows
private theorem box27512_4_gram0_run0_eq : (box27512_4_start.bind (run row27512Orientation.signs 3 0xb18696b186b1)) = box27512_4_gram0_run0 := by decide +kernel

private theorem box27512_4_gram0_run : box27512_4_start.bind (run row27512Orientation.signs 3 0xb18696b186b1) = box27512_4_gram0_run0 :=
  box27512_4_gram0_run0_eq

private def box27512_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram0_run0 0 0 3 11 (-111770001300544) false).map Grid.toRows)
private def box27512_4_gram0_left : Option (Grid 12) := box27512_4_gram0_leftRows.map Grid.ofRows
private theorem box27512_4_gram0_left_eq : splitChild? row27512Orientation.signs box27512_4_gram0_run0 0 0 3 11 (-111770001300544) false = box27512_4_gram0_left := by decide +kernel

private def box27512_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram0_run0 0 0 3 11 (-111770001300544) true).map Grid.toRows)
private def box27512_4_gram0_right : Option (Grid 12) := box27512_4_gram0_rightRows.map Grid.ofRows
private theorem box27512_4_gram0_right_eq : splitChild? row27512Orientation.signs box27512_4_gram0_run0 0 0 3 11 (-111770001300544) true = box27512_4_gram0_right := by decide +kernel

private def box27512_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1))).map Grid.toRows)
private def box27512_4_gram1_run0 : Option (Grid 12) := box27512_4_gram1_run0Rows.map Grid.ofRows
private theorem box27512_4_gram1_run0_eq : (box27512_4_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1)) = box27512_4_gram1_run0 := by decide +kernel

private theorem box27512_4_gram1_run : box27512_4_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1) = box27512_4_gram1_run0 :=
  box27512_4_gram1_run0_eq

private def box27512_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram1_run0 0 0 3 11 (-158702531986861) false).map Grid.toRows)
private def box27512_4_gram1_left : Option (Grid 12) := box27512_4_gram1_leftRows.map Grid.ofRows
private theorem box27512_4_gram1_left_eq : splitChild? row27512Orientation.signs box27512_4_gram1_run0 0 0 3 11 (-158702531986861) false = box27512_4_gram1_left := by decide +kernel

private def box27512_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram1_run0 0 0 3 11 (-158702531986861) true).map Grid.toRows)
private def box27512_4_gram1_right : Option (Grid 12) := box27512_4_gram1_rightRows.map Grid.ofRows
private theorem box27512_4_gram1_right_eq : splitChild? row27512Orientation.signs box27512_4_gram1_run0 0 0 3 11 (-158702531986861) true = box27512_4_gram1_right := by decide +kernel

private def box27512_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram1_left.bind (run row27512Orientation.signs 7 0x63b9b3a896b4b493ba5363b143b1))).map Grid.toRows)
private def box27512_4_gram2_run0 : Option (Grid 12) := box27512_4_gram2_run0Rows.map Grid.ofRows
private theorem box27512_4_gram2_run0_eq : (box27512_4_gram1_left.bind (run row27512Orientation.signs 7 0x63b9b3a896b4b493ba5363b143b1)) = box27512_4_gram2_run0 := by decide +kernel

private theorem box27512_4_gram2_run : box27512_4_gram1_left.bind (run row27512Orientation.signs 7 0x63b9b3a896b4b493ba5363b143b1) = box27512_4_gram2_run0 :=
  box27512_4_gram2_run0_eq

def box27512_4_gram2 : Tree 12 := .close 7 0x63b9b3a896b4b493ba5363b143b1
private theorem box27512_4_gram2_checked : box27512_4_gram2.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27512_4_gram2_run (by decide +kernel)

private def box27512_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram1_right.bind (run row27512Orientation.signs 26 0x6031602121b0612063b9b361b261b061b03160312160612063b9b163b3616031612063b9b3619631603163b99186968363b998b3))).map Grid.toRows)
private def box27512_4_gram3_run0 : Option (Grid 12) := box27512_4_gram3_run0Rows.map Grid.ofRows
private theorem box27512_4_gram3_run0_eq : (box27512_4_gram1_right.bind (run row27512Orientation.signs 26 0x6031602121b0612063b9b361b261b061b03160312160612063b9b163b3616031612063b9b3619631603163b99186968363b998b3)) = box27512_4_gram3_run0 := by decide +kernel

private theorem box27512_4_gram3_run : box27512_4_gram1_right.bind (run row27512Orientation.signs 26 0x6031602121b0612063b9b361b261b061b03160312160612063b9b163b3616031612063b9b3619631603163b99186968363b998b3) = box27512_4_gram3_run0 :=
  box27512_4_gram3_run0_eq

def box27512_4_gram3 : Tree 12 := .close 26 0x6031602121b0612063b9b361b261b061b03160312160612063b9b163b3616031612063b9b3619631603163b99186968363b998b3
private theorem box27512_4_gram3_checked : box27512_4_gram3.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27512_4_gram3_run (by decide +kernel)

def box27512_4_gram1 : Tree 12 := .split 2 0x43b963b1 3 11 (-158702531986861) box27512_4_gram2 box27512_4_gram3
private theorem box27512_4_gram1_checked : box27512_4_gram1.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27512_4_gram1_run box27512_4_gram1_left_eq box27512_4_gram1_right_eq box27512_4_gram2_checked box27512_4_gram3_checked

private theorem box27512_4_gram4_run : box27512_4_gram0_right.bind (run row27512Orientation.signs 0 0x0) = box27512_4_gram0_right :=
  run_from_zero row27512Orientation.signs 0 box27512_4_gram0_right

private def box27512_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram0_right 0 0 3 11 (-64837470614227) false).map Grid.toRows)
private def box27512_4_gram4_left : Option (Grid 12) := box27512_4_gram4_leftRows.map Grid.ofRows
private theorem box27512_4_gram4_left_eq : splitChild? row27512Orientation.signs box27512_4_gram0_right 0 0 3 11 (-64837470614227) false = box27512_4_gram4_left := by decide +kernel

private def box27512_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram0_right 0 0 3 11 (-64837470614227) true).map Grid.toRows)
private def box27512_4_gram4_right : Option (Grid 12) := box27512_4_gram4_rightRows.map Grid.ofRows
private theorem box27512_4_gram4_right_eq : splitChild? row27512Orientation.signs box27512_4_gram0_right 0 0 3 11 (-64837470614227) true = box27512_4_gram4_right := by decide +kernel

private def box27512_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1))).map Grid.toRows)
private def box27512_4_gram5_run0 : Option (Grid 12) := box27512_4_gram5_run0Rows.map Grid.ofRows
private theorem box27512_4_gram5_run0_eq : (box27512_4_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1)) = box27512_4_gram5_run0 := by decide +kernel

private theorem box27512_4_gram5_run : box27512_4_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1) = box27512_4_gram5_run0 :=
  box27512_4_gram5_run0_eq

private def box27512_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram5_run0 0 0 1 11 (59477511443320) false).map Grid.toRows)
private def box27512_4_gram5_left : Option (Grid 12) := box27512_4_gram5_leftRows.map Grid.ofRows
private theorem box27512_4_gram5_left_eq : splitChild? row27512Orientation.signs box27512_4_gram5_run0 0 0 1 11 (59477511443320) false = box27512_4_gram5_left := by decide +kernel

private def box27512_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram5_run0 0 0 1 11 (59477511443320) true).map Grid.toRows)
private def box27512_4_gram5_right : Option (Grid 12) := box27512_4_gram5_rightRows.map Grid.ofRows
private theorem box27512_4_gram5_right_eq : splitChild? row27512Orientation.signs box27512_4_gram5_run0 0 0 1 11 (59477511443320) true = box27512_4_gram5_right := by decide +kernel

private def box27512_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram5_left.bind (run row27512Orientation.signs 1 0x2160))).map Grid.toRows)
private def box27512_4_gram6_run0 : Option (Grid 12) := box27512_4_gram6_run0Rows.map Grid.ofRows
private theorem box27512_4_gram6_run0_eq : (box27512_4_gram5_left.bind (run row27512Orientation.signs 1 0x2160)) = box27512_4_gram6_run0 := by decide +kernel

private theorem box27512_4_gram6_run : box27512_4_gram5_left.bind (run row27512Orientation.signs 1 0x2160) = box27512_4_gram6_run0 :=
  box27512_4_gram6_run0_eq

private def box27512_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram6_run0 0 0 3 11 (-88303735957386) false).map Grid.toRows)
private def box27512_4_gram6_left : Option (Grid 12) := box27512_4_gram6_leftRows.map Grid.ofRows
private theorem box27512_4_gram6_left_eq : splitChild? row27512Orientation.signs box27512_4_gram6_run0 0 0 3 11 (-88303735957386) false = box27512_4_gram6_left := by decide +kernel

private def box27512_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram6_run0 0 0 3 11 (-88303735957386) true).map Grid.toRows)
private def box27512_4_gram6_right : Option (Grid 12) := box27512_4_gram6_rightRows.map Grid.ofRows
private theorem box27512_4_gram6_right_eq : splitChild? row27512Orientation.signs box27512_4_gram6_run0 0 0 3 11 (-88303735957386) true = box27512_4_gram6_right := by decide +kernel

private def box27512_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram6_left.bind (run row27512Orientation.signs 20 0x6031632160212160612032106031602121606120603160212160612060316120603163b9968363b1))).map Grid.toRows)
private def box27512_4_gram7_run0 : Option (Grid 12) := box27512_4_gram7_run0Rows.map Grid.ofRows
private theorem box27512_4_gram7_run0_eq : (box27512_4_gram6_left.bind (run row27512Orientation.signs 20 0x6031632160212160612032106031602121606120603160212160612060316120603163b9968363b1)) = box27512_4_gram7_run0 := by decide +kernel

private theorem box27512_4_gram7_run : box27512_4_gram6_left.bind (run row27512Orientation.signs 20 0x6031632160212160612032106031602121606120603160212160612060316120603163b9968363b1) = box27512_4_gram7_run0 :=
  box27512_4_gram7_run0_eq

def box27512_4_gram7 : Tree 12 := .close 20 0x6031632160212160612032106031602121606120603160212160612060316120603163b9968363b1
private theorem box27512_4_gram7_checked : box27512_4_gram7.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27512_4_gram7_run (by decide +kernel)

private def box27512_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram6_right.bind (run row27512Orientation.signs 18 0xb261216060212160602121606021216063b96194609491b39683b21063b991b898b3b031))).map Grid.toRows)
private def box27512_4_gram8_run0 : Option (Grid 12) := box27512_4_gram8_run0Rows.map Grid.ofRows
private theorem box27512_4_gram8_run0_eq : (box27512_4_gram6_right.bind (run row27512Orientation.signs 18 0xb261216060212160602121606021216063b96194609491b39683b21063b991b898b3b031)) = box27512_4_gram8_run0 := by decide +kernel

private theorem box27512_4_gram8_run : box27512_4_gram6_right.bind (run row27512Orientation.signs 18 0xb261216060212160602121606021216063b96194609491b39683b21063b991b898b3b031) = box27512_4_gram8_run0 :=
  box27512_4_gram8_run0_eq

private def box27512_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram8_run0 0 0 1 11 (38691225685615) false).map Grid.toRows)
private def box27512_4_gram8_left : Option (Grid 12) := box27512_4_gram8_leftRows.map Grid.ofRows
private theorem box27512_4_gram8_left_eq : splitChild? row27512Orientation.signs box27512_4_gram8_run0 0 0 1 11 (38691225685615) false = box27512_4_gram8_left := by decide +kernel

private def box27512_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram8_run0 0 0 1 11 (38691225685615) true).map Grid.toRows)
private def box27512_4_gram8_right : Option (Grid 12) := box27512_4_gram8_rightRows.map Grid.ofRows
private theorem box27512_4_gram8_right_eq : splitChild? row27512Orientation.signs box27512_4_gram8_run0 0 0 1 11 (38691225685615) true = box27512_4_gram8_right := by decide +kernel

private def box27512_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram8_left.bind (run row27512Orientation.signs 13 0xb36232b1b261632121306320b21032b632b1b261b031b2103210))).map Grid.toRows)
private def box27512_4_gram9_run0 : Option (Grid 12) := box27512_4_gram9_run0Rows.map Grid.ofRows
private theorem box27512_4_gram9_run0_eq : (box27512_4_gram8_left.bind (run row27512Orientation.signs 13 0xb36232b1b261632121306320b21032b632b1b261b031b2103210)) = box27512_4_gram9_run0 := by decide +kernel

private theorem box27512_4_gram9_run : box27512_4_gram8_left.bind (run row27512Orientation.signs 13 0xb36232b1b261632121306320b21032b632b1b261b031b2103210) = box27512_4_gram9_run0 :=
  box27512_4_gram9_run0_eq

def box27512_4_gram9 : Tree 12 := .close 13 0xb36232b1b261632121306320b21032b632b1b261b031b2103210
private theorem box27512_4_gram9_checked : box27512_4_gram9.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27512_4_gram9_run (by decide +kernel)

private def box27512_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram8_right.bind (run row27512Orientation.signs 12 0xb362b261326163212130b21032b6619491b363b1b0313210))).map Grid.toRows)
private def box27512_4_gram10_run0 : Option (Grid 12) := box27512_4_gram10_run0Rows.map Grid.ofRows
private theorem box27512_4_gram10_run0_eq : (box27512_4_gram8_right.bind (run row27512Orientation.signs 12 0xb362b261326163212130b21032b6619491b363b1b0313210)) = box27512_4_gram10_run0 := by decide +kernel

private theorem box27512_4_gram10_run : box27512_4_gram8_right.bind (run row27512Orientation.signs 12 0xb362b261326163212130b21032b6619491b363b1b0313210) = box27512_4_gram10_run0 :=
  box27512_4_gram10_run0_eq

def box27512_4_gram10 : Tree 12 := .close 12 0xb362b261326163212130b21032b6619491b363b1b0313210
private theorem box27512_4_gram10_checked : box27512_4_gram10.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27512_4_gram10_run (by decide +kernel)

def box27512_4_gram8 : Tree 12 := .split 18 0xb261216060212160602121606021216063b96194609491b39683b21063b991b898b3b031 1 11 (38691225685615) box27512_4_gram9 box27512_4_gram10
private theorem box27512_4_gram8_checked : box27512_4_gram8.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27512_4_gram8_run box27512_4_gram8_left_eq box27512_4_gram8_right_eq box27512_4_gram9_checked box27512_4_gram10_checked

def box27512_4_gram6 : Tree 12 := .split 1 0x2160 3 11 (-88303735957386) box27512_4_gram7 box27512_4_gram8
private theorem box27512_4_gram6_checked : box27512_4_gram6.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box27512_4_gram6_run box27512_4_gram6_left_eq box27512_4_gram6_right_eq box27512_4_gram7_checked box27512_4_gram8_checked

private def box27512_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram5_right.bind (run row27512Orientation.signs 32 0x6031602121306120321063b932b663b1b361b26160312160612063b9b186b361603160212160612063b9b36160316120603163b961b8b1868163965386b165b163b1))).map Grid.toRows)
private def box27512_4_gram11_run0 : Option (Grid 12) := box27512_4_gram11_run0Rows.map Grid.ofRows
private theorem box27512_4_gram11_run0_eq : (box27512_4_gram5_right.bind (run row27512Orientation.signs 32 0x6031602121306120321063b932b663b1b361b26160312160612063b9b186b361603160212160612063b9b36160316120603163b961b8b1868163965386b165b163b1)) = box27512_4_gram11_run0 := by decide +kernel

private def box27512_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram11_run0.bind (run row27512Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27512_4_gram11_run32 : Option (Grid 12) := box27512_4_gram11_run32Rows.map Grid.ofRows
private theorem box27512_4_gram11_run32_eq : (box27512_4_gram11_run0.bind (run row27512Orientation.signs 1 0x6031)) = box27512_4_gram11_run32 := by decide +kernel

private theorem box27512_4_gram11_run : box27512_4_gram5_right.bind (run row27512Orientation.signs 33 0x6031602121306120321063b932b663b1b361b26160312160612063b9b186b361603160212160612063b9b36160316120603163b961b8b1868163965386b165b163b1) = box27512_4_gram11_run32 :=
  run_from_eq row27512Orientation.signs 32 1 0x6031602121306120321063b932b663b1b361b26160312160612063b9b186b361603160212160612063b9b36160316120603163b961b8b1868163965386b165b163b1 box27512_4_gram11_run0_eq (box27512_4_gram11_run32_eq)

def box27512_4_gram11 : Tree 12 := .close 33 0x6031602121306120321063b932b663b1b361b26160312160612063b9b186b361603160212160612063b9b36160316120603163b961b8b1868163965386b165b163b1
private theorem box27512_4_gram11_checked : box27512_4_gram11.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27512_4_gram11_run (by decide +kernel)

def box27512_4_gram5 : Tree 12 := .split 6 0x63b99683b06163b998b363b1 1 11 (59477511443320) box27512_4_gram6 box27512_4_gram11
private theorem box27512_4_gram5_checked : box27512_4_gram5.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27512_4_gram5_run box27512_4_gram5_left_eq box27512_4_gram5_right_eq box27512_4_gram6_checked box27512_4_gram11_checked

private def box27512_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram4_right.bind (run row27512Orientation.signs 32 0x75a9a9b875a8ba8585b365b3ba53602187902160a3b8b398ba8598b385b380b37062b0316031602121607640b398619498b391b38193b093b16363b1603160212160b398619498b396b391b3b16363b191b8b39898b3b16363b1b39898b3b163b39898b3b39898b3968363b160212160b398609498b39683b16363b1b39898b3b39898b3859363b8b39898b3))).map Grid.toRows)
private def box27512_4_gram12_run0 : Option (Grid 12) := box27512_4_gram12_run0Rows.map Grid.ofRows
private theorem box27512_4_gram12_run0_eq : (box27512_4_gram4_right.bind (run row27512Orientation.signs 32 0x75a9a9b875a8ba8585b365b3ba53602187902160a3b8b398ba8598b385b380b37062b0316031602121607640b398619498b391b38193b093b16363b1603160212160b398619498b396b391b3b16363b191b8b39898b3b16363b1b39898b3b163b39898b3b39898b3968363b160212160b398609498b39683b16363b1b39898b3b39898b3859363b8b39898b3)) = box27512_4_gram12_run0 := by decide +kernel

private def box27512_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram12_run0.bind (run row27512Orientation.signs 32 0x75a9a9b875a8ba8585b365b3ba53602187902160a3b8b398ba8598b385b380b37062b0316031602121607640b398619498b391b38193b093b16363b1603160212160b398619498b396b391b3))).map Grid.toRows)
private def box27512_4_gram12_run32 : Option (Grid 12) := box27512_4_gram12_run32Rows.map Grid.ofRows
private theorem box27512_4_gram12_run32_eq : (box27512_4_gram12_run0.bind (run row27512Orientation.signs 32 0x75a9a9b875a8ba8585b365b3ba53602187902160a3b8b398ba8598b385b380b37062b0316031602121607640b398619498b391b38193b093b16363b1603160212160b398619498b396b391b3)) = box27512_4_gram12_run32 := by decide +kernel

private def box27512_4_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram12_run32.bind (run row27512Orientation.signs 6 0x75a9a9b875a8ba8585b365b3))).map Grid.toRows)
private def box27512_4_gram12_run64 : Option (Grid 12) := box27512_4_gram12_run64Rows.map Grid.ofRows
private theorem box27512_4_gram12_run64_eq : (box27512_4_gram12_run32.bind (run row27512Orientation.signs 6 0x75a9a9b875a8ba8585b365b3)) = box27512_4_gram12_run64 := by decide +kernel

private theorem box27512_4_gram12_run : box27512_4_gram4_right.bind (run row27512Orientation.signs 70 0x75a9a9b875a8ba8585b365b3ba53602187902160a3b8b398ba8598b385b380b37062b0316031602121607640b398619498b391b38193b093b16363b1603160212160b398619498b396b391b3b16363b191b8b39898b3b16363b1b39898b3b163b39898b3b39898b3968363b160212160b398609498b39683b16363b1b39898b3b39898b3859363b8b39898b3) = box27512_4_gram12_run64 :=
  run_from_eq row27512Orientation.signs 32 38 0x75a9a9b875a8ba8585b365b3ba53602187902160a3b8b398ba8598b385b380b37062b0316031602121607640b398619498b391b38193b093b16363b1603160212160b398619498b396b391b3b16363b191b8b39898b3b16363b1b39898b3b163b39898b3b39898b3968363b160212160b398609498b39683b16363b1b39898b3b39898b3859363b8b39898b3 box27512_4_gram12_run0_eq (run_from_eq row27512Orientation.signs 32 6 0x75a9a9b875a8ba8585b365b3ba53602187902160a3b8b398ba8598b385b380b37062b0316031602121607640b398619498b391b38193b093b16363b1603160212160b398619498b396b391b3 box27512_4_gram12_run32_eq (box27512_4_gram12_run64_eq))

private def box27512_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram12_run64 0 0 1 11 (53586286445444) false).map Grid.toRows)
private def box27512_4_gram12_left : Option (Grid 12) := box27512_4_gram12_leftRows.map Grid.ofRows
private theorem box27512_4_gram12_left_eq : splitChild? row27512Orientation.signs box27512_4_gram12_run64 0 0 1 11 (53586286445444) false = box27512_4_gram12_left := by decide +kernel

private def box27512_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_4_gram12_run64 0 0 1 11 (53586286445444) true).map Grid.toRows)
private def box27512_4_gram12_right : Option (Grid 12) := box27512_4_gram12_rightRows.map Grid.ofRows
private theorem box27512_4_gram12_right_eq : splitChild? row27512Orientation.signs box27512_4_gram12_run64 0 0 1 11 (53586286445444) true = box27512_4_gram12_right := by decide +kernel

private def box27512_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram12_left.bind (run row27512Orientation.signs 17 0x3295927592b352b39283b26363b182b152b132b1b2615261b2317590827021603210))).map Grid.toRows)
private def box27512_4_gram13_run0 : Option (Grid 12) := box27512_4_gram13_run0Rows.map Grid.ofRows
private theorem box27512_4_gram13_run0_eq : (box27512_4_gram12_left.bind (run row27512Orientation.signs 17 0x3295927592b352b39283b26363b182b152b132b1b2615261b2317590827021603210)) = box27512_4_gram13_run0 := by decide +kernel

private theorem box27512_4_gram13_run : box27512_4_gram12_left.bind (run row27512Orientation.signs 17 0x3295927592b352b39283b26363b182b152b132b1b2615261b2317590827021603210) = box27512_4_gram13_run0 :=
  box27512_4_gram13_run0_eq

def box27512_4_gram13 : Tree 12 := .close 17 0x3295927592b352b39283b26363b182b152b132b1b2615261b2317590827021603210
private theorem box27512_4_gram13_checked : box27512_4_gram13.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box27512_4_gram13_run (by decide +kernel)

private def box27512_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_4_gram12_right.bind (run row27512Orientation.signs 9 0x63212130321032b621b3b26363b1b2613210))).map Grid.toRows)
private def box27512_4_gram14_run0 : Option (Grid 12) := box27512_4_gram14_run0Rows.map Grid.ofRows
private theorem box27512_4_gram14_run0_eq : (box27512_4_gram12_right.bind (run row27512Orientation.signs 9 0x63212130321032b621b3b26363b1b2613210)) = box27512_4_gram14_run0 := by decide +kernel

private theorem box27512_4_gram14_run : box27512_4_gram12_right.bind (run row27512Orientation.signs 9 0x63212130321032b621b3b26363b1b2613210) = box27512_4_gram14_run0 :=
  box27512_4_gram14_run0_eq

def box27512_4_gram14 : Tree 12 := .close 9 0x63212130321032b621b3b26363b1b2613210
private theorem box27512_4_gram14_checked : box27512_4_gram14.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27512_4_gram14_run (by decide +kernel)

def box27512_4_gram12 : Tree 12 := .split 70 0x75a9a9b875a8ba8585b365b3ba53602187902160a3b8b398ba8598b385b380b37062b0316031602121607640b398619498b391b38193b093b16363b1603160212160b398619498b396b391b3b16363b191b8b39898b3b16363b1b39898b3b163b39898b3b39898b3968363b160212160b398609498b39683b16363b1b39898b3b39898b3859363b8b39898b3 1 11 (53586286445444) box27512_4_gram13 box27512_4_gram14
private theorem box27512_4_gram12_checked : box27512_4_gram12.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27512_4_gram12_run box27512_4_gram12_left_eq box27512_4_gram12_right_eq box27512_4_gram13_checked box27512_4_gram14_checked

def box27512_4_gram4 : Tree 12 := .split 0 0x0 3 11 (-64837470614227) box27512_4_gram5 box27512_4_gram12
private theorem box27512_4_gram4_checked : box27512_4_gram4.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27512_4_gram4_run box27512_4_gram4_left_eq box27512_4_gram4_right_eq box27512_4_gram5_checked box27512_4_gram12_checked

def box27512_4_gram0 : Tree 12 := .split 3 0xb18696b186b1 3 11 (-111770001300544) box27512_4_gram1 box27512_4_gram4
private theorem box27512_4_gram0_checked : box27512_4_gram0.checkToFrom row27512Orientation.signs (fun _ => false) box27512_4_start = true :=
  Tree.checkToFrom_split_eq box27512_4_gram0_run box27512_4_gram0_left_eq box27512_4_gram0_right_eq box27512_4_gram1_checked box27512_4_gram4_checked

def box27512_4 : CoherenceTree 12 := .box box27512_4_gram0

theorem box27512_4_checked : box27512_4.withAngles row27512Pattern row27512Orientation.signs row27512Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27512Pattern) (s := row27512Orientation.signs) (cuts := row27512Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27512_4_gram0)
    box27512_4_start_eq box27512_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
