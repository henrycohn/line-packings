module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27512 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27512_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27512Pattern row27512Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27512_1_start : Option (Grid 12) := box27512_1_startRows.map Grid.ofRows
private theorem box27512_1_start_eq : (some (angleStart row27512Pattern row27512Cuts (204157319045446, 204526754952379))) = box27512_1_start := by decide +kernel

private def box27512_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_start.bind (run row27512Orientation.signs 4 0x65b1b18696b186b1))).map Grid.toRows)
private def box27512_1_gram0_run0 : Option (Grid 12) := box27512_1_gram0_run0Rows.map Grid.ofRows
private theorem box27512_1_gram0_run0_eq : (box27512_1_start.bind (run row27512Orientation.signs 4 0x65b1b18696b186b1)) = box27512_1_gram0_run0 := by decide +kernel

private theorem box27512_1_gram0_run : box27512_1_start.bind (run row27512Orientation.signs 4 0x65b1b18696b186b1) = box27512_1_gram0_run0 :=
  box27512_1_gram0_run0_eq

private def box27512_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram0_run0 0 0 3 11 (-109603744591010) false).map Grid.toRows)
private def box27512_1_gram0_left : Option (Grid 12) := box27512_1_gram0_leftRows.map Grid.ofRows
private theorem box27512_1_gram0_left_eq : splitChild? row27512Orientation.signs box27512_1_gram0_run0 0 0 3 11 (-109603744591010) false = box27512_1_gram0_left := by decide +kernel

private def box27512_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram0_run0 0 0 3 11 (-109603744591010) true).map Grid.toRows)
private def box27512_1_gram0_right : Option (Grid 12) := box27512_1_gram0_rightRows.map Grid.ofRows
private theorem box27512_1_gram0_right_eq : splitChild? row27512Orientation.signs box27512_1_gram0_run0 0 0 3 11 (-109603744591010) true = box27512_1_gram0_right := by decide +kernel

private def box27512_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1))).map Grid.toRows)
private def box27512_1_gram1_run0 : Option (Grid 12) := box27512_1_gram1_run0Rows.map Grid.ofRows
private theorem box27512_1_gram1_run0_eq : (box27512_1_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1)) = box27512_1_gram1_run0 := by decide +kernel

private theorem box27512_1_gram1_run : box27512_1_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1) = box27512_1_gram1_run0 :=
  box27512_1_gram1_run0_eq

private def box27512_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram1_run0 0 0 3 11 (-157065249771695) false).map Grid.toRows)
private def box27512_1_gram1_left : Option (Grid 12) := box27512_1_gram1_leftRows.map Grid.ofRows
private theorem box27512_1_gram1_left_eq : splitChild? row27512Orientation.signs box27512_1_gram1_run0 0 0 3 11 (-157065249771695) false = box27512_1_gram1_left := by decide +kernel

private def box27512_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram1_run0 0 0 3 11 (-157065249771695) true).map Grid.toRows)
private def box27512_1_gram1_right : Option (Grid 12) := box27512_1_gram1_rightRows.map Grid.ofRows
private theorem box27512_1_gram1_right_eq : splitChild? row27512Orientation.signs box27512_1_gram1_run0 0 0 3 11 (-157065249771695) true = box27512_1_gram1_right := by decide +kernel

private def box27512_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram1_left.bind (run row27512Orientation.signs 11 0xb963b341963163b943b9918696b498b3b49363b143b1))).map Grid.toRows)
private def box27512_1_gram2_run0 : Option (Grid 12) := box27512_1_gram2_run0Rows.map Grid.ofRows
private theorem box27512_1_gram2_run0_eq : (box27512_1_gram1_left.bind (run row27512Orientation.signs 11 0xb963b341963163b943b9918696b498b3b49363b143b1)) = box27512_1_gram2_run0 := by decide +kernel

private theorem box27512_1_gram2_run : box27512_1_gram1_left.bind (run row27512Orientation.signs 11 0xb963b341963163b943b9918696b498b3b49363b143b1) = box27512_1_gram2_run0 :=
  box27512_1_gram2_run0_eq

def box27512_1_gram2 : Tree 12 := .close 11 0xb963b341963163b943b9918696b498b3b49363b143b1
private theorem box27512_1_gram2_checked : box27512_1_gram2.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27512_1_gram2_run (by decide +kernel)

private def box27512_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram1_right.bind (run row27512Orientation.signs 20 0x61206031612063b9b3616031612063b963b1b3616031612063b9b1639653603163b9968363b998b3))).map Grid.toRows)
private def box27512_1_gram3_run0 : Option (Grid 12) := box27512_1_gram3_run0Rows.map Grid.ofRows
private theorem box27512_1_gram3_run0_eq : (box27512_1_gram1_right.bind (run row27512Orientation.signs 20 0x61206031612063b9b3616031612063b963b1b3616031612063b9b1639653603163b9968363b998b3)) = box27512_1_gram3_run0 := by decide +kernel

private theorem box27512_1_gram3_run : box27512_1_gram1_right.bind (run row27512Orientation.signs 20 0x61206031612063b9b3616031612063b963b1b3616031612063b9b1639653603163b9968363b998b3) = box27512_1_gram3_run0 :=
  box27512_1_gram3_run0_eq

def box27512_1_gram3 : Tree 12 := .close 20 0x61206031612063b9b3616031612063b963b1b3616031612063b9b1639653603163b9968363b998b3
private theorem box27512_1_gram3_checked : box27512_1_gram3.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27512_1_gram3_run (by decide +kernel)

def box27512_1_gram1 : Tree 12 := .split 2 0x43b963b1 3 11 (-157065249771695) box27512_1_gram2 box27512_1_gram3
private theorem box27512_1_gram1_checked : box27512_1_gram1.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27512_1_gram1_run box27512_1_gram1_left_eq box27512_1_gram1_right_eq box27512_1_gram2_checked box27512_1_gram3_checked

private theorem box27512_1_gram4_run : box27512_1_gram0_right.bind (run row27512Orientation.signs 0 0x0) = box27512_1_gram0_right :=
  run_from_zero row27512Orientation.signs 0 box27512_1_gram0_right

private def box27512_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram0_right 0 0 3 11 (-62142239410325) false).map Grid.toRows)
private def box27512_1_gram4_left : Option (Grid 12) := box27512_1_gram4_leftRows.map Grid.ofRows
private theorem box27512_1_gram4_left_eq : splitChild? row27512Orientation.signs box27512_1_gram0_right 0 0 3 11 (-62142239410325) false = box27512_1_gram4_left := by decide +kernel

private def box27512_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram0_right 0 0 3 11 (-62142239410325) true).map Grid.toRows)
private def box27512_1_gram4_right : Option (Grid 12) := box27512_1_gram4_rightRows.map Grid.ofRows
private theorem box27512_1_gram4_right_eq : splitChild? row27512Orientation.signs box27512_1_gram0_right 0 0 3 11 (-62142239410325) true = box27512_1_gram4_right := by decide +kernel

private def box27512_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1))).map Grid.toRows)
private def box27512_1_gram5_run0 : Option (Grid 12) := box27512_1_gram5_run0Rows.map Grid.ofRows
private theorem box27512_1_gram5_run0_eq : (box27512_1_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1)) = box27512_1_gram5_run0 := by decide +kernel

private theorem box27512_1_gram5_run : box27512_1_gram4_left.bind (run row27512Orientation.signs 6 0x63b99683b06163b998b363b1) = box27512_1_gram5_run0 :=
  box27512_1_gram5_run0_eq

private def box27512_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram5_run0 0 0 1 11 (59832780975204) false).map Grid.toRows)
private def box27512_1_gram5_left : Option (Grid 12) := box27512_1_gram5_leftRows.map Grid.ofRows
private theorem box27512_1_gram5_left_eq : splitChild? row27512Orientation.signs box27512_1_gram5_run0 0 0 1 11 (59832780975204) false = box27512_1_gram5_left := by decide +kernel

private def box27512_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram5_run0 0 0 1 11 (59832780975204) true).map Grid.toRows)
private def box27512_1_gram5_right : Option (Grid 12) := box27512_1_gram5_rightRows.map Grid.ofRows
private theorem box27512_1_gram5_right_eq : splitChild? row27512Orientation.signs box27512_1_gram5_run0 0 0 1 11 (59832780975204) true = box27512_1_gram5_right := by decide +kernel

private def box27512_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram5_left.bind (run row27512Orientation.signs 7 0x60212160602121606094968363b1))).map Grid.toRows)
private def box27512_1_gram6_run0 : Option (Grid 12) := box27512_1_gram6_run0Rows.map Grid.ofRows
private theorem box27512_1_gram6_run0_eq : (box27512_1_gram5_left.bind (run row27512Orientation.signs 7 0x60212160602121606094968363b1)) = box27512_1_gram6_run0 := by decide +kernel

private theorem box27512_1_gram6_run : box27512_1_gram5_left.bind (run row27512Orientation.signs 7 0x60212160602121606094968363b1) = box27512_1_gram6_run0 :=
  box27512_1_gram6_run0_eq

private def box27512_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram6_run0 0 0 3 11 (-85872992000668) false).map Grid.toRows)
private def box27512_1_gram6_left : Option (Grid 12) := box27512_1_gram6_leftRows.map Grid.ofRows
private theorem box27512_1_gram6_left_eq : splitChild? row27512Orientation.signs box27512_1_gram6_run0 0 0 3 11 (-85872992000668) false = box27512_1_gram6_left := by decide +kernel

private def box27512_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram6_run0 0 0 3 11 (-85872992000668) true).map Grid.toRows)
private def box27512_1_gram6_right : Option (Grid 12) := box27512_1_gram6_rightRows.map Grid.ofRows
private theorem box27512_1_gram6_right_eq : splitChild? row27512Orientation.signs box27512_1_gram6_run0 0 0 3 11 (-85872992000668) true = box27512_1_gram6_right := by decide +kernel

private def box27512_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram6_left.bind (run row27512Orientation.signs 18 0x3120326121306120321032b1b2616031216061206031612060316120603163b9968363b1))).map Grid.toRows)
private def box27512_1_gram7_run0 : Option (Grid 12) := box27512_1_gram7_run0Rows.map Grid.ofRows
private theorem box27512_1_gram7_run0_eq : (box27512_1_gram6_left.bind (run row27512Orientation.signs 18 0x3120326121306120321032b1b2616031216061206031612060316120603163b9968363b1)) = box27512_1_gram7_run0 := by decide +kernel

private theorem box27512_1_gram7_run : box27512_1_gram6_left.bind (run row27512Orientation.signs 18 0x3120326121306120321032b1b2616031216061206031612060316120603163b9968363b1) = box27512_1_gram7_run0 :=
  box27512_1_gram7_run0_eq

def box27512_1_gram7 : Tree 12 := .close 18 0x3120326121306120321032b1b2616031216061206031612060316120603163b9968363b1
private theorem box27512_1_gram7_checked : box27512_1_gram7.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27512_1_gram7_run (by decide +kernel)

private def box27512_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram6_right.bind (run row27512Orientation.signs 24 0x60323261632160212130321032b632b1b261213032b1b2612130321032b1b261216063b960949683b21063b998b3b031))).map Grid.toRows)
private def box27512_1_gram8_run0 : Option (Grid 12) := box27512_1_gram8_run0Rows.map Grid.ofRows
private theorem box27512_1_gram8_run0_eq : (box27512_1_gram6_right.bind (run row27512Orientation.signs 24 0x60323261632160212130321032b632b1b261213032b1b2612130321032b1b261216063b960949683b21063b998b3b031)) = box27512_1_gram8_run0 := by decide +kernel

private theorem box27512_1_gram8_run : box27512_1_gram6_right.bind (run row27512Orientation.signs 24 0x60323261632160212130321032b632b1b261213032b1b2612130321032b1b261216063b960949683b21063b998b3b031) = box27512_1_gram8_run0 :=
  box27512_1_gram8_run0_eq

def box27512_1_gram8 : Tree 12 := .close 24 0x60323261632160212130321032b632b1b261213032b1b2612130321032b1b261216063b960949683b21063b998b3b031
private theorem box27512_1_gram8_checked : box27512_1_gram8.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27512_1_gram8_run (by decide +kernel)

def box27512_1_gram6 : Tree 12 := .split 7 0x60212160602121606094968363b1 3 11 (-85872992000668) box27512_1_gram7 box27512_1_gram8
private theorem box27512_1_gram6_checked : box27512_1_gram6.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27512_1_gram6_run box27512_1_gram6_left_eq box27512_1_gram6_right_eq box27512_1_gram7_checked box27512_1_gram8_checked

private def box27512_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram5_right.bind (run row27512Orientation.signs 16 0x312032612160612060316021216061206031612060316120603163b9968363b1))).map Grid.toRows)
private def box27512_1_gram9_run0 : Option (Grid 12) := box27512_1_gram9_run0Rows.map Grid.ofRows
private theorem box27512_1_gram9_run0_eq : (box27512_1_gram5_right.bind (run row27512Orientation.signs 16 0x312032612160612060316021216061206031612060316120603163b9968363b1)) = box27512_1_gram9_run0 := by decide +kernel

private theorem box27512_1_gram9_run : box27512_1_gram5_right.bind (run row27512Orientation.signs 16 0x312032612160612060316021216061206031612060316120603163b9968363b1) = box27512_1_gram9_run0 :=
  box27512_1_gram9_run0_eq

def box27512_1_gram9 : Tree 12 := .close 16 0x312032612160612060316021216061206031612060316120603163b9968363b1
private theorem box27512_1_gram9_checked : box27512_1_gram9.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box27512_1_gram9_run (by decide +kernel)

def box27512_1_gram5 : Tree 12 := .split 6 0x63b99683b06163b998b363b1 1 11 (59832780975204) box27512_1_gram6 box27512_1_gram9
private theorem box27512_1_gram5_checked : box27512_1_gram5.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27512_1_gram5_run box27512_1_gram5_left_eq box27512_1_gram5_right_eq box27512_1_gram6_checked box27512_1_gram9_checked

private def box27512_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram4_right.bind (run row27512Orientation.signs 21 0xa3b891b8b398ba8598b385b3b093b16360212160b398609498b3968363b1b39898b3859363b8b39898b3))).map Grid.toRows)
private def box27512_1_gram10_run0 : Option (Grid 12) := box27512_1_gram10_run0Rows.map Grid.ofRows
private theorem box27512_1_gram10_run0_eq : (box27512_1_gram4_right.bind (run row27512Orientation.signs 21 0xa3b891b8b398ba8598b385b3b093b16360212160b398609498b3968363b1b39898b3859363b8b39898b3)) = box27512_1_gram10_run0 := by decide +kernel

private theorem box27512_1_gram10_run : box27512_1_gram4_right.bind (run row27512Orientation.signs 21 0xa3b891b8b398ba8598b385b3b093b16360212160b398609498b3968363b1b39898b3859363b8b39898b3) = box27512_1_gram10_run0 :=
  box27512_1_gram10_run0_eq

private def box27512_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram10_run0 0 0 1 11 (56795850544979) false).map Grid.toRows)
private def box27512_1_gram10_left : Option (Grid 12) := box27512_1_gram10_leftRows.map Grid.ofRows
private theorem box27512_1_gram10_left_eq : splitChild? row27512Orientation.signs box27512_1_gram10_run0 0 0 1 11 (56795850544979) false = box27512_1_gram10_left := by decide +kernel

private def box27512_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_1_gram10_run0 0 0 1 11 (56795850544979) true).map Grid.toRows)
private def box27512_1_gram10_right : Option (Grid 12) := box27512_1_gram10_rightRows.map Grid.ofRows
private theorem box27512_1_gram10_right_eq : splitChild? row27512Orientation.signs box27512_1_gram10_run0 0 0 1 11 (56795850544979) true = box27512_1_gram10_right := by decide +kernel

private def box27512_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram10_left.bind (run row27512Orientation.signs 18 0xb362635232b1b26152612130b2105210321065b363b132b150b1b261b231b03121603210))).map Grid.toRows)
private def box27512_1_gram11_run0 : Option (Grid 12) := box27512_1_gram11_run0Rows.map Grid.ofRows
private theorem box27512_1_gram11_run0_eq : (box27512_1_gram10_left.bind (run row27512Orientation.signs 18 0xb362635232b1b26152612130b2105210321065b363b132b150b1b261b231b03121603210)) = box27512_1_gram11_run0 := by decide +kernel

private theorem box27512_1_gram11_run : box27512_1_gram10_left.bind (run row27512Orientation.signs 18 0xb362635232b1b26152612130b2105210321065b363b132b150b1b261b231b03121603210) = box27512_1_gram11_run0 :=
  box27512_1_gram11_run0_eq

def box27512_1_gram11 : Tree 12 := .close 18 0xb362635232b1b26152612130b2105210321065b363b132b150b1b261b231b03121603210
private theorem box27512_1_gram11_checked : box27512_1_gram11.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27512_1_gram11_run (by decide +kernel)

private def box27512_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_1_gram10_right.bind (run row27512Orientation.signs 30 0xa29792b6a29592b352b39283b263b26182615261326182302130b2103210a9b832b6ba85619485b365b391b381b39683b163ba5386b163b1b261b031))).map Grid.toRows)
private def box27512_1_gram12_run0 : Option (Grid 12) := box27512_1_gram12_run0Rows.map Grid.ofRows
private theorem box27512_1_gram12_run0_eq : (box27512_1_gram10_right.bind (run row27512Orientation.signs 30 0xa29792b6a29592b352b39283b263b26182615261326182302130b2103210a9b832b6ba85619485b365b391b381b39683b163ba5386b163b1b261b031)) = box27512_1_gram12_run0 := by decide +kernel

private theorem box27512_1_gram12_run : box27512_1_gram10_right.bind (run row27512Orientation.signs 30 0xa29792b6a29592b352b39283b263b26182615261326182302130b2103210a9b832b6ba85619485b365b391b381b39683b163ba5386b163b1b261b031) = box27512_1_gram12_run0 :=
  box27512_1_gram12_run0_eq

def box27512_1_gram12 : Tree 12 := .close 30 0xa29792b6a29592b352b39283b263b26182615261326182302130b2103210a9b832b6ba85619485b365b391b381b39683b163ba5386b163b1b261b031
private theorem box27512_1_gram12_checked : box27512_1_gram12.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27512_1_gram12_run (by decide +kernel)

def box27512_1_gram10 : Tree 12 := .split 21 0xa3b891b8b398ba8598b385b3b093b16360212160b398609498b3968363b1b39898b3859363b8b39898b3 1 11 (56795850544979) box27512_1_gram11 box27512_1_gram12
private theorem box27512_1_gram10_checked : box27512_1_gram10.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27512_1_gram10_run box27512_1_gram10_left_eq box27512_1_gram10_right_eq box27512_1_gram11_checked box27512_1_gram12_checked

def box27512_1_gram4 : Tree 12 := .split 0 0x0 3 11 (-62142239410325) box27512_1_gram5 box27512_1_gram10
private theorem box27512_1_gram4_checked : box27512_1_gram4.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27512_1_gram4_run box27512_1_gram4_left_eq box27512_1_gram4_right_eq box27512_1_gram5_checked box27512_1_gram10_checked

def box27512_1_gram0 : Tree 12 := .split 4 0x65b1b18696b186b1 3 11 (-109603744591010) box27512_1_gram1 box27512_1_gram4
private theorem box27512_1_gram0_checked : box27512_1_gram0.checkToFrom row27512Orientation.signs (fun _ => false) box27512_1_start = true :=
  Tree.checkToFrom_split_eq box27512_1_gram0_run box27512_1_gram0_left_eq box27512_1_gram0_right_eq box27512_1_gram1_checked box27512_1_gram4_checked

def box27512_1 : CoherenceTree 12 := .box box27512_1_gram0

theorem box27512_1_checked : box27512_1.withAngles row27512Pattern row27512Orientation.signs row27512Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27512Pattern) (s := row27512Orientation.signs) (cuts := row27512Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27512_1_gram0)
    box27512_1_start_eq box27512_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
