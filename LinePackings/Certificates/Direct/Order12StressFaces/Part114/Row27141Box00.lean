module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27141_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27141_0_start : Option (Grid 12) := box27141_0_startRows.map Grid.ofRows
private theorem box27141_0_start_eq : (some (angleStart row27141Pattern row27141Cuts (203787883138514, 204157319045446))) = box27141_0_start := by decide +kernel

private def box27141_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_start.bind (run row27141Orientation.signs 13 0x2130321021303210213032102130867254a3a04376a298b1b041))).map Grid.toRows)
private def box27141_0_gram0_run0 : Option (Grid 12) := box27141_0_gram0_run0Rows.map Grid.ofRows
private theorem box27141_0_gram0_run0_eq : (box27141_0_start.bind (run row27141Orientation.signs 13 0x2130321021303210213032102130867254a3a04376a298b1b041)) = box27141_0_gram0_run0 := by decide +kernel

private theorem box27141_0_gram0_run : box27141_0_start.bind (run row27141Orientation.signs 13 0x2130321021303210213032102130867254a3a04376a298b1b041) = box27141_0_gram0_run0 :=
  box27141_0_gram0_run0_eq

private def box27141_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram0_run0 0 0 1 6 (111320701832466) false).map Grid.toRows)
private def box27141_0_gram0_left : Option (Grid 12) := box27141_0_gram0_leftRows.map Grid.ofRows
private theorem box27141_0_gram0_left_eq : splitChild? row27141Orientation.signs box27141_0_gram0_run0 0 0 1 6 (111320701832466) false = box27141_0_gram0_left := by decide +kernel

private def box27141_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram0_run0 0 0 1 6 (111320701832466) true).map Grid.toRows)
private def box27141_0_gram0_right : Option (Grid 12) := box27141_0_gram0_rightRows.map Grid.ofRows
private theorem box27141_0_gram0_right_eq : splitChild? row27141Orientation.signs box27141_0_gram0_run0 0 0 1 6 (111320701832466) true = box27141_0_gram0_right := by decide +kernel

private def box27141_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram0_left.bind (run row27141Orientation.signs 10 0x6381b0a3869161b5b3a5ba61b65186b9a1b6b691))).map Grid.toRows)
private def box27141_0_gram1_run0 : Option (Grid 12) := box27141_0_gram1_run0Rows.map Grid.ofRows
private theorem box27141_0_gram1_run0_eq : (box27141_0_gram0_left.bind (run row27141Orientation.signs 10 0x6381b0a3869161b5b3a5ba61b65186b9a1b6b691)) = box27141_0_gram1_run0 := by decide +kernel

private theorem box27141_0_gram1_run : box27141_0_gram0_left.bind (run row27141Orientation.signs 10 0x6381b0a3869161b5b3a5ba61b65186b9a1b6b691) = box27141_0_gram1_run0 :=
  box27141_0_gram1_run0_eq

private def box27141_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram1_run0 0 0 4 6 (-75900152553021) false).map Grid.toRows)
private def box27141_0_gram1_left : Option (Grid 12) := box27141_0_gram1_leftRows.map Grid.ofRows
private theorem box27141_0_gram1_left_eq : splitChild? row27141Orientation.signs box27141_0_gram1_run0 0 0 4 6 (-75900152553021) false = box27141_0_gram1_left := by decide +kernel

private def box27141_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram1_run0 0 0 4 6 (-75900152553021) true).map Grid.toRows)
private def box27141_0_gram1_right : Option (Grid 12) := box27141_0_gram1_rightRows.map Grid.ofRows
private theorem box27141_0_gram1_right_eq : splitChild? row27141Orientation.signs box27141_0_gram1_run0 0 0 4 6 (-75900152553021) true = box27141_0_gram1_right := by decide +kernel

private def box27141_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram1_left.bind (run row27141Orientation.signs 11 0x8653854184a6a8915496a96464a995b663a4a964b654))).map Grid.toRows)
private def box27141_0_gram2_run0 : Option (Grid 12) := box27141_0_gram2_run0Rows.map Grid.ofRows
private theorem box27141_0_gram2_run0_eq : (box27141_0_gram1_left.bind (run row27141Orientation.signs 11 0x8653854184a6a8915496a96464a995b663a4a964b654)) = box27141_0_gram2_run0 := by decide +kernel

private theorem box27141_0_gram2_run : box27141_0_gram1_left.bind (run row27141Orientation.signs 11 0x8653854184a6a8915496a96464a995b663a4a964b654) = box27141_0_gram2_run0 :=
  box27141_0_gram2_run0_eq

private def box27141_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram2_run0 0 0 1 6 (77440947694246) false).map Grid.toRows)
private def box27141_0_gram2_left : Option (Grid 12) := box27141_0_gram2_leftRows.map Grid.ofRows
private theorem box27141_0_gram2_left_eq : splitChild? row27141Orientation.signs box27141_0_gram2_run0 0 0 1 6 (77440947694246) false = box27141_0_gram2_left := by decide +kernel

private def box27141_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram2_run0 0 0 1 6 (77440947694246) true).map Grid.toRows)
private def box27141_0_gram2_right : Option (Grid 12) := box27141_0_gram2_rightRows.map Grid.ofRows
private theorem box27141_0_gram2_right_eq : splitChild? row27141Orientation.signs box27141_0_gram2_run0 0 0 1 6 (77440947694246) true = box27141_0_gram2_right := by decide +kernel

private def box27141_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_0_gram3_run0 : Option (Grid 12) := box27141_0_gram3_run0Rows.map Grid.ofRows
private theorem box27141_0_gram3_run0_eq : (box27141_0_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_0_gram3_run0 := by decide +kernel

private theorem box27141_0_gram3_run : box27141_0_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_0_gram3_run0 :=
  box27141_0_gram3_run0_eq

def box27141_0_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_0_gram3_checked : box27141_0_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_0_gram3_run (by decide +kernel)

private def box27141_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram2_right.bind (run row27141Orientation.signs 6 0xa0626031a2876381a8618261))).map Grid.toRows)
private def box27141_0_gram4_run0 : Option (Grid 12) := box27141_0_gram4_run0Rows.map Grid.ofRows
private theorem box27141_0_gram4_run0_eq : (box27141_0_gram2_right.bind (run row27141Orientation.signs 6 0xa0626031a2876381a8618261)) = box27141_0_gram4_run0 := by decide +kernel

private theorem box27141_0_gram4_run : box27141_0_gram2_right.bind (run row27141Orientation.signs 6 0xa0626031a2876381a8618261) = box27141_0_gram4_run0 :=
  box27141_0_gram4_run0_eq

def box27141_0_gram4 : Tree 12 := .close 6 0xa0626031a2876381a8618261
private theorem box27141_0_gram4_checked : box27141_0_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27141_0_gram4_run (by decide +kernel)

def box27141_0_gram2 : Tree 12 := .split 11 0x8653854184a6a8915496a96464a995b663a4a964b654 1 6 (77440947694246) box27141_0_gram3 box27141_0_gram4
private theorem box27141_0_gram2_checked : box27141_0_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_0_gram2_run box27141_0_gram2_left_eq box27141_0_gram2_right_eq box27141_0_gram3_checked box27141_0_gram4_checked

private def box27141_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram1_right.bind (run row27141Orientation.signs 4 0x60b4b041b465b461))).map Grid.toRows)
private def box27141_0_gram5_run0 : Option (Grid 12) := box27141_0_gram5_run0Rows.map Grid.ofRows
private theorem box27141_0_gram5_run0_eq : (box27141_0_gram1_right.bind (run row27141Orientation.signs 4 0x60b4b041b465b461)) = box27141_0_gram5_run0 := by decide +kernel

private theorem box27141_0_gram5_run : box27141_0_gram1_right.bind (run row27141Orientation.signs 4 0x60b4b041b465b461) = box27141_0_gram5_run0 :=
  box27141_0_gram5_run0_eq

private def box27141_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram5_run0 0 0 1 6 (77440947694246) false).map Grid.toRows)
private def box27141_0_gram5_left : Option (Grid 12) := box27141_0_gram5_leftRows.map Grid.ofRows
private theorem box27141_0_gram5_left_eq : splitChild? row27141Orientation.signs box27141_0_gram5_run0 0 0 1 6 (77440947694246) false = box27141_0_gram5_left := by decide +kernel

private def box27141_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram5_run0 0 0 1 6 (77440947694246) true).map Grid.toRows)
private def box27141_0_gram5_right : Option (Grid 12) := box27141_0_gram5_rightRows.map Grid.ofRows
private theorem box27141_0_gram5_right_eq : splitChild? row27141Orientation.signs box27141_0_gram5_run0 0 0 1 6 (77440947694246) true = box27141_0_gram5_right := by decide +kernel

private def box27141_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram5_left.bind (run row27141Orientation.signs 11 0x10a4a164a163a0536381506163516041643160316310))).map Grid.toRows)
private def box27141_0_gram6_run0 : Option (Grid 12) := box27141_0_gram6_run0Rows.map Grid.ofRows
private theorem box27141_0_gram6_run0_eq : (box27141_0_gram5_left.bind (run row27141Orientation.signs 11 0x10a4a164a163a0536381506163516041643160316310)) = box27141_0_gram6_run0 := by decide +kernel

private theorem box27141_0_gram6_run : box27141_0_gram5_left.bind (run row27141Orientation.signs 11 0x10a4a164a163a0536381506163516041643160316310) = box27141_0_gram6_run0 :=
  box27141_0_gram6_run0_eq

def box27141_0_gram6 : Tree 12 := .close 11 0x10a4a164a163a0536381506163516041643160316310
private theorem box27141_0_gram6_checked : box27141_0_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box27141_0_gram6_run (by decide +kernel)

private def box27141_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram5_right.bind (run row27141Orientation.signs 11 0x864080648463865360436341631084a6603163106381))).map Grid.toRows)
private def box27141_0_gram7_run0 : Option (Grid 12) := box27141_0_gram7_run0Rows.map Grid.ofRows
private theorem box27141_0_gram7_run0_eq : (box27141_0_gram5_right.bind (run row27141Orientation.signs 11 0x864080648463865360436341631084a6603163106381)) = box27141_0_gram7_run0 := by decide +kernel

private theorem box27141_0_gram7_run : box27141_0_gram5_right.bind (run row27141Orientation.signs 11 0x864080648463865360436341631084a6603163106381) = box27141_0_gram7_run0 :=
  box27141_0_gram7_run0_eq

def box27141_0_gram7 : Tree 12 := .close 11 0x864080648463865360436341631084a6603163106381
private theorem box27141_0_gram7_checked : box27141_0_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27141_0_gram7_run (by decide +kernel)

def box27141_0_gram5 : Tree 12 := .split 4 0x60b4b041b465b461 1 6 (77440947694246) box27141_0_gram6 box27141_0_gram7
private theorem box27141_0_gram5_checked : box27141_0_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_0_gram5_run box27141_0_gram5_left_eq box27141_0_gram5_right_eq box27141_0_gram6_checked box27141_0_gram7_checked

def box27141_0_gram1 : Tree 12 := .split 10 0x6381b0a3869161b5b3a5ba61b65186b9a1b6b691 4 6 (-75900152553021) box27141_0_gram2 box27141_0_gram5
private theorem box27141_0_gram1_checked : box27141_0_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_0_gram1_run box27141_0_gram1_left_eq box27141_0_gram1_right_eq box27141_0_gram2_checked box27141_0_gram5_checked

private def box27141_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691))).map Grid.toRows)
private def box27141_0_gram8_run0 : Option (Grid 12) := box27141_0_gram8_run0Rows.map Grid.ofRows
private theorem box27141_0_gram8_run0_eq : (box27141_0_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691)) = box27141_0_gram8_run0 := by decide +kernel

private theorem box27141_0_gram8_run : box27141_0_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691) = box27141_0_gram8_run0 :=
  box27141_0_gram8_run0_eq

private def box27141_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram8_run0 0 0 4 6 (-75900152553021) false).map Grid.toRows)
private def box27141_0_gram8_left : Option (Grid 12) := box27141_0_gram8_leftRows.map Grid.ofRows
private theorem box27141_0_gram8_left_eq : splitChild? row27141Orientation.signs box27141_0_gram8_run0 0 0 4 6 (-75900152553021) false = box27141_0_gram8_left := by decide +kernel

private def box27141_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram8_run0 0 0 4 6 (-75900152553021) true).map Grid.toRows)
private def box27141_0_gram8_right : Option (Grid 12) := box27141_0_gram8_rightRows.map Grid.ofRows
private theorem box27141_0_gram8_right_eq : splitChild? row27141Orientation.signs box27141_0_gram8_run0 0 0 4 6 (-75900152553021) true = box27141_0_gram8_right := by decide +kernel

private def box27141_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram8_left.bind (run row27141Orientation.signs 9 0x84a3a891a96464a9a964a16464a963a4a964))).map Grid.toRows)
private def box27141_0_gram9_run0 : Option (Grid 12) := box27141_0_gram9_run0Rows.map Grid.ofRows
private theorem box27141_0_gram9_run0_eq : (box27141_0_gram8_left.bind (run row27141Orientation.signs 9 0x84a3a891a96464a9a964a16464a963a4a964)) = box27141_0_gram9_run0 := by decide +kernel

private theorem box27141_0_gram9_run : box27141_0_gram8_left.bind (run row27141Orientation.signs 9 0x84a3a891a96464a9a964a16464a963a4a964) = box27141_0_gram9_run0 :=
  box27141_0_gram9_run0_eq

private def box27141_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram9_run0 0 0 1 6 (144096492142894) false).map Grid.toRows)
private def box27141_0_gram9_left : Option (Grid 12) := box27141_0_gram9_leftRows.map Grid.ofRows
private theorem box27141_0_gram9_left_eq : splitChild? row27141Orientation.signs box27141_0_gram9_run0 0 0 1 6 (144096492142894) false = box27141_0_gram9_left := by decide +kernel

private def box27141_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram9_run0 0 0 1 6 (144096492142894) true).map Grid.toRows)
private def box27141_0_gram9_right : Option (Grid 12) := box27141_0_gram9_rightRows.map Grid.ofRows
private theorem box27141_0_gram9_right_eq : splitChild? row27141Orientation.signs box27141_0_gram9_run0 0 0 1 6 (144096492142894) true = box27141_0_gram9_right := by decide +kernel

private def box27141_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram9_left.bind (run row27141Orientation.signs 4 0x5261504154618631))).map Grid.toRows)
private def box27141_0_gram10_run0 : Option (Grid 12) := box27141_0_gram10_run0Rows.map Grid.ofRows
private theorem box27141_0_gram10_run0_eq : (box27141_0_gram9_left.bind (run row27141Orientation.signs 4 0x5261504154618631)) = box27141_0_gram10_run0 := by decide +kernel

private theorem box27141_0_gram10_run : box27141_0_gram9_left.bind (run row27141Orientation.signs 4 0x5261504154618631) = box27141_0_gram10_run0 :=
  box27141_0_gram10_run0_eq

private def box27141_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram10_run0 0 0 4 6 (-105770888458143) false).map Grid.toRows)
private def box27141_0_gram10_left : Option (Grid 12) := box27141_0_gram10_leftRows.map Grid.ofRows
private theorem box27141_0_gram10_left_eq : splitChild? row27141Orientation.signs box27141_0_gram10_run0 0 0 4 6 (-105770888458143) false = box27141_0_gram10_left := by decide +kernel

private def box27141_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram10_run0 0 0 4 6 (-105770888458143) true).map Grid.toRows)
private def box27141_0_gram10_right : Option (Grid 12) := box27141_0_gram10_rightRows.map Grid.ofRows
private theorem box27141_0_gram10_right_eq : splitChild? row27141Orientation.signs box27141_0_gram10_run0 0 0 4 6 (-105770888458143) true = box27141_0_gram10_right := by decide +kernel

private def box27141_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram10_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_0_gram11_run0 : Option (Grid 12) := box27141_0_gram11_run0Rows.map Grid.ofRows
private theorem box27141_0_gram11_run0_eq : (box27141_0_gram10_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_0_gram11_run0 := by decide +kernel

private theorem box27141_0_gram11_run : box27141_0_gram10_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_0_gram11_run0 :=
  box27141_0_gram11_run0_eq

def box27141_0_gram11 : Tree 12 := .close 1 0x6041
private theorem box27141_0_gram11_checked : box27141_0_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27141_0_gram11_run (by decide +kernel)

private def box27141_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram10_right.bind (run row27141Orientation.signs 29 0x826186212130219882a792a68694a9648463a263a653826132a03250a28784a6869463948493a89182615261a041213093a48694a964a1643250))).map Grid.toRows)
private def box27141_0_gram12_run0 : Option (Grid 12) := box27141_0_gram12_run0Rows.map Grid.ofRows
private theorem box27141_0_gram12_run0_eq : (box27141_0_gram10_right.bind (run row27141Orientation.signs 29 0x826186212130219882a792a68694a9648463a263a653826132a03250a28784a6869463948493a89182615261a041213093a48694a964a1643250)) = box27141_0_gram12_run0 := by decide +kernel

private theorem box27141_0_gram12_run : box27141_0_gram10_right.bind (run row27141Orientation.signs 29 0x826186212130219882a792a68694a9648463a263a653826132a03250a28784a6869463948493a89182615261a041213093a48694a964a1643250) = box27141_0_gram12_run0 :=
  box27141_0_gram12_run0_eq

def box27141_0_gram12 : Tree 12 := .close 29 0x826186212130219882a792a68694a9648463a263a653826132a03250a28784a6869463948493a89182615261a041213093a48694a964a1643250
private theorem box27141_0_gram12_checked : box27141_0_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27141_0_gram12_run (by decide +kernel)

def box27141_0_gram10 : Tree 12 := .split 4 0x5261504154618631 4 6 (-105770888458143) box27141_0_gram11 box27141_0_gram12
private theorem box27141_0_gram10_checked : box27141_0_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box27141_0_gram10_run box27141_0_gram10_left_eq box27141_0_gram10_right_eq box27141_0_gram11_checked box27141_0_gram12_checked

private def box27141_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram9_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_0_gram13_run0 : Option (Grid 12) := box27141_0_gram13_run0Rows.map Grid.ofRows
private theorem box27141_0_gram13_run0_eq : (box27141_0_gram9_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_0_gram13_run0 := by decide +kernel

private theorem box27141_0_gram13_run : box27141_0_gram9_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_0_gram13_run0 :=
  box27141_0_gram13_run0_eq

def box27141_0_gram13 : Tree 12 := .close 1 0x6041
private theorem box27141_0_gram13_checked : box27141_0_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27141_0_gram13_run (by decide +kernel)

def box27141_0_gram9 : Tree 12 := .split 9 0x84a3a891a96464a9a964a16464a963a4a964 1 6 (144096492142894) box27141_0_gram10 box27141_0_gram13
private theorem box27141_0_gram9_checked : box27141_0_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27141_0_gram9_run box27141_0_gram9_left_eq box27141_0_gram9_right_eq box27141_0_gram10_checked box27141_0_gram13_checked

private theorem box27141_0_gram14_run : box27141_0_gram8_right.bind (run row27141Orientation.signs 0 0x0) = box27141_0_gram8_right :=
  run_from_zero row27141Orientation.signs 0 box27141_0_gram8_right

private def box27141_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram8_right 0 0 1 6 (157739010438956) false).map Grid.toRows)
private def box27141_0_gram14_left : Option (Grid 12) := box27141_0_gram14_leftRows.map Grid.ofRows
private theorem box27141_0_gram14_left_eq : splitChild? row27141Orientation.signs box27141_0_gram8_right 0 0 1 6 (157739010438956) false = box27141_0_gram14_left := by decide +kernel

private def box27141_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram8_right 0 0 1 6 (157739010438956) true).map Grid.toRows)
private def box27141_0_gram14_right : Option (Grid 12) := box27141_0_gram14_rightRows.map Grid.ofRows
private theorem box27141_0_gram14_right_eq : splitChild? row27141Orientation.signs box27141_0_gram8_right 0 0 1 6 (157739010438956) true = box27141_0_gram14_right := by decide +kernel

private theorem box27141_0_gram15_run : box27141_0_gram14_left.bind (run row27141Orientation.signs 0 0x0) = box27141_0_gram14_left :=
  run_from_zero row27141Orientation.signs 0 box27141_0_gram14_left

private def box27141_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram14_left 0 0 4 6 (-44755015313466) false).map Grid.toRows)
private def box27141_0_gram15_left : Option (Grid 12) := box27141_0_gram15_leftRows.map Grid.ofRows
private theorem box27141_0_gram15_left_eq : splitChild? row27141Orientation.signs box27141_0_gram14_left 0 0 4 6 (-44755015313466) false = box27141_0_gram15_left := by decide +kernel

private def box27141_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram14_left 0 0 4 6 (-44755015313466) true).map Grid.toRows)
private def box27141_0_gram15_right : Option (Grid 12) := box27141_0_gram15_rightRows.map Grid.ofRows
private theorem box27141_0_gram15_right_eq : splitChild? row27141Orientation.signs box27141_0_gram14_left 0 0 4 6 (-44755015313466) true = box27141_0_gram15_right := by decide +kernel

private def box27141_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram15_left.bind (run row27141Orientation.signs 4 0x6394a89193a4a964))).map Grid.toRows)
private def box27141_0_gram16_run0 : Option (Grid 12) := box27141_0_gram16_run0Rows.map Grid.ofRows
private theorem box27141_0_gram16_run0_eq : (box27141_0_gram15_left.bind (run row27141Orientation.signs 4 0x6394a89193a4a964)) = box27141_0_gram16_run0 := by decide +kernel

private theorem box27141_0_gram16_run : box27141_0_gram15_left.bind (run row27141Orientation.signs 4 0x6394a89193a4a964) = box27141_0_gram16_run0 :=
  box27141_0_gram16_run0_eq

private def box27141_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram16_run0 0 0 1 6 (134529856135711) false).map Grid.toRows)
private def box27141_0_gram16_left : Option (Grid 12) := box27141_0_gram16_leftRows.map Grid.ofRows
private theorem box27141_0_gram16_left_eq : splitChild? row27141Orientation.signs box27141_0_gram16_run0 0 0 1 6 (134529856135711) false = box27141_0_gram16_left := by decide +kernel

private def box27141_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram16_run0 0 0 1 6 (134529856135711) true).map Grid.toRows)
private def box27141_0_gram16_right : Option (Grid 12) := box27141_0_gram16_rightRows.map Grid.ofRows
private theorem box27141_0_gram16_right_eq : splitChild? row27141Orientation.signs box27141_0_gram16_run0 0 0 1 6 (134529856135711) true = box27141_0_gram16_right := by decide +kernel

private def box27141_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram16_left.bind (run row27141Orientation.signs 6 0x325084a65041546152615061))).map Grid.toRows)
private def box27141_0_gram17_run0 : Option (Grid 12) := box27141_0_gram17_run0Rows.map Grid.ofRows
private theorem box27141_0_gram17_run0_eq : (box27141_0_gram16_left.bind (run row27141Orientation.signs 6 0x325084a65041546152615061)) = box27141_0_gram17_run0 := by decide +kernel

private theorem box27141_0_gram17_run : box27141_0_gram16_left.bind (run row27141Orientation.signs 6 0x325084a65041546152615061) = box27141_0_gram17_run0 :=
  box27141_0_gram17_run0_eq

private def box27141_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram17_run0 0 0 4 6 (-60327583933244) false).map Grid.toRows)
private def box27141_0_gram17_left : Option (Grid 12) := box27141_0_gram17_leftRows.map Grid.ofRows
private theorem box27141_0_gram17_left_eq : splitChild? row27141Orientation.signs box27141_0_gram17_run0 0 0 4 6 (-60327583933244) false = box27141_0_gram17_left := by decide +kernel

private def box27141_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram17_run0 0 0 4 6 (-60327583933244) true).map Grid.toRows)
private def box27141_0_gram17_right : Option (Grid 12) := box27141_0_gram17_rightRows.map Grid.ofRows
private theorem box27141_0_gram17_right_eq : splitChild? row27141Orientation.signs box27141_0_gram17_run0 0 0 4 6 (-60327583933244) true = box27141_0_gram17_right := by decide +kernel

private def box27141_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram17_left.bind (run row27141Orientation.signs 32 0x8621216082a7a296869460949084a964906480648463a6539043867292812160634082a786949364a263a653a8916031325084a963a46394a194a96452612130))).map Grid.toRows)
private def box27141_0_gram18_run0 : Option (Grid 12) := box27141_0_gram18_run0Rows.map Grid.ofRows
private theorem box27141_0_gram18_run0_eq : (box27141_0_gram17_left.bind (run row27141Orientation.signs 32 0x8621216082a7a296869460949084a964906480648463a6539043867292812160634082a786949364a263a653a8916031325084a963a46394a194a96452612130)) = box27141_0_gram18_run0 := by decide +kernel

private theorem box27141_0_gram18_run : box27141_0_gram17_left.bind (run row27141Orientation.signs 32 0x8621216082a7a296869460949084a964906480648463a6539043867292812160634082a786949364a263a653a8916031325084a963a46394a194a96452612130) = box27141_0_gram18_run0 :=
  box27141_0_gram18_run0_eq

def box27141_0_gram18 : Tree 12 := .close 32 0x8621216082a7a296869460949084a964906480648463a6539043867292812160634082a786949364a263a653a8916031325084a963a46394a194a96452612130
private theorem box27141_0_gram18_checked : box27141_0_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27141_0_gram18_run (by decide +kernel)

private def box27141_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram17_right.bind (run row27141Orientation.signs 13 0x908490648064846386316031631090a486946394a964a0646041))).map Grid.toRows)
private def box27141_0_gram19_run0 : Option (Grid 12) := box27141_0_gram19_run0Rows.map Grid.ofRows
private theorem box27141_0_gram19_run0_eq : (box27141_0_gram17_right.bind (run row27141Orientation.signs 13 0x908490648064846386316031631090a486946394a964a0646041)) = box27141_0_gram19_run0 := by decide +kernel

private theorem box27141_0_gram19_run : box27141_0_gram17_right.bind (run row27141Orientation.signs 13 0x908490648064846386316031631090a486946394a964a0646041) = box27141_0_gram19_run0 :=
  box27141_0_gram19_run0_eq

def box27141_0_gram19 : Tree 12 := .close 13 0x908490648064846386316031631090a486946394a964a0646041
private theorem box27141_0_gram19_checked : box27141_0_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box27141_0_gram19_run (by decide +kernel)

def box27141_0_gram17 : Tree 12 := .split 6 0x325084a65041546152615061 4 6 (-60327583933244) box27141_0_gram18 box27141_0_gram19
private theorem box27141_0_gram17_checked : box27141_0_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box27141_0_gram17_run box27141_0_gram17_left_eq box27141_0_gram17_right_eq box27141_0_gram18_checked box27141_0_gram19_checked

private def box27141_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram16_right.bind (run row27141Orientation.signs 32 0x8621219882a7a29621868694846386729281826182a7a296869486729281213082a784a68694a263a891325084a6869498b1a8915041631084a6b165a164b6915461526150616041))).map Grid.toRows)
private def box27141_0_gram20_run0 : Option (Grid 12) := box27141_0_gram20_run0Rows.map Grid.ofRows
private theorem box27141_0_gram20_run0_eq : (box27141_0_gram16_right.bind (run row27141Orientation.signs 32 0x8621219882a7a29621868694846386729281826182a7a296869486729281213082a784a68694a263a891325084a6869498b1a8915041631084a6b165a164b6915461526150616041)) = box27141_0_gram20_run0 := by decide +kernel

private def box27141_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram20_run0.bind (run row27141Orientation.signs 4 0x8621219882a7a296))).map Grid.toRows)
private def box27141_0_gram20_run32 : Option (Grid 12) := box27141_0_gram20_run32Rows.map Grid.ofRows
private theorem box27141_0_gram20_run32_eq : (box27141_0_gram20_run0.bind (run row27141Orientation.signs 4 0x8621219882a7a296)) = box27141_0_gram20_run32 := by decide +kernel

private theorem box27141_0_gram20_run : box27141_0_gram16_right.bind (run row27141Orientation.signs 36 0x8621219882a7a29621868694846386729281826182a7a296869486729281213082a784a68694a263a891325084a6869498b1a8915041631084a6b165a164b6915461526150616041) = box27141_0_gram20_run32 :=
  run_from_eq row27141Orientation.signs 32 4 0x8621219882a7a29621868694846386729281826182a7a296869486729281213082a784a68694a263a891325084a6869498b1a8915041631084a6b165a164b6915461526150616041 box27141_0_gram20_run0_eq (box27141_0_gram20_run32_eq)

def box27141_0_gram20 : Tree 12 := .close 36 0x8621219882a7a29621868694846386729281826182a7a296869486729281213082a784a68694a263a891325084a6869498b1a8915041631084a6b165a164b6915461526150616041
private theorem box27141_0_gram20_checked : box27141_0_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box27141_0_gram20_run (by decide +kernel)

def box27141_0_gram16 : Tree 12 := .split 4 0x6394a89193a4a964 1 6 (134529856135711) box27141_0_gram17 box27141_0_gram20
private theorem box27141_0_gram16_checked : box27141_0_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box27141_0_gram16_run box27141_0_gram16_left_eq box27141_0_gram16_right_eq box27141_0_gram17_checked box27141_0_gram20_checked

private theorem box27141_0_gram21_run : box27141_0_gram15_right.bind (run row27141Orientation.signs 0 0x0) = box27141_0_gram15_right :=
  run_from_zero row27141Orientation.signs 0 box27141_0_gram15_right

private def box27141_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram15_right 0 0 1 6 (134529856135711) false).map Grid.toRows)
private def box27141_0_gram21_left : Option (Grid 12) := box27141_0_gram21_leftRows.map Grid.ofRows
private theorem box27141_0_gram21_left_eq : splitChild? row27141Orientation.signs box27141_0_gram15_right 0 0 1 6 (134529856135711) false = box27141_0_gram21_left := by decide +kernel

private def box27141_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram15_right 0 0 1 6 (134529856135711) true).map Grid.toRows)
private def box27141_0_gram21_right : Option (Grid 12) := box27141_0_gram21_rightRows.map Grid.ofRows
private theorem box27141_0_gram21_right_eq : splitChild? row27141Orientation.signs box27141_0_gram15_right 0 0 1 6 (134529856135711) true = box27141_0_gram21_right := by decide +kernel

private def box27141_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram21_left.bind (run row27141Orientation.signs 15 0x86b1b6818641b16584638631b640b4108410b06580615061634160416310))).map Grid.toRows)
private def box27141_0_gram22_run0 : Option (Grid 12) := box27141_0_gram22_run0Rows.map Grid.ofRows
private theorem box27141_0_gram22_run0_eq : (box27141_0_gram21_left.bind (run row27141Orientation.signs 15 0x86b1b6818641b16584638631b640b4108410b06580615061634160416310)) = box27141_0_gram22_run0 := by decide +kernel

private theorem box27141_0_gram22_run : box27141_0_gram21_left.bind (run row27141Orientation.signs 15 0x86b1b6818641b16584638631b640b4108410b06580615061634160416310) = box27141_0_gram22_run0 :=
  box27141_0_gram22_run0_eq

def box27141_0_gram22 : Tree 12 := .close 15 0x86b1b6818641b16584638631b640b4108410b06580615061634160416310
private theorem box27141_0_gram22_checked : box27141_0_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box27141_0_gram22_run (by decide +kernel)

private def box27141_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram21_right.bind (run row27141Orientation.signs 16 0x325052612130325052614251213086b998b132506310b165b691526150616041))).map Grid.toRows)
private def box27141_0_gram23_run0 : Option (Grid 12) := box27141_0_gram23_run0Rows.map Grid.ofRows
private theorem box27141_0_gram23_run0_eq : (box27141_0_gram21_right.bind (run row27141Orientation.signs 16 0x325052612130325052614251213086b998b132506310b165b691526150616041)) = box27141_0_gram23_run0 := by decide +kernel

private theorem box27141_0_gram23_run : box27141_0_gram21_right.bind (run row27141Orientation.signs 16 0x325052612130325052614251213086b998b132506310b165b691526150616041) = box27141_0_gram23_run0 :=
  box27141_0_gram23_run0_eq

private def box27141_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram23_run0 0 0 4 6 (-29182446693688) false).map Grid.toRows)
private def box27141_0_gram23_left : Option (Grid 12) := box27141_0_gram23_leftRows.map Grid.ofRows
private theorem box27141_0_gram23_left_eq : splitChild? row27141Orientation.signs box27141_0_gram23_run0 0 0 4 6 (-29182446693688) false = box27141_0_gram23_left := by decide +kernel

private def box27141_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram23_run0 0 0 4 6 (-29182446693688) true).map Grid.toRows)
private def box27141_0_gram23_right : Option (Grid 12) := box27141_0_gram23_rightRows.map Grid.ofRows
private theorem box27141_0_gram23_right_eq : splitChild? row27141Orientation.signs box27141_0_gram23_run0 0 0 4 6 (-29182446693688) true = box27141_0_gram23_right := by decide +kernel

private def box27141_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram23_left.bind (run row27141Orientation.signs 32 0x8621824084302130321082a742a62165806452a38463a25352618640843021303210a28721658694806452a3826132508430a287869480648463867282615261213082a786948463a2538672325082a784a68694639484a3a25376a2a89150413250631093a4a964a164a2535461526160412130))).map Grid.toRows)
private def box27141_0_gram24_run0 : Option (Grid 12) := box27141_0_gram24_run0Rows.map Grid.ofRows
private theorem box27141_0_gram24_run0_eq : (box27141_0_gram23_left.bind (run row27141Orientation.signs 32 0x8621824084302130321082a742a62165806452a38463a25352618640843021303210a28721658694806452a3826132508430a287869480648463867282615261213082a786948463a2538672325082a784a68694639484a3a25376a2a89150413250631093a4a964a164a2535461526160412130)) = box27141_0_gram24_run0 := by decide +kernel

private def box27141_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram24_run0.bind (run row27141Orientation.signs 26 0x8621824084302130321082a742a62165806452a38463a25352618640843021303210a28721658694806452a3826132508430a287))).map Grid.toRows)
private def box27141_0_gram24_run32 : Option (Grid 12) := box27141_0_gram24_run32Rows.map Grid.ofRows
private theorem box27141_0_gram24_run32_eq : (box27141_0_gram24_run0.bind (run row27141Orientation.signs 26 0x8621824084302130321082a742a62165806452a38463a25352618640843021303210a28721658694806452a3826132508430a287)) = box27141_0_gram24_run32 := by decide +kernel

private theorem box27141_0_gram24_run : box27141_0_gram23_left.bind (run row27141Orientation.signs 58 0x8621824084302130321082a742a62165806452a38463a25352618640843021303210a28721658694806452a3826132508430a287869480648463867282615261213082a786948463a2538672325082a784a68694639484a3a25376a2a89150413250631093a4a964a164a2535461526160412130) = box27141_0_gram24_run32 :=
  run_from_eq row27141Orientation.signs 32 26 0x8621824084302130321082a742a62165806452a38463a25352618640843021303210a28721658694806452a3826132508430a287869480648463867282615261213082a786948463a2538672325082a784a68694639484a3a25376a2a89150413250631093a4a964a164a2535461526160412130 box27141_0_gram24_run0_eq (box27141_0_gram24_run32_eq)

def box27141_0_gram24 : Tree 12 := .close 58 0x8621824084302130321082a742a62165806452a38463a25352618640843021303210a28721658694806452a3826132508430a287869480648463867282615261213082a786948463a2538672325082a784a68694639484a3a25376a2a89150413250631093a4a964a164a2535461526160412130
private theorem box27141_0_gram24_checked : box27141_0_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box27141_0_gram24_run (by decide +kernel)

private def box27141_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram23_right.bind (run row27141Orientation.signs 32 0x219692869186218686b4918461848463986298b186b182b1b681b4819281b4518641219882a7b296b695b1659184a86495649264b65484634263a253546186313250b496a3645463526150616341604142312130))).map Grid.toRows)
private def box27141_0_gram25_run0 : Option (Grid 12) := box27141_0_gram25_run0Rows.map Grid.ofRows
private theorem box27141_0_gram25_run0_eq : (box27141_0_gram23_right.bind (run row27141Orientation.signs 32 0x219692869186218686b4918461848463986298b186b182b1b681b4819281b4518641219882a7b296b695b1659184a86495649264b65484634263a253546186313250b496a3645463526150616341604142312130)) = box27141_0_gram25_run0 := by decide +kernel

private def box27141_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram25_run0.bind (run row27141Orientation.signs 10 0x219692869186218686b4918461848463986298b1))).map Grid.toRows)
private def box27141_0_gram25_run32 : Option (Grid 12) := box27141_0_gram25_run32Rows.map Grid.ofRows
private theorem box27141_0_gram25_run32_eq : (box27141_0_gram25_run0.bind (run row27141Orientation.signs 10 0x219692869186218686b4918461848463986298b1)) = box27141_0_gram25_run32 := by decide +kernel

private theorem box27141_0_gram25_run : box27141_0_gram23_right.bind (run row27141Orientation.signs 42 0x219692869186218686b4918461848463986298b186b182b1b681b4819281b4518641219882a7b296b695b1659184a86495649264b65484634263a253546186313250b496a3645463526150616341604142312130) = box27141_0_gram25_run32 :=
  run_from_eq row27141Orientation.signs 32 10 0x219692869186218686b4918461848463986298b186b182b1b681b4819281b4518641219882a7b296b695b1659184a86495649264b65484634263a253546186313250b496a3645463526150616341604142312130 box27141_0_gram25_run0_eq (box27141_0_gram25_run32_eq)

def box27141_0_gram25 : Tree 12 := .close 42 0x219692869186218686b4918461848463986298b186b182b1b681b4819281b4518641219882a7b296b695b1659184a86495649264b65484634263a253546186313250b496a3645463526150616341604142312130
private theorem box27141_0_gram25_checked : box27141_0_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box27141_0_gram25_run (by decide +kernel)

def box27141_0_gram23 : Tree 12 := .split 16 0x325052612130325052614251213086b998b132506310b165b691526150616041 4 6 (-29182446693688) box27141_0_gram24 box27141_0_gram25
private theorem box27141_0_gram23_checked : box27141_0_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box27141_0_gram23_run box27141_0_gram23_left_eq box27141_0_gram23_right_eq box27141_0_gram24_checked box27141_0_gram25_checked

def box27141_0_gram21 : Tree 12 := .split 0 0x0 1 6 (134529856135711) box27141_0_gram22 box27141_0_gram23
private theorem box27141_0_gram21_checked : box27141_0_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box27141_0_gram21_run box27141_0_gram21_left_eq box27141_0_gram21_right_eq box27141_0_gram22_checked box27141_0_gram23_checked

def box27141_0_gram15 : Tree 12 := .split 0 0x0 4 6 (-44755015313466) box27141_0_gram16 box27141_0_gram21
private theorem box27141_0_gram15_checked : box27141_0_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box27141_0_gram15_run box27141_0_gram15_left_eq box27141_0_gram15_right_eq box27141_0_gram16_checked box27141_0_gram21_checked

private def box27141_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram14_right.bind (run row27141Orientation.signs 4 0x21657062b6916041))).map Grid.toRows)
private def box27141_0_gram26_run0 : Option (Grid 12) := box27141_0_gram26_run0Rows.map Grid.ofRows
private theorem box27141_0_gram26_run0_eq : (box27141_0_gram14_right.bind (run row27141Orientation.signs 4 0x21657062b6916041)) = box27141_0_gram26_run0 := by decide +kernel

private theorem box27141_0_gram26_run : box27141_0_gram14_right.bind (run row27141Orientation.signs 4 0x21657062b6916041) = box27141_0_gram26_run0 :=
  box27141_0_gram26_run0_eq

private def box27141_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram26_run0 0 0 4 6 (-44755015313466) false).map Grid.toRows)
private def box27141_0_gram26_left : Option (Grid 12) := box27141_0_gram26_leftRows.map Grid.ofRows
private theorem box27141_0_gram26_left_eq : splitChild? row27141Orientation.signs box27141_0_gram26_run0 0 0 4 6 (-44755015313466) false = box27141_0_gram26_left := by decide +kernel

private def box27141_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram26_run0 0 0 4 6 (-44755015313466) true).map Grid.toRows)
private def box27141_0_gram26_right : Option (Grid 12) := box27141_0_gram26_rightRows.map Grid.ofRows
private theorem box27141_0_gram26_right_eq : splitChild? row27141Orientation.signs box27141_0_gram26_run0 0 0 4 6 (-44755015313466) true = box27141_0_gram26_right := by decide +kernel

private def box27141_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram26_left.bind (run row27141Orientation.signs 13 0x207676a470a4a064a65374627062426063406410426163416041))).map Grid.toRows)
private def box27141_0_gram27_run0 : Option (Grid 12) := box27141_0_gram27_run0Rows.map Grid.ofRows
private theorem box27141_0_gram27_run0_eq : (box27141_0_gram26_left.bind (run row27141Orientation.signs 13 0x207676a470a4a064a65374627062426063406410426163416041)) = box27141_0_gram27_run0 := by decide +kernel

private theorem box27141_0_gram27_run : box27141_0_gram26_left.bind (run row27141Orientation.signs 13 0x207676a470a4a064a65374627062426063406410426163416041) = box27141_0_gram27_run0 :=
  box27141_0_gram27_run0_eq

def box27141_0_gram27 : Tree 12 := .close 13 0x207676a470a4a064a65374627062426063406410426163416041
private theorem box27141_0_gram27_checked : box27141_0_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box27141_0_gram27_run (by decide +kernel)

private def box27141_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram26_right.bind (run row27141Orientation.signs 2 0xa964a164))).map Grid.toRows)
private def box27141_0_gram28_run0 : Option (Grid 12) := box27141_0_gram28_run0Rows.map Grid.ofRows
private theorem box27141_0_gram28_run0_eq : (box27141_0_gram26_right.bind (run row27141Orientation.signs 2 0xa964a164)) = box27141_0_gram28_run0 := by decide +kernel

private theorem box27141_0_gram28_run : box27141_0_gram26_right.bind (run row27141Orientation.signs 2 0xa964a164) = box27141_0_gram28_run0 :=
  box27141_0_gram28_run0_eq

private def box27141_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram28_run0 0 0 1 6 (180948164742201) false).map Grid.toRows)
private def box27141_0_gram28_left : Option (Grid 12) := box27141_0_gram28_leftRows.map Grid.ofRows
private theorem box27141_0_gram28_left_eq : splitChild? row27141Orientation.signs box27141_0_gram28_run0 0 0 1 6 (180948164742201) false = box27141_0_gram28_left := by decide +kernel

private def box27141_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_0_gram28_run0 0 0 1 6 (180948164742201) true).map Grid.toRows)
private def box27141_0_gram28_right : Option (Grid 12) := box27141_0_gram28_rightRows.map Grid.ofRows
private theorem box27141_0_gram28_right_eq : splitChild? row27141Orientation.signs box27141_0_gram28_run0 0 0 1 6 (180948164742201) true = box27141_0_gram28_right := by decide +kernel

private def box27141_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram28_left.bind (run row27141Orientation.signs 32 0x312021b882a7b265216552a35263a25382b1a891b2815261a940a1402130321082a7a287216552a3a072906282b1a89192813250a940a140213082a7a28770645263a25376a2a072906282b1b28192813250213082a7a28774a6216570645263a25376a282b1b29192813250213082a7a28774a6b2962165a263526376a282b1b29192813250213082a7b29621659264a26352634253a89142313250213042a62165526398b150413250b165546152615061634163406310))).map Grid.toRows)
private def box27141_0_gram29_run0 : Option (Grid 12) := box27141_0_gram29_run0Rows.map Grid.ofRows
private theorem box27141_0_gram29_run0_eq : (box27141_0_gram28_left.bind (run row27141Orientation.signs 32 0x312021b882a7b265216552a35263a25382b1a891b2815261a940a1402130321082a7a287216552a3a072906282b1a89192813250a940a140213082a7a28770645263a25376a2a072906282b1b28192813250213082a7a28774a6216570645263a25376a282b1b29192813250213082a7a28774a6b2962165a263526376a282b1b29192813250213082a7b29621659264a26352634253a89142313250213042a62165526398b150413250b165546152615061634163406310)) = box27141_0_gram29_run0 := by decide +kernel

private def box27141_0_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram29_run0.bind (run row27141Orientation.signs 32 0x312021b882a7b265216552a35263a25382b1a891b2815261a940a1402130321082a7a287216552a3a072906282b1a89192813250a940a140213082a7a28770645263a25376a2a072906282b1b28192813250213082a7a28774a6216570645263a25376a282b1b29192813250213082a7a28774a6b2962165))).map Grid.toRows)
private def box27141_0_gram29_run32 : Option (Grid 12) := box27141_0_gram29_run32Rows.map Grid.ofRows
private theorem box27141_0_gram29_run32_eq : (box27141_0_gram29_run0.bind (run row27141Orientation.signs 32 0x312021b882a7b265216552a35263a25382b1a891b2815261a940a1402130321082a7a287216552a3a072906282b1a89192813250a940a140213082a7a28770645263a25376a2a072906282b1b28192813250213082a7a28774a6216570645263a25376a282b1b29192813250213082a7a28774a6b2962165)) = box27141_0_gram29_run32 := by decide +kernel

private def box27141_0_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram29_run32.bind (run row27141Orientation.signs 28 0x312021b882a7b265216552a35263a25382b1a891b2815261a940a1402130321082a7a287216552a3a072906282b1a89192813250a940a140))).map Grid.toRows)
private def box27141_0_gram29_run64 : Option (Grid 12) := box27141_0_gram29_run64Rows.map Grid.ofRows
private theorem box27141_0_gram29_run64_eq : (box27141_0_gram29_run32.bind (run row27141Orientation.signs 28 0x312021b882a7b265216552a35263a25382b1a891b2815261a940a1402130321082a7a287216552a3a072906282b1a89192813250a940a140)) = box27141_0_gram29_run64 := by decide +kernel

private theorem box27141_0_gram29_run : box27141_0_gram28_left.bind (run row27141Orientation.signs 92 0x312021b882a7b265216552a35263a25382b1a891b2815261a940a1402130321082a7a287216552a3a072906282b1a89192813250a940a140213082a7a28770645263a25376a2a072906282b1b28192813250213082a7a28774a6216570645263a25376a282b1b29192813250213082a7a28774a6b2962165a263526376a282b1b29192813250213082a7b29621659264a26352634253a89142313250213042a62165526398b150413250b165546152615061634163406310) = box27141_0_gram29_run64 :=
  run_from_eq row27141Orientation.signs 32 60 0x312021b882a7b265216552a35263a25382b1a891b2815261a940a1402130321082a7a287216552a3a072906282b1a89192813250a940a140213082a7a28770645263a25376a2a072906282b1b28192813250213082a7a28774a6216570645263a25376a282b1b29192813250213082a7a28774a6b2962165a263526376a282b1b29192813250213082a7b29621659264a26352634253a89142313250213042a62165526398b150413250b165546152615061634163406310 box27141_0_gram29_run0_eq (run_from_eq row27141Orientation.signs 32 28 0x312021b882a7b265216552a35263a25382b1a891b2815261a940a1402130321082a7a287216552a3a072906282b1a89192813250a940a140213082a7a28770645263a25376a2a072906282b1b28192813250213082a7a28774a6216570645263a25376a282b1b29192813250213082a7a28774a6b2962165 box27141_0_gram29_run32_eq (box27141_0_gram29_run64_eq))

def box27141_0_gram29 : Tree 12 := .close 92 0x312021b882a7b265216552a35263a25382b1a891b2815261a940a1402130321082a7a287216552a3a072906282b1a89192813250a940a140213082a7a28770645263a25376a2a072906282b1b28192813250213082a7a28774a6216570645263a25376a282b1b29192813250213082a7a28774a6b2962165a263526376a282b1b29192813250213082a7b29621659264a26352634253a89142313250213042a62165526398b150413250b165546152615061634163406310
private theorem box27141_0_gram29_checked : box27141_0_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box27141_0_gram29_run (by decide +kernel)

private def box27141_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_0_gram28_right.bind (run row27141Orientation.signs 24 0x76a4a653769297627462974276429261532174605260426032602160634061406410631074a691647062426150616041))).map Grid.toRows)
private def box27141_0_gram30_run0 : Option (Grid 12) := box27141_0_gram30_run0Rows.map Grid.ofRows
private theorem box27141_0_gram30_run0_eq : (box27141_0_gram28_right.bind (run row27141Orientation.signs 24 0x76a4a653769297627462974276429261532174605260426032602160634061406410631074a691647062426150616041)) = box27141_0_gram30_run0 := by decide +kernel

private theorem box27141_0_gram30_run : box27141_0_gram28_right.bind (run row27141Orientation.signs 24 0x76a4a653769297627462974276429261532174605260426032602160634061406410631074a691647062426150616041) = box27141_0_gram30_run0 :=
  box27141_0_gram30_run0_eq

def box27141_0_gram30 : Tree 12 := .close 24 0x76a4a653769297627462974276429261532174605260426032602160634061406410631074a691647062426150616041
private theorem box27141_0_gram30_checked : box27141_0_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box27141_0_gram30_run (by decide +kernel)

def box27141_0_gram28 : Tree 12 := .split 2 0xa964a164 1 6 (180948164742201) box27141_0_gram29 box27141_0_gram30
private theorem box27141_0_gram28_checked : box27141_0_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box27141_0_gram28_run box27141_0_gram28_left_eq box27141_0_gram28_right_eq box27141_0_gram29_checked box27141_0_gram30_checked

def box27141_0_gram26 : Tree 12 := .split 4 0x21657062b6916041 4 6 (-44755015313466) box27141_0_gram27 box27141_0_gram28
private theorem box27141_0_gram26_checked : box27141_0_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box27141_0_gram26_run box27141_0_gram26_left_eq box27141_0_gram26_right_eq box27141_0_gram27_checked box27141_0_gram28_checked

def box27141_0_gram14 : Tree 12 := .split 0 0x0 1 6 (157739010438956) box27141_0_gram15 box27141_0_gram26
private theorem box27141_0_gram14_checked : box27141_0_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27141_0_gram14_run box27141_0_gram14_left_eq box27141_0_gram14_right_eq box27141_0_gram15_checked box27141_0_gram26_checked

def box27141_0_gram8 : Tree 12 := .split 2 0x86b9b691 4 6 (-75900152553021) box27141_0_gram9 box27141_0_gram14
private theorem box27141_0_gram8_checked : box27141_0_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_0_gram8_run box27141_0_gram8_left_eq box27141_0_gram8_right_eq box27141_0_gram9_checked box27141_0_gram14_checked

def box27141_0_gram0 : Tree 12 := .split 13 0x2130321021303210213032102130867254a3a04376a298b1b041 1 6 (111320701832466) box27141_0_gram1 box27141_0_gram8
private theorem box27141_0_gram0_checked : box27141_0_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_0_start = true :=
  Tree.checkToFrom_split_eq box27141_0_gram0_run box27141_0_gram0_left_eq box27141_0_gram0_right_eq box27141_0_gram1_checked box27141_0_gram8_checked

def box27141_0 : CoherenceTree 12 := .box box27141_0_gram0

theorem box27141_0_checked : box27141_0.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27141_0_gram0)
    box27141_0_start_eq box27141_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
