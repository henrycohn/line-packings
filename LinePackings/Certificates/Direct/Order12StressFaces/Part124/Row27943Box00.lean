module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27943_0_start : Option (Grid 12) := box27943_0_startRows.map Grid.ofRows
private theorem box27943_0_start_eq : (some (angleStart row27943Pattern row27943Cuts (203787883138514, 204157319045446))) = box27943_0_start := by decide +kernel

private def box27943_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_start.bind (run row27943Orientation.signs 15 0xa2533210213032102130321021303210213091a3a15363a996a5ba95a395))).map Grid.toRows)
private def box27943_0_gram0_run0 : Option (Grid 12) := box27943_0_gram0_run0Rows.map Grid.ofRows
private theorem box27943_0_gram0_run0_eq : (box27943_0_start.bind (run row27943Orientation.signs 15 0xa2533210213032102130321021303210213091a3a15363a996a5ba95a395)) = box27943_0_gram0_run0 := by decide +kernel

private theorem box27943_0_gram0_run : box27943_0_start.bind (run row27943Orientation.signs 15 0xa2533210213032102130321021303210213091a3a15363a996a5ba95a395) = box27943_0_gram0_run0 :=
  box27943_0_gram0_run0_eq

private def box27943_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram0_run0 0 0 3 11 (-108883598559678) false).map Grid.toRows)
private def box27943_0_gram0_left : Option (Grid 12) := box27943_0_gram0_leftRows.map Grid.ofRows
private theorem box27943_0_gram0_left_eq : splitChild? row27943Orientation.signs box27943_0_gram0_run0 0 0 3 11 (-108883598559678) false = box27943_0_gram0_left := by decide +kernel

private def box27943_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram0_run0 0 0 3 11 (-108883598559678) true).map Grid.toRows)
private def box27943_0_gram0_right : Option (Grid 12) := box27943_0_gram0_rightRows.map Grid.ofRows
private theorem box27943_0_gram0_right_eq : splitChild? row27943Orientation.signs box27943_0_gram0_run0 0 0 3 11 (-108883598559678) true = box27943_0_gram0_right := by decide +kernel

private theorem box27943_0_gram1_run : box27943_0_gram0_left.bind (run row27943Orientation.signs 0 0x0) = box27943_0_gram0_left :=
  run_from_zero row27943Orientation.signs 0 box27943_0_gram0_left

private def box27943_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram0_left 0 0 1 11 (71532326081185) false).map Grid.toRows)
private def box27943_0_gram1_left : Option (Grid 12) := box27943_0_gram1_leftRows.map Grid.ofRows
private theorem box27943_0_gram1_left_eq : splitChild? row27943Orientation.signs box27943_0_gram0_left 0 0 1 11 (71532326081185) false = box27943_0_gram1_left := by decide +kernel

private def box27943_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram0_left 0 0 1 11 (71532326081185) true).map Grid.toRows)
private def box27943_0_gram1_right : Option (Grid 12) := box27943_0_gram1_rightRows.map Grid.ofRows
private theorem box27943_0_gram1_right_eq : splitChild? row27943Orientation.signs box27943_0_gram0_left 0 0 1 11 (71532326081185) true = box27943_0_gram1_right := by decide +kernel

private theorem box27943_0_gram2_run : box27943_0_gram1_left.bind (run row27943Orientation.signs 0 0x0) = box27943_0_gram1_left :=
  run_from_zero row27943Orientation.signs 0 box27943_0_gram1_left

private def box27943_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram1_left 0 0 3 11 (-156520458802562) false).map Grid.toRows)
private def box27943_0_gram2_left : Option (Grid 12) := box27943_0_gram2_leftRows.map Grid.ofRows
private theorem box27943_0_gram2_left_eq : splitChild? row27943Orientation.signs box27943_0_gram1_left 0 0 3 11 (-156520458802562) false = box27943_0_gram2_left := by decide +kernel

private def box27943_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram1_left 0 0 3 11 (-156520458802562) true).map Grid.toRows)
private def box27943_0_gram2_right : Option (Grid 12) := box27943_0_gram2_rightRows.map Grid.ofRows
private theorem box27943_0_gram2_right_eq : splitChild? row27943Orientation.signs box27943_0_gram1_left 0 0 3 11 (-156520458802562) true = box27943_0_gram2_right := by decide +kernel

private def box27943_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27943_0_gram3_run0 : Option (Grid 12) := box27943_0_gram3_run0Rows.map Grid.ofRows
private theorem box27943_0_gram3_run0_eq : (box27943_0_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3)) = box27943_0_gram3_run0 := by decide +kernel

private theorem box27943_0_gram3_run : box27943_0_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3) = box27943_0_gram3_run0 :=
  box27943_0_gram3_run0_eq

private def box27943_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram3_run0 0 0 1 11 (42571102077547) false).map Grid.toRows)
private def box27943_0_gram3_left : Option (Grid 12) := box27943_0_gram3_leftRows.map Grid.ofRows
private theorem box27943_0_gram3_left_eq : splitChild? row27943Orientation.signs box27943_0_gram3_run0 0 0 1 11 (42571102077547) false = box27943_0_gram3_left := by decide +kernel

private def box27943_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram3_run0 0 0 1 11 (42571102077547) true).map Grid.toRows)
private def box27943_0_gram3_right : Option (Grid 12) := box27943_0_gram3_rightRows.map Grid.ofRows
private theorem box27943_0_gram3_right_eq : splitChild? row27943Orientation.signs box27943_0_gram3_run0 0 0 1 11 (42571102077547) true = box27943_0_gram3_right := by decide +kernel

private def box27943_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram3_left.bind (run row27943Orientation.signs 5 0x63b161b5928385b182b1))).map Grid.toRows)
private def box27943_0_gram4_run0 : Option (Grid 12) := box27943_0_gram4_run0Rows.map Grid.ofRows
private theorem box27943_0_gram4_run0_eq : (box27943_0_gram3_left.bind (run row27943Orientation.signs 5 0x63b161b5928385b182b1)) = box27943_0_gram4_run0 := by decide +kernel

private theorem box27943_0_gram4_run : box27943_0_gram3_left.bind (run row27943Orientation.signs 5 0x63b161b5928385b182b1) = box27943_0_gram4_run0 :=
  box27943_0_gram4_run0_eq

private def box27943_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram4_run0 0 0 3 11 (-180338888924004) false).map Grid.toRows)
private def box27943_0_gram4_left : Option (Grid 12) := box27943_0_gram4_leftRows.map Grid.ofRows
private theorem box27943_0_gram4_left_eq : splitChild? row27943Orientation.signs box27943_0_gram4_run0 0 0 3 11 (-180338888924004) false = box27943_0_gram4_left := by decide +kernel

private def box27943_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram4_run0 0 0 3 11 (-180338888924004) true).map Grid.toRows)
private def box27943_0_gram4_right : Option (Grid 12) := box27943_0_gram4_rightRows.map Grid.ofRows
private theorem box27943_0_gram4_right_eq : splitChild? row27943Orientation.signs box27943_0_gram4_run0 0 0 3 11 (-180338888924004) true = box27943_0_gram4_right := by decide +kernel

private def box27943_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram4_left.bind (run row27943Orientation.signs 14 0x20b992a6b08392b1809196819281b031213032a698b391b3a25353b1))).map Grid.toRows)
private def box27943_0_gram5_run0 : Option (Grid 12) := box27943_0_gram5_run0Rows.map Grid.ofRows
private theorem box27943_0_gram5_run0_eq : (box27943_0_gram4_left.bind (run row27943Orientation.signs 14 0x20b992a6b08392b1809196819281b031213032a698b391b3a25353b1)) = box27943_0_gram5_run0 := by decide +kernel

private theorem box27943_0_gram5_run : box27943_0_gram4_left.bind (run row27943Orientation.signs 14 0x20b992a6b08392b1809196819281b031213032a698b391b3a25353b1) = box27943_0_gram5_run0 :=
  box27943_0_gram5_run0_eq

def box27943_0_gram5 : Tree 12 := .close 14 0x20b992a6b08392b1809196819281b031213032a698b391b3a25353b1
private theorem box27943_0_gram5_checked : box27943_0_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27943_0_gram5_run (by decide +kernel)

private def box27943_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram4_right.bind (run row27943Orientation.signs 24 0x21a3a15353a2a162a53252312130321032b992a6a25352b1968192812130321032a6928321b063b9968598b391b3b083))).map Grid.toRows)
private def box27943_0_gram6_run0 : Option (Grid 12) := box27943_0_gram6_run0Rows.map Grid.ofRows
private theorem box27943_0_gram6_run0_eq : (box27943_0_gram4_right.bind (run row27943Orientation.signs 24 0x21a3a15353a2a162a53252312130321032b992a6a25352b1968192812130321032a6928321b063b9968598b391b3b083)) = box27943_0_gram6_run0 := by decide +kernel

private theorem box27943_0_gram6_run : box27943_0_gram4_right.bind (run row27943Orientation.signs 24 0x21a3a15353a2a162a53252312130321032b992a6a25352b1968192812130321032a6928321b063b9968598b391b3b083) = box27943_0_gram6_run0 :=
  box27943_0_gram6_run0_eq

def box27943_0_gram6 : Tree 12 := .close 24 0x21a3a15353a2a162a53252312130321032b992a6a25352b1968192812130321032a6928321b063b9968598b391b3b083
private theorem box27943_0_gram6_checked : box27943_0_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27943_0_gram6_run (by decide +kernel)

def box27943_0_gram4 : Tree 12 := .split 5 0x63b161b5928385b182b1 3 11 (-180338888924004) box27943_0_gram5 box27943_0_gram6
private theorem box27943_0_gram4_checked : box27943_0_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27943_0_gram4_run box27943_0_gram4_left_eq box27943_0_gram4_right_eq box27943_0_gram5_checked box27943_0_gram6_checked

private def box27943_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram3_right.bind (run row27943Orientation.signs 13 0xa062a2b160b1ba31b031a031603163b9a1b661b59685a1b385b1))).map Grid.toRows)
private def box27943_0_gram7_run0 : Option (Grid 12) := box27943_0_gram7_run0Rows.map Grid.ofRows
private theorem box27943_0_gram7_run0_eq : (box27943_0_gram3_right.bind (run row27943Orientation.signs 13 0xa062a2b160b1ba31b031a031603163b9a1b661b59685a1b385b1)) = box27943_0_gram7_run0 := by decide +kernel

private theorem box27943_0_gram7_run : box27943_0_gram3_right.bind (run row27943Orientation.signs 13 0xa062a2b160b1ba31b031a031603163b9a1b661b59685a1b385b1) = box27943_0_gram7_run0 :=
  box27943_0_gram7_run0_eq

def box27943_0_gram7 : Tree 12 := .close 13 0xa062a2b160b1ba31b031a031603163b9a1b661b59685a1b385b1
private theorem box27943_0_gram7_checked : box27943_0_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27943_0_gram7_run (by decide +kernel)

def box27943_0_gram3 : Tree 12 := .split 2 0x809398b3 1 11 (42571102077547) box27943_0_gram4 box27943_0_gram7
private theorem box27943_0_gram3_checked : box27943_0_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_0_gram3_run box27943_0_gram3_left_eq box27943_0_gram3_right_eq box27943_0_gram4_checked box27943_0_gram7_checked

private def box27943_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram2_right.bind (run row27943Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27943_0_gram8_run0 : Option (Grid 12) := box27943_0_gram8_run0Rows.map Grid.ofRows
private theorem box27943_0_gram8_run0_eq : (box27943_0_gram2_right.bind (run row27943Orientation.signs 1 0x98b3)) = box27943_0_gram8_run0 := by decide +kernel

private theorem box27943_0_gram8_run : box27943_0_gram2_right.bind (run row27943Orientation.signs 1 0x98b3) = box27943_0_gram8_run0 :=
  box27943_0_gram8_run0_eq

private def box27943_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram8_run0 0 0 1 11 (42571102077547) false).map Grid.toRows)
private def box27943_0_gram8_left : Option (Grid 12) := box27943_0_gram8_leftRows.map Grid.ofRows
private theorem box27943_0_gram8_left_eq : splitChild? row27943Orientation.signs box27943_0_gram8_run0 0 0 1 11 (42571102077547) false = box27943_0_gram8_left := by decide +kernel

private def box27943_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram8_run0 0 0 1 11 (42571102077547) true).map Grid.toRows)
private def box27943_0_gram8_right : Option (Grid 12) := box27943_0_gram8_rightRows.map Grid.ofRows
private theorem box27943_0_gram8_right_eq : splitChild? row27943Orientation.signs box27943_0_gram8_run0 0 0 1 11 (42571102077547) true = box27943_0_gram8_right := by decide +kernel

private def box27943_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram8_left.bind (run row27943Orientation.signs 5 0x63b961b5968585b1b051))).map Grid.toRows)
private def box27943_0_gram9_run0 : Option (Grid 12) := box27943_0_gram9_run0Rows.map Grid.ofRows
private theorem box27943_0_gram9_run0_eq : (box27943_0_gram8_left.bind (run row27943Orientation.signs 5 0x63b961b5968585b1b051)) = box27943_0_gram9_run0 := by decide +kernel

private theorem box27943_0_gram9_run : box27943_0_gram8_left.bind (run row27943Orientation.signs 5 0x63b961b5968585b1b051) = box27943_0_gram9_run0 :=
  box27943_0_gram9_run0_eq

private def box27943_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram9_run0 0 0 3 11 (-132702028681120) false).map Grid.toRows)
private def box27943_0_gram9_left : Option (Grid 12) := box27943_0_gram9_leftRows.map Grid.ofRows
private theorem box27943_0_gram9_left_eq : splitChild? row27943Orientation.signs box27943_0_gram9_run0 0 0 3 11 (-132702028681120) false = box27943_0_gram9_left := by decide +kernel

private def box27943_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram9_run0 0 0 3 11 (-132702028681120) true).map Grid.toRows)
private def box27943_0_gram9_right : Option (Grid 12) := box27943_0_gram9_rightRows.map Grid.ofRows
private theorem box27943_0_gram9_right_eq : splitChild? row27943Orientation.signs box27943_0_gram9_run0 0 0 3 11 (-132702028681120) true = box27943_0_gram9_right := by decide +kernel

private def box27943_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram9_left.bind (run row27943Orientation.signs 32 0x52b6b2a352a3ba93a2635263a362ba2121306320321032b992a6a253925352b1928160312130321063b932b992a696858593928382b1213032a698b391b363b1))).map Grid.toRows)
private def box27943_0_gram10_run0 : Option (Grid 12) := box27943_0_gram10_run0Rows.map Grid.ofRows
private theorem box27943_0_gram10_run0_eq : (box27943_0_gram9_left.bind (run row27943Orientation.signs 32 0x52b6b2a352a3ba93a2635263a362ba2121306320321032b992a6a253925352b1928160312130321063b932b992a696858593928382b1213032a698b391b363b1)) = box27943_0_gram10_run0 := by decide +kernel

private theorem box27943_0_gram10_run : box27943_0_gram9_left.bind (run row27943Orientation.signs 32 0x52b6b2a352a3ba93a2635263a362ba2121306320321032b992a6a253925352b1928160312130321063b932b992a696858593928382b1213032a698b391b363b1) = box27943_0_gram10_run0 :=
  box27943_0_gram10_run0_eq

def box27943_0_gram10 : Tree 12 := .close 32 0x52b6b2a352a3ba93a2635263a362ba2121306320321032b992a6a253925352b1928160312130321063b932b992a696858593928382b1213032a698b391b363b1
private theorem box27943_0_gram10_checked : box27943_0_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27943_0_gram10_run (by decide +kernel)

private def box27943_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram9_right.bind (run row27943Orientation.signs 22 0x321032b992a592b39283a2635263a25382b152b121306320321032b1603121b0b08363b5809363b9968598b3))).map Grid.toRows)
private def box27943_0_gram11_run0 : Option (Grid 12) := box27943_0_gram11_run0Rows.map Grid.ofRows
private theorem box27943_0_gram11_run0_eq : (box27943_0_gram9_right.bind (run row27943Orientation.signs 22 0x321032b992a592b39283a2635263a25382b152b121306320321032b1603121b0b08363b5809363b9968598b3)) = box27943_0_gram11_run0 := by decide +kernel

private theorem box27943_0_gram11_run : box27943_0_gram9_right.bind (run row27943Orientation.signs 22 0x321032b992a592b39283a2635263a25382b152b121306320321032b1603121b0b08363b5809363b9968598b3) = box27943_0_gram11_run0 :=
  box27943_0_gram11_run0_eq

def box27943_0_gram11 : Tree 12 := .close 22 0x321032b992a592b39283a2635263a25382b152b121306320321032b1603121b0b08363b5809363b9968598b3
private theorem box27943_0_gram11_checked : box27943_0_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27943_0_gram11_run (by decide +kernel)

def box27943_0_gram9 : Tree 12 := .split 5 0x63b961b5968585b1b051 3 11 (-132702028681120) box27943_0_gram10 box27943_0_gram11
private theorem box27943_0_gram9_checked : box27943_0_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_0_gram9_run box27943_0_gram9_left_eq box27943_0_gram9_right_eq box27943_0_gram10_checked box27943_0_gram11_checked

private def box27943_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram8_right.bind (run row27943Orientation.signs 7 0x312032a6635163b961b5968585b1))).map Grid.toRows)
private def box27943_0_gram12_run0 : Option (Grid 12) := box27943_0_gram12_run0Rows.map Grid.ofRows
private theorem box27943_0_gram12_run0_eq : (box27943_0_gram8_right.bind (run row27943Orientation.signs 7 0x312032a6635163b961b5968585b1)) = box27943_0_gram12_run0 := by decide +kernel

private theorem box27943_0_gram12_run : box27943_0_gram8_right.bind (run row27943Orientation.signs 7 0x312032a6635163b961b5968585b1) = box27943_0_gram12_run0 :=
  box27943_0_gram12_run0_eq

def box27943_0_gram12 : Tree 12 := .close 7 0x312032a6635163b961b5968585b1
private theorem box27943_0_gram12_checked : box27943_0_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_0_gram12_run (by decide +kernel)

def box27943_0_gram8 : Tree 12 := .split 1 0x98b3 1 11 (42571102077547) box27943_0_gram9 box27943_0_gram12
private theorem box27943_0_gram8_checked : box27943_0_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_0_gram8_run box27943_0_gram8_left_eq box27943_0_gram8_right_eq box27943_0_gram9_checked box27943_0_gram12_checked

def box27943_0_gram2 : Tree 12 := .split 0 0x0 3 11 (-156520458802562) box27943_0_gram3 box27943_0_gram8
private theorem box27943_0_gram2_checked : box27943_0_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_0_gram2_run box27943_0_gram2_left_eq box27943_0_gram2_right_eq box27943_0_gram3_checked box27943_0_gram8_checked

private def box27943_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram1_right.bind (run row27943Orientation.signs 13 0xb653b3615361635163b961b5b1659683b361635161b5b1a398b1))).map Grid.toRows)
private def box27943_0_gram13_run0 : Option (Grid 12) := box27943_0_gram13_run0Rows.map Grid.ofRows
private theorem box27943_0_gram13_run0_eq : (box27943_0_gram1_right.bind (run row27943Orientation.signs 13 0xb653b3615361635163b961b5b1659683b361635161b5b1a398b1)) = box27943_0_gram13_run0 := by decide +kernel

private theorem box27943_0_gram13_run : box27943_0_gram1_right.bind (run row27943Orientation.signs 13 0xb653b3615361635163b961b5b1659683b361635161b5b1a398b1) = box27943_0_gram13_run0 :=
  box27943_0_gram13_run0_eq

def box27943_0_gram13 : Tree 12 := .close 13 0xb653b3615361635163b961b5b1659683b361635161b5b1a398b1
private theorem box27943_0_gram13_checked : box27943_0_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_0_gram13_run (by decide +kernel)

def box27943_0_gram1 : Tree 12 := .split 0 0x0 1 11 (71532326081185) box27943_0_gram2 box27943_0_gram13
private theorem box27943_0_gram1_checked : box27943_0_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_0_gram1_run box27943_0_gram1_left_eq box27943_0_gram1_right_eq box27943_0_gram2_checked box27943_0_gram13_checked

private def box27943_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram0_right.bind (run row27943Orientation.signs 3 0x859363b898b3))).map Grid.toRows)
private def box27943_0_gram14_run0 : Option (Grid 12) := box27943_0_gram14_run0Rows.map Grid.ofRows
private theorem box27943_0_gram14_run0_eq : (box27943_0_gram0_right.bind (run row27943Orientation.signs 3 0x859363b898b3)) = box27943_0_gram14_run0 := by decide +kernel

private theorem box27943_0_gram14_run : box27943_0_gram0_right.bind (run row27943Orientation.signs 3 0x859363b898b3) = box27943_0_gram14_run0 :=
  box27943_0_gram14_run0_eq

private def box27943_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram14_run0 0 0 1 11 (73032672539258) false).map Grid.toRows)
private def box27943_0_gram14_left : Option (Grid 12) := box27943_0_gram14_leftRows.map Grid.ofRows
private theorem box27943_0_gram14_left_eq : splitChild? row27943Orientation.signs box27943_0_gram14_run0 0 0 1 11 (73032672539258) false = box27943_0_gram14_left := by decide +kernel

private def box27943_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram14_run0 0 0 1 11 (73032672539258) true).map Grid.toRows)
private def box27943_0_gram14_right : Option (Grid 12) := box27943_0_gram14_rightRows.map Grid.ofRows
private theorem box27943_0_gram14_right_eq : splitChild? row27943Orientation.signs box27943_0_gram14_run0 0 0 1 11 (73032672539258) true = box27943_0_gram14_right := by decide +kernel

private def box27943_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram14_left.bind (run row27943Orientation.signs 5 0x859398b3b365635161b5))).map Grid.toRows)
private def box27943_0_gram15_run0 : Option (Grid 12) := box27943_0_gram15_run0Rows.map Grid.ofRows
private theorem box27943_0_gram15_run0_eq : (box27943_0_gram14_left.bind (run row27943Orientation.signs 5 0x859398b3b365635161b5)) = box27943_0_gram15_run0 := by decide +kernel

private theorem box27943_0_gram15_run : box27943_0_gram14_left.bind (run row27943Orientation.signs 5 0x859398b3b365635161b5) = box27943_0_gram15_run0 :=
  box27943_0_gram15_run0_eq

private def box27943_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram15_run0 0 0 3 11 (-67006119040508) false).map Grid.toRows)
private def box27943_0_gram15_left : Option (Grid 12) := box27943_0_gram15_leftRows.map Grid.ofRows
private theorem box27943_0_gram15_left_eq : splitChild? row27943Orientation.signs box27943_0_gram15_run0 0 0 3 11 (-67006119040508) false = box27943_0_gram15_left := by decide +kernel

private def box27943_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_0_gram15_run0 0 0 3 11 (-67006119040508) true).map Grid.toRows)
private def box27943_0_gram15_right : Option (Grid 12) := box27943_0_gram15_rightRows.map Grid.ofRows
private theorem box27943_0_gram15_right_eq : splitChild? row27943Orientation.signs box27943_0_gram15_run0 0 0 3 11 (-67006119040508) true = box27943_0_gram15_right := by decide +kernel

private def box27943_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram15_left.bind (run row27943Orientation.signs 7 0x6031613063106153603163b563b9))).map Grid.toRows)
private def box27943_0_gram16_run0 : Option (Grid 12) := box27943_0_gram16_run0Rows.map Grid.ofRows
private theorem box27943_0_gram16_run0_eq : (box27943_0_gram15_left.bind (run row27943Orientation.signs 7 0x6031613063106153603163b563b9)) = box27943_0_gram16_run0 := by decide +kernel

private theorem box27943_0_gram16_run : box27943_0_gram15_left.bind (run row27943Orientation.signs 7 0x6031613063106153603163b563b9) = box27943_0_gram16_run0 :=
  box27943_0_gram16_run0_eq

def box27943_0_gram16 : Tree 12 := .close 7 0x6031613063106153603163b563b9
private theorem box27943_0_gram16_checked : box27943_0_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box27943_0_gram16_run (by decide +kernel)

private def box27943_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram15_right.bind (run row27943Orientation.signs 3 0x81b5b13232b1))).map Grid.toRows)
private def box27943_0_gram17_run0 : Option (Grid 12) := box27943_0_gram17_run0Rows.map Grid.ofRows
private theorem box27943_0_gram17_run0_eq : (box27943_0_gram15_right.bind (run row27943Orientation.signs 3 0x81b5b13232b1)) = box27943_0_gram17_run0 := by decide +kernel

private theorem box27943_0_gram17_run : box27943_0_gram15_right.bind (run row27943Orientation.signs 3 0x81b5b13232b1) = box27943_0_gram17_run0 :=
  box27943_0_gram17_run0_eq

def box27943_0_gram17 : Tree 12 := .close 3 0x81b5b13232b1
private theorem box27943_0_gram17_checked : box27943_0_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27943_0_gram17_run (by decide +kernel)

def box27943_0_gram15 : Tree 12 := .split 5 0x859398b3b365635161b5 3 11 (-67006119040508) box27943_0_gram16 box27943_0_gram17
private theorem box27943_0_gram15_checked : box27943_0_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box27943_0_gram15_run box27943_0_gram15_left_eq box27943_0_gram15_right_eq box27943_0_gram16_checked box27943_0_gram17_checked

private def box27943_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_0_gram14_right.bind (run row27943Orientation.signs 1 0x81b5))).map Grid.toRows)
private def box27943_0_gram18_run0 : Option (Grid 12) := box27943_0_gram18_run0Rows.map Grid.ofRows
private theorem box27943_0_gram18_run0_eq : (box27943_0_gram14_right.bind (run row27943Orientation.signs 1 0x81b5)) = box27943_0_gram18_run0 := by decide +kernel

private theorem box27943_0_gram18_run : box27943_0_gram14_right.bind (run row27943Orientation.signs 1 0x81b5) = box27943_0_gram18_run0 :=
  box27943_0_gram18_run0_eq

def box27943_0_gram18 : Tree 12 := .close 1 0x81b5
private theorem box27943_0_gram18_checked : box27943_0_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27943_0_gram18_run (by decide +kernel)

def box27943_0_gram14 : Tree 12 := .split 3 0x859363b898b3 1 11 (73032672539258) box27943_0_gram15 box27943_0_gram18
private theorem box27943_0_gram14_checked : box27943_0_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_0_gram14_run box27943_0_gram14_left_eq box27943_0_gram14_right_eq box27943_0_gram15_checked box27943_0_gram18_checked

def box27943_0_gram0 : Tree 12 := .split 15 0xa2533210213032102130321021303210213091a3a15363a996a5ba95a395 3 11 (-108883598559678) box27943_0_gram1 box27943_0_gram14
private theorem box27943_0_gram0_checked : box27943_0_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_0_start = true :=
  Tree.checkToFrom_split_eq box27943_0_gram0_run box27943_0_gram0_left_eq box27943_0_gram0_right_eq box27943_0_gram1_checked box27943_0_gram14_checked

def box27943_0 : CoherenceTree 12 := .box box27943_0_gram0

theorem box27943_0_checked : box27943_0.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27943_0_gram0)
    box27943_0_start_eq box27943_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
