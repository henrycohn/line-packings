module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds

/-! # Gram checks for row 19941 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_2_gram82_run : box19941_2_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram2_right

private def box19941_2_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram2_right 0 0 1 11 (62096059921958) false).map Grid.toRows)
private def box19941_2_gram82_left : Option (Grid 12) := box19941_2_gram82_leftRows.map Grid.ofRows
private theorem box19941_2_gram82_left_eq : splitChild? row19941Orientation.signs box19941_2_gram2_right 0 0 1 11 (62096059921958) false = box19941_2_gram82_left := by decide +kernel

private def box19941_2_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram2_right 0 0 1 11 (62096059921958) true).map Grid.toRows)
private def box19941_2_gram82_right : Option (Grid 12) := box19941_2_gram82_rightRows.map Grid.ofRows
private theorem box19941_2_gram82_right_eq : splitChild? row19941Orientation.signs box19941_2_gram2_right 0 0 1 11 (62096059921958) true = box19941_2_gram82_right := by decide +kernel

private def box19941_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram82_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_2_gram83_run0 : Option (Grid 12) := box19941_2_gram83_run0Rows.map Grid.ofRows
private theorem box19941_2_gram83_run0_eq : (box19941_2_gram82_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_2_gram83_run0 := by decide +kernel

private theorem box19941_2_gram83_run : box19941_2_gram82_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_2_gram83_run0 :=
  box19941_2_gram83_run0_eq

private def box19941_2_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram83_run0 0 0 3 11 (-156926711306594) false).map Grid.toRows)
private def box19941_2_gram83_left : Option (Grid 12) := box19941_2_gram83_leftRows.map Grid.ofRows
private theorem box19941_2_gram83_left_eq : splitChild? row19941Orientation.signs box19941_2_gram83_run0 0 0 3 11 (-156926711306594) false = box19941_2_gram83_left := by decide +kernel

private def box19941_2_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram83_run0 0 0 3 11 (-156926711306594) true).map Grid.toRows)
private def box19941_2_gram83_right : Option (Grid 12) := box19941_2_gram83_rightRows.map Grid.ofRows
private theorem box19941_2_gram83_right_eq : splitChild? row19941Orientation.signs box19941_2_gram83_run0 0 0 3 11 (-156926711306594) true = box19941_2_gram83_right := by decide +kernel

private def box19941_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram83_left.bind (run row19941Orientation.signs 11 0x10535362502121303210215353626375754174bab731))).map Grid.toRows)
private def box19941_2_gram84_run0 : Option (Grid 12) := box19941_2_gram84_run0Rows.map Grid.ofRows
private theorem box19941_2_gram84_run0_eq : (box19941_2_gram83_left.bind (run row19941Orientation.signs 11 0x10535362502121303210215353626375754174bab731)) = box19941_2_gram84_run0 := by decide +kernel

private theorem box19941_2_gram84_run : box19941_2_gram83_left.bind (run row19941Orientation.signs 11 0x10535362502121303210215353626375754174bab731) = box19941_2_gram84_run0 :=
  box19941_2_gram84_run0_eq

def box19941_2_gram84 : Tree 12 := .close 11 0x10535362502121303210215353626375754174bab731
private theorem box19941_2_gram84_checked : box19941_2_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram83_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram84_run (by decide +kernel)

private theorem box19941_2_gram85_run : box19941_2_gram83_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram83_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram83_right

private def box19941_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram83_right 0 0 4 11 (156926711306594) false).map Grid.toRows)
private def box19941_2_gram85_left : Option (Grid 12) := box19941_2_gram85_leftRows.map Grid.ofRows
private theorem box19941_2_gram85_left_eq : splitChild? row19941Orientation.signs box19941_2_gram83_right 0 0 4 11 (156926711306594) false = box19941_2_gram85_left := by decide +kernel

private def box19941_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram83_right 0 0 4 11 (156926711306594) true).map Grid.toRows)
private def box19941_2_gram85_right : Option (Grid 12) := box19941_2_gram85_rightRows.map Grid.ofRows
private theorem box19941_2_gram85_right_eq : splitChild? row19941Orientation.signs box19941_2_gram83_right 0 0 4 11 (156926711306594) true = box19941_2_gram85_right := by decide +kernel

private def box19941_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram85_left.bind (run row19941Orientation.signs 5 0xb073703272b1b7a1a1b4))).map Grid.toRows)
private def box19941_2_gram86_run0 : Option (Grid 12) := box19941_2_gram86_run0Rows.map Grid.ofRows
private theorem box19941_2_gram86_run0_eq : (box19941_2_gram85_left.bind (run row19941Orientation.signs 5 0xb073703272b1b7a1a1b4)) = box19941_2_gram86_run0 := by decide +kernel

private theorem box19941_2_gram86_run : box19941_2_gram85_left.bind (run row19941Orientation.signs 5 0xb073703272b1b7a1a1b4) = box19941_2_gram86_run0 :=
  box19941_2_gram86_run0_eq

private def box19941_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram86_run0 0 0 1 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram86_left : Option (Grid 12) := box19941_2_gram86_leftRows.map Grid.ofRows
private theorem box19941_2_gram86_left_eq : splitChild? row19941Orientation.signs box19941_2_gram86_run0 0 0 1 11 (38388397075799) false = box19941_2_gram86_left := by decide +kernel

private def box19941_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram86_run0 0 0 1 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram86_right : Option (Grid 12) := box19941_2_gram86_rightRows.map Grid.ofRows
private theorem box19941_2_gram86_right_eq : splitChild? row19941Orientation.signs box19941_2_gram86_run0 0 0 1 11 (38388397075799) true = box19941_2_gram86_right := by decide +kernel

private def box19941_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram86_left.bind (run row19941Orientation.signs 30 0x63756532637565326375653270b175b4b052b27143b7b08774b5637575b470b1b7a175ba74ba74b5a5b4a1b487b3b0527532a5b154b172b1b271b731))).map Grid.toRows)
private def box19941_2_gram87_run0 : Option (Grid 12) := box19941_2_gram87_run0Rows.map Grid.ofRows
private theorem box19941_2_gram87_run0_eq : (box19941_2_gram86_left.bind (run row19941Orientation.signs 30 0x63756532637565326375653270b175b4b052b27143b7b08774b5637575b470b1b7a175ba74ba74b5a5b4a1b487b3b0527532a5b154b172b1b271b731)) = box19941_2_gram87_run0 := by decide +kernel

private theorem box19941_2_gram87_run : box19941_2_gram86_left.bind (run row19941Orientation.signs 30 0x63756532637565326375653270b175b4b052b27143b7b08774b5637575b470b1b7a175ba74ba74b5a5b4a1b487b3b0527532a5b154b172b1b271b731) = box19941_2_gram87_run0 :=
  box19941_2_gram87_run0_eq

private def box19941_2_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram87_run0 0 0 3 11 (-133219048460435) false).map Grid.toRows)
private def box19941_2_gram87_left : Option (Grid 12) := box19941_2_gram87_leftRows.map Grid.ofRows
private theorem box19941_2_gram87_left_eq : splitChild? row19941Orientation.signs box19941_2_gram87_run0 0 0 3 11 (-133219048460435) false = box19941_2_gram87_left := by decide +kernel

private def box19941_2_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram87_run0 0 0 3 11 (-133219048460435) true).map Grid.toRows)
private def box19941_2_gram87_right : Option (Grid 12) := box19941_2_gram87_rightRows.map Grid.ofRows
private theorem box19941_2_gram87_right_eq : splitChild? row19941Orientation.signs box19941_2_gram87_run0 0 0 3 11 (-133219048460435) true = box19941_2_gram87_right := by decide +kernel

private def box19941_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram87_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_2_gram88_run0 : Option (Grid 12) := box19941_2_gram88_run0Rows.map Grid.ofRows
private theorem box19941_2_gram88_run0_eq : (box19941_2_gram87_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731)) = box19941_2_gram88_run0 := by decide +kernel

private theorem box19941_2_gram88_run : box19941_2_gram87_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731) = box19941_2_gram88_run0 :=
  box19941_2_gram88_run0_eq

def box19941_2_gram88 : Tree 12 := .close 5 0xb1a7a1b471b3b173b731
private theorem box19941_2_gram88_checked : box19941_2_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram87_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram88_run (by decide +kernel)

private def box19941_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram87_right.bind (run row19941Orientation.signs 32 0x4263425353625431436063403240649884964276867575b4869484537253604360526532504132406430649885b78496427674b58675637575b4869487b384536052653272b140b1b7a150416430b21085b784b774b5637575b487b371b3b073b0526052653270b140b1b7a15041b210637571b3b0734253653243b140b1b031))).map Grid.toRows)
private def box19941_2_gram89_run0 : Option (Grid 12) := box19941_2_gram89_run0Rows.map Grid.ofRows
private theorem box19941_2_gram89_run0_eq : (box19941_2_gram87_right.bind (run row19941Orientation.signs 32 0x4263425353625431436063403240649884964276867575b4869484537253604360526532504132406430649885b78496427674b58675637575b4869487b384536052653272b140b1b7a150416430b21085b784b774b5637575b487b371b3b073b0526052653270b140b1b7a15041b210637571b3b0734253653243b140b1b031)) = box19941_2_gram89_run0 := by decide +kernel

private def box19941_2_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram89_run0.bind (run row19941Orientation.signs 32 0x4263425353625431436063403240649884964276867575b4869484537253604360526532504132406430649885b78496427674b58675637575b4869487b38453))).map Grid.toRows)
private def box19941_2_gram89_run32 : Option (Grid 12) := box19941_2_gram89_run32Rows.map Grid.ofRows
private theorem box19941_2_gram89_run32_eq : (box19941_2_gram89_run0.bind (run row19941Orientation.signs 32 0x4263425353625431436063403240649884964276867575b4869484537253604360526532504132406430649885b78496427674b58675637575b4869487b38453)) = box19941_2_gram89_run32 := by decide +kernel

private theorem box19941_2_gram89_run : box19941_2_gram87_right.bind (run row19941Orientation.signs 64 0x4263425353625431436063403240649884964276867575b4869484537253604360526532504132406430649885b78496427674b58675637575b4869487b384536052653272b140b1b7a150416430b21085b784b774b5637575b487b371b3b073b0526052653270b140b1b7a15041b210637571b3b0734253653243b140b1b031) = box19941_2_gram89_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x4263425353625431436063403240649884964276867575b4869484537253604360526532504132406430649885b78496427674b58675637575b4869487b384536052653272b140b1b7a150416430b21085b784b774b5637575b487b371b3b073b0526052653270b140b1b7a15041b210637571b3b0734253653243b140b1b031 box19941_2_gram89_run0_eq (box19941_2_gram89_run32_eq)

def box19941_2_gram89 : Tree 12 := .close 64 0x4263425353625431436063403240649884964276867575b4869484537253604360526532504132406430649885b78496427674b58675637575b4869487b384536052653272b140b1b7a150416430b21085b784b774b5637575b487b371b3b073b0526052653270b140b1b7a15041b210637571b3b0734253653243b140b1b031
private theorem box19941_2_gram89_checked : box19941_2_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram87_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram89_run (by decide +kernel)

def box19941_2_gram87 : Tree 12 := .split 30 0x63756532637565326375653270b175b4b052b27143b7b08774b5637575b470b1b7a175ba74ba74b5a5b4a1b487b3b0527532a5b154b172b1b271b731 3 11 (-133219048460435) box19941_2_gram88 box19941_2_gram89
private theorem box19941_2_gram87_checked : box19941_2_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram86_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram87_run box19941_2_gram87_left_eq box19941_2_gram87_right_eq box19941_2_gram88_checked box19941_2_gram89_checked

private def box19941_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram86_right.bind (run row19941Orientation.signs 5 0x74ba74b5753254b1b731))).map Grid.toRows)
private def box19941_2_gram90_run0 : Option (Grid 12) := box19941_2_gram90_run0Rows.map Grid.ofRows
private theorem box19941_2_gram90_run0_eq : (box19941_2_gram86_right.bind (run row19941Orientation.signs 5 0x74ba74b5753254b1b731)) = box19941_2_gram90_run0 := by decide +kernel

private theorem box19941_2_gram90_run : box19941_2_gram86_right.bind (run row19941Orientation.signs 5 0x74ba74b5753254b1b731) = box19941_2_gram90_run0 :=
  box19941_2_gram90_run0_eq

def box19941_2_gram90 : Tree 12 := .close 5 0x74ba74b5753254b1b731
private theorem box19941_2_gram90_checked : box19941_2_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram86_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram90_run (by decide +kernel)

def box19941_2_gram86 : Tree 12 := .split 5 0xb073703272b1b7a1a1b4 1 11 (38388397075799) box19941_2_gram87 box19941_2_gram90
private theorem box19941_2_gram86_checked : box19941_2_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram85_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram86_run box19941_2_gram86_left_eq box19941_2_gram86_right_eq box19941_2_gram87_checked box19941_2_gram90_checked

private def box19941_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram85_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4))).map Grid.toRows)
private def box19941_2_gram91_run0 : Option (Grid 12) := box19941_2_gram91_run0Rows.map Grid.ofRows
private theorem box19941_2_gram91_run0_eq : (box19941_2_gram85_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4)) = box19941_2_gram91_run0 := by decide +kernel

private theorem box19941_2_gram91_run : box19941_2_gram85_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4) = box19941_2_gram91_run0 :=
  box19941_2_gram91_run0_eq

private def box19941_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram91_run0 0 0 3 11 (-133219048460435) false).map Grid.toRows)
private def box19941_2_gram91_left : Option (Grid 12) := box19941_2_gram91_leftRows.map Grid.ofRows
private theorem box19941_2_gram91_left_eq : splitChild? row19941Orientation.signs box19941_2_gram91_run0 0 0 3 11 (-133219048460435) false = box19941_2_gram91_left := by decide +kernel

private def box19941_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram91_run0 0 0 3 11 (-133219048460435) true).map Grid.toRows)
private def box19941_2_gram91_right : Option (Grid 12) := box19941_2_gram91_rightRows.map Grid.ofRows
private theorem box19941_2_gram91_right_eq : splitChild? row19941Orientation.signs box19941_2_gram91_run0 0 0 3 11 (-133219048460435) true = box19941_2_gram91_right := by decide +kernel

private def box19941_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram91_left.bind (run row19941Orientation.signs 17 0x817481738143437274524271725175418470874074ba71ba708487b3425343b1b731))).map Grid.toRows)
private def box19941_2_gram92_run0 : Option (Grid 12) := box19941_2_gram92_run0Rows.map Grid.ofRows
private theorem box19941_2_gram92_run0_eq : (box19941_2_gram91_left.bind (run row19941Orientation.signs 17 0x817481738143437274524271725175418470874074ba71ba708487b3425343b1b731)) = box19941_2_gram92_run0 := by decide +kernel

private theorem box19941_2_gram92_run : box19941_2_gram91_left.bind (run row19941Orientation.signs 17 0x817481738143437274524271725175418470874074ba71ba708487b3425343b1b731) = box19941_2_gram92_run0 :=
  box19941_2_gram92_run0_eq

def box19941_2_gram92 : Tree 12 := .close 17 0x817481738143437274524271725175418470874074ba71ba708487b3425343b1b731
private theorem box19941_2_gram92_checked : box19941_2_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram91_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram92_run (by decide +kernel)

private def box19941_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram91_right.bind (run row19941Orientation.signs 5 0x708484b0b073708487b3))).map Grid.toRows)
private def box19941_2_gram93_run0 : Option (Grid 12) := box19941_2_gram93_run0Rows.map Grid.ofRows
private theorem box19941_2_gram93_run0_eq : (box19941_2_gram91_right.bind (run row19941Orientation.signs 5 0x708484b0b073708487b3)) = box19941_2_gram93_run0 := by decide +kernel

private theorem box19941_2_gram93_run : box19941_2_gram91_right.bind (run row19941Orientation.signs 5 0x708484b0b073708487b3) = box19941_2_gram93_run0 :=
  box19941_2_gram93_run0_eq

private def box19941_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram93_run0 0 0 4 11 (180634374152753) false).map Grid.toRows)
private def box19941_2_gram93_left : Option (Grid 12) := box19941_2_gram93_leftRows.map Grid.ofRows
private theorem box19941_2_gram93_left_eq : splitChild? row19941Orientation.signs box19941_2_gram93_run0 0 0 4 11 (180634374152753) false = box19941_2_gram93_left := by decide +kernel

private def box19941_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram93_run0 0 0 4 11 (180634374152753) true).map Grid.toRows)
private def box19941_2_gram93_right : Option (Grid 12) := box19941_2_gram93_rightRows.map Grid.ofRows
private theorem box19941_2_gram93_right_eq : splitChild? row19941Orientation.signs box19941_2_gram93_run0 0 0 4 11 (180634374152753) true = box19941_2_gram93_right := by decide +kernel

private def box19941_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram93_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4))).map Grid.toRows)
private def box19941_2_gram94_run0 : Option (Grid 12) := box19941_2_gram94_run0Rows.map Grid.ofRows
private theorem box19941_2_gram94_run0_eq : (box19941_2_gram93_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4)) = box19941_2_gram94_run0 := by decide +kernel

private theorem box19941_2_gram94_run : box19941_2_gram93_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4) = box19941_2_gram94_run0 :=
  box19941_2_gram94_run0_eq

def box19941_2_gram94 : Tree 12 := .close 5 0xb783b7a1874074baa1b4
private theorem box19941_2_gram94_checked : box19941_2_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram93_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram94_run (by decide +kernel)

private def box19941_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram93_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4))).map Grid.toRows)
private def box19941_2_gram95_run0 : Option (Grid 12) := box19941_2_gram95_run0Rows.map Grid.ofRows
private theorem box19941_2_gram95_run0_eq : (box19941_2_gram93_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4)) = box19941_2_gram95_run0 := by decide +kernel

private theorem box19941_2_gram95_run : box19941_2_gram93_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4) = box19941_2_gram95_run0 :=
  box19941_2_gram95_run0_eq

def box19941_2_gram95 : Tree 12 := .close 4 0xb7a1b731a1b4b1a4
private theorem box19941_2_gram95_checked : box19941_2_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram93_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram95_run (by decide +kernel)

def box19941_2_gram93 : Tree 12 := .split 5 0x708484b0b073708487b3 4 11 (180634374152753) box19941_2_gram94 box19941_2_gram95
private theorem box19941_2_gram93_checked : box19941_2_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram91_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram93_run box19941_2_gram93_left_eq box19941_2_gram93_right_eq box19941_2_gram94_checked box19941_2_gram95_checked

def box19941_2_gram91 : Tree 12 := .split 7 0x84b074ba54b1b051b731a1b4b1a4 3 11 (-133219048460435) box19941_2_gram92 box19941_2_gram93
private theorem box19941_2_gram91_checked : box19941_2_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram85_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram91_run box19941_2_gram91_left_eq box19941_2_gram91_right_eq box19941_2_gram92_checked box19941_2_gram93_checked

def box19941_2_gram85 : Tree 12 := .split 0 0x0 4 11 (156926711306594) box19941_2_gram86 box19941_2_gram91
private theorem box19941_2_gram85_checked : box19941_2_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram83_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram85_run box19941_2_gram85_left_eq box19941_2_gram85_right_eq box19941_2_gram86_checked box19941_2_gram91_checked

def box19941_2_gram83 : Tree 12 := .split 1 0x54b1 3 11 (-156926711306594) box19941_2_gram84 box19941_2_gram85
private theorem box19941_2_gram83_checked : box19941_2_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram83_run box19941_2_gram83_left_eq box19941_2_gram83_right_eq box19941_2_gram84_checked box19941_2_gram85_checked

private def box19941_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram82_right.bind (run row19941Orientation.signs 10 0xb471b74184b0b471b74174bab74174bab051b731))).map Grid.toRows)
private def box19941_2_gram96_run0 : Option (Grid 12) := box19941_2_gram96_run0Rows.map Grid.ofRows
private theorem box19941_2_gram96_run0_eq : (box19941_2_gram82_right.bind (run row19941Orientation.signs 10 0xb471b74184b0b471b74174bab74174bab051b731)) = box19941_2_gram96_run0 := by decide +kernel

private theorem box19941_2_gram96_run : box19941_2_gram82_right.bind (run row19941Orientation.signs 10 0xb471b74184b0b471b74174bab74174bab051b731) = box19941_2_gram96_run0 :=
  box19941_2_gram96_run0_eq

private def box19941_2_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram96_run0 0 0 3 11 (-156926711306594) false).map Grid.toRows)
private def box19941_2_gram96_left : Option (Grid 12) := box19941_2_gram96_leftRows.map Grid.ofRows
private theorem box19941_2_gram96_left_eq : splitChild? row19941Orientation.signs box19941_2_gram96_run0 0 0 3 11 (-156926711306594) false = box19941_2_gram96_left := by decide +kernel

private def box19941_2_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram96_run0 0 0 3 11 (-156926711306594) true).map Grid.toRows)
private def box19941_2_gram96_right : Option (Grid 12) := box19941_2_gram96_rightRows.map Grid.ofRows
private theorem box19941_2_gram96_right_eq : splitChild? row19941Orientation.signs box19941_2_gram96_run0 0 0 3 11 (-156926711306594) true = box19941_2_gram96_right := by decide +kernel

private def box19941_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram96_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_2_gram97_run0 : Option (Grid 12) := box19941_2_gram97_run0Rows.map Grid.ofRows
private theorem box19941_2_gram97_run0_eq : (box19941_2_gram96_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_2_gram97_run0 := by decide +kernel

private theorem box19941_2_gram97_run : box19941_2_gram96_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_2_gram97_run0 :=
  box19941_2_gram97_run0_eq

def box19941_2_gram97 : Tree 12 := .close 1 0xb031
private theorem box19941_2_gram97_checked : box19941_2_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram97_run (by decide +kernel)

private def box19941_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram96_right.bind (run row19941Orientation.signs 32 0xb17474b1b471b74174ba71baa1b7b4a7a1b4b7a4b783b471874074bab4a77084b783807384b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b47184b087407084b783b073b47184b087407084b783b073b47184b087407084b783b07384b087407084b073b47184b0b783b073b4718740708487b3b78384b08740))).map Grid.toRows)
private def box19941_2_gram98_run0 : Option (Grid 12) := box19941_2_gram98_run0Rows.map Grid.ofRows
private theorem box19941_2_gram98_run0_eq : (box19941_2_gram96_right.bind (run row19941Orientation.signs 32 0xb17474b1b471b74174ba71baa1b7b4a7a1b4b7a4b783b471874074bab4a77084b783807384b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b47184b087407084b783b073b47184b087407084b783b073b47184b087407084b783b07384b087407084b073b47184b0b783b073b4718740708487b3b78384b08740)) = box19941_2_gram98_run0 := by decide +kernel

private def box19941_2_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram98_run0.bind (run row19941Orientation.signs 32 0xb17474b1b471b74174ba71baa1b7b4a7a1b4b7a4b783b471874074bab4a77084b783807384b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b471))).map Grid.toRows)
private def box19941_2_gram98_run32 : Option (Grid 12) := box19941_2_gram98_run32Rows.map Grid.ofRows
private theorem box19941_2_gram98_run32_eq : (box19941_2_gram98_run0.bind (run row19941Orientation.signs 32 0xb17474b1b471b74174ba71baa1b7b4a7a1b4b7a4b783b471874074bab4a77084b783807384b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b471)) = box19941_2_gram98_run32 := by decide +kernel

private def box19941_2_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram98_run32.bind (run row19941Orientation.signs 2 0xb17474b1))).map Grid.toRows)
private def box19941_2_gram98_run64 : Option (Grid 12) := box19941_2_gram98_run64Rows.map Grid.ofRows
private theorem box19941_2_gram98_run64_eq : (box19941_2_gram98_run32.bind (run row19941Orientation.signs 2 0xb17474b1)) = box19941_2_gram98_run64 := by decide +kernel

private theorem box19941_2_gram98_run : box19941_2_gram96_right.bind (run row19941Orientation.signs 66 0xb17474b1b471b74174ba71baa1b7b4a7a1b4b7a4b783b471874074bab4a77084b783807384b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b47184b087407084b783b073b47184b087407084b783b073b47184b087407084b783b07384b087407084b073b47184b0b783b073b4718740708487b3b78384b08740) = box19941_2_gram98_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0xb17474b1b471b74174ba71baa1b7b4a7a1b4b7a4b783b471874074bab4a77084b783807384b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b47184b087407084b783b073b47184b087407084b783b073b47184b087407084b783b07384b087407084b073b47184b0b783b073b4718740708487b3b78384b08740 box19941_2_gram98_run0_eq (run_from_eq row19941Orientation.signs 32 2 0xb17474b1b471b74174ba71baa1b7b4a7a1b4b7a4b783b471874074bab4a77084b783807384b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b471 box19941_2_gram98_run32_eq (box19941_2_gram98_run64_eq))

def box19941_2_gram98 : Tree 12 := .close 66 0xb17474b1b471b74174ba71baa1b7b4a7a1b4b7a4b783b471874074bab4a77084b783807384b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b47184b087407084b783b073b47184b087407084b783b073b47184b087407084b783b07384b087407084b073b47184b0b783b073b4718740708487b3b78384b08740
private theorem box19941_2_gram98_checked : box19941_2_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram96_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram98_run (by decide +kernel)

def box19941_2_gram96 : Tree 12 := .split 10 0xb471b74184b0b471b74174bab74174bab051b731 3 11 (-156926711306594) box19941_2_gram97 box19941_2_gram98
private theorem box19941_2_gram96_checked : box19941_2_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram82_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram96_run box19941_2_gram96_left_eq box19941_2_gram96_right_eq box19941_2_gram97_checked box19941_2_gram98_checked

def box19941_2_gram82 : Tree 12 := .split 0 0x0 1 11 (62096059921958) box19941_2_gram83 box19941_2_gram96
theorem box19941_2_gram82_checked : box19941_2_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram82_run box19941_2_gram82_left_eq box19941_2_gram82_right_eq box19941_2_gram83_checked box19941_2_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
