module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11982_14_start : Option (Grid 12) := box11982_14_startRows.map Grid.ofRows
private theorem box11982_14_start_eq : (some (angleStart row11982Pattern row11982Cuts (208959985835573, 209329421742506))) = box11982_14_start := by decide +kernel

private def box11982_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_start.bind (run row11982Orientation.signs 32 0x8763b263816370636572b37293726072536297327632613270322130a6b753b792b6b376b276327692b5a673b263726370636572b37263726172763221303276a27596b3b2637263637260727632327661737263b3726372))).map Grid.toRows)
private def box11982_14_gram0_run0 : Option (Grid 12) := box11982_14_gram0_run0Rows.map Grid.ofRows
private theorem box11982_14_gram0_run0_eq : (box11982_14_start.bind (run row11982Orientation.signs 32 0x8763b263816370636572b37293726072536297327632613270322130a6b753b792b6b376b276327692b5a673b263726370636572b37263726172763221303276a27596b3b2637263637260727632327661737263b3726372)) = box11982_14_gram0_run0 := by decide +kernel

private def box11982_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram0_run0.bind (run row11982Orientation.signs 12 0x8763b263816370636572b372937260725362973276326132))).map Grid.toRows)
private def box11982_14_gram0_run32 : Option (Grid 12) := box11982_14_gram0_run32Rows.map Grid.ofRows
private theorem box11982_14_gram0_run32_eq : (box11982_14_gram0_run0.bind (run row11982Orientation.signs 12 0x8763b263816370636572b372937260725362973276326132)) = box11982_14_gram0_run32 := by decide +kernel

private theorem box11982_14_gram0_run : box11982_14_start.bind (run row11982Orientation.signs 44 0x8763b263816370636572b37293726072536297327632613270322130a6b753b792b6b376b276327692b5a673b263726370636572b37263726172763221303276a27596b3b2637263637260727632327661737263b3726372) = box11982_14_gram0_run32 :=
  run_from_eq row11982Orientation.signs 32 12 0x8763b263816370636572b37293726072536297327632613270322130a6b753b792b6b376b276327692b5a673b263726370636572b37263726172763221303276a27596b3b2637263637260727632327661737263b3726372 box11982_14_gram0_run0_eq (box11982_14_gram0_run32_eq)

private def box11982_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram0_run32 0 0 0 5 (91974116484543) false).map Grid.toRows)
private def box11982_14_gram0_left : Option (Grid 12) := box11982_14_gram0_leftRows.map Grid.ofRows
private theorem box11982_14_gram0_left_eq : splitChild? row11982Orientation.signs box11982_14_gram0_run32 0 0 0 5 (91974116484543) false = box11982_14_gram0_left := by decide +kernel

private def box11982_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram0_run32 0 0 0 5 (91974116484543) true).map Grid.toRows)
private def box11982_14_gram0_right : Option (Grid 12) := box11982_14_gram0_rightRows.map Grid.ofRows
private theorem box11982_14_gram0_right_eq : splitChild? row11982Orientation.signs box11982_14_gram0_run32 0 0 0 5 (91974116484543) true = box11982_14_gram0_right := by decide +kernel

private theorem box11982_14_gram1_run : box11982_14_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_14_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_14_gram0_left

private def box11982_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram0_left 0 0 3 5 (-128862802984448) false).map Grid.toRows)
private def box11982_14_gram1_left : Option (Grid 12) := box11982_14_gram1_leftRows.map Grid.ofRows
private theorem box11982_14_gram1_left_eq : splitChild? row11982Orientation.signs box11982_14_gram0_left 0 0 3 5 (-128862802984448) false = box11982_14_gram1_left := by decide +kernel

private def box11982_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram0_left 0 0 3 5 (-128862802984448) true).map Grid.toRows)
private def box11982_14_gram1_right : Option (Grid 12) := box11982_14_gram1_rightRows.map Grid.ofRows
private theorem box11982_14_gram1_right_eq : splitChild? row11982Orientation.signs box11982_14_gram0_left 0 0 3 5 (-128862802984448) true = box11982_14_gram1_right := by decide +kernel

private def box11982_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram1_left.bind (run row11982Orientation.signs 4 0x917292b696b56532))).map Grid.toRows)
private def box11982_14_gram2_run0 : Option (Grid 12) := box11982_14_gram2_run0Rows.map Grid.ofRows
private theorem box11982_14_gram2_run0_eq : (box11982_14_gram1_left.bind (run row11982Orientation.signs 4 0x917292b696b56532)) = box11982_14_gram2_run0 := by decide +kernel

private theorem box11982_14_gram2_run : box11982_14_gram1_left.bind (run row11982Orientation.signs 4 0x917292b696b56532) = box11982_14_gram2_run0 :=
  box11982_14_gram2_run0_eq

private def box11982_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram2_run0 0 0 0 5 (60376239371626) false).map Grid.toRows)
private def box11982_14_gram2_left : Option (Grid 12) := box11982_14_gram2_leftRows.map Grid.ofRows
private theorem box11982_14_gram2_left_eq : splitChild? row11982Orientation.signs box11982_14_gram2_run0 0 0 0 5 (60376239371626) false = box11982_14_gram2_left := by decide +kernel

private def box11982_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram2_run0 0 0 0 5 (60376239371626) true).map Grid.toRows)
private def box11982_14_gram2_right : Option (Grid 12) := box11982_14_gram2_rightRows.map Grid.ofRows
private theorem box11982_14_gram2_right_eq : splitChild? row11982Orientation.signs box11982_14_gram2_run0 0 0 0 5 (60376239371626) true = box11982_14_gram2_right := by decide +kernel

private def box11982_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram2_left.bind (run row11982Orientation.signs 1 0x9085))).map Grid.toRows)
private def box11982_14_gram3_run0 : Option (Grid 12) := box11982_14_gram3_run0Rows.map Grid.ofRows
private theorem box11982_14_gram3_run0_eq : (box11982_14_gram2_left.bind (run row11982Orientation.signs 1 0x9085)) = box11982_14_gram3_run0 := by decide +kernel

private theorem box11982_14_gram3_run : box11982_14_gram2_left.bind (run row11982Orientation.signs 1 0x9085) = box11982_14_gram3_run0 :=
  box11982_14_gram3_run0_eq

private def box11982_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram3_run0 0 0 3 5 (-157865143252910) false).map Grid.toRows)
private def box11982_14_gram3_left : Option (Grid 12) := box11982_14_gram3_leftRows.map Grid.ofRows
private theorem box11982_14_gram3_left_eq : splitChild? row11982Orientation.signs box11982_14_gram3_run0 0 0 3 5 (-157865143252910) false = box11982_14_gram3_left := by decide +kernel

private def box11982_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram3_run0 0 0 3 5 (-157865143252910) true).map Grid.toRows)
private def box11982_14_gram3_right : Option (Grid 12) := box11982_14_gram3_rightRows.map Grid.ofRows
private theorem box11982_14_gram3_right_eq : splitChild? row11982Orientation.signs box11982_14_gram3_run0 0 0 3 5 (-157865143252910) true = box11982_14_gram3_right := by decide +kernel

private def box11982_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram3_left.bind (run row11982Orientation.signs 32 0x956292312130928682753275826591a4a18372638753657293725362a95291329231213063a89286327672a5a875a375a2758275826591a4a18372638753a2536572937253628732763263a8a98696b592b572a5a875a3758275327572638753a25365725362a652873265329132213063a8327672a5a875a375a2758275b26372638753a2536572b37263725362a65287327632817032767285a37582758265708380738753a2536532))).map Grid.toRows)
private def box11982_14_gram4_run0 : Option (Grid 12) := box11982_14_gram4_run0Rows.map Grid.ofRows
private theorem box11982_14_gram4_run0_eq : (box11982_14_gram3_left.bind (run row11982Orientation.signs 32 0x956292312130928682753275826591a4a18372638753657293725362a95291329231213063a89286327672a5a875a375a2758275826591a4a18372638753a2536572937253628732763263a8a98696b592b572a5a875a3758275327572638753a25365725362a652873265329132213063a8327672a5a875a375a2758275b26372638753a2536572b37263725362a65287327632817032767285a37582758265708380738753a2536532)) = box11982_14_gram4_run0 := by decide +kernel

private def box11982_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram4_run0.bind (run row11982Orientation.signs 32 0x956292312130928682753275826591a4a18372638753657293725362a95291329231213063a89286327672a5a875a375a2758275826591a4a18372638753a2536572937253628732763263a8a98696b592b572a5a875a3758275327572638753a25365725362a6528732))).map Grid.toRows)
private def box11982_14_gram4_run32 : Option (Grid 12) := box11982_14_gram4_run32Rows.map Grid.ofRows
private theorem box11982_14_gram4_run32_eq : (box11982_14_gram4_run0.bind (run row11982Orientation.signs 32 0x956292312130928682753275826591a4a18372638753657293725362a95291329231213063a89286327672a5a875a375a2758275826591a4a18372638753a2536572937253628732763263a8a98696b592b572a5a875a3758275327572638753a25365725362a6528732)) = box11982_14_gram4_run32 := by decide +kernel

private def box11982_14_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram4_run32.bind (run row11982Orientation.signs 21 0x956292312130928682753275826591a4a18372638753657293725362a95291329231213063a892863276))).map Grid.toRows)
private def box11982_14_gram4_run64 : Option (Grid 12) := box11982_14_gram4_run64Rows.map Grid.ofRows
private theorem box11982_14_gram4_run64_eq : (box11982_14_gram4_run32.bind (run row11982Orientation.signs 21 0x956292312130928682753275826591a4a18372638753657293725362a95291329231213063a892863276)) = box11982_14_gram4_run64 := by decide +kernel

private theorem box11982_14_gram4_run : box11982_14_gram3_left.bind (run row11982Orientation.signs 85 0x956292312130928682753275826591a4a18372638753657293725362a95291329231213063a89286327672a5a875a375a2758275826591a4a18372638753a2536572937253628732763263a8a98696b592b572a5a875a3758275327572638753a25365725362a652873265329132213063a8327672a5a875a375a2758275b26372638753a2536572b37263725362a65287327632817032767285a37582758265708380738753a2536532) = box11982_14_gram4_run64 :=
  run_from_eq row11982Orientation.signs 32 53 0x956292312130928682753275826591a4a18372638753657293725362a95291329231213063a89286327672a5a875a375a2758275826591a4a18372638753a2536572937253628732763263a8a98696b592b572a5a875a3758275327572638753a25365725362a652873265329132213063a8327672a5a875a375a2758275b26372638753a2536572b37263725362a65287327632817032767285a37582758265708380738753a2536532 box11982_14_gram4_run0_eq (run_from_eq row11982Orientation.signs 32 21 0x956292312130928682753275826591a4a18372638753657293725362a95291329231213063a89286327672a5a875a375a2758275826591a4a18372638753a2536572937253628732763263a8a98696b592b572a5a875a3758275327572638753a25365725362a6528732 box11982_14_gram4_run32_eq (box11982_14_gram4_run64_eq))

def box11982_14_gram4 : Tree 12 := .close 85 0x956292312130928682753275826591a4a18372638753657293725362a95291329231213063a89286327672a5a875a375a2758275826591a4a18372638753a2536572937253628732763263a8a98696b592b572a5a875a3758275327572638753a25365725362a652873265329132213063a8327672a5a875a375a2758275b26372638753a2536572b37263725362a65287327632817032767285a37582758265708380738753a2536532
private theorem box11982_14_gram4_checked : box11982_14_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box11982_14_gram4_run (by decide +kernel)

private def box11982_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram3_right.bind (run row11982Orientation.signs 9 0x913292b6518381709687a875a3758753a053))).map Grid.toRows)
private def box11982_14_gram5_run0 : Option (Grid 12) := box11982_14_gram5_run0Rows.map Grid.ofRows
private theorem box11982_14_gram5_run0_eq : (box11982_14_gram3_right.bind (run row11982Orientation.signs 9 0x913292b6518381709687a875a3758753a053)) = box11982_14_gram5_run0 := by decide +kernel

private theorem box11982_14_gram5_run : box11982_14_gram3_right.bind (run row11982Orientation.signs 9 0x913292b6518381709687a875a3758753a053) = box11982_14_gram5_run0 :=
  box11982_14_gram5_run0_eq

private def box11982_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram5_run0 0 0 0 5 (44577300815168) false).map Grid.toRows)
private def box11982_14_gram5_left : Option (Grid 12) := box11982_14_gram5_leftRows.map Grid.ofRows
private theorem box11982_14_gram5_left_eq : splitChild? row11982Orientation.signs box11982_14_gram5_run0 0 0 0 5 (44577300815168) false = box11982_14_gram5_left := by decide +kernel

private def box11982_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram5_run0 0 0 0 5 (44577300815168) true).map Grid.toRows)
private def box11982_14_gram5_right : Option (Grid 12) := box11982_14_gram5_rightRows.map Grid.ofRows
private theorem box11982_14_gram5_right_eq : splitChild? row11982Orientation.signs box11982_14_gram5_run0 0 0 0 5 (44577300815168) true = box11982_14_gram5_right := by decide +kernel

private def box11982_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram5_left.bind (run row11982Orientation.signs 6 0x6172a632a250a07521505120))).map Grid.toRows)
private def box11982_14_gram6_run0 : Option (Grid 12) := box11982_14_gram6_run0Rows.map Grid.ofRows
private theorem box11982_14_gram6_run0_eq : (box11982_14_gram5_left.bind (run row11982Orientation.signs 6 0x6172a632a250a07521505120)) = box11982_14_gram6_run0 := by decide +kernel

private theorem box11982_14_gram6_run : box11982_14_gram5_left.bind (run row11982Orientation.signs 6 0x6172a632a250a07521505120) = box11982_14_gram6_run0 :=
  box11982_14_gram6_run0_eq

private def box11982_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram6_run0 0 0 3 5 (-143363973118679) false).map Grid.toRows)
private def box11982_14_gram6_left : Option (Grid 12) := box11982_14_gram6_leftRows.map Grid.ofRows
private theorem box11982_14_gram6_left_eq : splitChild? row11982Orientation.signs box11982_14_gram6_run0 0 0 3 5 (-143363973118679) false = box11982_14_gram6_left := by decide +kernel

private def box11982_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram6_run0 0 0 3 5 (-143363973118679) true).map Grid.toRows)
private def box11982_14_gram6_right : Option (Grid 12) := box11982_14_gram6_rightRows.map Grid.ofRows
private theorem box11982_14_gram6_right_eq : splitChild? row11982Orientation.signs box11982_14_gram6_run0 0 0 3 5 (-143363973118679) true = box11982_14_gram6_right := by decide +kernel

private def box11982_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram6_left.bind (run row11982Orientation.signs 32 0xa963a94193219650915063a993a89065a67365739051a9419031215063a891a451a4a154a183a6739172a6526032817054a89687978692868276a875a375708382738753a2536532))).map Grid.toRows)
private def box11982_14_gram7_run0 : Option (Grid 12) := box11982_14_gram7_run0Rows.map Grid.ofRows
private theorem box11982_14_gram7_run0_eq : (box11982_14_gram6_left.bind (run row11982Orientation.signs 32 0xa963a94193219650915063a993a89065a67365739051a9419031215063a891a451a4a154a183a6739172a6526032817054a89687978692868276a875a375708382738753a2536532)) = box11982_14_gram7_run0 := by decide +kernel

private def box11982_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram7_run0.bind (run row11982Orientation.signs 4 0xa963a94193219650))).map Grid.toRows)
private def box11982_14_gram7_run32 : Option (Grid 12) := box11982_14_gram7_run32Rows.map Grid.ofRows
private theorem box11982_14_gram7_run32_eq : (box11982_14_gram7_run0.bind (run row11982Orientation.signs 4 0xa963a94193219650)) = box11982_14_gram7_run32 := by decide +kernel

private theorem box11982_14_gram7_run : box11982_14_gram6_left.bind (run row11982Orientation.signs 36 0xa963a94193219650915063a993a89065a67365739051a9419031215063a891a451a4a154a183a6739172a6526032817054a89687978692868276a875a375708382738753a2536532) = box11982_14_gram7_run32 :=
  run_from_eq row11982Orientation.signs 32 4 0xa963a94193219650915063a993a89065a67365739051a9419031215063a891a451a4a154a183a6739172a6526032817054a89687978692868276a875a375708382738753a2536532 box11982_14_gram7_run0_eq (box11982_14_gram7_run32_eq)

def box11982_14_gram7 : Tree 12 := .close 36 0xa963a94193219650915063a993a89065a67365739051a9419031215063a891a451a4a154a183a6739172a6526032817054a89687978692868276a875a375708382738753a2536532
private theorem box11982_14_gram7_checked : box11982_14_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box11982_14_gram7_run (by decide +kernel)

private def box11982_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram6_right.bind (run row11982Orientation.signs 12 0x91a4a183a963a65381539372965291526571925121505130))).map Grid.toRows)
private def box11982_14_gram8_run0 : Option (Grid 12) := box11982_14_gram8_run0Rows.map Grid.ofRows
private theorem box11982_14_gram8_run0_eq : (box11982_14_gram6_right.bind (run row11982Orientation.signs 12 0x91a4a183a963a65381539372965291526571925121505130)) = box11982_14_gram8_run0 := by decide +kernel

private theorem box11982_14_gram8_run : box11982_14_gram6_right.bind (run row11982Orientation.signs 12 0x91a4a183a963a65381539372965291526571925121505130) = box11982_14_gram8_run0 :=
  box11982_14_gram8_run0_eq

def box11982_14_gram8 : Tree 12 := .close 12 0x91a4a183a963a65381539372965291526571925121505130
private theorem box11982_14_gram8_checked : box11982_14_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box11982_14_gram8_run (by decide +kernel)

def box11982_14_gram6 : Tree 12 := .split 6 0x6172a632a250a07521505120 3 5 (-143363973118679) box11982_14_gram7 box11982_14_gram8
private theorem box11982_14_gram6_checked : box11982_14_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box11982_14_gram6_run box11982_14_gram6_left_eq box11982_14_gram6_right_eq box11982_14_gram7_checked box11982_14_gram8_checked

private theorem box11982_14_gram9_run : box11982_14_gram5_right.bind (run row11982Orientation.signs 0 0x0) = box11982_14_gram5_right :=
  run_from_zero row11982Orientation.signs 0 box11982_14_gram5_right

private def box11982_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram5_right 0 0 3 5 (-143363973118679) false).map Grid.toRows)
private def box11982_14_gram9_left : Option (Grid 12) := box11982_14_gram9_leftRows.map Grid.ofRows
private theorem box11982_14_gram9_left_eq : splitChild? row11982Orientation.signs box11982_14_gram5_right 0 0 3 5 (-143363973118679) false = box11982_14_gram9_left := by decide +kernel

private def box11982_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram5_right 0 0 3 5 (-143363973118679) true).map Grid.toRows)
private def box11982_14_gram9_right : Option (Grid 12) := box11982_14_gram9_rightRows.map Grid.ofRows
private theorem box11982_14_gram9_right_eq : splitChild? row11982Orientation.signs box11982_14_gram5_right 0 0 3 5 (-143363973118679) true = box11982_14_gram9_right := by decide +kernel

private def box11982_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram9_left.bind (run row11982Orientation.signs 23 0xa39893a696a3a673a94191a4a154a1839172a652978692868276a875a375718382738753a2538153653281505130))).map Grid.toRows)
private def box11982_14_gram10_run0 : Option (Grid 12) := box11982_14_gram10_run0Rows.map Grid.ofRows
private theorem box11982_14_gram10_run0_eq : (box11982_14_gram9_left.bind (run row11982Orientation.signs 23 0xa39893a696a3a673a94191a4a154a1839172a652978692868276a875a375718382738753a2538153653281505130)) = box11982_14_gram10_run0 := by decide +kernel

private theorem box11982_14_gram10_run : box11982_14_gram9_left.bind (run row11982Orientation.signs 23 0xa39893a696a3a673a94191a4a154a1839172a652978692868276a875a375718382738753a2538153653281505130) = box11982_14_gram10_run0 :=
  box11982_14_gram10_run0_eq

def box11982_14_gram10 : Tree 12 := .close 23 0xa39893a696a3a673a94191a4a154a1839172a652978692868276a875a375718382738753a2538153653281505130
private theorem box11982_14_gram10_checked : box11982_14_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box11982_14_gram10_run (by decide +kernel)

private def box11982_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram9_right.bind (run row11982Orientation.signs 14 0x6198619791a4a1837183a95381709786a37593657083657380738753))).map Grid.toRows)
private def box11982_14_gram11_run0 : Option (Grid 12) := box11982_14_gram11_run0Rows.map Grid.ofRows
private theorem box11982_14_gram11_run0_eq : (box11982_14_gram9_right.bind (run row11982Orientation.signs 14 0x6198619791a4a1837183a95381709786a37593657083657380738753)) = box11982_14_gram11_run0 := by decide +kernel

private theorem box11982_14_gram11_run : box11982_14_gram9_right.bind (run row11982Orientation.signs 14 0x6198619791a4a1837183a95381709786a37593657083657380738753) = box11982_14_gram11_run0 :=
  box11982_14_gram11_run0_eq

def box11982_14_gram11 : Tree 12 := .close 14 0x6198619791a4a1837183a95381709786a37593657083657380738753
private theorem box11982_14_gram11_checked : box11982_14_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box11982_14_gram11_run (by decide +kernel)

def box11982_14_gram9 : Tree 12 := .split 0 0x0 3 5 (-143363973118679) box11982_14_gram10 box11982_14_gram11
private theorem box11982_14_gram9_checked : box11982_14_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box11982_14_gram9_run box11982_14_gram9_left_eq box11982_14_gram9_right_eq box11982_14_gram10_checked box11982_14_gram11_checked

def box11982_14_gram5 : Tree 12 := .split 9 0x913292b6518381709687a875a3758753a053 0 5 (44577300815168) box11982_14_gram6 box11982_14_gram9
private theorem box11982_14_gram5_checked : box11982_14_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_14_gram5_run box11982_14_gram5_left_eq box11982_14_gram5_right_eq box11982_14_gram6_checked box11982_14_gram9_checked

def box11982_14_gram3 : Tree 12 := .split 1 0x9085 3 5 (-157865143252910) box11982_14_gram4 box11982_14_gram5
private theorem box11982_14_gram3_checked : box11982_14_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_14_gram3_run box11982_14_gram3_left_eq box11982_14_gram3_right_eq box11982_14_gram4_checked box11982_14_gram5_checked

private theorem box11982_14_gram12_run : box11982_14_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_14_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_14_gram2_right

private def box11982_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram2_right 0 0 3 5 (-157865143252910) false).map Grid.toRows)
private def box11982_14_gram12_left : Option (Grid 12) := box11982_14_gram12_leftRows.map Grid.ofRows
private theorem box11982_14_gram12_left_eq : splitChild? row11982Orientation.signs box11982_14_gram2_right 0 0 3 5 (-157865143252910) false = box11982_14_gram12_left := by decide +kernel

private def box11982_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram2_right 0 0 3 5 (-157865143252910) true).map Grid.toRows)
private def box11982_14_gram12_right : Option (Grid 12) := box11982_14_gram12_rightRows.map Grid.ofRows
private theorem box11982_14_gram12_right_eq : splitChild? row11982Orientation.signs box11982_14_gram2_right 0 0 3 5 (-157865143252910) true = box11982_14_gram12_right := by decide +kernel

private def box11982_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram12_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_14_gram13_run0 : Option (Grid 12) := box11982_14_gram13_run0Rows.map Grid.ofRows
private theorem box11982_14_gram13_run0_eq : (box11982_14_gram12_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_14_gram13_run0 := by decide +kernel

private theorem box11982_14_gram13_run : box11982_14_gram12_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_14_gram13_run0 :=
  box11982_14_gram13_run0_eq

def box11982_14_gram13 : Tree 12 := .close 1 0x5130
private theorem box11982_14_gram13_checked : box11982_14_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box11982_14_gram13_run (by decide +kernel)

private theorem box11982_14_gram14_run : box11982_14_gram12_right.bind (run row11982Orientation.signs 0 0x0) = box11982_14_gram12_right :=
  run_from_zero row11982Orientation.signs 0 box11982_14_gram12_right

private def box11982_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram12_right 0 0 0 5 (76175177928084) false).map Grid.toRows)
private def box11982_14_gram14_left : Option (Grid 12) := box11982_14_gram14_leftRows.map Grid.ofRows
private theorem box11982_14_gram14_left_eq : splitChild? row11982Orientation.signs box11982_14_gram12_right 0 0 0 5 (76175177928084) false = box11982_14_gram14_left := by decide +kernel

private def box11982_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram12_right 0 0 0 5 (76175177928084) true).map Grid.toRows)
private def box11982_14_gram14_right : Option (Grid 12) := box11982_14_gram14_rightRows.map Grid.ofRows
private theorem box11982_14_gram14_right_eq : splitChild? row11982Orientation.signs box11982_14_gram12_right 0 0 0 5 (76175177928084) true = box11982_14_gram14_right := by decide +kernel

private theorem box11982_14_gram15_run : box11982_14_gram14_left.bind (run row11982Orientation.signs 0 0x0) = box11982_14_gram14_left :=
  run_from_zero row11982Orientation.signs 0 box11982_14_gram14_left

private def box11982_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram14_left 0 0 3 5 (-143363973118679) false).map Grid.toRows)
private def box11982_14_gram15_left : Option (Grid 12) := box11982_14_gram15_leftRows.map Grid.ofRows
private theorem box11982_14_gram15_left_eq : splitChild? row11982Orientation.signs box11982_14_gram14_left 0 0 3 5 (-143363973118679) false = box11982_14_gram15_left := by decide +kernel

private def box11982_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_14_gram14_left 0 0 3 5 (-143363973118679) true).map Grid.toRows)
private def box11982_14_gram15_right : Option (Grid 12) := box11982_14_gram15_rightRows.map Grid.ofRows
private theorem box11982_14_gram15_right_eq : splitChild? row11982Orientation.signs box11982_14_gram14_left 0 0 3 5 (-143363973118679) true = box11982_14_gram15_right := by decide +kernel

private def box11982_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram15_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_14_gram16_run0 : Option (Grid 12) := box11982_14_gram16_run0Rows.map Grid.ofRows
private theorem box11982_14_gram16_run0_eq : (box11982_14_gram15_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_14_gram16_run0 := by decide +kernel

private theorem box11982_14_gram16_run : box11982_14_gram15_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_14_gram16_run0 :=
  box11982_14_gram16_run0_eq

def box11982_14_gram16 : Tree 12 := .close 1 0x5130
private theorem box11982_14_gram16_checked : box11982_14_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box11982_14_gram16_run (by decide +kernel)

private def box11982_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram15_right.bind (run row11982Orientation.signs 18 0x619791a4a983a1837183917281709687978692868276a875a37593656573827387537053))).map Grid.toRows)
private def box11982_14_gram17_run0 : Option (Grid 12) := box11982_14_gram17_run0Rows.map Grid.ofRows
private theorem box11982_14_gram17_run0_eq : (box11982_14_gram15_right.bind (run row11982Orientation.signs 18 0x619791a4a983a1837183917281709687978692868276a875a37593656573827387537053)) = box11982_14_gram17_run0 := by decide +kernel

private theorem box11982_14_gram17_run : box11982_14_gram15_right.bind (run row11982Orientation.signs 18 0x619791a4a983a1837183917281709687978692868276a875a37593656573827387537053) = box11982_14_gram17_run0 :=
  box11982_14_gram17_run0_eq

def box11982_14_gram17 : Tree 12 := .close 18 0x619791a4a983a1837183917281709687978692868276a875a37593656573827387537053
private theorem box11982_14_gram17_checked : box11982_14_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11982_14_gram17_run (by decide +kernel)

def box11982_14_gram15 : Tree 12 := .split 0 0x0 3 5 (-143363973118679) box11982_14_gram16 box11982_14_gram17
private theorem box11982_14_gram15_checked : box11982_14_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box11982_14_gram15_run box11982_14_gram15_left_eq box11982_14_gram15_right_eq box11982_14_gram16_checked box11982_14_gram17_checked

private def box11982_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram14_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_14_gram18_run0 : Option (Grid 12) := box11982_14_gram18_run0Rows.map Grid.ofRows
private theorem box11982_14_gram18_run0_eq : (box11982_14_gram14_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_14_gram18_run0 := by decide +kernel

private theorem box11982_14_gram18_run : box11982_14_gram14_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_14_gram18_run0 :=
  box11982_14_gram18_run0_eq

def box11982_14_gram18 : Tree 12 := .close 1 0x5130
private theorem box11982_14_gram18_checked : box11982_14_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box11982_14_gram18_run (by decide +kernel)

def box11982_14_gram14 : Tree 12 := .split 0 0x0 0 5 (76175177928084) box11982_14_gram15 box11982_14_gram18
private theorem box11982_14_gram14_checked : box11982_14_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box11982_14_gram14_run box11982_14_gram14_left_eq box11982_14_gram14_right_eq box11982_14_gram15_checked box11982_14_gram18_checked

def box11982_14_gram12 : Tree 12 := .split 0 0x0 3 5 (-157865143252910) box11982_14_gram13 box11982_14_gram14
private theorem box11982_14_gram12_checked : box11982_14_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_14_gram12_run box11982_14_gram12_left_eq box11982_14_gram12_right_eq box11982_14_gram13_checked box11982_14_gram14_checked

def box11982_14_gram2 : Tree 12 := .split 4 0x917292b696b56532 0 5 (60376239371626) box11982_14_gram3 box11982_14_gram12
private theorem box11982_14_gram2_checked : box11982_14_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_14_gram2_run box11982_14_gram2_left_eq box11982_14_gram2_right_eq box11982_14_gram3_checked box11982_14_gram12_checked

private def box11982_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram1_right.bind (run row11982Orientation.signs 32 0x923193212197936591a46583a1836573a963a6539672937263729132923153a87285a875a375936591a4a983a18387539132923153a892b697868276a875a375936565838753913253a891769785a8759375936565836573827387539653))).map Grid.toRows)
private def box11982_14_gram19_run0 : Option (Grid 12) := box11982_14_gram19_run0Rows.map Grid.ofRows
private theorem box11982_14_gram19_run0_eq : (box11982_14_gram1_right.bind (run row11982Orientation.signs 32 0x923193212197936591a46583a1836573a963a6539672937263729132923153a87285a875a375936591a4a983a18387539132923153a892b697868276a875a375936565838753913253a891769785a8759375936565836573827387539653)) = box11982_14_gram19_run0 := by decide +kernel

private def box11982_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram19_run0.bind (run row11982Orientation.signs 15 0x923193212197936591a46583a1836573a963a65396729372637291329231))).map Grid.toRows)
private def box11982_14_gram19_run32 : Option (Grid 12) := box11982_14_gram19_run32Rows.map Grid.ofRows
private theorem box11982_14_gram19_run32_eq : (box11982_14_gram19_run0.bind (run row11982Orientation.signs 15 0x923193212197936591a46583a1836573a963a65396729372637291329231)) = box11982_14_gram19_run32 := by decide +kernel

private theorem box11982_14_gram19_run : box11982_14_gram1_right.bind (run row11982Orientation.signs 47 0x923193212197936591a46583a1836573a963a6539672937263729132923153a87285a875a375936591a4a983a18387539132923153a892b697868276a875a375936565838753913253a891769785a8759375936565836573827387539653) = box11982_14_gram19_run32 :=
  run_from_eq row11982Orientation.signs 32 15 0x923193212197936591a46583a1836573a963a6539672937263729132923153a87285a875a375936591a4a983a18387539132923153a892b697868276a875a375936565838753913253a891769785a8759375936565836573827387539653 box11982_14_gram19_run0_eq (box11982_14_gram19_run32_eq)

def box11982_14_gram19 : Tree 12 := .close 47 0x923193212197936591a46583a1836573a963a6539672937263729132923153a87285a875a375936591a4a983a18387539132923153a892b697868276a875a375936565838753913253a891769785a8759375936565836573827387539653
private theorem box11982_14_gram19_checked : box11982_14_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box11982_14_gram19_run (by decide +kernel)

def box11982_14_gram1 : Tree 12 := .split 0 0x0 3 5 (-128862802984448) box11982_14_gram2 box11982_14_gram19
private theorem box11982_14_gram1_checked : box11982_14_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_14_gram1_run box11982_14_gram1_left_eq box11982_14_gram1_right_eq box11982_14_gram2_checked box11982_14_gram19_checked

private def box11982_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_14_gram0_right.bind (run row11982Orientation.signs 24 0x9052907192319380917021709750509792b6978670957183816390526130968792b69085907596725062605265808750))).map Grid.toRows)
private def box11982_14_gram20_run0 : Option (Grid 12) := box11982_14_gram20_run0Rows.map Grid.ofRows
private theorem box11982_14_gram20_run0_eq : (box11982_14_gram0_right.bind (run row11982Orientation.signs 24 0x9052907192319380917021709750509792b6978670957183816390526130968792b69085907596725062605265808750)) = box11982_14_gram20_run0 := by decide +kernel

private theorem box11982_14_gram20_run : box11982_14_gram0_right.bind (run row11982Orientation.signs 24 0x9052907192319380917021709750509792b6978670957183816390526130968792b69085907596725062605265808750) = box11982_14_gram20_run0 :=
  box11982_14_gram20_run0_eq

def box11982_14_gram20 : Tree 12 := .close 24 0x9052907192319380917021709750509792b6978670957183816390526130968792b69085907596725062605265808750
private theorem box11982_14_gram20_checked : box11982_14_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box11982_14_gram20_run (by decide +kernel)

def box11982_14_gram0 : Tree 12 := .split 44 0x8763b263816370636572b37293726072536297327632613270322130a6b753b792b6b376b276327692b5a673b263726370636572b37263726172763221303276a27596b3b2637263637260727632327661737263b3726372 0 5 (91974116484543) box11982_14_gram1 box11982_14_gram20
private theorem box11982_14_gram0_checked : box11982_14_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_14_start = true :=
  Tree.checkToFrom_split_eq box11982_14_gram0_run box11982_14_gram0_left_eq box11982_14_gram0_right_eq box11982_14_gram1_checked box11982_14_gram20_checked

def box11982_14 : CoherenceTree 12 := .box box11982_14_gram0

theorem box11982_14_checked : box11982_14.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11982_14_gram0)
    box11982_14_start_eq box11982_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
