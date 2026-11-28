module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30233_11_start : Option (Grid 12) := box30233_11_startRows.map Grid.ofRows
private theorem box30233_11_start_eq : (some (angleStart row30233Pattern row30233Cuts (207851678114774, 208221114021707))) = box30233_11_start := by decide +kernel

private def box30233_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_start.bind (run row30233Orientation.signs 4 0x3140b398a3866072))).map Grid.toRows)
private def box30233_11_gram0_run0 : Option (Grid 12) := box30233_11_gram0_run0Rows.map Grid.ofRows
private theorem box30233_11_gram0_run0_eq : (box30233_11_start.bind (run row30233Orientation.signs 4 0x3140b398a3866072)) = box30233_11_gram0_run0 := by decide +kernel

private theorem box30233_11_gram0_run : box30233_11_start.bind (run row30233Orientation.signs 4 0x3140b398a3866072) = box30233_11_gram0_run0 :=
  box30233_11_gram0_run0_eq

private def box30233_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram0_run0 0 0 0 6 (131280148111517) false).map Grid.toRows)
private def box30233_11_gram0_left : Option (Grid 12) := box30233_11_gram0_leftRows.map Grid.ofRows
private theorem box30233_11_gram0_left_eq : splitChild? row30233Orientation.signs box30233_11_gram0_run0 0 0 0 6 (131280148111517) false = box30233_11_gram0_left := by decide +kernel

private def box30233_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram0_run0 0 0 0 6 (131280148111517) true).map Grid.toRows)
private def box30233_11_gram0_right : Option (Grid 12) := box30233_11_gram0_rightRows.map Grid.ofRows
private theorem box30233_11_gram0_right_eq : splitChild? row30233Orientation.signs box30233_11_gram0_run0 0 0 0 6 (131280148111517) true = box30233_11_gram0_right := by decide +kernel

private def box30233_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram0_left.bind (run row30233Orientation.signs 3 0xa063a3623260))).map Grid.toRows)
private def box30233_11_gram1_run0 : Option (Grid 12) := box30233_11_gram1_run0Rows.map Grid.ofRows
private theorem box30233_11_gram1_run0_eq : (box30233_11_gram0_left.bind (run row30233Orientation.signs 3 0xa063a3623260)) = box30233_11_gram1_run0 := by decide +kernel

private theorem box30233_11_gram1_run : box30233_11_gram0_left.bind (run row30233Orientation.signs 3 0xa063a3623260) = box30233_11_gram1_run0 :=
  box30233_11_gram1_run0_eq

private def box30233_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram1_run0 0 0 1 3 (81316881852646) false).map Grid.toRows)
private def box30233_11_gram1_left : Option (Grid 12) := box30233_11_gram1_leftRows.map Grid.ofRows
private theorem box30233_11_gram1_left_eq : splitChild? row30233Orientation.signs box30233_11_gram1_run0 0 0 1 3 (81316881852646) false = box30233_11_gram1_left := by decide +kernel

private def box30233_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram1_run0 0 0 1 3 (81316881852646) true).map Grid.toRows)
private def box30233_11_gram1_right : Option (Grid 12) := box30233_11_gram1_rightRows.map Grid.ofRows
private theorem box30233_11_gram1_right_eq : splitChild? row30233Orientation.signs box30233_11_gram1_run0 0 0 1 3 (81316881852646) true = box30233_11_gram1_right := by decide +kernel

private def box30233_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram1_left.bind (run row30233Orientation.signs 3 0x9143b0414031))).map Grid.toRows)
private def box30233_11_gram2_run0 : Option (Grid 12) := box30233_11_gram2_run0Rows.map Grid.ofRows
private theorem box30233_11_gram2_run0_eq : (box30233_11_gram1_left.bind (run row30233Orientation.signs 3 0x9143b0414031)) = box30233_11_gram2_run0 := by decide +kernel

private theorem box30233_11_gram2_run : box30233_11_gram1_left.bind (run row30233Orientation.signs 3 0x9143b0414031) = box30233_11_gram2_run0 :=
  box30233_11_gram2_run0_eq

private def box30233_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram2_run0 0 0 0 6 (92809665156422) false).map Grid.toRows)
private def box30233_11_gram2_left : Option (Grid 12) := box30233_11_gram2_leftRows.map Grid.ofRows
private theorem box30233_11_gram2_left_eq : splitChild? row30233Orientation.signs box30233_11_gram2_run0 0 0 0 6 (92809665156422) false = box30233_11_gram2_left := by decide +kernel

private def box30233_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram2_run0 0 0 0 6 (92809665156422) true).map Grid.toRows)
private def box30233_11_gram2_right : Option (Grid 12) := box30233_11_gram2_rightRows.map Grid.ofRows
private theorem box30233_11_gram2_right_eq : splitChild? row30233Orientation.signs box30233_11_gram2_run0 0 0 0 6 (92809665156422) true = box30233_11_gram2_right := by decide +kernel

private def box30233_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram2_left.bind (run row30233Orientation.signs 32 0x876387a286a282618621816081306130213061b931b8b6a8b3a882a6b183867387a2a362ba2181b0a6708760823081302130a120b310b21080a6a086b183b083867387a2a6708760326082308130213082a680a6a0867063a0726072a06282307263a06380637063607272603260))).map Grid.toRows)
private def box30233_11_gram3_run0 : Option (Grid 12) := box30233_11_gram3_run0Rows.map Grid.ofRows
private theorem box30233_11_gram3_run0_eq : (box30233_11_gram2_left.bind (run row30233Orientation.signs 32 0x876387a286a282618621816081306130213061b931b8b6a8b3a882a6b183867387a2a362ba2181b0a6708760823081302130a120b310b21080a6a086b183b083867387a2a6708760326082308130213082a680a6a0867063a0726072a06282307263a06380637063607272603260)) = box30233_11_gram3_run0 := by decide +kernel

private def box30233_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram3_run0.bind (run row30233Orientation.signs 23 0x876387a286a282618621816081306130213061b931b8b6a8b3a882a6b183867387a2a362ba2181b0a67087608230))).map Grid.toRows)
private def box30233_11_gram3_run32 : Option (Grid 12) := box30233_11_gram3_run32Rows.map Grid.ofRows
private theorem box30233_11_gram3_run32_eq : (box30233_11_gram3_run0.bind (run row30233Orientation.signs 23 0x876387a286a282618621816081306130213061b931b8b6a8b3a882a6b183867387a2a362ba2181b0a67087608230)) = box30233_11_gram3_run32 := by decide +kernel

private theorem box30233_11_gram3_run : box30233_11_gram2_left.bind (run row30233Orientation.signs 55 0x876387a286a282618621816081306130213061b931b8b6a8b3a882a6b183867387a2a362ba2181b0a6708760823081302130a120b310b21080a6a086b183b083867387a2a6708760326082308130213082a680a6a0867063a0726072a06282307263a06380637063607272603260) = box30233_11_gram3_run32 :=
  run_from_eq row30233Orientation.signs 32 23 0x876387a286a282618621816081306130213061b931b8b6a8b3a882a6b183867387a2a362ba2181b0a6708760823081302130a120b310b21080a6a086b183b083867387a2a6708760326082308130213082a680a6a0867063a0726072a06282307263a06380637063607272603260 box30233_11_gram3_run0_eq (box30233_11_gram3_run32_eq)

def box30233_11_gram3 : Tree 12 := .close 55 0x876387a286a282618621816081306130213061b931b8b6a8b3a882a6b183867387a2a362ba2181b0a6708760823081302130a120b310b21080a6a086b183b083867387a2a6708760326082308130213082a680a6a0867063a0726072a06282307263a06380637063607272603260
private theorem box30233_11_gram3_checked : box30233_11_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box30233_11_gram3_run (by decide +kernel)

private def box30233_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram2_right.bind (run row30233Orientation.signs 6 0x813080a6a086a08380a6a062))).map Grid.toRows)
private def box30233_11_gram4_run0 : Option (Grid 12) := box30233_11_gram4_run0Rows.map Grid.ofRows
private theorem box30233_11_gram4_run0_eq : (box30233_11_gram2_right.bind (run row30233Orientation.signs 6 0x813080a6a086a08380a6a062)) = box30233_11_gram4_run0 := by decide +kernel

private theorem box30233_11_gram4_run : box30233_11_gram2_right.bind (run row30233Orientation.signs 6 0x813080a6a086a08380a6a062) = box30233_11_gram4_run0 :=
  box30233_11_gram4_run0_eq

private def box30233_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram4_run0 0 0 1 3 (53406426128872) false).map Grid.toRows)
private def box30233_11_gram4_left : Option (Grid 12) := box30233_11_gram4_leftRows.map Grid.ofRows
private theorem box30233_11_gram4_left_eq : splitChild? row30233Orientation.signs box30233_11_gram4_run0 0 0 1 3 (53406426128872) false = box30233_11_gram4_left := by decide +kernel

private def box30233_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram4_run0 0 0 1 3 (53406426128872) true).map Grid.toRows)
private def box30233_11_gram4_right : Option (Grid 12) := box30233_11_gram4_rightRows.map Grid.ofRows
private theorem box30233_11_gram4_right_eq : splitChild? row30233Orientation.signs box30233_11_gram4_run0 0 0 1 3 (53406426128872) true = box30233_11_gram4_right := by decide +kernel

private def box30233_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram4_left.bind (run row30233Orientation.signs 6 0xb18381b0b310b083b3919143))).map Grid.toRows)
private def box30233_11_gram5_run0 : Option (Grid 12) := box30233_11_gram5_run0Rows.map Grid.ofRows
private theorem box30233_11_gram5_run0_eq : (box30233_11_gram4_left.bind (run row30233Orientation.signs 6 0xb18381b0b310b083b3919143)) = box30233_11_gram5_run0 := by decide +kernel

private theorem box30233_11_gram5_run : box30233_11_gram4_left.bind (run row30233Orientation.signs 6 0xb18381b0b310b083b3919143) = box30233_11_gram5_run0 :=
  box30233_11_gram5_run0_eq

def box30233_11_gram5 : Tree 12 := .close 6 0xb18381b0b310b083b3919143
private theorem box30233_11_gram5_checked : box30233_11_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box30233_11_gram5_run (by decide +kernel)

private def box30233_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram4_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_11_gram6_run0 : Option (Grid 12) := box30233_11_gram6_run0Rows.map Grid.ofRows
private theorem box30233_11_gram6_run0_eq : (box30233_11_gram4_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_11_gram6_run0 := by decide +kernel

private theorem box30233_11_gram6_run : box30233_11_gram4_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_11_gram6_run0 :=
  box30233_11_gram6_run0_eq

def box30233_11_gram6 : Tree 12 := .close 2 0xb1838130
private theorem box30233_11_gram6_checked : box30233_11_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box30233_11_gram6_run (by decide +kernel)

def box30233_11_gram4 : Tree 12 := .split 6 0x813080a6a086a08380a6a062 1 3 (53406426128872) box30233_11_gram5 box30233_11_gram6
private theorem box30233_11_gram4_checked : box30233_11_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box30233_11_gram4_run box30233_11_gram4_left_eq box30233_11_gram4_right_eq box30233_11_gram5_checked box30233_11_gram6_checked

def box30233_11_gram2 : Tree 12 := .split 3 0x9143b0414031 0 6 (92809665156422) box30233_11_gram3 box30233_11_gram4
private theorem box30233_11_gram2_checked : box30233_11_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30233_11_gram2_run box30233_11_gram2_left_eq box30233_11_gram2_right_eq box30233_11_gram3_checked box30233_11_gram4_checked

private def box30233_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram1_right.bind (run row30233Orientation.signs 23 0x21a771a5a163716361a2a362a162213075206120321021a6a186615353218130613053108063a152502121303210))).map Grid.toRows)
private def box30233_11_gram7_run0 : Option (Grid 12) := box30233_11_gram7_run0Rows.map Grid.ofRows
private theorem box30233_11_gram7_run0_eq : (box30233_11_gram1_right.bind (run row30233Orientation.signs 23 0x21a771a5a163716361a2a362a162213075206120321021a6a186615353218130613053108063a152502121303210)) = box30233_11_gram7_run0 := by decide +kernel

private theorem box30233_11_gram7_run : box30233_11_gram1_right.bind (run row30233Orientation.signs 23 0x21a771a5a163716361a2a362a162213075206120321021a6a186615353218130613053108063a152502121303210) = box30233_11_gram7_run0 :=
  box30233_11_gram7_run0_eq

def box30233_11_gram7 : Tree 12 := .close 23 0x21a771a5a163716361a2a362a162213075206120321021a6a186615353218130613053108063a152502121303210
private theorem box30233_11_gram7_checked : box30233_11_gram7.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box30233_11_gram7_run (by decide +kernel)

def box30233_11_gram1 : Tree 12 := .split 3 0xa063a3623260 1 3 (81316881852646) box30233_11_gram2 box30233_11_gram7
private theorem box30233_11_gram1_checked : box30233_11_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30233_11_gram1_run box30233_11_gram1_left_eq box30233_11_gram1_right_eq box30233_11_gram2_checked box30233_11_gram7_checked

private def box30233_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram0_right.bind (run row30233Orientation.signs 2 0x32705062))).map Grid.toRows)
private def box30233_11_gram8_run0 : Option (Grid 12) := box30233_11_gram8_run0Rows.map Grid.ofRows
private theorem box30233_11_gram8_run0_eq : (box30233_11_gram0_right.bind (run row30233Orientation.signs 2 0x32705062)) = box30233_11_gram8_run0 := by decide +kernel

private theorem box30233_11_gram8_run : box30233_11_gram0_right.bind (run row30233Orientation.signs 2 0x32705062) = box30233_11_gram8_run0 :=
  box30233_11_gram8_run0_eq

private def box30233_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram8_run0 0 0 1 3 (81316881852646) false).map Grid.toRows)
private def box30233_11_gram8_left : Option (Grid 12) := box30233_11_gram8_leftRows.map Grid.ofRows
private theorem box30233_11_gram8_left_eq : splitChild? row30233Orientation.signs box30233_11_gram8_run0 0 0 1 3 (81316881852646) false = box30233_11_gram8_left := by decide +kernel

private def box30233_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram8_run0 0 0 1 3 (81316881852646) true).map Grid.toRows)
private def box30233_11_gram8_right : Option (Grid 12) := box30233_11_gram8_rightRows.map Grid.ofRows
private theorem box30233_11_gram8_right_eq : splitChild? row30233Orientation.signs box30233_11_gram8_run0 0 0 1 3 (81316881852646) true = box30233_11_gram8_right := by decide +kernel

private theorem box30233_11_gram9_run : box30233_11_gram8_left.bind (run row30233Orientation.signs 0 0x0) = box30233_11_gram8_left :=
  run_from_zero row30233Orientation.signs 0 box30233_11_gram8_left

private def box30233_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram8_left 0 0 0 6 (169750631066612) false).map Grid.toRows)
private def box30233_11_gram9_left : Option (Grid 12) := box30233_11_gram9_leftRows.map Grid.ofRows
private theorem box30233_11_gram9_left_eq : splitChild? row30233Orientation.signs box30233_11_gram8_left 0 0 0 6 (169750631066612) false = box30233_11_gram9_left := by decide +kernel

private def box30233_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram8_left 0 0 0 6 (169750631066612) true).map Grid.toRows)
private def box30233_11_gram9_right : Option (Grid 12) := box30233_11_gram9_rightRows.map Grid.ofRows
private theorem box30233_11_gram9_right_eq : splitChild? row30233Orientation.signs box30233_11_gram8_left 0 0 0 6 (169750631066612) true = box30233_11_gram9_right := by decide +kernel

private def box30233_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram9_left.bind (run row30233Orientation.signs 20 0xb1838130b310b0838062823082a6a670827080a6a083a67080a6a062a063a3623270a07670633260))).map Grid.toRows)
private def box30233_11_gram10_run0 : Option (Grid 12) := box30233_11_gram10_run0Rows.map Grid.ofRows
private theorem box30233_11_gram10_run0_eq : (box30233_11_gram9_left.bind (run row30233Orientation.signs 20 0xb1838130b310b0838062823082a6a670827080a6a083a67080a6a062a063a3623270a07670633260)) = box30233_11_gram10_run0 := by decide +kernel

private theorem box30233_11_gram10_run : box30233_11_gram9_left.bind (run row30233Orientation.signs 20 0xb1838130b310b0838062823082a6a670827080a6a083a67080a6a062a063a3623270a07670633260) = box30233_11_gram10_run0 :=
  box30233_11_gram10_run0_eq

def box30233_11_gram10 : Tree 12 := .close 20 0xb1838130b310b0838062823082a6a670827080a6a083a67080a6a062a063a3623270a07670633260
private theorem box30233_11_gram10_checked : box30233_11_gram10.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box30233_11_gram10_run (by decide +kernel)

private theorem box30233_11_gram11_run : box30233_11_gram9_right.bind (run row30233Orientation.signs 0 0x0) = box30233_11_gram9_right :=
  run_from_zero row30233Orientation.signs 0 box30233_11_gram9_right

private def box30233_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram9_right 0 0 1 3 (53406426128872) false).map Grid.toRows)
private def box30233_11_gram11_left : Option (Grid 12) := box30233_11_gram11_leftRows.map Grid.ofRows
private theorem box30233_11_gram11_left_eq : splitChild? row30233Orientation.signs box30233_11_gram9_right 0 0 1 3 (53406426128872) false = box30233_11_gram11_left := by decide +kernel

private def box30233_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram9_right 0 0 1 3 (53406426128872) true).map Grid.toRows)
private def box30233_11_gram11_right : Option (Grid 12) := box30233_11_gram11_rightRows.map Grid.ofRows
private theorem box30233_11_gram11_right_eq : splitChild? row30233Orientation.signs box30233_11_gram9_right 0 0 1 3 (53406426128872) true = box30233_11_gram11_right := by decide +kernel

private theorem box30233_11_gram12_run : box30233_11_gram11_left.bind (run row30233Orientation.signs 0 0x0) = box30233_11_gram11_left :=
  run_from_zero row30233Orientation.signs 0 box30233_11_gram11_left

private def box30233_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram11_left 0 0 0 6 (188985872544159) false).map Grid.toRows)
private def box30233_11_gram12_left : Option (Grid 12) := box30233_11_gram12_leftRows.map Grid.ofRows
private theorem box30233_11_gram12_left_eq : splitChild? row30233Orientation.signs box30233_11_gram11_left 0 0 0 6 (188985872544159) false = box30233_11_gram12_left := by decide +kernel

private def box30233_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram11_left 0 0 0 6 (188985872544159) true).map Grid.toRows)
private def box30233_11_gram12_right : Option (Grid 12) := box30233_11_gram12_rightRows.map Grid.ofRows
private theorem box30233_11_gram12_right_eq : splitChild? row30233Orientation.signs box30233_11_gram11_left 0 0 0 6 (188985872544159) true = box30233_11_gram12_right := by decide +kernel

private def box30233_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram12_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260))).map Grid.toRows)
private def box30233_11_gram13_run0 : Option (Grid 12) := box30233_11_gram13_run0Rows.map Grid.ofRows
private theorem box30233_11_gram13_run0_eq : (box30233_11_gram12_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260)) = box30233_11_gram13_run0 := by decide +kernel

private theorem box30233_11_gram13_run : box30233_11_gram12_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260) = box30233_11_gram13_run0 :=
  box30233_11_gram13_run0_eq

def box30233_11_gram13 : Tree 12 := .close 8 0x30a2a372a362a0623270a07670633260
private theorem box30233_11_gram13_checked : box30233_11_gram13.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box30233_11_gram13_run (by decide +kernel)

private def box30233_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram12_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260))).map Grid.toRows)
private def box30233_11_gram14_run0 : Option (Grid 12) := box30233_11_gram14_run0Rows.map Grid.ofRows
private theorem box30233_11_gram14_run0_eq : (box30233_11_gram12_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260)) = box30233_11_gram14_run0 := by decide +kernel

private theorem box30233_11_gram14_run : box30233_11_gram12_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260) = box30233_11_gram14_run0 :=
  box30233_11_gram14_run0_eq

def box30233_11_gram14 : Tree 12 := .close 8 0xa051a12050a2a0622130a086a0763260
private theorem box30233_11_gram14_checked : box30233_11_gram14.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box30233_11_gram14_run (by decide +kernel)

def box30233_11_gram12 : Tree 12 := .split 0 0x0 0 6 (188985872544159) box30233_11_gram13 box30233_11_gram14
private theorem box30233_11_gram12_checked : box30233_11_gram12.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box30233_11_gram12_run box30233_11_gram12_left_eq box30233_11_gram12_right_eq box30233_11_gram13_checked box30233_11_gram14_checked

private def box30233_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram11_right.bind (run row30233Orientation.signs 7 0x5062653153105062652050616130))).map Grid.toRows)
private def box30233_11_gram15_run0 : Option (Grid 12) := box30233_11_gram15_run0Rows.map Grid.ofRows
private theorem box30233_11_gram15_run0_eq : (box30233_11_gram11_right.bind (run row30233Orientation.signs 7 0x5062653153105062652050616130)) = box30233_11_gram15_run0 := by decide +kernel

private theorem box30233_11_gram15_run : box30233_11_gram11_right.bind (run row30233Orientation.signs 7 0x5062653153105062652050616130) = box30233_11_gram15_run0 :=
  box30233_11_gram15_run0_eq

private def box30233_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram15_run0 0 0 0 6 (188985872544159) false).map Grid.toRows)
private def box30233_11_gram15_left : Option (Grid 12) := box30233_11_gram15_leftRows.map Grid.ofRows
private theorem box30233_11_gram15_left_eq : splitChild? row30233Orientation.signs box30233_11_gram15_run0 0 0 0 6 (188985872544159) false = box30233_11_gram15_left := by decide +kernel

private def box30233_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram15_run0 0 0 0 6 (188985872544159) true).map Grid.toRows)
private def box30233_11_gram15_right : Option (Grid 12) := box30233_11_gram15_rightRows.map Grid.ofRows
private theorem box30233_11_gram15_right_eq : splitChild? row30233Orientation.signs box30233_11_gram15_run0 0 0 0 6 (188985872544159) true = box30233_11_gram15_right := by decide +kernel

private def box30233_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram15_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260))).map Grid.toRows)
private def box30233_11_gram16_run0 : Option (Grid 12) := box30233_11_gram16_run0Rows.map Grid.ofRows
private theorem box30233_11_gram16_run0_eq : (box30233_11_gram15_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260)) = box30233_11_gram16_run0 := by decide +kernel

private theorem box30233_11_gram16_run : box30233_11_gram15_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260) = box30233_11_gram16_run0 :=
  box30233_11_gram16_run0_eq

def box30233_11_gram16 : Tree 12 := .close 8 0x30a2a372a362a0623270a07670633260
private theorem box30233_11_gram16_checked : box30233_11_gram16.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box30233_11_gram16_run (by decide +kernel)

private def box30233_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram15_right.bind (run row30233Orientation.signs 11 0xa051a120a062a0512130a07650625061326061306520))).map Grid.toRows)
private def box30233_11_gram17_run0 : Option (Grid 12) := box30233_11_gram17_run0Rows.map Grid.ofRows
private theorem box30233_11_gram17_run0_eq : (box30233_11_gram15_right.bind (run row30233Orientation.signs 11 0xa051a120a062a0512130a07650625061326061306520)) = box30233_11_gram17_run0 := by decide +kernel

private theorem box30233_11_gram17_run : box30233_11_gram15_right.bind (run row30233Orientation.signs 11 0xa051a120a062a0512130a07650625061326061306520) = box30233_11_gram17_run0 :=
  box30233_11_gram17_run0_eq

def box30233_11_gram17 : Tree 12 := .close 11 0xa051a120a062a0512130a07650625061326061306520
private theorem box30233_11_gram17_checked : box30233_11_gram17.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box30233_11_gram17_run (by decide +kernel)

def box30233_11_gram15 : Tree 12 := .split 7 0x5062653153105062652050616130 0 6 (188985872544159) box30233_11_gram16 box30233_11_gram17
private theorem box30233_11_gram15_checked : box30233_11_gram15.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box30233_11_gram15_run box30233_11_gram15_left_eq box30233_11_gram15_right_eq box30233_11_gram16_checked box30233_11_gram17_checked

def box30233_11_gram11 : Tree 12 := .split 0 0x0 1 3 (53406426128872) box30233_11_gram12 box30233_11_gram15
private theorem box30233_11_gram11_checked : box30233_11_gram11.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box30233_11_gram11_run box30233_11_gram11_left_eq box30233_11_gram11_right_eq box30233_11_gram12_checked box30233_11_gram15_checked

def box30233_11_gram9 : Tree 12 := .split 0 0x0 0 6 (169750631066612) box30233_11_gram10 box30233_11_gram11
private theorem box30233_11_gram9_checked : box30233_11_gram9.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box30233_11_gram9_run box30233_11_gram9_left_eq box30233_11_gram9_right_eq box30233_11_gram10_checked box30233_11_gram11_checked

private def box30233_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram8_right.bind (run row30233Orientation.signs 5 0x53103140403150212130))).map Grid.toRows)
private def box30233_11_gram18_run0 : Option (Grid 12) := box30233_11_gram18_run0Rows.map Grid.ofRows
private theorem box30233_11_gram18_run0_eq : (box30233_11_gram8_right.bind (run row30233Orientation.signs 5 0x53103140403150212130)) = box30233_11_gram18_run0 := by decide +kernel

private theorem box30233_11_gram18_run : box30233_11_gram8_right.bind (run row30233Orientation.signs 5 0x53103140403150212130) = box30233_11_gram18_run0 :=
  box30233_11_gram18_run0_eq

private def box30233_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram18_run0 0 0 0 6 (169750631066612) false).map Grid.toRows)
private def box30233_11_gram18_left : Option (Grid 12) := box30233_11_gram18_leftRows.map Grid.ofRows
private theorem box30233_11_gram18_left_eq : splitChild? row30233Orientation.signs box30233_11_gram18_run0 0 0 0 6 (169750631066612) false = box30233_11_gram18_left := by decide +kernel

private def box30233_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_11_gram18_run0 0 0 0 6 (169750631066612) true).map Grid.toRows)
private def box30233_11_gram18_right : Option (Grid 12) := box30233_11_gram18_rightRows.map Grid.ofRows
private theorem box30233_11_gram18_right_eq : splitChild? row30233Orientation.signs box30233_11_gram18_run0 0 0 0 6 (169750631066612) true = box30233_11_gram18_right := by decide +kernel

private def box30233_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram18_left.bind (run row30233Orientation.signs 22 0x10a2a162a062a152615260525021215021306520a06350213270213032a721a670636153a362536132606130))).map Grid.toRows)
private def box30233_11_gram19_run0 : Option (Grid 12) := box30233_11_gram19_run0Rows.map Grid.ofRows
private theorem box30233_11_gram19_run0_eq : (box30233_11_gram18_left.bind (run row30233Orientation.signs 22 0x10a2a162a062a152615260525021215021306520a06350213270213032a721a670636153a362536132606130)) = box30233_11_gram19_run0 := by decide +kernel

private theorem box30233_11_gram19_run : box30233_11_gram18_left.bind (run row30233Orientation.signs 22 0x10a2a162a062a152615260525021215021306520a06350213270213032a721a670636153a362536132606130) = box30233_11_gram19_run0 :=
  box30233_11_gram19_run0_eq

def box30233_11_gram19 : Tree 12 := .close 22 0x10a2a162a062a152615260525021215021306520a06350213270213032a721a670636153a362536132606130
private theorem box30233_11_gram19_checked : box30233_11_gram19.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box30233_11_gram19_run (by decide +kernel)

private def box30233_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram18_right.bind (run row30233Orientation.signs 32 0xa632a261a621a32132706130213031203210a3b8a16570636153b352a1526052ba615361b631b231b321502132702150613021306520532061203120321070635062a15260525021327021506520706350626052502121502130652050625021327021506520706350626520))).map Grid.toRows)
private def box30233_11_gram20_run0 : Option (Grid 12) := box30233_11_gram20_run0Rows.map Grid.ofRows
private theorem box30233_11_gram20_run0_eq : (box30233_11_gram18_right.bind (run row30233Orientation.signs 32 0xa632a261a621a32132706130213031203210a3b8a16570636153b352a1526052ba615361b631b231b321502132702150613021306520532061203120321070635062a15260525021327021506520706350626052502121502130652050625021327021506520706350626520)) = box30233_11_gram20_run0 := by decide +kernel

private def box30233_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_11_gram20_run0.bind (run row30233Orientation.signs 22 0xa632a261a621a32132706130213031203210a3b8a16570636153b352a1526052ba615361b631b231b3215021))).map Grid.toRows)
private def box30233_11_gram20_run32 : Option (Grid 12) := box30233_11_gram20_run32Rows.map Grid.ofRows
private theorem box30233_11_gram20_run32_eq : (box30233_11_gram20_run0.bind (run row30233Orientation.signs 22 0xa632a261a621a32132706130213031203210a3b8a16570636153b352a1526052ba615361b631b231b3215021)) = box30233_11_gram20_run32 := by decide +kernel

private theorem box30233_11_gram20_run : box30233_11_gram18_right.bind (run row30233Orientation.signs 54 0xa632a261a621a32132706130213031203210a3b8a16570636153b352a1526052ba615361b631b231b321502132702150613021306520532061203120321070635062a15260525021327021506520706350626052502121502130652050625021327021506520706350626520) = box30233_11_gram20_run32 :=
  run_from_eq row30233Orientation.signs 32 22 0xa632a261a621a32132706130213031203210a3b8a16570636153b352a1526052ba615361b631b231b321502132702150613021306520532061203120321070635062a15260525021327021506520706350626052502121502130652050625021327021506520706350626520 box30233_11_gram20_run0_eq (box30233_11_gram20_run32_eq)

def box30233_11_gram20 : Tree 12 := .close 54 0xa632a261a621a32132706130213031203210a3b8a16570636153b352a1526052ba615361b631b231b321502132702150613021306520532061203120321070635062a15260525021327021506520706350626052502121502130652050625021327021506520706350626520
private theorem box30233_11_gram20_checked : box30233_11_gram20.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box30233_11_gram20_run (by decide +kernel)

def box30233_11_gram18 : Tree 12 := .split 5 0x53103140403150212130 0 6 (169750631066612) box30233_11_gram19 box30233_11_gram20
private theorem box30233_11_gram18_checked : box30233_11_gram18.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box30233_11_gram18_run box30233_11_gram18_left_eq box30233_11_gram18_right_eq box30233_11_gram19_checked box30233_11_gram20_checked

def box30233_11_gram8 : Tree 12 := .split 2 0x32705062 1 3 (81316881852646) box30233_11_gram9 box30233_11_gram18
private theorem box30233_11_gram8_checked : box30233_11_gram8.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_11_gram8_run box30233_11_gram8_left_eq box30233_11_gram8_right_eq box30233_11_gram9_checked box30233_11_gram18_checked

def box30233_11_gram0 : Tree 12 := .split 4 0x3140b398a3866072 0 6 (131280148111517) box30233_11_gram1 box30233_11_gram8
private theorem box30233_11_gram0_checked : box30233_11_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_11_start = true :=
  Tree.checkToFrom_split_eq box30233_11_gram0_run box30233_11_gram0_left_eq box30233_11_gram0_right_eq box30233_11_gram1_checked box30233_11_gram8_checked

def box30233_11 : CoherenceTree 12 := .box box30233_11_gram0

theorem box30233_11_checked : box30233_11.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30233_11_gram0)
    box30233_11_start_eq box30233_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
