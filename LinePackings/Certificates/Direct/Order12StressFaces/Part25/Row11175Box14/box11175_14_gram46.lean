module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Box14.Bounds

/-! # Gram checks for row 11175 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11175_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram0_right.bind (run row11175Orientation.signs 4 0x84966083a6438631))).map Grid.toRows)
private def box11175_14_gram46_run0 : Option (Grid 12) := box11175_14_gram46_run0Rows.map Grid.ofRows
private theorem box11175_14_gram46_run0_eq : (box11175_14_gram0_right.bind (run row11175Orientation.signs 4 0x84966083a6438631)) = box11175_14_gram46_run0 := by decide +kernel

private theorem box11175_14_gram46_run : box11175_14_gram0_right.bind (run row11175Orientation.signs 4 0x84966083a6438631) = box11175_14_gram46_run0 :=
  box11175_14_gram46_run0_eq

private def box11175_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram46_run0 0 0 3 4 (75083016844308) false).map Grid.toRows)
private def box11175_14_gram46_left : Option (Grid 12) := box11175_14_gram46_leftRows.map Grid.ofRows
private theorem box11175_14_gram46_left_eq : splitChild? row11175Orientation.signs box11175_14_gram46_run0 0 0 3 4 (75083016844308) false = box11175_14_gram46_left := by decide +kernel

private def box11175_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram46_run0 0 0 3 4 (75083016844308) true).map Grid.toRows)
private def box11175_14_gram46_right : Option (Grid 12) := box11175_14_gram46_rightRows.map Grid.ofRows
private theorem box11175_14_gram46_right_eq : splitChild? row11175Orientation.signs box11175_14_gram46_run0 0 0 3 4 (75083016844308) true = box11175_14_gram46_right := by decide +kernel

private def box11175_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram46_left.bind (run row11175Orientation.signs 10 0x3210213032102130321090832130639493643264))).map Grid.toRows)
private def box11175_14_gram47_run0 : Option (Grid 12) := box11175_14_gram47_run0Rows.map Grid.ofRows
private theorem box11175_14_gram47_run0_eq : (box11175_14_gram46_left.bind (run row11175Orientation.signs 10 0x3210213032102130321090832130639493643264)) = box11175_14_gram47_run0 := by decide +kernel

private theorem box11175_14_gram47_run : box11175_14_gram46_left.bind (run row11175Orientation.signs 10 0x3210213032102130321090832130639493643264) = box11175_14_gram47_run0 :=
  box11175_14_gram47_run0_eq

private def box11175_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram47_run0 0 0 3 6 (135168012170405) false).map Grid.toRows)
private def box11175_14_gram47_left : Option (Grid 12) := box11175_14_gram47_leftRows.map Grid.ofRows
private theorem box11175_14_gram47_left_eq : splitChild? row11175Orientation.signs box11175_14_gram47_run0 0 0 3 6 (135168012170405) false = box11175_14_gram47_left := by decide +kernel

private def box11175_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram47_run0 0 0 3 6 (135168012170405) true).map Grid.toRows)
private def box11175_14_gram47_right : Option (Grid 12) := box11175_14_gram47_rightRows.map Grid.ofRows
private theorem box11175_14_gram47_right_eq : splitChild? row11175Orientation.signs box11175_14_gram47_run0 0 0 3 6 (135168012170405) true = box11175_14_gram47_right := by decide +kernel

private def box11175_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram47_left.bind (run row11175Orientation.signs 3 0xa073a3767063))).map Grid.toRows)
private def box11175_14_gram48_run0 : Option (Grid 12) := box11175_14_gram48_run0Rows.map Grid.ofRows
private theorem box11175_14_gram48_run0_eq : (box11175_14_gram47_left.bind (run row11175Orientation.signs 3 0xa073a3767063)) = box11175_14_gram48_run0 := by decide +kernel

private theorem box11175_14_gram48_run : box11175_14_gram47_left.bind (run row11175Orientation.signs 3 0xa073a3767063) = box11175_14_gram48_run0 :=
  box11175_14_gram48_run0_eq

private def box11175_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram48_run0 0 0 3 4 (51930689551509) false).map Grid.toRows)
private def box11175_14_gram48_left : Option (Grid 12) := box11175_14_gram48_leftRows.map Grid.ofRows
private theorem box11175_14_gram48_left_eq : splitChild? row11175Orientation.signs box11175_14_gram48_run0 0 0 3 4 (51930689551509) false = box11175_14_gram48_left := by decide +kernel

private def box11175_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram48_run0 0 0 3 4 (51930689551509) true).map Grid.toRows)
private def box11175_14_gram48_right : Option (Grid 12) := box11175_14_gram48_rightRows.map Grid.ofRows
private theorem box11175_14_gram48_right_eq : splitChild? row11175Orientation.signs box11175_14_gram48_run0 0 0 3 4 (51930689551509) true = box11175_14_gram48_right := by decide +kernel

private def box11175_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram48_left.bind (run row11175Orientation.signs 8 0x9243321090432130b398936432644031))).map Grid.toRows)
private def box11175_14_gram49_run0 : Option (Grid 12) := box11175_14_gram49_run0Rows.map Grid.ofRows
private theorem box11175_14_gram49_run0_eq : (box11175_14_gram48_left.bind (run row11175Orientation.signs 8 0x9243321090432130b398936432644031)) = box11175_14_gram49_run0 := by decide +kernel

private theorem box11175_14_gram49_run : box11175_14_gram48_left.bind (run row11175Orientation.signs 8 0x9243321090432130b398936432644031) = box11175_14_gram49_run0 :=
  box11175_14_gram49_run0_eq

private def box11175_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram49_run0 0 0 3 6 (123165407467611) false).map Grid.toRows)
private def box11175_14_gram49_left : Option (Grid 12) := box11175_14_gram49_leftRows.map Grid.ofRows
private theorem box11175_14_gram49_left_eq : splitChild? row11175Orientation.signs box11175_14_gram49_run0 0 0 3 6 (123165407467611) false = box11175_14_gram49_left := by decide +kernel

private def box11175_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram49_run0 0 0 3 6 (123165407467611) true).map Grid.toRows)
private def box11175_14_gram49_right : Option (Grid 12) := box11175_14_gram49_rightRows.map Grid.ofRows
private theorem box11175_14_gram49_right_eq : splitChild? row11175Orientation.signs box11175_14_gram49_run0 0 0 3 6 (123165407467611) true = box11175_14_gram49_right := by decide +kernel

private def box11175_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram49_left.bind (run row11175Orientation.signs 5 0xa0979072726370636031))).map Grid.toRows)
private def box11175_14_gram50_run0 : Option (Grid 12) := box11175_14_gram50_run0Rows.map Grid.ofRows
private theorem box11175_14_gram50_run0_eq : (box11175_14_gram49_left.bind (run row11175Orientation.signs 5 0xa0979072726370636031)) = box11175_14_gram50_run0 := by decide +kernel

private theorem box11175_14_gram50_run : box11175_14_gram49_left.bind (run row11175Orientation.signs 5 0xa0979072726370636031) = box11175_14_gram50_run0 :=
  box11175_14_gram50_run0_eq

private def box11175_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram50_run0 0 0 3 4 (40354525905109) false).map Grid.toRows)
private def box11175_14_gram50_left : Option (Grid 12) := box11175_14_gram50_leftRows.map Grid.ofRows
private theorem box11175_14_gram50_left_eq : splitChild? row11175Orientation.signs box11175_14_gram50_run0 0 0 3 4 (40354525905109) false = box11175_14_gram50_left := by decide +kernel

private def box11175_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram50_run0 0 0 3 4 (40354525905109) true).map Grid.toRows)
private def box11175_14_gram50_right : Option (Grid 12) := box11175_14_gram50_rightRows.map Grid.ofRows
private theorem box11175_14_gram50_right_eq : splitChild? row11175Orientation.signs box11175_14_gram50_run0 0 0 3 4 (40354525905109) true = box11175_14_gram50_right := by decide +kernel

private def box11175_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram50_left.bind (run row11175Orientation.signs 19 0x70b9b7a9b097b0a4a964b7a3b493b083a643a3b9b3a9a3979764936474637063604374324031))).map Grid.toRows)
private def box11175_14_gram51_run0 : Option (Grid 12) := box11175_14_gram51_run0Rows.map Grid.ofRows
private theorem box11175_14_gram51_run0_eq : (box11175_14_gram50_left.bind (run row11175Orientation.signs 19 0x70b9b7a9b097b0a4a964b7a3b493b083a643a3b9b3a9a3979764936474637063604374324031)) = box11175_14_gram51_run0 := by decide +kernel

private theorem box11175_14_gram51_run : box11175_14_gram50_left.bind (run row11175Orientation.signs 19 0x70b9b7a9b097b0a4a964b7a3b493b083a643a3b9b3a9a3979764936474637063604374324031) = box11175_14_gram51_run0 :=
  box11175_14_gram51_run0_eq

def box11175_14_gram51 : Tree 12 := .close 19 0x70b9b7a9b097b0a4a964b7a3b493b083a643a3b9b3a9a3979764936474637063604374324031
private theorem box11175_14_gram51_checked : box11175_14_gram51.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram51_run (by decide +kernel)

private def box11175_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram50_right.bind (run row11175Orientation.signs 27 0x42b5b2a4b4934263a253a543a24393425432b4a0a24032404230a3b9a0b9b3a9b098a397b097b0a4936432647063a043904360434031))).map Grid.toRows)
private def box11175_14_gram52_run0 : Option (Grid 12) := box11175_14_gram52_run0Rows.map Grid.ofRows
private theorem box11175_14_gram52_run0_eq : (box11175_14_gram50_right.bind (run row11175Orientation.signs 27 0x42b5b2a4b4934263a253a543a24393425432b4a0a24032404230a3b9a0b9b3a9b098a397b097b0a4936432647063a043904360434031)) = box11175_14_gram52_run0 := by decide +kernel

private theorem box11175_14_gram52_run : box11175_14_gram50_right.bind (run row11175Orientation.signs 27 0x42b5b2a4b4934263a253a543a24393425432b4a0a24032404230a3b9a0b9b3a9b098a397b097b0a4936432647063a043904360434031) = box11175_14_gram52_run0 :=
  box11175_14_gram52_run0_eq

def box11175_14_gram52 : Tree 12 := .close 27 0x42b5b2a4b4934263a253a543a24393425432b4a0a24032404230a3b9a0b9b3a9b098a397b097b0a4936432647063a043904360434031
private theorem box11175_14_gram52_checked : box11175_14_gram52.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram52_run (by decide +kernel)

def box11175_14_gram50 : Tree 12 := .split 5 0xa0979072726370636031 3 4 (40354525905109) box11175_14_gram51 box11175_14_gram52
private theorem box11175_14_gram50_checked : box11175_14_gram50.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram50_run box11175_14_gram50_left_eq box11175_14_gram50_right_eq box11175_14_gram51_checked box11175_14_gram52_checked

private def box11175_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram49_right.bind (run row11175Orientation.signs 14 0xa7b9b7a9b790b0a4b08390439062b3a9a397a0979364608370636031))).map Grid.toRows)
private def box11175_14_gram53_run0 : Option (Grid 12) := box11175_14_gram53_run0Rows.map Grid.ofRows
private theorem box11175_14_gram53_run0_eq : (box11175_14_gram49_right.bind (run row11175Orientation.signs 14 0xa7b9b7a9b790b0a4b08390439062b3a9a397a0979364608370636031)) = box11175_14_gram53_run0 := by decide +kernel

private theorem box11175_14_gram53_run : box11175_14_gram49_right.bind (run row11175Orientation.signs 14 0xa7b9b7a9b790b0a4b08390439062b3a9a397a0979364608370636031) = box11175_14_gram53_run0 :=
  box11175_14_gram53_run0_eq

def box11175_14_gram53 : Tree 12 := .close 14 0xa7b9b7a9b790b0a4b08390439062b3a9a397a0979364608370636031
private theorem box11175_14_gram53_checked : box11175_14_gram53.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram53_run (by decide +kernel)

def box11175_14_gram49 : Tree 12 := .split 8 0x9243321090432130b398936432644031 3 6 (123165407467611) box11175_14_gram50 box11175_14_gram53
private theorem box11175_14_gram49_checked : box11175_14_gram49.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram49_run box11175_14_gram49_left_eq box11175_14_gram49_right_eq box11175_14_gram50_checked box11175_14_gram53_checked

private def box11175_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram48_right.bind (run row11175Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11175_14_gram54_run0 : Option (Grid 12) := box11175_14_gram54_run0Rows.map Grid.ofRows
private theorem box11175_14_gram54_run0_eq : (box11175_14_gram48_right.bind (run row11175Orientation.signs 3 0x432032644031)) = box11175_14_gram54_run0 := by decide +kernel

private theorem box11175_14_gram54_run : box11175_14_gram48_right.bind (run row11175Orientation.signs 3 0x432032644031) = box11175_14_gram54_run0 :=
  box11175_14_gram54_run0_eq

def box11175_14_gram54 : Tree 12 := .close 3 0x432032644031
private theorem box11175_14_gram54_checked : box11175_14_gram54.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram54_run (by decide +kernel)

def box11175_14_gram48 : Tree 12 := .split 3 0xa073a3767063 3 4 (51930689551509) box11175_14_gram49 box11175_14_gram54
private theorem box11175_14_gram48_checked : box11175_14_gram48.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram48_run box11175_14_gram48_left_eq box11175_14_gram48_right_eq box11175_14_gram49_checked box11175_14_gram54_checked

private def box11175_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram47_right.bind (run row11175Orientation.signs 32 0x2173726371b2b152513272b1b271b7212130321053b85198b28591849583b18372638241823121303210b3a9a3978496a3768694936432648463916381632163))).map Grid.toRows)
private def box11175_14_gram55_run0 : Option (Grid 12) := box11175_14_gram55_run0Rows.map Grid.ofRows
private theorem box11175_14_gram55_run0_eq : (box11175_14_gram47_right.bind (run row11175Orientation.signs 32 0x2173726371b2b152513272b1b271b7212130321053b85198b28591849583b18372638241823121303210b3a9a3978496a3768694936432648463916381632163)) = box11175_14_gram55_run0 := by decide +kernel

private theorem box11175_14_gram55_run : box11175_14_gram47_right.bind (run row11175Orientation.signs 32 0x2173726371b2b152513272b1b271b7212130321053b85198b28591849583b18372638241823121303210b3a9a3978496a3768694936432648463916381632163) = box11175_14_gram55_run0 :=
  box11175_14_gram55_run0_eq

def box11175_14_gram55 : Tree 12 := .close 32 0x2173726371b2b152513272b1b271b7212130321053b85198b28591849583b18372638241823121303210b3a9a3978496a3768694936432648463916381632163
private theorem box11175_14_gram55_checked : box11175_14_gram55.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram55_run (by decide +kernel)

def box11175_14_gram47 : Tree 12 := .split 10 0x3210213032102130321090832130639493643264 3 6 (135168012170405) box11175_14_gram48 box11175_14_gram55
private theorem box11175_14_gram47_checked : box11175_14_gram47.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram47_run box11175_14_gram47_left_eq box11175_14_gram47_right_eq box11175_14_gram48_checked box11175_14_gram55_checked

private def box11175_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram46_right.bind (run row11175Orientation.signs 4 0x6498849686948463))).map Grid.toRows)
private def box11175_14_gram56_run0 : Option (Grid 12) := box11175_14_gram56_run0Rows.map Grid.ofRows
private theorem box11175_14_gram56_run0_eq : (box11175_14_gram46_right.bind (run row11175Orientation.signs 4 0x6498849686948463)) = box11175_14_gram56_run0 := by decide +kernel

private theorem box11175_14_gram56_run : box11175_14_gram46_right.bind (run row11175Orientation.signs 4 0x6498849686948463) = box11175_14_gram56_run0 :=
  box11175_14_gram56_run0_eq

def box11175_14_gram56 : Tree 12 := .close 4 0x6498849686948463
private theorem box11175_14_gram56_checked : box11175_14_gram56.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram56_run (by decide +kernel)

def box11175_14_gram46 : Tree 12 := .split 4 0x84966083a6438631 3 4 (75083016844308) box11175_14_gram47 box11175_14_gram56
theorem box11175_14_gram46_checked : box11175_14_gram46.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11175_14_gram46_run box11175_14_gram46_left_eq box11175_14_gram46_right_eq box11175_14_gram47_checked box11175_14_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
