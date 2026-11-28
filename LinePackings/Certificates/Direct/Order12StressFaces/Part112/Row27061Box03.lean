module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27061_3_start : Option (Grid 12) := box27061_3_startRows.map Grid.ofRows
private theorem box27061_3_start_eq : (some (angleStart row27061Pattern row27061Cuts (204896190859312, 205265626766245))) = box27061_3_start := by decide +kernel

private def box27061_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_start.bind (run row27061Orientation.signs 14 0xa897a0412160924032108694a04390438491b0619041653160312160))).map Grid.toRows)
private def box27061_3_gram0_run0 : Option (Grid 12) := box27061_3_gram0_run0Rows.map Grid.ofRows
private theorem box27061_3_gram0_run0_eq : (box27061_3_start.bind (run row27061Orientation.signs 14 0xa897a0412160924032108694a04390438491b0619041653160312160)) = box27061_3_gram0_run0 := by decide +kernel

private theorem box27061_3_gram0_run : box27061_3_start.bind (run row27061Orientation.signs 14 0xa897a0412160924032108694a04390438491b0619041653160312160) = box27061_3_gram0_run0 :=
  box27061_3_gram0_run0_eq

private def box27061_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_3_gram0_run0 0 0 4 11 (-111046945961444) false).map Grid.toRows)
private def box27061_3_gram0_left : Option (Grid 12) := box27061_3_gram0_leftRows.map Grid.ofRows
private theorem box27061_3_gram0_left_eq : splitChild? row27061Orientation.signs box27061_3_gram0_run0 0 0 4 11 (-111046945961444) false = box27061_3_gram0_left := by decide +kernel

private def box27061_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_3_gram0_run0 0 0 4 11 (-111046945961444) true).map Grid.toRows)
private def box27061_3_gram0_right : Option (Grid 12) := box27061_3_gram0_rightRows.map Grid.ofRows
private theorem box27061_3_gram0_right_eq : splitChild? row27061Orientation.signs box27061_3_gram0_run0 0 0 4 11 (-111046945961444) true = box27061_3_gram0_right := by decide +kernel

private def box27061_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_gram0_left.bind (run row27061Orientation.signs 18 0xba94a9b3ba43b4a0b490a3b4a0b490b4b394b094b4a3904393bab3a9b3a4b0a4b394ba64))).map Grid.toRows)
private def box27061_3_gram1_run0 : Option (Grid 12) := box27061_3_gram1_run0Rows.map Grid.ofRows
private theorem box27061_3_gram1_run0_eq : (box27061_3_gram0_left.bind (run row27061Orientation.signs 18 0xba94a9b3ba43b4a0b490a3b4a0b490b4b394b094b4a3904393bab3a9b3a4b0a4b394ba64)) = box27061_3_gram1_run0 := by decide +kernel

private theorem box27061_3_gram1_run : box27061_3_gram0_left.bind (run row27061Orientation.signs 18 0xba94a9b3ba43b4a0b490a3b4a0b490b4b394b094b4a3904393bab3a9b3a4b0a4b394ba64) = box27061_3_gram1_run0 :=
  box27061_3_gram1_run0_eq

def box27061_3_gram1 : Tree 12 := .close 18 0xba94a9b3ba43b4a0b490a3b4a0b490b4b394b094b4a3904393bab3a9b3a4b0a4b394ba64
private theorem box27061_3_gram1_checked : box27061_3_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_3_gram1_run (by decide +kernel)

private def box27061_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_gram0_right.bind (run row27061Orientation.signs 1 0xb364))).map Grid.toRows)
private def box27061_3_gram2_run0 : Option (Grid 12) := box27061_3_gram2_run0Rows.map Grid.ofRows
private theorem box27061_3_gram2_run0_eq : (box27061_3_gram0_right.bind (run row27061Orientation.signs 1 0xb364)) = box27061_3_gram2_run0 := by decide +kernel

private theorem box27061_3_gram2_run : box27061_3_gram0_right.bind (run row27061Orientation.signs 1 0xb364) = box27061_3_gram2_run0 :=
  box27061_3_gram2_run0_eq

private def box27061_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_3_gram2_run0 0 0 1 11 (75307240986179) false).map Grid.toRows)
private def box27061_3_gram2_left : Option (Grid 12) := box27061_3_gram2_leftRows.map Grid.ofRows
private theorem box27061_3_gram2_left_eq : splitChild? row27061Orientation.signs box27061_3_gram2_run0 0 0 1 11 (75307240986179) false = box27061_3_gram2_left := by decide +kernel

private def box27061_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_3_gram2_run0 0 0 1 11 (75307240986179) true).map Grid.toRows)
private def box27061_3_gram2_right : Option (Grid 12) := box27061_3_gram2_rightRows.map Grid.ofRows
private theorem box27061_3_gram2_right_eq : splitChild? row27061Orientation.signs box27061_3_gram2_run0 0 0 1 11 (75307240986179) true = box27061_3_gram2_right := by decide +kernel

private def box27061_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351))).map Grid.toRows)
private def box27061_3_gram3_run0 : Option (Grid 12) := box27061_3_gram3_run0Rows.map Grid.ofRows
private theorem box27061_3_gram3_run0_eq : (box27061_3_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351)) = box27061_3_gram3_run0 := by decide +kernel

private theorem box27061_3_gram3_run : box27061_3_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351) = box27061_3_gram3_run0 :=
  box27061_3_gram3_run0_eq

def box27061_3_gram3 : Tree 12 := .close 5 0xb84384b1b891b361b351
private theorem box27061_3_gram3_checked : box27061_3_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_3_gram3_run (by decide +kernel)

private def box27061_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_gram2_right.bind (run row27061Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27061_3_gram4_run0 : Option (Grid 12) := box27061_3_gram4_run0Rows.map Grid.ofRows
private theorem box27061_3_gram4_run0_eq : (box27061_3_gram2_right.bind (run row27061Orientation.signs 1 0xb261)) = box27061_3_gram4_run0 := by decide +kernel

private theorem box27061_3_gram4_run : box27061_3_gram2_right.bind (run row27061Orientation.signs 1 0xb261) = box27061_3_gram4_run0 :=
  box27061_3_gram4_run0_eq

private def box27061_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_3_gram4_run0 0 0 4 11 (-63937605559043) false).map Grid.toRows)
private def box27061_3_gram4_left : Option (Grid 12) := box27061_3_gram4_leftRows.map Grid.ofRows
private theorem box27061_3_gram4_left_eq : splitChild? row27061Orientation.signs box27061_3_gram4_run0 0 0 4 11 (-63937605559043) false = box27061_3_gram4_left := by decide +kernel

private def box27061_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_3_gram4_run0 0 0 4 11 (-63937605559043) true).map Grid.toRows)
private def box27061_3_gram4_right : Option (Grid 12) := box27061_3_gram4_rightRows.map Grid.ofRows
private theorem box27061_3_gram4_right_eq : splitChild? row27061Orientation.signs box27061_3_gram4_run0 0 0 4 11 (-63937605559043) true = box27061_3_gram4_right := by decide +kernel

private def box27061_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_gram4_left.bind (run row27061Orientation.signs 4 0xb16596b4b3a4b394))).map Grid.toRows)
private def box27061_3_gram5_run0 : Option (Grid 12) := box27061_3_gram5_run0Rows.map Grid.ofRows
private theorem box27061_3_gram5_run0_eq : (box27061_3_gram4_left.bind (run row27061Orientation.signs 4 0xb16596b4b3a4b394)) = box27061_3_gram5_run0 := by decide +kernel

private theorem box27061_3_gram5_run : box27061_3_gram4_left.bind (run row27061Orientation.signs 4 0xb16596b4b3a4b394) = box27061_3_gram5_run0 :=
  box27061_3_gram5_run0_eq

private def box27061_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_3_gram5_run0 0 0 1 11 (103816923687256) false).map Grid.toRows)
private def box27061_3_gram5_left : Option (Grid 12) := box27061_3_gram5_leftRows.map Grid.ofRows
private theorem box27061_3_gram5_left_eq : splitChild? row27061Orientation.signs box27061_3_gram5_run0 0 0 1 11 (103816923687256) false = box27061_3_gram5_left := by decide +kernel

private def box27061_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_3_gram5_run0 0 0 1 11 (103816923687256) true).map Grid.toRows)
private def box27061_3_gram5_right : Option (Grid 12) := box27061_3_gram5_rightRows.map Grid.ofRows
private theorem box27061_3_gram5_right_eq : splitChild? row27061Orientation.signs box27061_3_gram5_run0 0 0 1 11 (103816923687256) true = box27061_3_gram5_right := by decide +kernel

private def box27061_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_gram5_left.bind (run row27061Orientation.signs 18 0xa287a8b3ba91b89182919261a290213091bab8a992b632b690a46394a964ba5396b1b361))).map Grid.toRows)
private def box27061_3_gram6_run0 : Option (Grid 12) := box27061_3_gram6_run0Rows.map Grid.ofRows
private theorem box27061_3_gram6_run0_eq : (box27061_3_gram5_left.bind (run row27061Orientation.signs 18 0xa287a8b3ba91b89182919261a290213091bab8a992b632b690a46394a964ba5396b1b361)) = box27061_3_gram6_run0 := by decide +kernel

private theorem box27061_3_gram6_run : box27061_3_gram5_left.bind (run row27061Orientation.signs 18 0xa287a8b3ba91b89182919261a290213091bab8a992b632b690a46394a964ba5396b1b361) = box27061_3_gram6_run0 :=
  box27061_3_gram6_run0_eq

def box27061_3_gram6 : Tree 12 := .close 18 0xa287a8b3ba91b89182919261a290213091bab8a992b632b690a46394a964ba5396b1b361
private theorem box27061_3_gram6_checked : box27061_3_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27061_3_gram6_run (by decide +kernel)

private def box27061_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_gram5_right.bind (run row27061Orientation.signs 32 0xa29882a7a287a964a863a653a872869196815361926182618621a29021306120321082a7a287326590a4a96452a3a653a09265b1a8918691928153619261826152616031a2902160a1406120321082a7a287b165a06265b19281926182616031a2902160612082a7a287b165a65365b18691928182616031a29021606120b16590a465b1a89186918291a041603192b6a1b561b5b261))).map Grid.toRows)
private def box27061_3_gram7_run0 : Option (Grid 12) := box27061_3_gram7_run0Rows.map Grid.ofRows
private theorem box27061_3_gram7_run0_eq : (box27061_3_gram5_right.bind (run row27061Orientation.signs 32 0xa29882a7a287a964a863a653a872869196815361926182618621a29021306120321082a7a287326590a4a96452a3a653a09265b1a8918691928153619261826152616031a2902160a1406120321082a7a287b165a06265b19281926182616031a2902160612082a7a287b165a65365b18691928182616031a29021606120b16590a465b1a89186918291a041603192b6a1b561b5b261)) = box27061_3_gram7_run0 := by decide +kernel

private def box27061_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_gram7_run0.bind (run row27061Orientation.signs 32 0xa29882a7a287a964a863a653a872869196815361926182618621a29021306120321082a7a287326590a4a96452a3a653a09265b1a8918691928153619261826152616031a2902160a1406120321082a7a287b165a062))).map Grid.toRows)
private def box27061_3_gram7_run32 : Option (Grid 12) := box27061_3_gram7_run32Rows.map Grid.ofRows
private theorem box27061_3_gram7_run32_eq : (box27061_3_gram7_run0.bind (run row27061Orientation.signs 32 0xa29882a7a287a964a863a653a872869196815361926182618621a29021306120321082a7a287326590a4a96452a3a653a09265b1a8918691928153619261826152616031a2902160a1406120321082a7a287b165a062)) = box27061_3_gram7_run32 := by decide +kernel

private def box27061_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_gram7_run32.bind (run row27061Orientation.signs 11 0xa29882a7a287a964a863a653a8728691968153619261))).map Grid.toRows)
private def box27061_3_gram7_run64 : Option (Grid 12) := box27061_3_gram7_run64Rows.map Grid.ofRows
private theorem box27061_3_gram7_run64_eq : (box27061_3_gram7_run32.bind (run row27061Orientation.signs 11 0xa29882a7a287a964a863a653a8728691968153619261)) = box27061_3_gram7_run64 := by decide +kernel

private theorem box27061_3_gram7_run : box27061_3_gram5_right.bind (run row27061Orientation.signs 75 0xa29882a7a287a964a863a653a872869196815361926182618621a29021306120321082a7a287326590a4a96452a3a653a09265b1a8918691928153619261826152616031a2902160a1406120321082a7a287b165a06265b19281926182616031a2902160612082a7a287b165a65365b18691928182616031a29021606120b16590a465b1a89186918291a041603192b6a1b561b5b261) = box27061_3_gram7_run64 :=
  run_from_eq row27061Orientation.signs 32 43 0xa29882a7a287a964a863a653a872869196815361926182618621a29021306120321082a7a287326590a4a96452a3a653a09265b1a8918691928153619261826152616031a2902160a1406120321082a7a287b165a06265b19281926182616031a2902160612082a7a287b165a65365b18691928182616031a29021606120b16590a465b1a89186918291a041603192b6a1b561b5b261 box27061_3_gram7_run0_eq (run_from_eq row27061Orientation.signs 32 11 0xa29882a7a287a964a863a653a872869196815361926182618621a29021306120321082a7a287326590a4a96452a3a653a09265b1a8918691928153619261826152616031a2902160a1406120321082a7a287b165a062 box27061_3_gram7_run32_eq (box27061_3_gram7_run64_eq))

def box27061_3_gram7 : Tree 12 := .close 75 0xa29882a7a287a964a863a653a872869196815361926182618621a29021306120321082a7a287326590a4a96452a3a653a09265b1a8918691928153619261826152616031a2902160a1406120321082a7a287b165a06265b19281926182616031a2902160612082a7a287b165a65365b18691928182616031a29021606120b16590a465b1a89186918291a041603192b6a1b561b5b261
private theorem box27061_3_gram7_checked : box27061_3_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27061_3_gram7_run (by decide +kernel)

def box27061_3_gram5 : Tree 12 := .split 4 0xb16596b4b3a4b394 1 11 (103816923687256) box27061_3_gram6 box27061_3_gram7
private theorem box27061_3_gram5_checked : box27061_3_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_3_gram5_run box27061_3_gram5_left_eq box27061_3_gram5_right_eq box27061_3_gram6_checked box27061_3_gram7_checked

private def box27061_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_3_gram4_right.bind (run row27061Orientation.signs 10 0x61202186869182a7a86381638691a29092b696b4))).map Grid.toRows)
private def box27061_3_gram8_run0 : Option (Grid 12) := box27061_3_gram8_run0Rows.map Grid.ofRows
private theorem box27061_3_gram8_run0_eq : (box27061_3_gram4_right.bind (run row27061Orientation.signs 10 0x61202186869182a7a86381638691a29092b696b4)) = box27061_3_gram8_run0 := by decide +kernel

private theorem box27061_3_gram8_run : box27061_3_gram4_right.bind (run row27061Orientation.signs 10 0x61202186869182a7a86381638691a29092b696b4) = box27061_3_gram8_run0 :=
  box27061_3_gram8_run0_eq

def box27061_3_gram8 : Tree 12 := .close 10 0x61202186869182a7a86381638691a29092b696b4
private theorem box27061_3_gram8_checked : box27061_3_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_3_gram8_run (by decide +kernel)

def box27061_3_gram4 : Tree 12 := .split 1 0xb261 4 11 (-63937605559043) box27061_3_gram5 box27061_3_gram8
private theorem box27061_3_gram4_checked : box27061_3_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_3_gram4_run box27061_3_gram4_left_eq box27061_3_gram4_right_eq box27061_3_gram5_checked box27061_3_gram8_checked

def box27061_3_gram2 : Tree 12 := .split 1 0xb364 1 11 (75307240986179) box27061_3_gram3 box27061_3_gram4
private theorem box27061_3_gram2_checked : box27061_3_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_3_gram2_run box27061_3_gram2_left_eq box27061_3_gram2_right_eq box27061_3_gram3_checked box27061_3_gram4_checked

def box27061_3_gram0 : Tree 12 := .split 14 0xa897a0412160924032108694a04390438491b0619041653160312160 4 11 (-111046945961444) box27061_3_gram1 box27061_3_gram2
private theorem box27061_3_gram0_checked : box27061_3_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_3_start = true :=
  Tree.checkToFrom_split_eq box27061_3_gram0_run box27061_3_gram0_left_eq box27061_3_gram0_right_eq box27061_3_gram1_checked box27061_3_gram2_checked

def box27061_3 : CoherenceTree 12 := .box box27061_3_gram0

theorem box27061_3_checked : box27061_3.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27061_3_gram0)
    box27061_3_start_eq box27061_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
