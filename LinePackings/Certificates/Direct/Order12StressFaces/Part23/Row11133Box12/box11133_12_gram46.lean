module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box12.Bounds

/-! # Gram checks for row 11133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11133_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram0_right.bind (run row11133Orientation.signs 2 0xa3424361))).map Grid.toRows)
private def box11133_12_gram46_run0 : Option (Grid 12) := box11133_12_gram46_run0Rows.map Grid.ofRows
private theorem box11133_12_gram46_run0_eq : (box11133_12_gram0_right.bind (run row11133Orientation.signs 2 0xa3424361)) = box11133_12_gram46_run0 := by decide +kernel

private theorem box11133_12_gram46_run : box11133_12_gram0_right.bind (run row11133Orientation.signs 2 0xa3424361) = box11133_12_gram46_run0 :=
  box11133_12_gram46_run0_eq

private def box11133_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram46_run0 0 0 3 4 (74161717366544) false).map Grid.toRows)
private def box11133_12_gram46_left : Option (Grid 12) := box11133_12_gram46_leftRows.map Grid.ofRows
private theorem box11133_12_gram46_left_eq : splitChild? row11133Orientation.signs box11133_12_gram46_run0 0 0 3 4 (74161717366544) false = box11133_12_gram46_left := by decide +kernel

private def box11133_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram46_run0 0 0 3 4 (74161717366544) true).map Grid.toRows)
private def box11133_12_gram46_right : Option (Grid 12) := box11133_12_gram46_rightRows.map Grid.ofRows
private theorem box11133_12_gram46_right_eq : splitChild? row11133Orientation.signs box11133_12_gram46_run0 0 0 3 4 (74161717366544) true = box11133_12_gram46_right := by decide +kernel

private def box11133_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram46_left.bind (run row11133Orientation.signs 9 0x321021303210213032109083639493643264))).map Grid.toRows)
private def box11133_12_gram47_run0 : Option (Grid 12) := box11133_12_gram47_run0Rows.map Grid.ofRows
private theorem box11133_12_gram47_run0_eq : (box11133_12_gram46_left.bind (run row11133Orientation.signs 9 0x321021303210213032109083639493643264)) = box11133_12_gram47_run0 := by decide +kernel

private theorem box11133_12_gram47_run : box11133_12_gram46_left.bind (run row11133Orientation.signs 9 0x321021303210213032109083639493643264) = box11133_12_gram47_run0 :=
  box11133_12_gram47_run0_eq

private def box11133_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram47_run0 0 0 3 6 (138516298769725) false).map Grid.toRows)
private def box11133_12_gram47_left : Option (Grid 12) := box11133_12_gram47_leftRows.map Grid.ofRows
private theorem box11133_12_gram47_left_eq : splitChild? row11133Orientation.signs box11133_12_gram47_run0 0 0 3 6 (138516298769725) false = box11133_12_gram47_left := by decide +kernel

private def box11133_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram47_run0 0 0 3 6 (138516298769725) true).map Grid.toRows)
private def box11133_12_gram47_right : Option (Grid 12) := box11133_12_gram47_rightRows.map Grid.ofRows
private theorem box11133_12_gram47_right_eq : splitChild? row11133Orientation.signs box11133_12_gram47_run0 0 0 3 6 (138516298769725) true = box11133_12_gram47_right := by decide +kernel

private theorem box11133_12_gram48_run : box11133_12_gram47_left.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram47_left :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram47_left

private def box11133_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram47_left 0 0 3 4 (50374939425501) false).map Grid.toRows)
private def box11133_12_gram48_left : Option (Grid 12) := box11133_12_gram48_leftRows.map Grid.ofRows
private theorem box11133_12_gram48_left_eq : splitChild? row11133Orientation.signs box11133_12_gram47_left 0 0 3 4 (50374939425501) false = box11133_12_gram48_left := by decide +kernel

private def box11133_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram47_left 0 0 3 4 (50374939425501) true).map Grid.toRows)
private def box11133_12_gram48_right : Option (Grid 12) := box11133_12_gram48_rightRows.map Grid.ofRows
private theorem box11133_12_gram48_right_eq : splitChild? row11133Orientation.signs box11133_12_gram47_left 0 0 3 4 (50374939425501) true = box11133_12_gram48_right := by decide +kernel

private def box11133_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram48_left.bind (run row11133Orientation.signs 6 0x956232109243213032644031))).map Grid.toRows)
private def box11133_12_gram49_run0 : Option (Grid 12) := box11133_12_gram49_run0Rows.map Grid.ofRows
private theorem box11133_12_gram49_run0_eq : (box11133_12_gram48_left.bind (run row11133Orientation.signs 6 0x956232109243213032644031)) = box11133_12_gram49_run0 := by decide +kernel

private theorem box11133_12_gram49_run : box11133_12_gram48_left.bind (run row11133Orientation.signs 6 0x956232109243213032644031) = box11133_12_gram49_run0 :=
  box11133_12_gram49_run0_eq

private def box11133_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram49_run0 0 0 3 6 (125623041823869) false).map Grid.toRows)
private def box11133_12_gram49_left : Option (Grid 12) := box11133_12_gram49_leftRows.map Grid.ofRows
private theorem box11133_12_gram49_left_eq : splitChild? row11133Orientation.signs box11133_12_gram49_run0 0 0 3 6 (125623041823869) false = box11133_12_gram49_left := by decide +kernel

private def box11133_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram49_run0 0 0 3 6 (125623041823869) true).map Grid.toRows)
private def box11133_12_gram49_right : Option (Grid 12) := box11133_12_gram49_rightRows.map Grid.ofRows
private theorem box11133_12_gram49_right_eq : splitChild? row11133Orientation.signs box11133_12_gram49_run0 0 0 3 6 (125623041823869) true = box11133_12_gram49_right := by decide +kernel

private def box11133_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram49_left.bind (run row11133Orientation.signs 2 0x74327263))).map Grid.toRows)
private def box11133_12_gram50_run0 : Option (Grid 12) := box11133_12_gram50_run0Rows.map Grid.ofRows
private theorem box11133_12_gram50_run0_eq : (box11133_12_gram49_left.bind (run row11133Orientation.signs 2 0x74327263)) = box11133_12_gram50_run0 := by decide +kernel

private theorem box11133_12_gram50_run : box11133_12_gram49_left.bind (run row11133Orientation.signs 2 0x74327263) = box11133_12_gram50_run0 :=
  box11133_12_gram50_run0_eq

private def box11133_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram50_run0 0 0 3 4 (38481550454979) false).map Grid.toRows)
private def box11133_12_gram50_left : Option (Grid 12) := box11133_12_gram50_leftRows.map Grid.ofRows
private theorem box11133_12_gram50_left_eq : splitChild? row11133Orientation.signs box11133_12_gram50_run0 0 0 3 4 (38481550454979) false = box11133_12_gram50_left := by decide +kernel

private def box11133_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram50_run0 0 0 3 4 (38481550454979) true).map Grid.toRows)
private def box11133_12_gram50_right : Option (Grid 12) := box11133_12_gram50_rightRows.map Grid.ofRows
private theorem box11133_12_gram50_right_eq : splitChild? row11133Orientation.signs box11133_12_gram50_run0 0 0 3 4 (38481550454979) true = box11133_12_gram50_right := by decide +kernel

private def box11133_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram50_left.bind (run row11133Orientation.signs 17 0x3210213032102130321021303210a397a964a6432130a39797649364326474634031))).map Grid.toRows)
private def box11133_12_gram51_run0 : Option (Grid 12) := box11133_12_gram51_run0Rows.map Grid.ofRows
private theorem box11133_12_gram51_run0_eq : (box11133_12_gram50_left.bind (run row11133Orientation.signs 17 0x3210213032102130321021303210a397a964a6432130a39797649364326474634031)) = box11133_12_gram51_run0 := by decide +kernel

private theorem box11133_12_gram51_run : box11133_12_gram50_left.bind (run row11133Orientation.signs 17 0x3210213032102130321021303210a397a964a6432130a39797649364326474634031) = box11133_12_gram51_run0 :=
  box11133_12_gram51_run0_eq

private def box11133_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram51_run0 0 0 3 6 (119176413350941) false).map Grid.toRows)
private def box11133_12_gram51_left : Option (Grid 12) := box11133_12_gram51_leftRows.map Grid.ofRows
private theorem box11133_12_gram51_left_eq : splitChild? row11133Orientation.signs box11133_12_gram51_run0 0 0 3 6 (119176413350941) false = box11133_12_gram51_left := by decide +kernel

private def box11133_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram51_run0 0 0 3 6 (119176413350941) true).map Grid.toRows)
private def box11133_12_gram51_right : Option (Grid 12) := box11133_12_gram51_rightRows.map Grid.ofRows
private theorem box11133_12_gram51_right_eq : splitChild? row11133Orientation.signs box11133_12_gram51_run0 0 0 3 6 (119176413350941) true = box11133_12_gram51_right := by decide +kernel

private def box11133_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram51_left.bind (run row11133Orientation.signs 32 0xa276a2b5b2a5b2a472a4a67442a3b4837263b243b4a274a2b3a2a342321032bab398a2b5b2a5b943b2432170b398a2b5b2a5a26372634263b943b243b34272613210b398b9a7a397b2a56194a9648493a263a6439143b7422170a397b2a5a964976493647463a263726342637063a6436043))).map Grid.toRows)
private def box11133_12_gram52_run0 : Option (Grid 12) := box11133_12_gram52_run0Rows.map Grid.ofRows
private theorem box11133_12_gram52_run0_eq : (box11133_12_gram51_left.bind (run row11133Orientation.signs 32 0xa276a2b5b2a5b2a472a4a67442a3b4837263b243b4a274a2b3a2a342321032bab398a2b5b2a5b943b2432170b398a2b5b2a5a26372634263b943b243b34272613210b398b9a7a397b2a56194a9648493a263a6439143b7422170a397b2a5a964976493647463a263726342637063a6436043)) = box11133_12_gram52_run0 := by decide +kernel

private def box11133_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram52_run0.bind (run row11133Orientation.signs 25 0xa276a2b5b2a5b2a472a4a67442a3b4837263b243b4a274a2b3a2a342321032bab398a2b5b2a5b943b2432170b398a2b5b2a5))).map Grid.toRows)
private def box11133_12_gram52_run32 : Option (Grid 12) := box11133_12_gram52_run32Rows.map Grid.ofRows
private theorem box11133_12_gram52_run32_eq : (box11133_12_gram52_run0.bind (run row11133Orientation.signs 25 0xa276a2b5b2a5b2a472a4a67442a3b4837263b243b4a274a2b3a2a342321032bab398a2b5b2a5b943b2432170b398a2b5b2a5)) = box11133_12_gram52_run32 := by decide +kernel

private theorem box11133_12_gram52_run : box11133_12_gram51_left.bind (run row11133Orientation.signs 57 0xa276a2b5b2a5b2a472a4a67442a3b4837263b243b4a274a2b3a2a342321032bab398a2b5b2a5b943b2432170b398a2b5b2a5a26372634263b943b243b34272613210b398b9a7a397b2a56194a9648493a263a6439143b7422170a397b2a5a964976493647463a263726342637063a6436043) = box11133_12_gram52_run32 :=
  run_from_eq row11133Orientation.signs 32 25 0xa276a2b5b2a5b2a472a4a67442a3b4837263b243b4a274a2b3a2a342321032bab398a2b5b2a5b943b2432170b398a2b5b2a5a26372634263b943b243b34272613210b398b9a7a397b2a56194a9648493a263a6439143b7422170a397b2a5a964976493647463a263726342637063a6436043 box11133_12_gram52_run0_eq (box11133_12_gram52_run32_eq)

def box11133_12_gram52 : Tree 12 := .close 57 0xa276a2b5b2a5b2a472a4a67442a3b4837263b243b4a274a2b3a2a342321032bab398a2b5b2a5b943b2432170b398a2b5b2a5a26372634263b943b243b34272613210b398b9a7a397b2a56194a9648493a263a6439143b7422170a397b2a5a964976493647463a263726342637063a6436043
private theorem box11133_12_gram52_checked : box11133_12_gram52.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box11133_12_gram52_run (by decide +kernel)

private def box11133_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram51_right.bind (run row11133Orientation.signs 32 0x764374a2a2b5b2a57263b2433210b398b9a7a2b5a964a643b243b7422130b398b9a7a397b2a5a964a2637263a643b742a397b2a59764936432647463a26372634263))).map Grid.toRows)
private def box11133_12_gram53_run0 : Option (Grid 12) := box11133_12_gram53_run0Rows.map Grid.ofRows
private theorem box11133_12_gram53_run0_eq : (box11133_12_gram51_right.bind (run row11133Orientation.signs 32 0x764374a2a2b5b2a57263b2433210b398b9a7a2b5a964a643b243b7422130b398b9a7a397b2a5a964a2637263a643b742a397b2a59764936432647463a26372634263)) = box11133_12_gram53_run0 := by decide +kernel

private def box11133_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram53_run0.bind (run row11133Orientation.signs 1 0x7643))).map Grid.toRows)
private def box11133_12_gram53_run32 : Option (Grid 12) := box11133_12_gram53_run32Rows.map Grid.ofRows
private theorem box11133_12_gram53_run32_eq : (box11133_12_gram53_run0.bind (run row11133Orientation.signs 1 0x7643)) = box11133_12_gram53_run32 := by decide +kernel

private theorem box11133_12_gram53_run : box11133_12_gram51_right.bind (run row11133Orientation.signs 33 0x764374a2a2b5b2a57263b2433210b398b9a7a2b5a964a643b243b7422130b398b9a7a397b2a5a964a2637263a643b742a397b2a59764936432647463a26372634263) = box11133_12_gram53_run32 :=
  run_from_eq row11133Orientation.signs 32 1 0x764374a2a2b5b2a57263b2433210b398b9a7a2b5a964a643b243b7422130b398b9a7a397b2a5a964a2637263a643b742a397b2a59764936432647463a26372634263 box11133_12_gram53_run0_eq (box11133_12_gram53_run32_eq)

def box11133_12_gram53 : Tree 12 := .close 33 0x764374a2a2b5b2a57263b2433210b398b9a7a2b5a964a643b243b7422130b398b9a7a397b2a5a964a2637263a643b742a397b2a59764936432647463a26372634263
private theorem box11133_12_gram53_checked : box11133_12_gram53.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram53_run (by decide +kernel)

def box11133_12_gram51 : Tree 12 := .split 17 0x3210213032102130321021303210a397a964a6432130a39797649364326474634031 3 6 (119176413350941) box11133_12_gram52 box11133_12_gram53
private theorem box11133_12_gram51_checked : box11133_12_gram51.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram51_run box11133_12_gram51_left_eq box11133_12_gram51_right_eq box11133_12_gram52_checked box11133_12_gram53_checked

private def box11133_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram50_right.bind (run row11133Orientation.signs 21 0x5273726353626342653232404230532065a753a7a397509797649364326474637063a643904360434031))).map Grid.toRows)
private def box11133_12_gram54_run0 : Option (Grid 12) := box11133_12_gram54_run0Rows.map Grid.ofRows
private theorem box11133_12_gram54_run0_eq : (box11133_12_gram50_right.bind (run row11133Orientation.signs 21 0x5273726353626342653232404230532065a753a7a397509797649364326474637063a643904360434031)) = box11133_12_gram54_run0 := by decide +kernel

private theorem box11133_12_gram54_run : box11133_12_gram50_right.bind (run row11133Orientation.signs 21 0x5273726353626342653232404230532065a753a7a397509797649364326474637063a643904360434031) = box11133_12_gram54_run0 :=
  box11133_12_gram54_run0_eq

def box11133_12_gram54 : Tree 12 := .close 21 0x5273726353626342653232404230532065a753a7a397509797649364326474637063a643904360434031
private theorem box11133_12_gram54_checked : box11133_12_gram54.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram54_run (by decide +kernel)

def box11133_12_gram50 : Tree 12 := .split 2 0x74327263 3 4 (38481550454979) box11133_12_gram51 box11133_12_gram54
private theorem box11133_12_gram50_checked : box11133_12_gram50.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram50_run box11133_12_gram50_left_eq box11133_12_gram50_right_eq box11133_12_gram51_checked box11133_12_gram54_checked

private def box11133_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram49_right.bind (run row11133Orientation.signs 32 0x517071305130532053763275657370637253537250626052653253205120537660737263507270526532536150215320321050977263706365435172907251427132603221305320321050977263426370636032213032109043213093643264))).map Grid.toRows)
private def box11133_12_gram55_run0 : Option (Grid 12) := box11133_12_gram55_run0Rows.map Grid.ofRows
private theorem box11133_12_gram55_run0_eq : (box11133_12_gram49_right.bind (run row11133Orientation.signs 32 0x517071305130532053763275657370637253537250626052653253205120537660737263507270526532536150215320321050977263706365435172907251427132603221305320321050977263426370636032213032109043213093643264)) = box11133_12_gram55_run0 := by decide +kernel

private def box11133_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram55_run0.bind (run row11133Orientation.signs 16 0x5170713051305320537632756573706372535372506260526532532051205376))).map Grid.toRows)
private def box11133_12_gram55_run32 : Option (Grid 12) := box11133_12_gram55_run32Rows.map Grid.ofRows
private theorem box11133_12_gram55_run32_eq : (box11133_12_gram55_run0.bind (run row11133Orientation.signs 16 0x5170713051305320537632756573706372535372506260526532532051205376)) = box11133_12_gram55_run32 := by decide +kernel

private theorem box11133_12_gram55_run : box11133_12_gram49_right.bind (run row11133Orientation.signs 48 0x517071305130532053763275657370637253537250626052653253205120537660737263507270526532536150215320321050977263706365435172907251427132603221305320321050977263426370636032213032109043213093643264) = box11133_12_gram55_run32 :=
  run_from_eq row11133Orientation.signs 32 16 0x517071305130532053763275657370637253537250626052653253205120537660737263507270526532536150215320321050977263706365435172907251427132603221305320321050977263426370636032213032109043213093643264 box11133_12_gram55_run0_eq (box11133_12_gram55_run32_eq)

def box11133_12_gram55 : Tree 12 := .close 48 0x517071305130532053763275657370637253537250626052653253205120537660737263507270526532536150215320321050977263706365435172907251427132603221305320321050977263426370636032213032109043213093643264
private theorem box11133_12_gram55_checked : box11133_12_gram55.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram55_run (by decide +kernel)

def box11133_12_gram49 : Tree 12 := .split 6 0x956232109243213032644031 3 6 (125623041823869) box11133_12_gram50 box11133_12_gram55
private theorem box11133_12_gram49_checked : box11133_12_gram49.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram49_run box11133_12_gram49_left_eq box11133_12_gram49_right_eq box11133_12_gram50_checked box11133_12_gram55_checked

private def box11133_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram48_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_12_gram56_run0 : Option (Grid 12) := box11133_12_gram56_run0Rows.map Grid.ofRows
private theorem box11133_12_gram56_run0_eq : (box11133_12_gram48_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_12_gram56_run0 := by decide +kernel

private theorem box11133_12_gram56_run : box11133_12_gram48_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_12_gram56_run0 :=
  box11133_12_gram56_run0_eq

def box11133_12_gram56 : Tree 12 := .close 3 0x432032644031
private theorem box11133_12_gram56_checked : box11133_12_gram56.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram56_run (by decide +kernel)

def box11133_12_gram48 : Tree 12 := .split 0 0x0 3 4 (50374939425501) box11133_12_gram49 box11133_12_gram56
private theorem box11133_12_gram48_checked : box11133_12_gram48.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram48_run box11133_12_gram48_left_eq box11133_12_gram48_right_eq box11133_12_gram49_checked box11133_12_gram56_checked

private def box11133_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram47_right.bind (run row11133Orientation.signs 32 0x7521517021303210507670838763726370635142653271325132603221305320321053a7a397509742868694639493643264726370639043658290625062603292418241823180314031432121303210849693643264608384639163816321638631))).map Grid.toRows)
private def box11133_12_gram57_run0 : Option (Grid 12) := box11133_12_gram57_run0Rows.map Grid.ofRows
private theorem box11133_12_gram57_run0_eq : (box11133_12_gram47_right.bind (run row11133Orientation.signs 32 0x7521517021303210507670838763726370635142653271325132603221305320321053a7a397509742868694639493643264726370639043658290625062603292418241823180314031432121303210849693643264608384639163816321638631)) = box11133_12_gram57_run0 := by decide +kernel

private def box11133_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram57_run0.bind (run row11133Orientation.signs 17 0x75215170213032105076708387637263706351426532713251326032213053203210))).map Grid.toRows)
private def box11133_12_gram57_run32 : Option (Grid 12) := box11133_12_gram57_run32Rows.map Grid.ofRows
private theorem box11133_12_gram57_run32_eq : (box11133_12_gram57_run0.bind (run row11133Orientation.signs 17 0x75215170213032105076708387637263706351426532713251326032213053203210)) = box11133_12_gram57_run32 := by decide +kernel

private theorem box11133_12_gram57_run : box11133_12_gram47_right.bind (run row11133Orientation.signs 49 0x7521517021303210507670838763726370635142653271325132603221305320321053a7a397509742868694639493643264726370639043658290625062603292418241823180314031432121303210849693643264608384639163816321638631) = box11133_12_gram57_run32 :=
  run_from_eq row11133Orientation.signs 32 17 0x7521517021303210507670838763726370635142653271325132603221305320321053a7a397509742868694639493643264726370639043658290625062603292418241823180314031432121303210849693643264608384639163816321638631 box11133_12_gram57_run0_eq (box11133_12_gram57_run32_eq)

def box11133_12_gram57 : Tree 12 := .close 49 0x7521517021303210507670838763726370635142653271325132603221305320321053a7a397509742868694639493643264726370639043658290625062603292418241823180314031432121303210849693643264608384639163816321638631
private theorem box11133_12_gram57_checked : box11133_12_gram57.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram57_run (by decide +kernel)

def box11133_12_gram47 : Tree 12 := .split 9 0x321021303210213032109083639493643264 3 6 (138516298769725) box11133_12_gram48 box11133_12_gram57
private theorem box11133_12_gram47_checked : box11133_12_gram47.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram47_run box11133_12_gram47_left_eq box11133_12_gram47_right_eq box11133_12_gram48_checked box11133_12_gram57_checked

private def box11133_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram46_right.bind (run row11133Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11133_12_gram58_run0 : Option (Grid 12) := box11133_12_gram58_run0Rows.map Grid.ofRows
private theorem box11133_12_gram58_run0_eq : (box11133_12_gram46_right.bind (run row11133Orientation.signs 2 0x31203264)) = box11133_12_gram58_run0 := by decide +kernel

private theorem box11133_12_gram58_run : box11133_12_gram46_right.bind (run row11133Orientation.signs 2 0x31203264) = box11133_12_gram58_run0 :=
  box11133_12_gram58_run0_eq

def box11133_12_gram58 : Tree 12 := .close 2 0x31203264
private theorem box11133_12_gram58_checked : box11133_12_gram58.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram58_run (by decide +kernel)

def box11133_12_gram46 : Tree 12 := .split 2 0xa3424361 3 4 (74161717366544) box11133_12_gram47 box11133_12_gram58
theorem box11133_12_gram46_checked : box11133_12_gram46.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_12_gram46_run box11133_12_gram46_left_eq box11133_12_gram46_right_eq box11133_12_gram47_checked box11133_12_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
