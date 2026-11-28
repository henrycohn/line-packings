module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram640_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_17_gram641_run0 : Option (Grid 12) := box12112_17_gram641_run0Rows.map Grid.ofRows
private theorem box12112_17_gram641_run0_eq : (box12112_17_gram640_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_17_gram641_run0 := by decide +kernel

private theorem box12112_17_gram641_run : box12112_17_gram640_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_17_gram641_run0 :=
  box12112_17_gram641_run0_eq

private def box12112_17_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram641_run0 0 0 2 8 (-68858685215995) false).map Grid.toRows)
private def box12112_17_gram641_left : Option (Grid 12) := box12112_17_gram641_leftRows.map Grid.ofRows
private theorem box12112_17_gram641_left_eq : splitChild? row12112Orientation.signs box12112_17_gram641_run0 0 0 2 8 (-68858685215995) false = box12112_17_gram641_left := by decide +kernel

private def box12112_17_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram641_run0 0 0 2 8 (-68858685215995) true).map Grid.toRows)
private def box12112_17_gram641_right : Option (Grid 12) := box12112_17_gram641_rightRows.map Grid.ofRows
private theorem box12112_17_gram641_right_eq : splitChild? row12112Orientation.signs box12112_17_gram641_run0 0 0 2 8 (-68858685215995) true = box12112_17_gram641_right := by decide +kernel

private theorem box12112_17_gram642_run : box12112_17_gram641_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram641_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram641_left

private def box12112_17_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram641_left 0 0 2 3 (55229946933649) false).map Grid.toRows)
private def box12112_17_gram642_left : Option (Grid 12) := box12112_17_gram642_leftRows.map Grid.ofRows
private theorem box12112_17_gram642_left_eq : splitChild? row12112Orientation.signs box12112_17_gram641_left 0 0 2 3 (55229946933649) false = box12112_17_gram642_left := by decide +kernel

private def box12112_17_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram641_left 0 0 2 3 (55229946933649) true).map Grid.toRows)
private def box12112_17_gram642_right : Option (Grid 12) := box12112_17_gram642_rightRows.map Grid.ofRows
private theorem box12112_17_gram642_right_eq : splitChild? row12112Orientation.signs box12112_17_gram641_left 0 0 2 3 (55229946933649) true = box12112_17_gram642_right := by decide +kernel

private def box12112_17_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram642_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_17_gram643_run0 : Option (Grid 12) := box12112_17_gram643_run0Rows.map Grid.ofRows
private theorem box12112_17_gram643_run0_eq : (box12112_17_gram642_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_17_gram643_run0 := by decide +kernel

private theorem box12112_17_gram643_run : box12112_17_gram642_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_17_gram643_run0 :=
  box12112_17_gram643_run0_eq

private def box12112_17_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram643_run0 0 0 3 6 (40188086196931) false).map Grid.toRows)
private def box12112_17_gram643_left : Option (Grid 12) := box12112_17_gram643_leftRows.map Grid.ofRows
private theorem box12112_17_gram643_left_eq : splitChild? row12112Orientation.signs box12112_17_gram643_run0 0 0 3 6 (40188086196931) false = box12112_17_gram643_left := by decide +kernel

private def box12112_17_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram643_run0 0 0 3 6 (40188086196931) true).map Grid.toRows)
private def box12112_17_gram643_right : Option (Grid 12) := box12112_17_gram643_rightRows.map Grid.ofRows
private theorem box12112_17_gram643_right_eq : splitChild? row12112Orientation.signs box12112_17_gram643_run0 0 0 3 6 (40188086196931) true = box12112_17_gram643_right := by decide +kernel

private def box12112_17_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram643_left.bind (run row12112Orientation.signs 28 0xb18771b6b1a57183b873b863b56381636532b132813261325132b130213053863286b376b276768372838263b06363826082516286326132))).map Grid.toRows)
private def box12112_17_gram644_run0 : Option (Grid 12) := box12112_17_gram644_run0Rows.map Grid.ofRows
private theorem box12112_17_gram644_run0_eq : (box12112_17_gram643_left.bind (run row12112Orientation.signs 28 0xb18771b6b1a57183b873b863b56381636532b132813261325132b130213053863286b376b276768372838263b06363826082516286326132)) = box12112_17_gram644_run0 := by decide +kernel

private theorem box12112_17_gram644_run : box12112_17_gram643_left.bind (run row12112Orientation.signs 28 0xb18771b6b1a57183b873b863b56381636532b132813261325132b130213053863286b376b276768372838263b06363826082516286326132) = box12112_17_gram644_run0 :=
  box12112_17_gram644_run0_eq

def box12112_17_gram644 : Tree 12 := .close 28 0xb18771b6b1a57183b873b863b56381636532b132813261325132b130213053863286b376b276768372838263b06363826082516286326132
private theorem box12112_17_gram644_checked : box12112_17_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram643_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram644_run (by decide +kernel)

private def box12112_17_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram643_right.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_17_gram645_run0 : Option (Grid 12) := box12112_17_gram645_run0Rows.map Grid.ofRows
private theorem box12112_17_gram645_run0_eq : (box12112_17_gram643_right.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_17_gram645_run0 := by decide +kernel

private theorem box12112_17_gram645_run : box12112_17_gram643_right.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_17_gram645_run0 :=
  box12112_17_gram645_run0_eq

def box12112_17_gram645 : Tree 12 := .close 3 0x865286326532
private theorem box12112_17_gram645_checked : box12112_17_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram643_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram645_run (by decide +kernel)

def box12112_17_gram643 : Tree 12 := .split 3 0x865265322130 3 6 (40188086196931) box12112_17_gram644 box12112_17_gram645
private theorem box12112_17_gram643_checked : box12112_17_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram642_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram643_run box12112_17_gram643_left_eq box12112_17_gram643_right_eq box12112_17_gram644_checked box12112_17_gram645_checked

private def box12112_17_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram642_right.bind (run row12112Orientation.signs 2 0x65322130))).map Grid.toRows)
private def box12112_17_gram646_run0 : Option (Grid 12) := box12112_17_gram646_run0Rows.map Grid.ofRows
private theorem box12112_17_gram646_run0_eq : (box12112_17_gram642_right.bind (run row12112Orientation.signs 2 0x65322130)) = box12112_17_gram646_run0 := by decide +kernel

private theorem box12112_17_gram646_run : box12112_17_gram642_right.bind (run row12112Orientation.signs 2 0x65322130) = box12112_17_gram646_run0 :=
  box12112_17_gram646_run0_eq

private def box12112_17_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram646_run0 0 0 3 6 (40188086196931) false).map Grid.toRows)
private def box12112_17_gram646_left : Option (Grid 12) := box12112_17_gram646_leftRows.map Grid.ofRows
private theorem box12112_17_gram646_left_eq : splitChild? row12112Orientation.signs box12112_17_gram646_run0 0 0 3 6 (40188086196931) false = box12112_17_gram646_left := by decide +kernel

private def box12112_17_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram646_run0 0 0 3 6 (40188086196931) true).map Grid.toRows)
private def box12112_17_gram646_right : Option (Grid 12) := box12112_17_gram646_rightRows.map Grid.ofRows
private theorem box12112_17_gram646_right_eq : splitChild? row12112Orientation.signs box12112_17_gram646_run0 0 0 3 6 (40188086196931) true = box12112_17_gram646_right := by decide +kernel

private def box12112_17_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram646_left.bind (run row12112Orientation.signs 2 0x51626132))).map Grid.toRows)
private def box12112_17_gram647_run0 : Option (Grid 12) := box12112_17_gram647_run0Rows.map Grid.ofRows
private theorem box12112_17_gram647_run0_eq : (box12112_17_gram646_left.bind (run row12112Orientation.signs 2 0x51626132)) = box12112_17_gram647_run0 := by decide +kernel

private theorem box12112_17_gram647_run : box12112_17_gram646_left.bind (run row12112Orientation.signs 2 0x51626132) = box12112_17_gram647_run0 :=
  box12112_17_gram647_run0_eq

private def box12112_17_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram647_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram647_left : Option (Grid 12) := box12112_17_gram647_leftRows.map Grid.ofRows
private theorem box12112_17_gram647_left_eq : splitChild? row12112Orientation.signs box12112_17_gram647_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram647_left := by decide +kernel

private def box12112_17_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram647_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram647_right : Option (Grid 12) := box12112_17_gram647_rightRows.map Grid.ofRows
private theorem box12112_17_gram647_right_eq : splitChild? row12112Orientation.signs box12112_17_gram647_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram647_right := by decide +kernel

private theorem box12112_17_gram648_run : box12112_17_gram647_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram647_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram647_left

private def box12112_17_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram647_left 0 0 2 3 (71457931306628) false).map Grid.toRows)
private def box12112_17_gram648_left : Option (Grid 12) := box12112_17_gram648_leftRows.map Grid.ofRows
private theorem box12112_17_gram648_left_eq : splitChild? row12112Orientation.signs box12112_17_gram647_left 0 0 2 3 (71457931306628) false = box12112_17_gram648_left := by decide +kernel

private def box12112_17_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram647_left 0 0 2 3 (71457931306628) true).map Grid.toRows)
private def box12112_17_gram648_right : Option (Grid 12) := box12112_17_gram648_rightRows.map Grid.ofRows
private theorem box12112_17_gram648_right_eq : splitChild? row12112Orientation.signs box12112_17_gram647_left 0 0 2 3 (71457931306628) true = box12112_17_gram648_right := by decide +kernel

private def box12112_17_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram648_left.bind (run row12112Orientation.signs 32 0x42314321421042a543b25461425140316480431051baa2b842a5b1a5b873b56343b2a1526532b1325132403151baa2b8b3875386a8b542a5b1a5b873b563b26343b2a152b8326532b13251324251a2b8b387549695865386a8b5b1a5b873b563b263a152b832a2b8b387a8b5b873b563b263b83265325132b3875386b873b263b372b832b263b372b263b372b27676837283726380638632768386526532613260322130))).map Grid.toRows)
private def box12112_17_gram649_run0 : Option (Grid 12) := box12112_17_gram649_run0Rows.map Grid.ofRows
private theorem box12112_17_gram649_run0_eq : (box12112_17_gram648_left.bind (run row12112Orientation.signs 32 0x42314321421042a543b25461425140316480431051baa2b842a5b1a5b873b56343b2a1526532b1325132403151baa2b8b3875386a8b542a5b1a5b873b563b26343b2a152b8326532b13251324251a2b8b387549695865386a8b5b1a5b873b563b263a152b832a2b8b387a8b5b873b563b263b83265325132b3875386b873b263b372b832b263b372b263b372b27676837283726380638632768386526532613260322130)) = box12112_17_gram649_run0 := by decide +kernel

private def box12112_17_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram649_run0.bind (run row12112Orientation.signs 32 0x42314321421042a543b25461425140316480431051baa2b842a5b1a5b873b56343b2a1526532b1325132403151baa2b8b3875386a8b542a5b1a5b873b563b26343b2a152b8326532b13251324251a2b8b387549695865386a8b5b1a5b873b563b263a152))).map Grid.toRows)
private def box12112_17_gram649_run32 : Option (Grid 12) := box12112_17_gram649_run32Rows.map Grid.ofRows
private theorem box12112_17_gram649_run32_eq : (box12112_17_gram649_run0.bind (run row12112Orientation.signs 32 0x42314321421042a543b25461425140316480431051baa2b842a5b1a5b873b56343b2a1526532b1325132403151baa2b8b3875386a8b542a5b1a5b873b563b26343b2a152b8326532b13251324251a2b8b387549695865386a8b5b1a5b873b563b263a152)) = box12112_17_gram649_run32 := by decide +kernel

private def box12112_17_gram649_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram649_run32.bind (run row12112Orientation.signs 18 0x42314321421042a543b25461425140316480431051baa2b842a5b1a5b873b56343b2a152))).map Grid.toRows)
private def box12112_17_gram649_run64 : Option (Grid 12) := box12112_17_gram649_run64Rows.map Grid.ofRows
private theorem box12112_17_gram649_run64_eq : (box12112_17_gram649_run32.bind (run row12112Orientation.signs 18 0x42314321421042a543b25461425140316480431051baa2b842a5b1a5b873b56343b2a152)) = box12112_17_gram649_run64 := by decide +kernel

private theorem box12112_17_gram649_run : box12112_17_gram648_left.bind (run row12112Orientation.signs 82 0x42314321421042a543b25461425140316480431051baa2b842a5b1a5b873b56343b2a1526532b1325132403151baa2b8b3875386a8b542a5b1a5b873b563b26343b2a152b8326532b13251324251a2b8b387549695865386a8b5b1a5b873b563b263a152b832a2b8b387a8b5b873b563b263b83265325132b3875386b873b263b372b832b263b372b263b372b27676837283726380638632768386526532613260322130) = box12112_17_gram649_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0x42314321421042a543b25461425140316480431051baa2b842a5b1a5b873b56343b2a1526532b1325132403151baa2b8b3875386a8b542a5b1a5b873b563b26343b2a152b8326532b13251324251a2b8b387549695865386a8b5b1a5b873b563b263a152b832a2b8b387a8b5b873b563b263b83265325132b3875386b873b263b372b832b263b372b263b372b27676837283726380638632768386526532613260322130 box12112_17_gram649_run0_eq (run_from_eq row12112Orientation.signs 32 18 0x42314321421042a543b25461425140316480431051baa2b842a5b1a5b873b56343b2a1526532b1325132403151baa2b8b3875386a8b542a5b1a5b873b563b26343b2a152b8326532b13251324251a2b8b387549695865386a8b5b1a5b873b563b263a152 box12112_17_gram649_run32_eq (box12112_17_gram649_run64_eq))

def box12112_17_gram649 : Tree 12 := .close 82 0x42314321421042a543b25461425140316480431051baa2b842a5b1a5b873b56343b2a1526532b1325132403151baa2b8b3875386a8b542a5b1a5b873b563b26343b2a152b8326532b13251324251a2b8b387549695865386a8b5b1a5b873b563b263a152b832a2b8b387a8b5b873b563b263b83265325132b3875386b873b263b372b832b263b372b263b372b27676837283726380638632768386526532613260322130
private theorem box12112_17_gram649_checked : box12112_17_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram648_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram649_run (by decide +kernel)

private def box12112_17_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram648_right.bind (run row12112Orientation.signs 6 0x92717283b162865251322130))).map Grid.toRows)
private def box12112_17_gram650_run0 : Option (Grid 12) := box12112_17_gram650_run0Rows.map Grid.ofRows
private theorem box12112_17_gram650_run0_eq : (box12112_17_gram648_right.bind (run row12112Orientation.signs 6 0x92717283b162865251322130)) = box12112_17_gram650_run0 := by decide +kernel

private theorem box12112_17_gram650_run : box12112_17_gram648_right.bind (run row12112Orientation.signs 6 0x92717283b162865251322130) = box12112_17_gram650_run0 :=
  box12112_17_gram650_run0_eq

private def box12112_17_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram650_run0 0 0 3 6 (28264891903790) false).map Grid.toRows)
private def box12112_17_gram650_left : Option (Grid 12) := box12112_17_gram650_leftRows.map Grid.ofRows
private theorem box12112_17_gram650_left_eq : splitChild? row12112Orientation.signs box12112_17_gram650_run0 0 0 3 6 (28264891903790) false = box12112_17_gram650_left := by decide +kernel

private def box12112_17_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram650_run0 0 0 3 6 (28264891903790) true).map Grid.toRows)
private def box12112_17_gram650_right : Option (Grid 12) := box12112_17_gram650_rightRows.map Grid.ofRows
private theorem box12112_17_gram650_right_eq : splitChild? row12112Orientation.signs box12112_17_gram650_run0 0 0 3 6 (28264891903790) true = box12112_17_gram650_right := by decide +kernel

private def box12112_17_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram650_left.bind (run row12112Orientation.signs 3 0x906261326032))).map Grid.toRows)
private def box12112_17_gram651_run0 : Option (Grid 12) := box12112_17_gram651_run0Rows.map Grid.ofRows
private theorem box12112_17_gram651_run0_eq : (box12112_17_gram650_left.bind (run row12112Orientation.signs 3 0x906261326032)) = box12112_17_gram651_run0 := by decide +kernel

private theorem box12112_17_gram651_run : box12112_17_gram650_left.bind (run row12112Orientation.signs 3 0x906261326032) = box12112_17_gram651_run0 :=
  box12112_17_gram651_run0_eq

private def box12112_17_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram651_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram651_left : Option (Grid 12) := box12112_17_gram651_leftRows.map Grid.ofRows
private theorem box12112_17_gram651_left_eq : splitChild? row12112Orientation.signs box12112_17_gram651_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram651_left := by decide +kernel

private def box12112_17_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram651_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram651_right : Option (Grid 12) := box12112_17_gram651_rightRows.map Grid.ofRows
private theorem box12112_17_gram651_right_eq : splitChild? row12112Orientation.signs box12112_17_gram651_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram651_right := by decide +kernel

private def box12112_17_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram651_left.bind (run row12112Orientation.signs 11 0x86909071728591837063936275217683728386328132))).map Grid.toRows)
private def box12112_17_gram652_run0 : Option (Grid 12) := box12112_17_gram652_run0Rows.map Grid.ofRows
private theorem box12112_17_gram652_run0_eq : (box12112_17_gram651_left.bind (run row12112Orientation.signs 11 0x86909071728591837063936275217683728386328132)) = box12112_17_gram652_run0 := by decide +kernel

private theorem box12112_17_gram652_run : box12112_17_gram651_left.bind (run row12112Orientation.signs 11 0x86909071728591837063936275217683728386328132) = box12112_17_gram652_run0 :=
  box12112_17_gram652_run0_eq

private def box12112_17_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram652_run0 0 0 2 3 (79571923493118) false).map Grid.toRows)
private def box12112_17_gram652_left : Option (Grid 12) := box12112_17_gram652_leftRows.map Grid.ofRows
private theorem box12112_17_gram652_left_eq : splitChild? row12112Orientation.signs box12112_17_gram652_run0 0 0 2 3 (79571923493118) false = box12112_17_gram652_left := by decide +kernel

private def box12112_17_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram652_run0 0 0 2 3 (79571923493118) true).map Grid.toRows)
private def box12112_17_gram652_right : Option (Grid 12) := box12112_17_gram652_rightRows.map Grid.ofRows
private theorem box12112_17_gram652_right_eq : splitChild? row12112Orientation.signs box12112_17_gram652_run0 0 0 2 3 (79571923493118) true = box12112_17_gram652_right := by decide +kernel

private def box12112_17_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram652_left.bind (run row12112Orientation.signs 16 0xb1a5a1949183b563b372b17293626532713251329271b2767683728353828632))).map Grid.toRows)
private def box12112_17_gram653_run0 : Option (Grid 12) := box12112_17_gram653_run0Rows.map Grid.ofRows
private theorem box12112_17_gram653_run0_eq : (box12112_17_gram652_left.bind (run row12112Orientation.signs 16 0xb1a5a1949183b563b372b17293626532713251329271b2767683728353828632)) = box12112_17_gram653_run0 := by decide +kernel

private theorem box12112_17_gram653_run : box12112_17_gram652_left.bind (run row12112Orientation.signs 16 0xb1a5a1949183b563b372b17293626532713251329271b2767683728353828632) = box12112_17_gram653_run0 :=
  box12112_17_gram653_run0_eq

def box12112_17_gram653 : Tree 12 := .close 16 0xb1a5a1949183b563b372b17293626532713251329271b2767683728353828632
private theorem box12112_17_gram653_checked : box12112_17_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram652_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram653_run (by decide +kernel)

private def box12112_17_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram652_right.bind (run row12112Orientation.signs 13 0x6194643043214391421091839362815281326132603292712130))).map Grid.toRows)
private def box12112_17_gram654_run0 : Option (Grid 12) := box12112_17_gram654_run0Rows.map Grid.ofRows
private theorem box12112_17_gram654_run0_eq : (box12112_17_gram652_right.bind (run row12112Orientation.signs 13 0x6194643043214391421091839362815281326132603292712130)) = box12112_17_gram654_run0 := by decide +kernel

private theorem box12112_17_gram654_run : box12112_17_gram652_right.bind (run row12112Orientation.signs 13 0x6194643043214391421091839362815281326132603292712130) = box12112_17_gram654_run0 :=
  box12112_17_gram654_run0_eq

def box12112_17_gram654 : Tree 12 := .close 13 0x6194643043214391421091839362815281326132603292712130
private theorem box12112_17_gram654_checked : box12112_17_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram652_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram654_run (by decide +kernel)

def box12112_17_gram652 : Tree 12 := .split 11 0x86909071728591837063936275217683728386328132 2 3 (79571923493118) box12112_17_gram653 box12112_17_gram654
private theorem box12112_17_gram652_checked : box12112_17_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram651_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram652_run box12112_17_gram652_left_eq box12112_17_gram652_right_eq box12112_17_gram653_checked box12112_17_gram654_checked

private def box12112_17_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram651_right.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152b1325461a25151baa2b8b387a8b5b1a5b873b563b263b372a152a2b1b821b321b1a5b563b263b372b172b263b372b276a19476837283718372636582918251828632653281327683538286528152))).map Grid.toRows)
private def box12112_17_gram655_run0 : Option (Grid 12) := box12112_17_gram655_run0Rows.map Grid.ofRows
private theorem box12112_17_gram655_run0_eq : (box12112_17_gram651_right.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152b1325461a25151baa2b8b387a8b5b1a5b873b563b263b372a152a2b1b821b321b1a5b563b263b372b172b263b372b276a19476837283718372636582918251828632653281327683538286528152)) = box12112_17_gram655_run0 := by decide +kernel

private def box12112_17_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram655_run0.bind (run row12112Orientation.signs 11 0xa154a1b2b1a2a152b1325461a25151baa2b8b387a8b5))).map Grid.toRows)
private def box12112_17_gram655_run32 : Option (Grid 12) := box12112_17_gram655_run32Rows.map Grid.ofRows
private theorem box12112_17_gram655_run32_eq : (box12112_17_gram655_run0.bind (run row12112Orientation.signs 11 0xa154a1b2b1a2a152b1325461a25151baa2b8b387a8b5)) = box12112_17_gram655_run32 := by decide +kernel

private theorem box12112_17_gram655_run : box12112_17_gram651_right.bind (run row12112Orientation.signs 43 0xa154a1b2b1a2a152b1325461a25151baa2b8b387a8b5b1a5b873b563b263b372a152a2b1b821b321b1a5b563b263b372b172b263b372b276a19476837283718372636582918251828632653281327683538286528152) = box12112_17_gram655_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xa154a1b2b1a2a152b1325461a25151baa2b8b387a8b5b1a5b873b563b263b372a152a2b1b821b321b1a5b563b263b372b172b263b372b276a19476837283718372636582918251828632653281327683538286528152 box12112_17_gram655_run0_eq (box12112_17_gram655_run32_eq)

def box12112_17_gram655 : Tree 12 := .close 43 0xa154a1b2b1a2a152b1325461a25151baa2b8b387a8b5b1a5b873b563b263b372a152a2b1b821b321b1a5b563b263b372b172b263b372b276a19476837283718372636582918251828632653281327683538286528152
private theorem box12112_17_gram655_checked : box12112_17_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram651_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram655_run (by decide +kernel)

def box12112_17_gram651 : Tree 12 := .split 3 0x906261326032 2 8 (-103422215487223) box12112_17_gram652 box12112_17_gram655
private theorem box12112_17_gram651_checked : box12112_17_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram650_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram651_run box12112_17_gram651_left_eq box12112_17_gram651_right_eq box12112_17_gram652_checked box12112_17_gram655_checked

private def box12112_17_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram650_right.bind (run row12112Orientation.signs 2 0x76836532))).map Grid.toRows)
private def box12112_17_gram656_run0 : Option (Grid 12) := box12112_17_gram656_run0Rows.map Grid.ofRows
private theorem box12112_17_gram656_run0_eq : (box12112_17_gram650_right.bind (run row12112Orientation.signs 2 0x76836532)) = box12112_17_gram656_run0 := by decide +kernel

private theorem box12112_17_gram656_run : box12112_17_gram650_right.bind (run row12112Orientation.signs 2 0x76836532) = box12112_17_gram656_run0 :=
  box12112_17_gram656_run0_eq

private def box12112_17_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram656_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram656_left : Option (Grid 12) := box12112_17_gram656_leftRows.map Grid.ofRows
private theorem box12112_17_gram656_left_eq : splitChild? row12112Orientation.signs box12112_17_gram656_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram656_left := by decide +kernel

private def box12112_17_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram656_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram656_right : Option (Grid 12) := box12112_17_gram656_rightRows.map Grid.ofRows
private theorem box12112_17_gram656_right_eq : splitChild? row12112Orientation.signs box12112_17_gram656_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram656_right := by decide +kernel

private def box12112_17_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram656_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_17_gram657_run0 : Option (Grid 12) := box12112_17_gram657_run0Rows.map Grid.ofRows
private theorem box12112_17_gram657_run0_eq : (box12112_17_gram656_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_17_gram657_run0 := by decide +kernel

private theorem box12112_17_gram657_run : box12112_17_gram656_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_17_gram657_run0 :=
  box12112_17_gram657_run0_eq

private def box12112_17_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram657_run0 0 0 2 3 (79571923493118) false).map Grid.toRows)
private def box12112_17_gram657_left : Option (Grid 12) := box12112_17_gram657_leftRows.map Grid.ofRows
private theorem box12112_17_gram657_left_eq : splitChild? row12112Orientation.signs box12112_17_gram657_run0 0 0 2 3 (79571923493118) false = box12112_17_gram657_left := by decide +kernel

private def box12112_17_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram657_run0 0 0 2 3 (79571923493118) true).map Grid.toRows)
private def box12112_17_gram657_right : Option (Grid 12) := box12112_17_gram657_rightRows.map Grid.ofRows
private theorem box12112_17_gram657_right_eq : splitChild? row12112Orientation.signs box12112_17_gram657_run0 0 0 2 3 (79571923493118) true = box12112_17_gram657_right := by decide +kernel

private def box12112_17_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram657_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325132a19472839183b26353829362813292712130))).map Grid.toRows)
private def box12112_17_gram658_run0 : Option (Grid 12) := box12112_17_gram658_run0Rows.map Grid.ofRows
private theorem box12112_17_gram658_run0_eq : (box12112_17_gram657_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325132a19472839183b26353829362813292712130)) = box12112_17_gram658_run0 := by decide +kernel

private theorem box12112_17_gram658_run : box12112_17_gram657_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325132a19472839183b26353829362813292712130) = box12112_17_gram658_run0 :=
  box12112_17_gram658_run0_eq

def box12112_17_gram658 : Tree 12 := .close 16 0xb1a5b563b372b172653271325132a19472839183b26353829362813292712130
private theorem box12112_17_gram658_checked : box12112_17_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram657_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram658_run (by decide +kernel)

private def box12112_17_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram657_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130))).map Grid.toRows)
private def box12112_17_gram659_run0 : Option (Grid 12) := box12112_17_gram659_run0Rows.map Grid.ofRows
private theorem box12112_17_gram659_run0_eq : (box12112_17_gram657_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130)) = box12112_17_gram659_run0 := by decide +kernel

private theorem box12112_17_gram659_run : box12112_17_gram657_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130) = box12112_17_gram659_run0 :=
  box12112_17_gram659_run0_eq

def box12112_17_gram659 : Tree 12 := .close 13 0x6194643040314321439142109183936281326132603292712130
private theorem box12112_17_gram659_checked : box12112_17_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram657_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram659_run (by decide +kernel)

def box12112_17_gram657 : Tree 12 := .split 3 0x728575217283 2 3 (79571923493118) box12112_17_gram658 box12112_17_gram659
private theorem box12112_17_gram657_checked : box12112_17_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram656_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram657_run box12112_17_gram657_left_eq box12112_17_gram657_right_eq box12112_17_gram658_checked box12112_17_gram659_checked

private def box12112_17_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram656_right.bind (run row12112Orientation.signs 29 0xb273b263b321b387b1a5b873b863b563b263b372b17265325386b263b372b276a194768372839182518286326532813272857563538286528152))).map Grid.toRows)
private def box12112_17_gram660_run0 : Option (Grid 12) := box12112_17_gram660_run0Rows.map Grid.ofRows
private theorem box12112_17_gram660_run0_eq : (box12112_17_gram656_right.bind (run row12112Orientation.signs 29 0xb273b263b321b387b1a5b873b863b563b263b372b17265325386b263b372b276a194768372839182518286326532813272857563538286528152)) = box12112_17_gram660_run0 := by decide +kernel

private theorem box12112_17_gram660_run : box12112_17_gram656_right.bind (run row12112Orientation.signs 29 0xb273b263b321b387b1a5b873b863b563b263b372b17265325386b263b372b276a194768372839182518286326532813272857563538286528152) = box12112_17_gram660_run0 :=
  box12112_17_gram660_run0_eq

def box12112_17_gram660 : Tree 12 := .close 29 0xb273b263b321b387b1a5b873b863b563b263b372b17265325386b263b372b276a194768372839182518286326532813272857563538286528152
private theorem box12112_17_gram660_checked : box12112_17_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram656_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram660_run (by decide +kernel)

def box12112_17_gram656 : Tree 12 := .split 2 0x76836532 2 8 (-103422215487223) box12112_17_gram657 box12112_17_gram660
private theorem box12112_17_gram656_checked : box12112_17_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram650_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram656_run box12112_17_gram656_left_eq box12112_17_gram656_right_eq box12112_17_gram657_checked box12112_17_gram660_checked

def box12112_17_gram650 : Tree 12 := .split 6 0x92717283b162865251322130 3 6 (28264891903790) box12112_17_gram651 box12112_17_gram656
private theorem box12112_17_gram650_checked : box12112_17_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram648_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram650_run box12112_17_gram650_left_eq box12112_17_gram650_right_eq box12112_17_gram651_checked box12112_17_gram656_checked

def box12112_17_gram648 : Tree 12 := .split 0 0x0 2 3 (71457931306628) box12112_17_gram649 box12112_17_gram650
private theorem box12112_17_gram648_checked : box12112_17_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram647_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram648_run box12112_17_gram648_left_eq box12112_17_gram648_right_eq box12112_17_gram649_checked box12112_17_gram650_checked

private def box12112_17_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram647_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_17_gram661_run0 : Option (Grid 12) := box12112_17_gram661_run0Rows.map Grid.ofRows
private theorem box12112_17_gram661_run0_eq : (box12112_17_gram647_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_17_gram661_run0 := by decide +kernel

private theorem box12112_17_gram661_run : box12112_17_gram647_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_17_gram661_run0 :=
  box12112_17_gram661_run0_eq

private def box12112_17_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram661_run0 0 0 2 3 (71457931306628) false).map Grid.toRows)
private def box12112_17_gram661_left : Option (Grid 12) := box12112_17_gram661_leftRows.map Grid.ofRows
private theorem box12112_17_gram661_left_eq : splitChild? row12112Orientation.signs box12112_17_gram661_run0 0 0 2 3 (71457931306628) false = box12112_17_gram661_left := by decide +kernel

private def box12112_17_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram661_run0 0 0 2 3 (71457931306628) true).map Grid.toRows)
private def box12112_17_gram661_right : Option (Grid 12) := box12112_17_gram661_rightRows.map Grid.ofRows
private theorem box12112_17_gram661_right_eq : splitChild? row12112Orientation.signs box12112_17_gram661_run0 0 0 2 3 (71457931306628) true = box12112_17_gram661_right := by decide +kernel

private def box12112_17_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram661_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_17_gram662_run0 : Option (Grid 12) := box12112_17_gram662_run0Rows.map Grid.ofRows
private theorem box12112_17_gram662_run0_eq : (box12112_17_gram661_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_17_gram662_run0 := by decide +kernel

private theorem box12112_17_gram662_run : box12112_17_gram661_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_17_gram662_run0 :=
  box12112_17_gram662_run0_eq

def box12112_17_gram662 : Tree 12 := .close 1 0x8632
private theorem box12112_17_gram662_checked : box12112_17_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram661_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram662_run (by decide +kernel)

private def box12112_17_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram661_right.bind (run row12112Orientation.signs 32 0x643242818461843143216430431042106082403143b24251b38754969586b873b863b26365325132b3875386b873b86365325386b37676838163618286326532813261322130))).map Grid.toRows)
private def box12112_17_gram663_run0 : Option (Grid 12) := box12112_17_gram663_run0Rows.map Grid.ofRows
private theorem box12112_17_gram663_run0_eq : (box12112_17_gram661_right.bind (run row12112Orientation.signs 32 0x643242818461843143216430431042106082403143b24251b38754969586b873b863b26365325132b3875386b873b86365325386b37676838163618286326532813261322130)) = box12112_17_gram663_run0 := by decide +kernel

private def box12112_17_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram663_run0.bind (run row12112Orientation.signs 3 0x643242818461))).map Grid.toRows)
private def box12112_17_gram663_run32 : Option (Grid 12) := box12112_17_gram663_run32Rows.map Grid.ofRows
private theorem box12112_17_gram663_run32_eq : (box12112_17_gram663_run0.bind (run row12112Orientation.signs 3 0x643242818461)) = box12112_17_gram663_run32 := by decide +kernel

private theorem box12112_17_gram663_run : box12112_17_gram661_right.bind (run row12112Orientation.signs 35 0x643242818461843143216430431042106082403143b24251b38754969586b873b863b26365325132b3875386b873b86365325386b37676838163618286326532813261322130) = box12112_17_gram663_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x643242818461843143216430431042106082403143b24251b38754969586b873b863b26365325132b3875386b873b86365325386b37676838163618286326532813261322130 box12112_17_gram663_run0_eq (box12112_17_gram663_run32_eq)

def box12112_17_gram663 : Tree 12 := .close 35 0x643242818461843143216430431042106082403143b24251b38754969586b873b863b26365325132b3875386b873b86365325386b37676838163618286326532813261322130
private theorem box12112_17_gram663_checked : box12112_17_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram661_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram663_run (by decide +kernel)

def box12112_17_gram661 : Tree 12 := .split 2 0x42858652 2 3 (71457931306628) box12112_17_gram662 box12112_17_gram663
private theorem box12112_17_gram661_checked : box12112_17_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram647_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram661_run box12112_17_gram661_left_eq box12112_17_gram661_right_eq box12112_17_gram662_checked box12112_17_gram663_checked

def box12112_17_gram647 : Tree 12 := .split 2 0x51626132 2 8 (-91901038730147) box12112_17_gram648 box12112_17_gram661
private theorem box12112_17_gram647_checked : box12112_17_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram646_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram647_run box12112_17_gram647_left_eq box12112_17_gram647_right_eq box12112_17_gram648_checked box12112_17_gram661_checked

private def box12112_17_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram646_right.bind (run row12112Orientation.signs 4 0x7263516265326132))).map Grid.toRows)
private def box12112_17_gram664_run0 : Option (Grid 12) := box12112_17_gram664_run0Rows.map Grid.ofRows
private theorem box12112_17_gram664_run0_eq : (box12112_17_gram646_right.bind (run row12112Orientation.signs 4 0x7263516265326132)) = box12112_17_gram664_run0 := by decide +kernel

private theorem box12112_17_gram664_run : box12112_17_gram646_right.bind (run row12112Orientation.signs 4 0x7263516265326132) = box12112_17_gram664_run0 :=
  box12112_17_gram664_run0_eq

private def box12112_17_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram664_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram664_left : Option (Grid 12) := box12112_17_gram664_leftRows.map Grid.ofRows
private theorem box12112_17_gram664_left_eq : splitChild? row12112Orientation.signs box12112_17_gram664_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram664_left := by decide +kernel

private def box12112_17_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram664_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram664_right : Option (Grid 12) := box12112_17_gram664_rightRows.map Grid.ofRows
private theorem box12112_17_gram664_right_eq : splitChild? row12112Orientation.signs box12112_17_gram664_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram664_right := by decide +kernel

private theorem box12112_17_gram665_run : box12112_17_gram664_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram664_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram664_left

private def box12112_17_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram664_left 0 0 2 3 (71457931306628) false).map Grid.toRows)
private def box12112_17_gram665_left : Option (Grid 12) := box12112_17_gram665_leftRows.map Grid.ofRows
private theorem box12112_17_gram665_left_eq : splitChild? row12112Orientation.signs box12112_17_gram664_left 0 0 2 3 (71457931306628) false = box12112_17_gram665_left := by decide +kernel

private def box12112_17_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram664_left 0 0 2 3 (71457931306628) true).map Grid.toRows)
private def box12112_17_gram665_right : Option (Grid 12) := box12112_17_gram665_rightRows.map Grid.ofRows
private theorem box12112_17_gram665_right_eq : splitChild? row12112Orientation.signs box12112_17_gram664_left 0 0 2 3 (71457931306628) true = box12112_17_gram665_right := by decide +kernel

private def box12112_17_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram665_left.bind (run row12112Orientation.signs 25 0xb273b263b321b1a5a194b563b263b37291626532513253869286b276768372837263863276836382b1628652653261322130))).map Grid.toRows)
private def box12112_17_gram666_run0 : Option (Grid 12) := box12112_17_gram666_run0Rows.map Grid.ofRows
private theorem box12112_17_gram666_run0_eq : (box12112_17_gram665_left.bind (run row12112Orientation.signs 25 0xb273b263b321b1a5a194b563b263b37291626532513253869286b276768372837263863276836382b1628652653261322130)) = box12112_17_gram666_run0 := by decide +kernel

private theorem box12112_17_gram666_run : box12112_17_gram665_left.bind (run row12112Orientation.signs 25 0xb273b263b321b1a5a194b563b263b37291626532513253869286b276768372837263863276836382b1628652653261322130) = box12112_17_gram666_run0 :=
  box12112_17_gram666_run0_eq

def box12112_17_gram666 : Tree 12 := .close 25 0xb273b263b321b1a5a194b563b263b37291626532513253869286b276768372837263863276836382b1628652653261322130
private theorem box12112_17_gram666_checked : box12112_17_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram665_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram666_run (by decide +kernel)

private def box12112_17_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram665_right.bind (run row12112Orientation.signs 9 0x9271728391639362b1626132927172302130))).map Grid.toRows)
private def box12112_17_gram667_run0 : Option (Grid 12) := box12112_17_gram667_run0Rows.map Grid.ofRows
private theorem box12112_17_gram667_run0_eq : (box12112_17_gram665_right.bind (run row12112Orientation.signs 9 0x9271728391639362b1626132927172302130)) = box12112_17_gram667_run0 := by decide +kernel

private theorem box12112_17_gram667_run : box12112_17_gram665_right.bind (run row12112Orientation.signs 9 0x9271728391639362b1626132927172302130) = box12112_17_gram667_run0 :=
  box12112_17_gram667_run0_eq

private def box12112_17_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram667_run0 0 0 3 6 (52111280490072) false).map Grid.toRows)
private def box12112_17_gram667_left : Option (Grid 12) := box12112_17_gram667_leftRows.map Grid.ofRows
private theorem box12112_17_gram667_left_eq : splitChild? row12112Orientation.signs box12112_17_gram667_run0 0 0 3 6 (52111280490072) false = box12112_17_gram667_left := by decide +kernel

private def box12112_17_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram667_run0 0 0 3 6 (52111280490072) true).map Grid.toRows)
private def box12112_17_gram667_right : Option (Grid 12) := box12112_17_gram667_rightRows.map Grid.ofRows
private theorem box12112_17_gram667_right_eq : splitChild? row12112Orientation.signs box12112_17_gram667_run0 0 0 3 6 (52111280490072) true = box12112_17_gram667_right := by decide +kernel

private def box12112_17_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram667_left.bind (run row12112Orientation.signs 4 0x728575637683b263))).map Grid.toRows)
private def box12112_17_gram668_run0 : Option (Grid 12) := box12112_17_gram668_run0Rows.map Grid.ofRows
private theorem box12112_17_gram668_run0_eq : (box12112_17_gram667_left.bind (run row12112Orientation.signs 4 0x728575637683b263)) = box12112_17_gram668_run0 := by decide +kernel

private theorem box12112_17_gram668_run : box12112_17_gram667_left.bind (run row12112Orientation.signs 4 0x728575637683b263) = box12112_17_gram668_run0 :=
  box12112_17_gram668_run0_eq

private def box12112_17_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram668_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram668_left : Option (Grid 12) := box12112_17_gram668_leftRows.map Grid.ofRows
private theorem box12112_17_gram668_left_eq : splitChild? row12112Orientation.signs box12112_17_gram668_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram668_left := by decide +kernel

private def box12112_17_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram668_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram668_right : Option (Grid 12) := box12112_17_gram668_rightRows.map Grid.ofRows
private theorem box12112_17_gram668_right_eq : splitChild? row12112Orientation.signs box12112_17_gram668_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram668_right := by decide +kernel

private theorem box12112_17_gram669_run : box12112_17_gram668_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram668_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram668_left

private def box12112_17_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram668_left 0 0 2 3 (79571923493118) false).map Grid.toRows)
private def box12112_17_gram669_left : Option (Grid 12) := box12112_17_gram669_leftRows.map Grid.ofRows
private theorem box12112_17_gram669_left_eq : splitChild? row12112Orientation.signs box12112_17_gram668_left 0 0 2 3 (79571923493118) false = box12112_17_gram669_left := by decide +kernel

private def box12112_17_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram668_left 0 0 2 3 (79571923493118) true).map Grid.toRows)
private def box12112_17_gram669_right : Option (Grid 12) := box12112_17_gram669_rightRows.map Grid.ofRows
private theorem box12112_17_gram669_right_eq : splitChild? row12112Orientation.signs box12112_17_gram668_left 0 0 2 3 (79571923493118) true = box12112_17_gram669_right := by decide +kernel

private def box12112_17_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram669_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b17265327132513272835382916261322130))).map Grid.toRows)
private def box12112_17_gram670_run0 : Option (Grid 12) := box12112_17_gram670_run0Rows.map Grid.ofRows
private theorem box12112_17_gram670_run0_eq : (box12112_17_gram669_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b17265327132513272835382916261322130)) = box12112_17_gram670_run0 := by decide +kernel

private theorem box12112_17_gram670_run : box12112_17_gram669_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b17265327132513272835382916261322130) = box12112_17_gram670_run0 :=
  box12112_17_gram670_run0_eq

def box12112_17_gram670 : Tree 12 := .close 13 0xb1a5a194b563b372b17265327132513272835382916261322130
private theorem box12112_17_gram670_checked : box12112_17_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram669_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram670_run (by decide +kernel)

private def box12112_17_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram669_right.bind (run row12112Orientation.signs 13 0x6194643040314321425343914210918393628132613260322130))).map Grid.toRows)
private def box12112_17_gram671_run0 : Option (Grid 12) := box12112_17_gram671_run0Rows.map Grid.ofRows
private theorem box12112_17_gram671_run0_eq : (box12112_17_gram669_right.bind (run row12112Orientation.signs 13 0x6194643040314321425343914210918393628132613260322130)) = box12112_17_gram671_run0 := by decide +kernel

private theorem box12112_17_gram671_run : box12112_17_gram669_right.bind (run row12112Orientation.signs 13 0x6194643040314321425343914210918393628132613260322130) = box12112_17_gram671_run0 :=
  box12112_17_gram671_run0_eq

def box12112_17_gram671 : Tree 12 := .close 13 0x6194643040314321425343914210918393628132613260322130
private theorem box12112_17_gram671_checked : box12112_17_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram669_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram671_run (by decide +kernel)

def box12112_17_gram669 : Tree 12 := .split 0 0x0 2 3 (79571923493118) box12112_17_gram670 box12112_17_gram671
private theorem box12112_17_gram669_checked : box12112_17_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram668_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram669_run box12112_17_gram669_left_eq box12112_17_gram669_right_eq box12112_17_gram670_checked box12112_17_gram671_checked

private def box12112_17_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram668_right.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b263b372b17265325386a194b263658291825182b37286328132713251328130728386528032))).map Grid.toRows)
private def box12112_17_gram672_run0 : Option (Grid 12) := box12112_17_gram672_run0Rows.map Grid.ofRows
private theorem box12112_17_gram672_run0_eq : (box12112_17_gram668_right.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b263b372b17265325386a194b263658291825182b37286328132713251328130728386528032)) = box12112_17_gram672_run0 := by decide +kernel

private theorem box12112_17_gram672_run : box12112_17_gram668_right.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b263b372b17265325386a194b263658291825182b37286328132713251328130728386528032) = box12112_17_gram672_run0 :=
  box12112_17_gram672_run0_eq

def box12112_17_gram672 : Tree 12 := .close 22 0x21b7b1a5b563b263b372b17265325386a194b263658291825182b37286328132713251328130728386528032
private theorem box12112_17_gram672_checked : box12112_17_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram668_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram672_run (by decide +kernel)

def box12112_17_gram668 : Tree 12 := .split 4 0x728575637683b263 2 8 (-103422215487223) box12112_17_gram669 box12112_17_gram672
private theorem box12112_17_gram668_checked : box12112_17_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram667_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram668_run box12112_17_gram668_left_eq box12112_17_gram668_right_eq box12112_17_gram669_checked box12112_17_gram672_checked

private def box12112_17_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram667_right.bind (run row12112Orientation.signs 6 0x72857563a194768391626132))).map Grid.toRows)
private def box12112_17_gram673_run0 : Option (Grid 12) := box12112_17_gram673_run0Rows.map Grid.ofRows
private theorem box12112_17_gram673_run0_eq : (box12112_17_gram667_right.bind (run row12112Orientation.signs 6 0x72857563a194768391626132)) = box12112_17_gram673_run0 := by decide +kernel

private theorem box12112_17_gram673_run : box12112_17_gram667_right.bind (run row12112Orientation.signs 6 0x72857563a194768391626132) = box12112_17_gram673_run0 :=
  box12112_17_gram673_run0_eq

private def box12112_17_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram673_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram673_left : Option (Grid 12) := box12112_17_gram673_leftRows.map Grid.ofRows
private theorem box12112_17_gram673_left_eq : splitChild? row12112Orientation.signs box12112_17_gram673_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram673_left := by decide +kernel

private def box12112_17_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram673_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram673_right : Option (Grid 12) := box12112_17_gram673_rightRows.map Grid.ofRows
private theorem box12112_17_gram673_right_eq : splitChild? row12112Orientation.signs box12112_17_gram673_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram673_right := by decide +kernel

private theorem box12112_17_gram674_run : box12112_17_gram673_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram673_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram673_left

private def box12112_17_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram673_left 0 0 2 3 (79571923493118) false).map Grid.toRows)
private def box12112_17_gram674_left : Option (Grid 12) := box12112_17_gram674_leftRows.map Grid.ofRows
private theorem box12112_17_gram674_left_eq : splitChild? row12112Orientation.signs box12112_17_gram673_left 0 0 2 3 (79571923493118) false = box12112_17_gram674_left := by decide +kernel

private def box12112_17_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram673_left 0 0 2 3 (79571923493118) true).map Grid.toRows)
private def box12112_17_gram674_right : Option (Grid 12) := box12112_17_gram674_rightRows.map Grid.ofRows
private theorem box12112_17_gram674_right_eq : splitChild? row12112Orientation.signs box12112_17_gram673_left 0 0 2 3 (79571923493118) true = box12112_17_gram674_right := by decide +kernel

private def box12112_17_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram674_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1726532713251327283b263538291626132))).map Grid.toRows)
private def box12112_17_gram675_run0 : Option (Grid 12) := box12112_17_gram675_run0Rows.map Grid.ofRows
private theorem box12112_17_gram675_run0_eq : (box12112_17_gram674_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1726532713251327283b263538291626132)) = box12112_17_gram675_run0 := by decide +kernel

private theorem box12112_17_gram675_run : box12112_17_gram674_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1726532713251327283b263538291626132) = box12112_17_gram675_run0 :=
  box12112_17_gram675_run0_eq

def box12112_17_gram675 : Tree 12 := .close 13 0xb1a5a194b563b372b1726532713251327283b263538291626132
private theorem box12112_17_gram675_checked : box12112_17_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram674_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram675_run (by decide +kernel)

private def box12112_17_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram674_right.bind (run row12112Orientation.signs 11 0x61946430403143214391421093629162613260322130))).map Grid.toRows)
private def box12112_17_gram676_run0 : Option (Grid 12) := box12112_17_gram676_run0Rows.map Grid.ofRows
private theorem box12112_17_gram676_run0_eq : (box12112_17_gram674_right.bind (run row12112Orientation.signs 11 0x61946430403143214391421093629162613260322130)) = box12112_17_gram676_run0 := by decide +kernel

private theorem box12112_17_gram676_run : box12112_17_gram674_right.bind (run row12112Orientation.signs 11 0x61946430403143214391421093629162613260322130) = box12112_17_gram676_run0 :=
  box12112_17_gram676_run0_eq

def box12112_17_gram676 : Tree 12 := .close 11 0x61946430403143214391421093629162613260322130
private theorem box12112_17_gram676_checked : box12112_17_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram674_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram676_run (by decide +kernel)

def box12112_17_gram674 : Tree 12 := .split 0 0x0 2 3 (79571923493118) box12112_17_gram675 box12112_17_gram676
private theorem box12112_17_gram674_checked : box12112_17_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram673_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram674_run box12112_17_gram674_left_eq box12112_17_gram674_right_eq box12112_17_gram675_checked box12112_17_gram676_checked

private def box12112_17_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram673_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b2635182b372b17265328132713281307283b26353828032))).map Grid.toRows)
private def box12112_17_gram677_run0 : Option (Grid 12) := box12112_17_gram677_run0Rows.map Grid.ofRows
private theorem box12112_17_gram677_run0_eq : (box12112_17_gram673_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b2635182b372b17265328132713281307283b26353828032)) = box12112_17_gram677_run0 := by decide +kernel

private theorem box12112_17_gram677_run : box12112_17_gram673_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b2635182b372b17265328132713281307283b26353828032) = box12112_17_gram677_run0 :=
  box12112_17_gram677_run0_eq

def box12112_17_gram677 : Tree 12 := .close 15 0x21b7b1a5b563b2635182b372b17265328132713281307283b26353828032
private theorem box12112_17_gram677_checked : box12112_17_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram673_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram677_run (by decide +kernel)

def box12112_17_gram673 : Tree 12 := .split 6 0x72857563a194768391626132 2 8 (-103422215487223) box12112_17_gram674 box12112_17_gram677
private theorem box12112_17_gram673_checked : box12112_17_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram667_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram673_run box12112_17_gram673_left_eq box12112_17_gram673_right_eq box12112_17_gram674_checked box12112_17_gram677_checked

def box12112_17_gram667 : Tree 12 := .split 9 0x9271728391639362b1626132927172302130 3 6 (52111280490072) box12112_17_gram668 box12112_17_gram673
private theorem box12112_17_gram667_checked : box12112_17_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram665_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram667_run box12112_17_gram667_left_eq box12112_17_gram667_right_eq box12112_17_gram668_checked box12112_17_gram673_checked

def box12112_17_gram665 : Tree 12 := .split 0 0x0 2 3 (71457931306628) box12112_17_gram666 box12112_17_gram667
private theorem box12112_17_gram665_checked : box12112_17_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram664_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram665_run box12112_17_gram665_left_eq box12112_17_gram665_right_eq box12112_17_gram666_checked box12112_17_gram667_checked

private def box12112_17_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram664_right.bind (run row12112Orientation.signs 22 0x8142813242818461425121305498849695863286518684656183618251828632813242858163658263828652))).map Grid.toRows)
private def box12112_17_gram678_run0 : Option (Grid 12) := box12112_17_gram678_run0Rows.map Grid.ofRows
private theorem box12112_17_gram678_run0_eq : (box12112_17_gram664_right.bind (run row12112Orientation.signs 22 0x8142813242818461425121305498849695863286518684656183618251828632813242858163658263828652)) = box12112_17_gram678_run0 := by decide +kernel

private theorem box12112_17_gram678_run : box12112_17_gram664_right.bind (run row12112Orientation.signs 22 0x8142813242818461425121305498849695863286518684656183618251828632813242858163658263828652) = box12112_17_gram678_run0 :=
  box12112_17_gram678_run0_eq

def box12112_17_gram678 : Tree 12 := .close 22 0x8142813242818461425121305498849695863286518684656183618251828632813242858163658263828652
private theorem box12112_17_gram678_checked : box12112_17_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram664_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram678_run (by decide +kernel)

def box12112_17_gram664 : Tree 12 := .split 4 0x7263516265326132 2 8 (-91901038730147) box12112_17_gram665 box12112_17_gram678
private theorem box12112_17_gram664_checked : box12112_17_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram646_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram664_run box12112_17_gram664_left_eq box12112_17_gram664_right_eq box12112_17_gram665_checked box12112_17_gram678_checked

def box12112_17_gram646 : Tree 12 := .split 2 0x65322130 3 6 (40188086196931) box12112_17_gram647 box12112_17_gram664
private theorem box12112_17_gram646_checked : box12112_17_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram642_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram646_run box12112_17_gram646_left_eq box12112_17_gram646_right_eq box12112_17_gram647_checked box12112_17_gram664_checked

def box12112_17_gram642 : Tree 12 := .split 0 0x0 2 3 (55229946933649) box12112_17_gram643 box12112_17_gram646
private theorem box12112_17_gram642_checked : box12112_17_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram641_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram642_run box12112_17_gram642_left_eq box12112_17_gram642_right_eq box12112_17_gram643_checked box12112_17_gram646_checked

private def box12112_17_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram641_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_17_gram679_run0 : Option (Grid 12) := box12112_17_gram679_run0Rows.map Grid.ofRows
private theorem box12112_17_gram679_run0_eq : (box12112_17_gram641_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_17_gram679_run0 := by decide +kernel

private theorem box12112_17_gram679_run : box12112_17_gram641_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_17_gram679_run0 :=
  box12112_17_gram679_run0_eq

private def box12112_17_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram679_run0 0 0 2 3 (55229946933649) false).map Grid.toRows)
private def box12112_17_gram679_left : Option (Grid 12) := box12112_17_gram679_leftRows.map Grid.ofRows
private theorem box12112_17_gram679_left_eq : splitChild? row12112Orientation.signs box12112_17_gram679_run0 0 0 2 3 (55229946933649) false = box12112_17_gram679_left := by decide +kernel

private def box12112_17_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram679_run0 0 0 2 3 (55229946933649) true).map Grid.toRows)
private def box12112_17_gram679_right : Option (Grid 12) := box12112_17_gram679_rightRows.map Grid.ofRows
private theorem box12112_17_gram679_right_eq : splitChild? row12112Orientation.signs box12112_17_gram679_run0 0 0 2 3 (55229946933649) true = box12112_17_gram679_right := by decide +kernel

private def box12112_17_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram679_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_17_gram680_run0 : Option (Grid 12) := box12112_17_gram680_run0Rows.map Grid.ofRows
private theorem box12112_17_gram680_run0_eq : (box12112_17_gram679_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_17_gram680_run0 := by decide +kernel

private theorem box12112_17_gram680_run : box12112_17_gram679_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_17_gram680_run0 :=
  box12112_17_gram680_run0_eq

def box12112_17_gram680 : Tree 12 := .close 1 0x6532
private theorem box12112_17_gram680_checked : box12112_17_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram679_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram680_run (by decide +kernel)

private def box12112_17_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram679_right.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_17_gram681_run0 : Option (Grid 12) := box12112_17_gram681_run0Rows.map Grid.ofRows
private theorem box12112_17_gram681_run0_eq : (box12112_17_gram679_right.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_17_gram681_run0 := by decide +kernel

private theorem box12112_17_gram681_run : box12112_17_gram679_right.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_17_gram681_run0 :=
  box12112_17_gram681_run0_eq

def box12112_17_gram681 : Tree 12 := .close 3 0x865286326532
private theorem box12112_17_gram681_checked : box12112_17_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram679_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram681_run (by decide +kernel)

def box12112_17_gram679 : Tree 12 := .split 2 0x65828632 2 3 (55229946933649) box12112_17_gram680 box12112_17_gram681
private theorem box12112_17_gram679_checked : box12112_17_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram641_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram679_run box12112_17_gram679_left_eq box12112_17_gram679_right_eq box12112_17_gram680_checked box12112_17_gram681_checked

def box12112_17_gram641 : Tree 12 := .split 2 0x61306032 2 8 (-68858685215995) box12112_17_gram642 box12112_17_gram679
theorem box12112_17_gram641_checked : box12112_17_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram640_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram641_run box12112_17_gram641_left_eq box12112_17_gram641_right_eq box12112_17_gram642_checked box12112_17_gram679_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
