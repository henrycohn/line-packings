module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_8_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram270_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_8_gram271_run0 : Option (Grid 12) := box18909_8_gram271_run0Rows.map Grid.ofRows
private theorem box18909_8_gram271_run0_eq : (box18909_8_gram270_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_8_gram271_run0 := by decide +kernel

private theorem box18909_8_gram271_run : box18909_8_gram270_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_8_gram271_run0 :=
  box18909_8_gram271_run0_eq

private def box18909_8_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram271_run0 0 0 1 9 (110982155991281) false).map Grid.toRows)
private def box18909_8_gram271_left : Option (Grid 12) := box18909_8_gram271_leftRows.map Grid.ofRows
private theorem box18909_8_gram271_left_eq : splitChild? row18909Orientation.signs box18909_8_gram271_run0 0 0 1 9 (110982155991281) false = box18909_8_gram271_left := by decide +kernel

private def box18909_8_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram271_run0 0 0 1 9 (110982155991281) true).map Grid.toRows)
private def box18909_8_gram271_right : Option (Grid 12) := box18909_8_gram271_rightRows.map Grid.ofRows
private theorem box18909_8_gram271_right_eq : splitChild? row18909Orientation.signs box18909_8_gram271_run0 0 0 1 9 (110982155991281) true = box18909_8_gram271_right := by decide +kernel

private def box18909_8_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram271_left.bind (run row18909Orientation.signs 1 0x5491))).map Grid.toRows)
private def box18909_8_gram272_run0 : Option (Grid 12) := box18909_8_gram272_run0Rows.map Grid.ofRows
private theorem box18909_8_gram272_run0_eq : (box18909_8_gram271_left.bind (run row18909Orientation.signs 1 0x5491)) = box18909_8_gram272_run0 := by decide +kernel

private theorem box18909_8_gram272_run : box18909_8_gram271_left.bind (run row18909Orientation.signs 1 0x5491) = box18909_8_gram272_run0 :=
  box18909_8_gram272_run0_eq

private def box18909_8_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram272_run0 0 0 3 9 (-45341255885944) false).map Grid.toRows)
private def box18909_8_gram272_left : Option (Grid 12) := box18909_8_gram272_leftRows.map Grid.ofRows
private theorem box18909_8_gram272_left_eq : splitChild? row18909Orientation.signs box18909_8_gram272_run0 0 0 3 9 (-45341255885944) false = box18909_8_gram272_left := by decide +kernel

private def box18909_8_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram272_run0 0 0 3 9 (-45341255885944) true).map Grid.toRows)
private def box18909_8_gram272_right : Option (Grid 12) := box18909_8_gram272_rightRows.map Grid.ofRows
private theorem box18909_8_gram272_right_eq : splitChild? row18909Orientation.signs box18909_8_gram272_run0 0 0 3 9 (-45341255885944) true = box18909_8_gram272_right := by decide +kernel

private def box18909_8_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram272_left.bind (run row18909Orientation.signs 4 0x6593819392539031))).map Grid.toRows)
private def box18909_8_gram273_run0 : Option (Grid 12) := box18909_8_gram273_run0Rows.map Grid.ofRows
private theorem box18909_8_gram273_run0_eq : (box18909_8_gram272_left.bind (run row18909Orientation.signs 4 0x6593819392539031)) = box18909_8_gram273_run0 := by decide +kernel

private theorem box18909_8_gram273_run : box18909_8_gram272_left.bind (run row18909Orientation.signs 4 0x6593819392539031) = box18909_8_gram273_run0 :=
  box18909_8_gram273_run0_eq

private def box18909_8_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram273_run0 0 0 5 9 (146301667360058) false).map Grid.toRows)
private def box18909_8_gram273_left : Option (Grid 12) := box18909_8_gram273_leftRows.map Grid.ofRows
private theorem box18909_8_gram273_left_eq : splitChild? row18909Orientation.signs box18909_8_gram273_run0 0 0 5 9 (146301667360058) false = box18909_8_gram273_left := by decide +kernel

private def box18909_8_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram273_run0 0 0 5 9 (146301667360058) true).map Grid.toRows)
private def box18909_8_gram273_right : Option (Grid 12) := box18909_8_gram273_rightRows.map Grid.ofRows
private theorem box18909_8_gram273_right_eq : splitChild? row18909Orientation.signs box18909_8_gram273_run0 0 0 5 9 (146301667360058) true = box18909_8_gram273_right := by decide +kernel

private def box18909_8_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram273_left.bind (run row18909Orientation.signs 14 0xa195a971a951a195a971a19561526532a971639063954395a1959051))).map Grid.toRows)
private def box18909_8_gram274_run0 : Option (Grid 12) := box18909_8_gram274_run0Rows.map Grid.ofRows
private theorem box18909_8_gram274_run0_eq : (box18909_8_gram273_left.bind (run row18909Orientation.signs 14 0xa195a971a951a195a971a19561526532a971639063954395a1959051)) = box18909_8_gram274_run0 := by decide +kernel

private theorem box18909_8_gram274_run : box18909_8_gram273_left.bind (run row18909Orientation.signs 14 0xa195a971a951a195a971a19561526532a971639063954395a1959051) = box18909_8_gram274_run0 :=
  box18909_8_gram274_run0_eq

private def box18909_8_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram274_run0 0 0 1 9 (96932622841031) false).map Grid.toRows)
private def box18909_8_gram274_left : Option (Grid 12) := box18909_8_gram274_leftRows.map Grid.ofRows
private theorem box18909_8_gram274_left_eq : splitChild? row18909Orientation.signs box18909_8_gram274_run0 0 0 1 9 (96932622841031) false = box18909_8_gram274_left := by decide +kernel

private def box18909_8_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram274_run0 0 0 1 9 (96932622841031) true).map Grid.toRows)
private def box18909_8_gram274_right : Option (Grid 12) := box18909_8_gram274_rightRows.map Grid.ofRows
private theorem box18909_8_gram274_right_eq : splitChild? row18909Orientation.signs box18909_8_gram274_run0 0 0 1 9 (96932622841031) true = box18909_8_gram274_right := by decide +kernel

private def box18909_8_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram274_left.bind (run row18909Orientation.signs 23 0x4321213032104296219661946152653264a1a691a491a971a951a4519251923121303210a1956195719321934391))).map Grid.toRows)
private def box18909_8_gram275_run0 : Option (Grid 12) := box18909_8_gram275_run0Rows.map Grid.ofRows
private theorem box18909_8_gram275_run0_eq : (box18909_8_gram274_left.bind (run row18909Orientation.signs 23 0x4321213032104296219661946152653264a1a691a491a971a951a4519251923121303210a1956195719321934391)) = box18909_8_gram275_run0 := by decide +kernel

private theorem box18909_8_gram275_run : box18909_8_gram274_left.bind (run row18909Orientation.signs 23 0x4321213032104296219661946152653264a1a691a491a971a951a4519251923121303210a1956195719321934391) = box18909_8_gram275_run0 :=
  box18909_8_gram275_run0_eq

def box18909_8_gram275 : Tree 12 := .close 23 0x4321213032104296219661946152653264a1a691a491a971a951a4519251923121303210a1956195719321934391
private theorem box18909_8_gram275_checked : box18909_8_gram275.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram274_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram275_run (by decide +kernel)

private def box18909_8_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram274_right.bind (run row18909Orientation.signs 32 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b26521939263b56250626152a0526532a4916391a291a971a071926160316321639032909840a19561946094a09370936152a052605265326391a971a4716451a251905150212130a397a19561947193925321536152653264a1a691a4916391a971a471a951a451403163903290a195719461946453609254914391a971905198419031))).map Grid.toRows)
private def box18909_8_gram276_run0 : Option (Grid 12) := box18909_8_gram276_run0Rows.map Grid.ofRows
private theorem box18909_8_gram276_run0_eq : (box18909_8_gram274_right.bind (run row18909Orientation.signs 32 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b26521939263b56250626152a0526532a4916391a291a971a071926160316321639032909840a19561946094a09370936152a052605265326391a971a4716451a251905150212130a397a19561947193925321536152653264a1a691a4916391a971a471a951a451403163903290a195719461946453609254914391a971905198419031)) = box18909_8_gram276_run0 := by decide +kernel

private def box18909_8_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram276_run0.bind (run row18909Orientation.signs 32 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b26521939263b56250626152a0526532a4916391a291a971a071926160316321639032909840a19561946094a09370936152a052605265326391a971a4716451a2519051))).map Grid.toRows)
private def box18909_8_gram276_run32 : Option (Grid 12) := box18909_8_gram276_run32Rows.map Grid.ofRows
private theorem box18909_8_gram276_run32_eq : (box18909_8_gram276_run0.bind (run row18909Orientation.signs 32 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b26521939263b56250626152a0526532a4916391a291a971a071926160316321639032909840a19561946094a09370936152a052605265326391a971a4716451a2519051)) = box18909_8_gram276_run32 := by decide +kernel

private def box18909_8_gram276_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram276_run32.bind (run row18909Orientation.signs 32 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b2652193))).map Grid.toRows)
private def box18909_8_gram276_run64 : Option (Grid 12) := box18909_8_gram276_run64Rows.map Grid.ofRows
private theorem box18909_8_gram276_run64_eq : (box18909_8_gram276_run32.bind (run row18909Orientation.signs 32 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b2652193)) = box18909_8_gram276_run64 := by decide +kernel

private def box18909_8_gram276_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram276_run64.bind (run row18909Orientation.signs 3 0x9840983080ba))).map Grid.toRows)
private def box18909_8_gram276_run96 : Option (Grid 12) := box18909_8_gram276_run96Rows.map Grid.ofRows
private theorem box18909_8_gram276_run96_eq : (box18909_8_gram276_run64.bind (run row18909Orientation.signs 3 0x9840983080ba)) = box18909_8_gram276_run96 := by decide +kernel

private theorem box18909_8_gram276_run : box18909_8_gram274_right.bind (run row18909Orientation.signs 99 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b26521939263b56250626152a0526532a4916391a291a971a071926160316321639032909840a19561946094a09370936152a052605265326391a971a4716451a251905150212130a397a19561947193925321536152653264a1a691a4916391a971a471a951a451403163903290a195719461946453609254914391a971905198419031) = box18909_8_gram276_run96 :=
  run_from_eq row18909Orientation.signs 32 67 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b26521939263b56250626152a0526532a4916391a291a971a071926160316321639032909840a19561946094a09370936152a052605265326391a971a4716451a251905150212130a397a19561947193925321536152653264a1a691a4916391a971a471a951a451403163903290a195719461946453609254914391a971905198419031 box18909_8_gram276_run0_eq (run_from_eq row18909Orientation.signs 32 35 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b26521939263b56250626152a0526532a4916391a291a971a071926160316321639032909840a19561946094a09370936152a052605265326391a971a4716451a2519051 box18909_8_gram276_run32_eq (run_from_eq row18909Orientation.signs 32 3 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b2652193 box18909_8_gram276_run64_eq (box18909_8_gram276_run96_eq)))

def box18909_8_gram276 : Tree 12 := .close 99 0x9840983080baa0b890b893a7a097b9a6a365b065a065659370939063b5625362b062506260526532a6916391a971a96153616051a62163215021a84021303210a195b26521939263b56250626152a0526532a4916391a291a971a071926160316321639032909840a19561946094a09370936152a052605265326391a971a4716451a251905150212130a397a19561947193925321536152653264a1a691a4916391a971a471a951a451403163903290a195719461946453609254914391a971905198419031
private theorem box18909_8_gram276_checked : box18909_8_gram276.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram274_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram276_run (by decide +kernel)

def box18909_8_gram274 : Tree 12 := .split 14 0xa195a971a951a195a971a19561526532a971639063954395a1959051 1 9 (96932622841031) box18909_8_gram275 box18909_8_gram276
private theorem box18909_8_gram274_checked : box18909_8_gram274.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram273_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram274_run box18909_8_gram274_left_eq box18909_8_gram274_right_eq box18909_8_gram275_checked box18909_8_gram276_checked

private def box18909_8_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram273_right.bind (run row18909Orientation.signs 32 0x6194916461526532913264916391213032102193926361526532639163212130321061942193925361526532645163902130321061956152605265329051502163902130321063952195))).map Grid.toRows)
private def box18909_8_gram277_run0 : Option (Grid 12) := box18909_8_gram277_run0Rows.map Grid.ofRows
private theorem box18909_8_gram277_run0_eq : (box18909_8_gram273_right.bind (run row18909Orientation.signs 32 0x6194916461526532913264916391213032102193926361526532639163212130321061942193925361526532645163902130321061956152605265329051502163902130321063952195)) = box18909_8_gram277_run0 := by decide +kernel

private def box18909_8_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram277_run0.bind (run row18909Orientation.signs 5 0x61949164615265329132))).map Grid.toRows)
private def box18909_8_gram277_run32 : Option (Grid 12) := box18909_8_gram277_run32Rows.map Grid.ofRows
private theorem box18909_8_gram277_run32_eq : (box18909_8_gram277_run0.bind (run row18909Orientation.signs 5 0x61949164615265329132)) = box18909_8_gram277_run32 := by decide +kernel

private theorem box18909_8_gram277_run : box18909_8_gram273_right.bind (run row18909Orientation.signs 37 0x6194916461526532913264916391213032102193926361526532639163212130321061942193925361526532645163902130321061956152605265329051502163902130321063952195) = box18909_8_gram277_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x6194916461526532913264916391213032102193926361526532639163212130321061942193925361526532645163902130321061956152605265329051502163902130321063952195 box18909_8_gram277_run0_eq (box18909_8_gram277_run32_eq)

def box18909_8_gram277 : Tree 12 := .close 37 0x6194916461526532913264916391213032102193926361526532639163212130321061942193925361526532645163902130321061956152605265329051502163902130321063952195
private theorem box18909_8_gram277_checked : box18909_8_gram277.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram273_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram277_run (by decide +kernel)

def box18909_8_gram273 : Tree 12 := .split 4 0x6593819392539031 5 9 (146301667360058) box18909_8_gram274 box18909_8_gram277
private theorem box18909_8_gram273_checked : box18909_8_gram273.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram272_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram273_run box18909_8_gram273_left_eq box18909_8_gram273_right_eq box18909_8_gram274_checked box18909_8_gram277_checked

private def box18909_8_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram272_right.bind (run row18909Orientation.signs 13 0x4321429664936392439192316390213032104395219392539031))).map Grid.toRows)
private def box18909_8_gram278_run0 : Option (Grid 12) := box18909_8_gram278_run0Rows.map Grid.ofRows
private theorem box18909_8_gram278_run0_eq : (box18909_8_gram272_right.bind (run row18909Orientation.signs 13 0x4321429664936392439192316390213032104395219392539031)) = box18909_8_gram278_run0 := by decide +kernel

private theorem box18909_8_gram278_run : box18909_8_gram272_right.bind (run row18909Orientation.signs 13 0x4321429664936392439192316390213032104395219392539031) = box18909_8_gram278_run0 :=
  box18909_8_gram278_run0_eq

def box18909_8_gram278 : Tree 12 := .close 13 0x4321429664936392439192316390213032104395219392539031
private theorem box18909_8_gram278_checked : box18909_8_gram278.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram272_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram278_run (by decide +kernel)

def box18909_8_gram272 : Tree 12 := .split 1 0x5491 3 9 (-45341255885944) box18909_8_gram273 box18909_8_gram278
private theorem box18909_8_gram272_checked : box18909_8_gram272.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram271_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram272_run box18909_8_gram272_left_eq box18909_8_gram272_right_eq box18909_8_gram273_checked box18909_8_gram278_checked

private def box18909_8_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram271_right.bind (run row18909Orientation.signs 11 0x91747491435191747491549191747491437198417194))).map Grid.toRows)
private def box18909_8_gram279_run0 : Option (Grid 12) := box18909_8_gram279_run0Rows.map Grid.ofRows
private theorem box18909_8_gram279_run0_eq : (box18909_8_gram271_right.bind (run row18909Orientation.signs 11 0x91747491435191747491549191747491437198417194)) = box18909_8_gram279_run0 := by decide +kernel

private theorem box18909_8_gram279_run : box18909_8_gram271_right.bind (run row18909Orientation.signs 11 0x91747491435191747491549191747491437198417194) = box18909_8_gram279_run0 :=
  box18909_8_gram279_run0_eq

private def box18909_8_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram279_run0 0 0 3 9 (-45341255885944) false).map Grid.toRows)
private def box18909_8_gram279_left : Option (Grid 12) := box18909_8_gram279_leftRows.map Grid.ofRows
private theorem box18909_8_gram279_left_eq : splitChild? row18909Orientation.signs box18909_8_gram279_run0 0 0 3 9 (-45341255885944) false = box18909_8_gram279_left := by decide +kernel

private def box18909_8_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram279_run0 0 0 3 9 (-45341255885944) true).map Grid.toRows)
private def box18909_8_gram279_right : Option (Grid 12) := box18909_8_gram279_rightRows.map Grid.ofRows
private theorem box18909_8_gram279_right_eq : splitChild? row18909Orientation.signs box18909_8_gram279_run0 0 0 3 9 (-45341255885944) true = box18909_8_gram279_right := by decide +kernel

private def box18909_8_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram279_left.bind (run row18909Orientation.signs 4 0xa3979253a9719031))).map Grid.toRows)
private def box18909_8_gram280_run0 : Option (Grid 12) := box18909_8_gram280_run0Rows.map Grid.ofRows
private theorem box18909_8_gram280_run0_eq : (box18909_8_gram279_left.bind (run row18909Orientation.signs 4 0xa3979253a9719031)) = box18909_8_gram280_run0 := by decide +kernel

private theorem box18909_8_gram280_run : box18909_8_gram279_left.bind (run row18909Orientation.signs 4 0xa3979253a9719031) = box18909_8_gram280_run0 :=
  box18909_8_gram280_run0_eq

private def box18909_8_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram280_run0 0 0 5 9 (146301667360058) false).map Grid.toRows)
private def box18909_8_gram280_left : Option (Grid 12) := box18909_8_gram280_leftRows.map Grid.ofRows
private theorem box18909_8_gram280_left_eq : splitChild? row18909Orientation.signs box18909_8_gram280_run0 0 0 5 9 (146301667360058) false = box18909_8_gram280_left := by decide +kernel

private def box18909_8_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram280_run0 0 0 5 9 (146301667360058) true).map Grid.toRows)
private def box18909_8_gram280_right : Option (Grid 12) := box18909_8_gram280_rightRows.map Grid.ofRows
private theorem box18909_8_gram280_right_eq : splitChild? row18909Orientation.signs box18909_8_gram280_run0 0 0 5 9 (146301667360058) true = box18909_8_gram280_right := by decide +kernel

private def box18909_8_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram280_left.bind (run row18909Orientation.signs 20 0xa395a1956194a97164a9a195a491a971a195a971a195a971a195a971a47163906395a19554919051))).map Grid.toRows)
private def box18909_8_gram281_run0 : Option (Grid 12) := box18909_8_gram281_run0Rows.map Grid.ofRows
private theorem box18909_8_gram281_run0_eq : (box18909_8_gram280_left.bind (run row18909Orientation.signs 20 0xa395a1956194a97164a9a195a491a971a195a971a195a971a195a971a47163906395a19554919051)) = box18909_8_gram281_run0 := by decide +kernel

private theorem box18909_8_gram281_run : box18909_8_gram280_left.bind (run row18909Orientation.signs 20 0xa395a1956194a97164a9a195a491a971a195a971a195a971a195a971a47163906395a19554919051) = box18909_8_gram281_run0 :=
  box18909_8_gram281_run0_eq

private def box18909_8_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram281_run0 0 0 3 9 (-56896366629870) false).map Grid.toRows)
private def box18909_8_gram281_left : Option (Grid 12) := box18909_8_gram281_leftRows.map Grid.ofRows
private theorem box18909_8_gram281_left_eq : splitChild? row18909Orientation.signs box18909_8_gram281_run0 0 0 3 9 (-56896366629870) false = box18909_8_gram281_left := by decide +kernel

private def box18909_8_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram281_run0 0 0 3 9 (-56896366629870) true).map Grid.toRows)
private def box18909_8_gram281_right : Option (Grid 12) := box18909_8_gram281_rightRows.map Grid.ofRows
private theorem box18909_8_gram281_right_eq : splitChild? row18909Orientation.signs box18909_8_gram281_run0 0 0 3 9 (-56896366629870) true = box18909_8_gram281_right := by decide +kernel

private def box18909_8_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram281_left.bind (run row18909Orientation.signs 32 0xa0b8b084b062a052b4a0b2a6b0a6b062506260a1a6212130b265619421536152a0526532a69163916471a27163903290a840213061947293925361526052653276a164a1a6917691a491a071507140316390329072105397a09772a56395a19561947593a2937093645392536152653275a163914391a9719031))).map Grid.toRows)
private def box18909_8_gram282_run0 : Option (Grid 12) := box18909_8_gram282_run0Rows.map Grid.ofRows
private theorem box18909_8_gram282_run0_eq : (box18909_8_gram281_left.bind (run row18909Orientation.signs 32 0xa0b8b084b062a052b4a0b2a6b0a6b062506260a1a6212130b265619421536152a0526532a69163916471a27163903290a840213061947293925361526052653276a164a1a6917691a491a071507140316390329072105397a09772a56395a19561947593a2937093645392536152653275a163914391a9719031)) = box18909_8_gram282_run0 := by decide +kernel

private def box18909_8_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram282_run0.bind (run row18909Orientation.signs 29 0xa0b8b084b062a052b4a0b2a6b0a6b062506260a1a6212130b265619421536152a0526532a69163916471a27163903290a8402130619472939253))).map Grid.toRows)
private def box18909_8_gram282_run32 : Option (Grid 12) := box18909_8_gram282_run32Rows.map Grid.ofRows
private theorem box18909_8_gram282_run32_eq : (box18909_8_gram282_run0.bind (run row18909Orientation.signs 29 0xa0b8b084b062a052b4a0b2a6b0a6b062506260a1a6212130b265619421536152a0526532a69163916471a27163903290a8402130619472939253)) = box18909_8_gram282_run32 := by decide +kernel

private theorem box18909_8_gram282_run : box18909_8_gram281_left.bind (run row18909Orientation.signs 61 0xa0b8b084b062a052b4a0b2a6b0a6b062506260a1a6212130b265619421536152a0526532a69163916471a27163903290a840213061947293925361526052653276a164a1a6917691a491a071507140316390329072105397a09772a56395a19561947593a2937093645392536152653275a163914391a9719031) = box18909_8_gram282_run32 :=
  run_from_eq row18909Orientation.signs 32 29 0xa0b8b084b062a052b4a0b2a6b0a6b062506260a1a6212130b265619421536152a0526532a69163916471a27163903290a840213061947293925361526052653276a164a1a6917691a491a071507140316390329072105397a09772a56395a19561947593a2937093645392536152653275a163914391a9719031 box18909_8_gram282_run0_eq (box18909_8_gram282_run32_eq)

def box18909_8_gram282 : Tree 12 := .close 61 0xa0b8b084b062a052b4a0b2a6b0a6b062506260a1a6212130b265619421536152a0526532a69163916471a27163903290a840213061947293925361526052653276a164a1a6917691a491a071507140316390329072105397a09772a56395a19561947593a2937093645392536152653275a163914391a9719031
private theorem box18909_8_gram282_checked : box18909_8_gram282.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram281_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram282_run (by decide +kernel)

private def box18909_8_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram281_right.bind (run row18909Orientation.signs 32 0x40b8b496b980b0626052b271b7616051502121306194b1847293926321536152653272a1769164916321639032902130b49892a561946094819361526052653263916471a27150216390329098402130619472936453925361526052653276a17691639172514031502163903290213061947593b1936453925321536152653275a14391903163903290))).map Grid.toRows)
private def box18909_8_gram283_run0 : Option (Grid 12) := box18909_8_gram283_run0Rows.map Grid.ofRows
private theorem box18909_8_gram283_run0_eq : (box18909_8_gram281_right.bind (run row18909Orientation.signs 32 0x40b8b496b980b0626052b271b7616051502121306194b1847293926321536152653272a1769164916321639032902130b49892a561946094819361526052653263916471a27150216390329098402130619472936453925361526052653276a17691639172514031502163903290213061947593b1936453925321536152653275a14391903163903290)) = box18909_8_gram283_run0 := by decide +kernel

private def box18909_8_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram283_run0.bind (run row18909Orientation.signs 32 0x40b8b496b980b0626052b271b7616051502121306194b1847293926321536152653272a1769164916321639032902130b49892a561946094819361526052653263916471a27150216390))).map Grid.toRows)
private def box18909_8_gram283_run32 : Option (Grid 12) := box18909_8_gram283_run32Rows.map Grid.ofRows
private theorem box18909_8_gram283_run32_eq : (box18909_8_gram283_run0.bind (run row18909Orientation.signs 32 0x40b8b496b980b0626052b271b7616051502121306194b1847293926321536152653272a1769164916321639032902130b49892a561946094819361526052653263916471a27150216390)) = box18909_8_gram283_run32 := by decide +kernel

private def box18909_8_gram283_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram283_run32.bind (run row18909Orientation.signs 5 0x40b8b496b980b0626052))).map Grid.toRows)
private def box18909_8_gram283_run64 : Option (Grid 12) := box18909_8_gram283_run64Rows.map Grid.ofRows
private theorem box18909_8_gram283_run64_eq : (box18909_8_gram283_run32.bind (run row18909Orientation.signs 5 0x40b8b496b980b0626052)) = box18909_8_gram283_run64 := by decide +kernel

private theorem box18909_8_gram283_run : box18909_8_gram281_right.bind (run row18909Orientation.signs 69 0x40b8b496b980b0626052b271b7616051502121306194b1847293926321536152653272a1769164916321639032902130b49892a561946094819361526052653263916471a27150216390329098402130619472936453925361526052653276a17691639172514031502163903290213061947593b1936453925321536152653275a14391903163903290) = box18909_8_gram283_run64 :=
  run_from_eq row18909Orientation.signs 32 37 0x40b8b496b980b0626052b271b7616051502121306194b1847293926321536152653272a1769164916321639032902130b49892a561946094819361526052653263916471a27150216390329098402130619472936453925361526052653276a17691639172514031502163903290213061947593b1936453925321536152653275a14391903163903290 box18909_8_gram283_run0_eq (run_from_eq row18909Orientation.signs 32 5 0x40b8b496b980b0626052b271b7616051502121306194b1847293926321536152653272a1769164916321639032902130b49892a561946094819361526052653263916471a27150216390 box18909_8_gram283_run32_eq (box18909_8_gram283_run64_eq))

def box18909_8_gram283 : Tree 12 := .close 69 0x40b8b496b980b0626052b271b7616051502121306194b1847293926321536152653272a1769164916321639032902130b49892a561946094819361526052653263916471a27150216390329098402130619472936453925361526052653276a17691639172514031502163903290213061947593b1936453925321536152653275a14391903163903290
private theorem box18909_8_gram283_checked : box18909_8_gram283.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram281_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram283_run (by decide +kernel)

def box18909_8_gram281 : Tree 12 := .split 20 0xa395a1956194a97164a9a195a491a971a195a971a195a971a195a971a47163906395a19554919051 3 9 (-56896366629870) box18909_8_gram282 box18909_8_gram283
private theorem box18909_8_gram281_checked : box18909_8_gram281.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram280_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram281_run box18909_8_gram281_left_eq box18909_8_gram281_right_eq box18909_8_gram282_checked box18909_8_gram283_checked

private def box18909_8_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram280_right.bind (run row18909Orientation.signs 16 0xa95175a1a1956592a971a1957291a971a1959253a97172516395a19575919051))).map Grid.toRows)
private def box18909_8_gram284_run0 : Option (Grid 12) := box18909_8_gram284_run0Rows.map Grid.ofRows
private theorem box18909_8_gram284_run0_eq : (box18909_8_gram280_right.bind (run row18909Orientation.signs 16 0xa95175a1a1956592a971a1957291a971a1959253a97172516395a19575919051)) = box18909_8_gram284_run0 := by decide +kernel

private theorem box18909_8_gram284_run : box18909_8_gram280_right.bind (run row18909Orientation.signs 16 0xa95175a1a1956592a971a1957291a971a1959253a97172516395a19575919051) = box18909_8_gram284_run0 :=
  box18909_8_gram284_run0_eq

private def box18909_8_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram284_run0 0 0 3 9 (-56896366629870) false).map Grid.toRows)
private def box18909_8_gram284_left : Option (Grid 12) := box18909_8_gram284_leftRows.map Grid.ofRows
private theorem box18909_8_gram284_left_eq : splitChild? row18909Orientation.signs box18909_8_gram284_run0 0 0 3 9 (-56896366629870) false = box18909_8_gram284_left := by decide +kernel

private def box18909_8_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram284_run0 0 0 3 9 (-56896366629870) true).map Grid.toRows)
private def box18909_8_gram284_right : Option (Grid 12) := box18909_8_gram284_rightRows.map Grid.ofRows
private theorem box18909_8_gram284_right_eq : splitChild? row18909Orientation.signs box18909_8_gram284_run0 0 0 3 9 (-56896366629870) true = box18909_8_gram284_right := by decide +kernel

private def box18909_8_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram284_left.bind (run row18909Orientation.signs 32 0x10a3a162a352a061a6212130a610a27561946094729364536152a05260526532a691a071639032906395a275619475937293709392536152a0526052a2719051503140313290a397539775937293925343919031))).map Grid.toRows)
private def box18909_8_gram285_run0 : Option (Grid 12) := box18909_8_gram285_run0Rows.map Grid.ofRows
private theorem box18909_8_gram285_run0_eq : (box18909_8_gram284_left.bind (run row18909Orientation.signs 32 0x10a3a162a352a061a6212130a610a27561946094729364536152a05260526532a691a071639032906395a275619475937293709392536152a0526052a2719051503140313290a397539775937293925343919031)) = box18909_8_gram285_run0 := by decide +kernel

private def box18909_8_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram285_run0.bind (run row18909Orientation.signs 10 0x10a3a162a352a061a6212130a610a27561946094))).map Grid.toRows)
private def box18909_8_gram285_run32 : Option (Grid 12) := box18909_8_gram285_run32Rows.map Grid.ofRows
private theorem box18909_8_gram285_run32_eq : (box18909_8_gram285_run0.bind (run row18909Orientation.signs 10 0x10a3a162a352a061a6212130a610a27561946094)) = box18909_8_gram285_run32 := by decide +kernel

private theorem box18909_8_gram285_run : box18909_8_gram284_left.bind (run row18909Orientation.signs 42 0x10a3a162a352a061a6212130a610a27561946094729364536152a05260526532a691a071639032906395a275619475937293709392536152a0526052a2719051503140313290a397539775937293925343919031) = box18909_8_gram285_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x10a3a162a352a061a6212130a610a27561946094729364536152a05260526532a691a071639032906395a275619475937293709392536152a0526052a2719051503140313290a397539775937293925343919031 box18909_8_gram285_run0_eq (box18909_8_gram285_run32_eq)

def box18909_8_gram285 : Tree 12 := .close 42 0x10a3a162a352a061a6212130a610a27561946094729364536152a05260526532a691a071639032906395a275619475937293709392536152a0526052a2719051503140313290a397539775937293925343919031
private theorem box18909_8_gram285_checked : box18909_8_gram285.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram284_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram285_run (by decide +kernel)

private def box18909_8_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram284_right.bind (run row18909Orientation.signs 32 0x40b8b496b982b06282b6b2a6869382939263a621632163903290984061946094925361526052a6916471a2719051502121306194729364536152653276a14031639032902130925321536152439190313290))).map Grid.toRows)
private def box18909_8_gram286_run0 : Option (Grid 12) := box18909_8_gram286_run0Rows.map Grid.ofRows
private theorem box18909_8_gram286_run0_eq : (box18909_8_gram284_right.bind (run row18909Orientation.signs 32 0x40b8b496b982b06282b6b2a6869382939263a621632163903290984061946094925361526052a6916471a2719051502121306194729364536152653276a14031639032902130925321536152439190313290)) = box18909_8_gram286_run0 := by decide +kernel

private def box18909_8_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram286_run0.bind (run row18909Orientation.signs 9 0x40b8b496b982b06282b6b2a6869382939263))).map Grid.toRows)
private def box18909_8_gram286_run32 : Option (Grid 12) := box18909_8_gram286_run32Rows.map Grid.ofRows
private theorem box18909_8_gram286_run32_eq : (box18909_8_gram286_run0.bind (run row18909Orientation.signs 9 0x40b8b496b982b06282b6b2a6869382939263)) = box18909_8_gram286_run32 := by decide +kernel

private theorem box18909_8_gram286_run : box18909_8_gram284_right.bind (run row18909Orientation.signs 41 0x40b8b496b982b06282b6b2a6869382939263a621632163903290984061946094925361526052a6916471a2719051502121306194729364536152653276a14031639032902130925321536152439190313290) = box18909_8_gram286_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x40b8b496b982b06282b6b2a6869382939263a621632163903290984061946094925361526052a6916471a2719051502121306194729364536152653276a14031639032902130925321536152439190313290 box18909_8_gram286_run0_eq (box18909_8_gram286_run32_eq)

def box18909_8_gram286 : Tree 12 := .close 41 0x40b8b496b982b06282b6b2a6869382939263a621632163903290984061946094925361526052a6916471a2719051502121306194729364536152653276a14031639032902130925321536152439190313290
private theorem box18909_8_gram286_checked : box18909_8_gram286.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram284_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram286_run (by decide +kernel)

def box18909_8_gram284 : Tree 12 := .split 16 0xa95175a1a1956592a971a1957291a971a1959253a97172516395a19575919051 3 9 (-56896366629870) box18909_8_gram285 box18909_8_gram286
private theorem box18909_8_gram284_checked : box18909_8_gram284.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram280_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram284_run box18909_8_gram284_left_eq box18909_8_gram284_right_eq box18909_8_gram285_checked box18909_8_gram286_checked

def box18909_8_gram280 : Tree 12 := .split 4 0xa3979253a9719031 5 9 (146301667360058) box18909_8_gram281 box18909_8_gram284
private theorem box18909_8_gram280_checked : box18909_8_gram280.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram279_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram280_run box18909_8_gram280_left_eq box18909_8_gram280_right_eq box18909_8_gram281_checked box18909_8_gram284_checked

private def box18909_8_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram279_right.bind (run row18909Orientation.signs 32 0x42969253215390515021329021309051502132902130925321539051502132902130905150213290213092532153a9713290a1959253a971905150212130a1953290925343919031))).map Grid.toRows)
private def box18909_8_gram287_run0 : Option (Grid 12) := box18909_8_gram287_run0Rows.map Grid.ofRows
private theorem box18909_8_gram287_run0_eq : (box18909_8_gram279_right.bind (run row18909Orientation.signs 32 0x42969253215390515021329021309051502132902130925321539051502132902130905150213290213092532153a9713290a1959253a971905150212130a1953290925343919031)) = box18909_8_gram287_run0 := by decide +kernel

private def box18909_8_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram287_run0.bind (run row18909Orientation.signs 4 0x4296925321539051))).map Grid.toRows)
private def box18909_8_gram287_run32 : Option (Grid 12) := box18909_8_gram287_run32Rows.map Grid.ofRows
private theorem box18909_8_gram287_run32_eq : (box18909_8_gram287_run0.bind (run row18909Orientation.signs 4 0x4296925321539051)) = box18909_8_gram287_run32 := by decide +kernel

private theorem box18909_8_gram287_run : box18909_8_gram279_right.bind (run row18909Orientation.signs 36 0x42969253215390515021329021309051502132902130925321539051502132902130905150213290213092532153a9713290a1959253a971905150212130a1953290925343919031) = box18909_8_gram287_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x42969253215390515021329021309051502132902130925321539051502132902130905150213290213092532153a9713290a1959253a971905150212130a1953290925343919031 box18909_8_gram287_run0_eq (box18909_8_gram287_run32_eq)

private def box18909_8_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram287_run32 0 0 5 9 (146301667360058) false).map Grid.toRows)
private def box18909_8_gram287_left : Option (Grid 12) := box18909_8_gram287_leftRows.map Grid.ofRows
private theorem box18909_8_gram287_left_eq : splitChild? row18909Orientation.signs box18909_8_gram287_run32 0 0 5 9 (146301667360058) false = box18909_8_gram287_left := by decide +kernel

private def box18909_8_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram287_run32 0 0 5 9 (146301667360058) true).map Grid.toRows)
private def box18909_8_gram287_right : Option (Grid 12) := box18909_8_gram287_rightRows.map Grid.ofRows
private theorem box18909_8_gram287_right_eq : splitChild? row18909Orientation.signs box18909_8_gram287_run32 0 0 5 9 (146301667360058) true = box18909_8_gram287_right := by decide +kernel

private def box18909_8_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram287_left.bind (run row18909Orientation.signs 32 0x312032962196926392535362615265326391632121303210619421949253615265326391647163903290213042966194925361526052653263916471905150213290213061942194645392536152653276a176916391905150216390329021304296a19561949253215364926092615260526532a9719051423150216390329021304296a1959253215364926052a9719051423150213290213042966395a1956593925321536492549190514231502132902130))).map Grid.toRows)
private def box18909_8_gram288_run0 : Option (Grid 12) := box18909_8_gram288_run0Rows.map Grid.ofRows
private theorem box18909_8_gram288_run0_eq : (box18909_8_gram287_left.bind (run row18909Orientation.signs 32 0x312032962196926392535362615265326391632121303210619421949253615265326391647163903290213042966194925361526052653263916471905150213290213061942194645392536152653276a176916391905150216390329021304296a19561949253215364926092615260526532a9719051423150216390329021304296a1959253215364926052a9719051423150213290213042966395a1956593925321536492549190514231502132902130)) = box18909_8_gram288_run0 := by decide +kernel

private def box18909_8_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram288_run0.bind (run row18909Orientation.signs 32 0x312032962196926392535362615265326391632121303210619421949253615265326391647163903290213042966194925361526052653263916471905150213290213061942194645392536152653276a176916391905150216390329021304296a19561949253215364926092615260526532))).map Grid.toRows)
private def box18909_8_gram288_run32 : Option (Grid 12) := box18909_8_gram288_run32Rows.map Grid.ofRows
private theorem box18909_8_gram288_run32_eq : (box18909_8_gram288_run0.bind (run row18909Orientation.signs 32 0x312032962196926392535362615265326391632121303210619421949253615265326391647163903290213042966194925361526052653263916471905150213290213061942194645392536152653276a176916391905150216390329021304296a19561949253215364926092615260526532)) = box18909_8_gram288_run32 := by decide +kernel

private def box18909_8_gram288_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram288_run32.bind (run row18909Orientation.signs 26 0x31203296219692639253536261526532639163212130321061942194925361526532639164716390329021304296619492536152))).map Grid.toRows)
private def box18909_8_gram288_run64 : Option (Grid 12) := box18909_8_gram288_run64Rows.map Grid.ofRows
private theorem box18909_8_gram288_run64_eq : (box18909_8_gram288_run32.bind (run row18909Orientation.signs 26 0x31203296219692639253536261526532639163212130321061942194925361526532639164716390329021304296619492536152)) = box18909_8_gram288_run64 := by decide +kernel

private theorem box18909_8_gram288_run : box18909_8_gram287_left.bind (run row18909Orientation.signs 90 0x312032962196926392535362615265326391632121303210619421949253615265326391647163903290213042966194925361526052653263916471905150213290213061942194645392536152653276a176916391905150216390329021304296a19561949253215364926092615260526532a9719051423150216390329021304296a1959253215364926052a9719051423150213290213042966395a1956593925321536492549190514231502132902130) = box18909_8_gram288_run64 :=
  run_from_eq row18909Orientation.signs 32 58 0x312032962196926392535362615265326391632121303210619421949253615265326391647163903290213042966194925361526052653263916471905150213290213061942194645392536152653276a176916391905150216390329021304296a19561949253215364926092615260526532a9719051423150216390329021304296a1959253215364926052a9719051423150213290213042966395a1956593925321536492549190514231502132902130 box18909_8_gram288_run0_eq (run_from_eq row18909Orientation.signs 32 26 0x312032962196926392535362615265326391632121303210619421949253615265326391647163903290213042966194925361526052653263916471905150213290213061942194645392536152653276a176916391905150216390329021304296a19561949253215364926092615260526532 box18909_8_gram288_run32_eq (box18909_8_gram288_run64_eq))

def box18909_8_gram288 : Tree 12 := .close 90 0x312032962196926392535362615265326391632121303210619421949253615265326391647163903290213042966194925361526052653263916471905150213290213061942194645392536152653276a176916391905150216390329021304296a19561949253215364926092615260526532a9719051423150216390329021304296a1959253215364926052a9719051423150213290213042966395a1956593925321536492549190514231502132902130
private theorem box18909_8_gram288_checked : box18909_8_gram288.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram287_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram288_run (by decide +kernel)

private def box18909_8_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram287_right.bind (run row18909Orientation.signs 32 0x61526532639121305310321021939263506261526532603163216390619461526052653263919051605164315021639032902130321061942193925364926152605265329051423150216390213032104296639521939253))).map Grid.toRows)
private def box18909_8_gram289_run0 : Option (Grid 12) := box18909_8_gram289_run0Rows.map Grid.ofRows
private theorem box18909_8_gram289_run0_eq : (box18909_8_gram287_right.bind (run row18909Orientation.signs 32 0x61526532639121305310321021939263506261526532603163216390619461526052653263919051605164315021639032902130321061942193925364926152605265329051423150216390213032104296639521939253)) = box18909_8_gram289_run0 := by decide +kernel

private def box18909_8_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram289_run0.bind (run row18909Orientation.signs 12 0x615265326391213053103210219392635062615265326031))).map Grid.toRows)
private def box18909_8_gram289_run32 : Option (Grid 12) := box18909_8_gram289_run32Rows.map Grid.ofRows
private theorem box18909_8_gram289_run32_eq : (box18909_8_gram289_run0.bind (run row18909Orientation.signs 12 0x615265326391213053103210219392635062615265326031)) = box18909_8_gram289_run32 := by decide +kernel

private theorem box18909_8_gram289_run : box18909_8_gram287_right.bind (run row18909Orientation.signs 44 0x61526532639121305310321021939263506261526532603163216390619461526052653263919051605164315021639032902130321061942193925364926152605265329051423150216390213032104296639521939253) = box18909_8_gram289_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x61526532639121305310321021939263506261526532603163216390619461526052653263919051605164315021639032902130321061942193925364926152605265329051423150216390213032104296639521939253 box18909_8_gram289_run0_eq (box18909_8_gram289_run32_eq)

def box18909_8_gram289 : Tree 12 := .close 44 0x61526532639121305310321021939263506261526532603163216390619461526052653263919051605164315021639032902130321061942193925364926152605265329051423150216390213032104296639521939253
private theorem box18909_8_gram289_checked : box18909_8_gram289.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram287_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram289_run (by decide +kernel)

def box18909_8_gram287 : Tree 12 := .split 36 0x42969253215390515021329021309051502132902130925321539051502132902130905150213290213092532153a9713290a1959253a971905150212130a1953290925343919031 5 9 (146301667360058) box18909_8_gram288 box18909_8_gram289
private theorem box18909_8_gram287_checked : box18909_8_gram287.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram279_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram287_run box18909_8_gram287_left_eq box18909_8_gram287_right_eq box18909_8_gram288_checked box18909_8_gram289_checked

def box18909_8_gram279 : Tree 12 := .split 11 0x91747491435191747491549191747491437198417194 3 9 (-45341255885944) box18909_8_gram280 box18909_8_gram287
private theorem box18909_8_gram279_checked : box18909_8_gram279.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram271_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram279_run box18909_8_gram279_left_eq box18909_8_gram279_right_eq box18909_8_gram280_checked box18909_8_gram287_checked

def box18909_8_gram271 : Tree 12 := .split 1 0x9051 1 9 (110982155991281) box18909_8_gram272 box18909_8_gram279
theorem box18909_8_gram271_checked : box18909_8_gram271.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram270_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram271_run box18909_8_gram271_left_eq box18909_8_gram271_right_eq box18909_8_gram272_checked box18909_8_gram279_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
