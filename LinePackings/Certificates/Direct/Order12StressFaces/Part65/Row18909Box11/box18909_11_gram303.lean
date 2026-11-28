module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_11_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram302_left.bind (run row18909Orientation.signs 2 0x92519041))).map Grid.toRows)
private def box18909_11_gram303_run0 : Option (Grid 12) := box18909_11_gram303_run0Rows.map Grid.ofRows
private theorem box18909_11_gram303_run0_eq : (box18909_11_gram302_left.bind (run row18909Orientation.signs 2 0x92519041)) = box18909_11_gram303_run0 := by decide +kernel

private theorem box18909_11_gram303_run : box18909_11_gram302_left.bind (run row18909Orientation.signs 2 0x92519041) = box18909_11_gram303_run0 :=
  box18909_11_gram303_run0_eq

private def box18909_11_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram303_run0 0 0 3 9 (-71177256309251) false).map Grid.toRows)
private def box18909_11_gram303_left : Option (Grid 12) := box18909_11_gram303_leftRows.map Grid.ofRows
private theorem box18909_11_gram303_left_eq : splitChild? row18909Orientation.signs box18909_11_gram303_run0 0 0 3 9 (-71177256309251) false = box18909_11_gram303_left := by decide +kernel

private def box18909_11_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram303_run0 0 0 3 9 (-71177256309251) true).map Grid.toRows)
private def box18909_11_gram303_right : Option (Grid 12) := box18909_11_gram303_rightRows.map Grid.ofRows
private theorem box18909_11_gram303_right_eq : splitChild? row18909Orientation.signs box18909_11_gram303_run0 0 0 3 9 (-71177256309251) true = box18909_11_gram303_right := by decide +kernel

private theorem box18909_11_gram304_run : box18909_11_gram303_left.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram303_left :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram303_left

private def box18909_11_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram303_left 0 0 5 9 (161652251252568) false).map Grid.toRows)
private def box18909_11_gram304_left : Option (Grid 12) := box18909_11_gram304_leftRows.map Grid.ofRows
private theorem box18909_11_gram304_left_eq : splitChild? row18909Orientation.signs box18909_11_gram303_left 0 0 5 9 (161652251252568) false = box18909_11_gram304_left := by decide +kernel

private def box18909_11_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram303_left 0 0 5 9 (161652251252568) true).map Grid.toRows)
private def box18909_11_gram304_right : Option (Grid 12) := box18909_11_gram304_rightRows.map Grid.ofRows
private theorem box18909_11_gram304_right_eq : splitChild? row18909Orientation.signs box18909_11_gram303_left 0 0 5 9 (161652251252568) true = box18909_11_gram304_right := by decide +kernel

private def box18909_11_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram304_left.bind (run row18909Orientation.signs 19 0x3210a19560526532a9515021213063203210a1956052a9515021213032106395a19561952195))).map Grid.toRows)
private def box18909_11_gram305_run0 : Option (Grid 12) := box18909_11_gram305_run0Rows.map Grid.ofRows
private theorem box18909_11_gram305_run0_eq : (box18909_11_gram304_left.bind (run row18909Orientation.signs 19 0x3210a19560526532a9515021213063203210a1956052a9515021213032106395a19561952195)) = box18909_11_gram305_run0 := by decide +kernel

private theorem box18909_11_gram305_run : box18909_11_gram304_left.bind (run row18909Orientation.signs 19 0x3210a19560526532a9515021213063203210a1956052a9515021213032106395a19561952195) = box18909_11_gram305_run0 :=
  box18909_11_gram305_run0_eq

private def box18909_11_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram305_run0 0 0 1 9 (55013483816505) false).map Grid.toRows)
private def box18909_11_gram305_left : Option (Grid 12) := box18909_11_gram305_leftRows.map Grid.ofRows
private theorem box18909_11_gram305_left_eq : splitChild? row18909Orientation.signs box18909_11_gram305_run0 0 0 1 9 (55013483816505) false = box18909_11_gram305_left := by decide +kernel

private def box18909_11_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram305_run0 0 0 1 9 (55013483816505) true).map Grid.toRows)
private def box18909_11_gram305_right : Option (Grid 12) := box18909_11_gram305_rightRows.map Grid.ofRows
private theorem box18909_11_gram305_right_eq : splitChild? row18909Orientation.signs box18909_11_gram305_run0 0 0 1 9 (55013483816505) true = box18909_11_gram305_right := by decide +kernel

private def box18909_11_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram305_left.bind (run row18909Orientation.signs 13 0x925192312130321093a72195a3529132a2913291a971a9519251))).map Grid.toRows)
private def box18909_11_gram306_run0 : Option (Grid 12) := box18909_11_gram306_run0Rows.map Grid.ofRows
private theorem box18909_11_gram306_run0_eq : (box18909_11_gram305_left.bind (run row18909Orientation.signs 13 0x925192312130321093a72195a3529132a2913291a971a9519251)) = box18909_11_gram306_run0 := by decide +kernel

private theorem box18909_11_gram306_run : box18909_11_gram305_left.bind (run row18909Orientation.signs 13 0x925192312130321093a72195a3529132a2913291a971a9519251) = box18909_11_gram306_run0 :=
  box18909_11_gram306_run0_eq

def box18909_11_gram306 : Tree 12 := .close 13 0x925192312130321093a72195a3529132a2913291a971a9519251
private theorem box18909_11_gram306_checked : box18909_11_gram306.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram305_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram306_run (by decide +kernel)

private def box18909_11_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram305_right.bind (run row18909Orientation.signs 21 0xa397a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a195549192519051))).map Grid.toRows)
private def box18909_11_gram307_run0 : Option (Grid 12) := box18909_11_gram307_run0Rows.map Grid.ofRows
private theorem box18909_11_gram307_run0_eq : (box18909_11_gram305_right.bind (run row18909Orientation.signs 21 0xa397a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a195549192519051)) = box18909_11_gram307_run0 := by decide +kernel

private theorem box18909_11_gram307_run : box18909_11_gram305_right.bind (run row18909Orientation.signs 21 0xa397a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a195549192519051) = box18909_11_gram307_run0 :=
  box18909_11_gram307_run0_eq

private def box18909_11_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram307_run0 0 0 3 9 (-94017899261327) false).map Grid.toRows)
private def box18909_11_gram307_left : Option (Grid 12) := box18909_11_gram307_leftRows.map Grid.ofRows
private theorem box18909_11_gram307_left_eq : splitChild? row18909Orientation.signs box18909_11_gram307_run0 0 0 3 9 (-94017899261327) false = box18909_11_gram307_left := by decide +kernel

private def box18909_11_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram307_run0 0 0 3 9 (-94017899261327) true).map Grid.toRows)
private def box18909_11_gram307_right : Option (Grid 12) := box18909_11_gram307_rightRows.map Grid.ofRows
private theorem box18909_11_gram307_right_eq : splitChild? row18909Orientation.signs box18909_11_gram307_run0 0 0 3 9 (-94017899261327) true = box18909_11_gram307_right := by decide +kernel

private def box18909_11_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram307_left.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a031a397a052a291))).map Grid.toRows)
private def box18909_11_gram308_run0 : Option (Grid 12) := box18909_11_gram308_run0Rows.map Grid.ofRows
private theorem box18909_11_gram308_run0_eq : (box18909_11_gram307_left.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a031a397a052a291)) = box18909_11_gram308_run0 := by decide +kernel

private theorem box18909_11_gram308_run : box18909_11_gram307_left.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a031a397a052a291) = box18909_11_gram308_run0 :=
  box18909_11_gram308_run0_eq

def box18909_11_gram308 : Tree 12 := .close 8 0x10a3a352a052a231a031a397a052a291
private theorem box18909_11_gram308_checked : box18909_11_gram308.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram307_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram308_run (by decide +kernel)

private def box18909_11_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram307_right.bind (run row18909Orientation.signs 32 0x10a3a052a397a1656194a653a25350626152653260a16391a951a031a6216321a39791a5a1656194a973a653a3526152a05265326391a951a6216321a39791a5a1656194a973a653a253a352615265326391a951a6216321a39791a5a1956194a973a253a35261526532a95164516321a397a1956194a253a352a691a971a9516451a397a195a29361526532a971a9516390a1957193a9536092a352a291a9519031))).map Grid.toRows)
private def box18909_11_gram309_run0 : Option (Grid 12) := box18909_11_gram309_run0Rows.map Grid.ofRows
private theorem box18909_11_gram309_run0_eq : (box18909_11_gram307_right.bind (run row18909Orientation.signs 32 0x10a3a052a397a1656194a653a25350626152653260a16391a951a031a6216321a39791a5a1656194a973a653a3526152a05265326391a951a6216321a39791a5a1656194a973a653a253a352615265326391a951a6216321a39791a5a1956194a973a253a35261526532a95164516321a397a1956194a253a352a691a971a9516451a397a195a29361526532a971a9516390a1957193a9536092a352a291a9519031)) = box18909_11_gram309_run0 := by decide +kernel

private def box18909_11_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram309_run0.bind (run row18909Orientation.signs 32 0x10a3a052a397a1656194a653a25350626152653260a16391a951a031a6216321a39791a5a1656194a973a653a3526152a05265326391a951a6216321a39791a5a1656194a973a653a253a352615265326391a951a6216321a39791a5a1956194a973))).map Grid.toRows)
private def box18909_11_gram309_run32 : Option (Grid 12) := box18909_11_gram309_run32Rows.map Grid.ofRows
private theorem box18909_11_gram309_run32_eq : (box18909_11_gram309_run0.bind (run row18909Orientation.signs 32 0x10a3a052a397a1656194a653a25350626152653260a16391a951a031a6216321a39791a5a1656194a973a653a3526152a05265326391a951a6216321a39791a5a1656194a973a653a253a352615265326391a951a6216321a39791a5a1956194a973)) = box18909_11_gram309_run32 := by decide +kernel

private def box18909_11_gram309_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram309_run32.bind (run row18909Orientation.signs 17 0x10a3a052a397a1656194a653a25350626152653260a16391a951a031a6216321a397))).map Grid.toRows)
private def box18909_11_gram309_run64 : Option (Grid 12) := box18909_11_gram309_run64Rows.map Grid.ofRows
private theorem box18909_11_gram309_run64_eq : (box18909_11_gram309_run32.bind (run row18909Orientation.signs 17 0x10a3a052a397a1656194a653a25350626152653260a16391a951a031a6216321a397)) = box18909_11_gram309_run64 := by decide +kernel

private theorem box18909_11_gram309_run : box18909_11_gram307_right.bind (run row18909Orientation.signs 81 0x10a3a052a397a1656194a653a25350626152653260a16391a951a031a6216321a39791a5a1656194a973a653a3526152a05265326391a951a6216321a39791a5a1656194a973a653a253a352615265326391a951a6216321a39791a5a1956194a973a253a35261526532a95164516321a397a1956194a253a352a691a971a9516451a397a195a29361526532a971a9516390a1957193a9536092a352a291a9519031) = box18909_11_gram309_run64 :=
  run_from_eq row18909Orientation.signs 32 49 0x10a3a052a397a1656194a653a25350626152653260a16391a951a031a6216321a39791a5a1656194a973a653a3526152a05265326391a951a6216321a39791a5a1656194a973a653a253a352615265326391a951a6216321a39791a5a1956194a973a253a35261526532a95164516321a397a1956194a253a352a691a971a9516451a397a195a29361526532a971a9516390a1957193a9536092a352a291a9519031 box18909_11_gram309_run0_eq (run_from_eq row18909Orientation.signs 32 17 0x10a3a052a397a1656194a653a25350626152653260a16391a951a031a6216321a39791a5a1656194a973a653a3526152a05265326391a951a6216321a39791a5a1656194a973a653a253a352615265326391a951a6216321a39791a5a1956194a973 box18909_11_gram309_run32_eq (box18909_11_gram309_run64_eq))

def box18909_11_gram309 : Tree 12 := .close 81 0x10a3a052a397a1656194a653a25350626152653260a16391a951a031a6216321a39791a5a1656194a973a653a3526152a05265326391a951a6216321a39791a5a1656194a973a653a253a352615265326391a951a6216321a39791a5a1956194a973a253a35261526532a95164516321a397a1956194a253a352a691a971a9516451a397a195a29361526532a971a9516390a1957193a9536092a352a291a9519031
private theorem box18909_11_gram309_checked : box18909_11_gram309.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram307_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram309_run (by decide +kernel)

def box18909_11_gram307 : Tree 12 := .split 21 0xa397a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a195549192519051 3 9 (-94017899261327) box18909_11_gram308 box18909_11_gram309
private theorem box18909_11_gram307_checked : box18909_11_gram307.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram305_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram307_run box18909_11_gram307_left_eq box18909_11_gram307_right_eq box18909_11_gram308_checked box18909_11_gram309_checked

def box18909_11_gram305 : Tree 12 := .split 19 0x3210a19560526532a9515021213063203210a1956052a9515021213032106395a19561952195 1 9 (55013483816505) box18909_11_gram306 box18909_11_gram307
private theorem box18909_11_gram305_checked : box18909_11_gram305.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram304_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram305_run box18909_11_gram305_left_eq box18909_11_gram305_right_eq box18909_11_gram306_checked box18909_11_gram307_checked

private def box18909_11_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram304_right.bind (run row18909Orientation.signs 2 0x91529251))).map Grid.toRows)
private def box18909_11_gram310_run0 : Option (Grid 12) := box18909_11_gram310_run0Rows.map Grid.ofRows
private theorem box18909_11_gram310_run0_eq : (box18909_11_gram304_right.bind (run row18909Orientation.signs 2 0x91529251)) = box18909_11_gram310_run0 := by decide +kernel

private theorem box18909_11_gram310_run : box18909_11_gram304_right.bind (run row18909Orientation.signs 2 0x91529251) = box18909_11_gram310_run0 :=
  box18909_11_gram310_run0_eq

def box18909_11_gram310 : Tree 12 := .close 2 0x91529251
private theorem box18909_11_gram310_checked : box18909_11_gram310.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram304_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram310_run (by decide +kernel)

def box18909_11_gram304 : Tree 12 := .split 0 0x0 5 9 (161652251252568) box18909_11_gram305 box18909_11_gram310
private theorem box18909_11_gram304_checked : box18909_11_gram304.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram303_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram304_run box18909_11_gram304_left_eq box18909_11_gram304_right_eq box18909_11_gram305_checked box18909_11_gram310_checked

private def box18909_11_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram303_right.bind (run row18909Orientation.signs 13 0x9052925192319031932150212130321021959532913232919231))).map Grid.toRows)
private def box18909_11_gram311_run0 : Option (Grid 12) := box18909_11_gram311_run0Rows.map Grid.ofRows
private theorem box18909_11_gram311_run0_eq : (box18909_11_gram303_right.bind (run row18909Orientation.signs 13 0x9052925192319031932150212130321021959532913232919231)) = box18909_11_gram311_run0 := by decide +kernel

private theorem box18909_11_gram311_run : box18909_11_gram303_right.bind (run row18909Orientation.signs 13 0x9052925192319031932150212130321021959532913232919231) = box18909_11_gram311_run0 :=
  box18909_11_gram311_run0_eq

def box18909_11_gram311 : Tree 12 := .close 13 0x9052925192319031932150212130321021959532913232919231
private theorem box18909_11_gram311_checked : box18909_11_gram311.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram303_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram311_run (by decide +kernel)

def box18909_11_gram303 : Tree 12 := .split 2 0x92519041 3 9 (-71177256309251) box18909_11_gram304 box18909_11_gram311
theorem box18909_11_gram303_checked : box18909_11_gram303.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram302_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram303_run box18909_11_gram303_left_eq box18909_11_gram303_right_eq box18909_11_gram304_checked box18909_11_gram311_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
