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
private def box18909_11_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram327_left.bind (run row18909Orientation.signs 1 0x5491))).map Grid.toRows)
private def box18909_11_gram328_run0 : Option (Grid 12) := box18909_11_gram328_run0Rows.map Grid.ofRows
private theorem box18909_11_gram328_run0_eq : (box18909_11_gram327_left.bind (run row18909Orientation.signs 1 0x5491)) = box18909_11_gram328_run0 := by decide +kernel

private theorem box18909_11_gram328_run : box18909_11_gram327_left.bind (run row18909Orientation.signs 1 0x5491) = box18909_11_gram328_run0 :=
  box18909_11_gram328_run0_eq

private def box18909_11_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram328_run0 0 0 3 9 (-48336613357175) false).map Grid.toRows)
private def box18909_11_gram328_left : Option (Grid 12) := box18909_11_gram328_leftRows.map Grid.ofRows
private theorem box18909_11_gram328_left_eq : splitChild? row18909Orientation.signs box18909_11_gram328_run0 0 0 3 9 (-48336613357175) false = box18909_11_gram328_left := by decide +kernel

private def box18909_11_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram328_run0 0 0 3 9 (-48336613357175) true).map Grid.toRows)
private def box18909_11_gram328_right : Option (Grid 12) := box18909_11_gram328_rightRows.map Grid.ofRows
private theorem box18909_11_gram328_right_eq : splitChild? row18909Orientation.signs box18909_11_gram328_run0 0 0 3 9 (-48336613357175) true = box18909_11_gram328_right := by decide +kernel

private def box18909_11_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram328_left.bind (run row18909Orientation.signs 3 0x925398319031))).map Grid.toRows)
private def box18909_11_gram329_run0 : Option (Grid 12) := box18909_11_gram329_run0Rows.map Grid.ofRows
private theorem box18909_11_gram329_run0_eq : (box18909_11_gram328_left.bind (run row18909Orientation.signs 3 0x925398319031)) = box18909_11_gram329_run0 := by decide +kernel

private theorem box18909_11_gram329_run : box18909_11_gram328_left.bind (run row18909Orientation.signs 3 0x925398319031) = box18909_11_gram329_run0 :=
  box18909_11_gram329_run0_eq

private def box18909_11_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram329_run0 0 0 5 9 (146887587047341) false).map Grid.toRows)
private def box18909_11_gram329_left : Option (Grid 12) := box18909_11_gram329_leftRows.map Grid.ofRows
private theorem box18909_11_gram329_left_eq : splitChild? row18909Orientation.signs box18909_11_gram329_run0 0 0 5 9 (146887587047341) false = box18909_11_gram329_left := by decide +kernel

private def box18909_11_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram329_run0 0 0 5 9 (146887587047341) true).map Grid.toRows)
private def box18909_11_gram329_right : Option (Grid 12) := box18909_11_gram329_rightRows.map Grid.ofRows
private theorem box18909_11_gram329_right_eq : splitChild? row18909Orientation.signs box18909_11_gram329_run0 0 0 5 9 (146887587047341) true = box18909_11_gram329_right := by decide +kernel

private def box18909_11_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram329_left.bind (run row18909Orientation.signs 29 0x3290905150212130639032909051502121303290a19590515021213021533290905150212130a9713290905150212130329063954395a1959051))).map Grid.toRows)
private def box18909_11_gram330_run0 : Option (Grid 12) := box18909_11_gram330_run0Rows.map Grid.ofRows
private theorem box18909_11_gram330_run0_eq : (box18909_11_gram329_left.bind (run row18909Orientation.signs 29 0x3290905150212130639032909051502121303290a19590515021213021533290905150212130a9713290905150212130329063954395a1959051)) = box18909_11_gram330_run0 := by decide +kernel

private theorem box18909_11_gram330_run : box18909_11_gram329_left.bind (run row18909Orientation.signs 29 0x3290905150212130639032909051502121303290a19590515021213021533290905150212130a9713290905150212130329063954395a1959051) = box18909_11_gram330_run0 :=
  box18909_11_gram330_run0_eq

private def box18909_11_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram330_run0 0 0 1 9 (97996411221940) false).map Grid.toRows)
private def box18909_11_gram330_left : Option (Grid 12) := box18909_11_gram330_leftRows.map Grid.ofRows
private theorem box18909_11_gram330_left_eq : splitChild? row18909Orientation.signs box18909_11_gram330_run0 0 0 1 9 (97996411221940) false = box18909_11_gram330_left := by decide +kernel

private def box18909_11_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram330_run0 0 0 1 9 (97996411221940) true).map Grid.toRows)
private def box18909_11_gram330_right : Option (Grid 12) := box18909_11_gram330_rightRows.map Grid.ofRows
private theorem box18909_11_gram330_right_eq : splitChild? row18909Orientation.signs box18909_11_gram330_run0 0 0 1 9 (97996411221940) true = box18909_11_gram330_right := by decide +kernel

private def box18909_11_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram330_left.bind (run row18909Orientation.signs 32 0x634164316321432163902130321042962193926390636152605265326391923160316321502163902130321061942193609261526052653264a1a691a491a971a45192519051534150216390923021303210a19561957193219392536092615260526532549153914391a971a9519251903150212130))).map Grid.toRows)
private def box18909_11_gram331_run0 : Option (Grid 12) := box18909_11_gram331_run0Rows.map Grid.ofRows
private theorem box18909_11_gram331_run0_eq : (box18909_11_gram330_left.bind (run row18909Orientation.signs 32 0x634164316321432163902130321042962193926390636152605265326391923160316321502163902130321061942193609261526052653264a1a691a491a971a45192519051534150216390923021303210a19561957193219392536092615260526532549153914391a971a9519251903150212130)) = box18909_11_gram331_run0 := by decide +kernel

private def box18909_11_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram331_run0.bind (run row18909Orientation.signs 27 0x634164316321432163902130321042962193926390636152605265326391923160316321502163902130321061942193609261526052))).map Grid.toRows)
private def box18909_11_gram331_run32 : Option (Grid 12) := box18909_11_gram331_run32Rows.map Grid.ofRows
private theorem box18909_11_gram331_run32_eq : (box18909_11_gram331_run0.bind (run row18909Orientation.signs 27 0x634164316321432163902130321042962193926390636152605265326391923160316321502163902130321061942193609261526052)) = box18909_11_gram331_run32 := by decide +kernel

private theorem box18909_11_gram331_run : box18909_11_gram330_left.bind (run row18909Orientation.signs 59 0x634164316321432163902130321042962193926390636152605265326391923160316321502163902130321061942193609261526052653264a1a691a491a971a45192519051534150216390923021303210a19561957193219392536092615260526532549153914391a971a9519251903150212130) = box18909_11_gram331_run32 :=
  run_from_eq row18909Orientation.signs 32 27 0x634164316321432163902130321042962193926390636152605265326391923160316321502163902130321061942193609261526052653264a1a691a491a971a45192519051534150216390923021303210a19561957193219392536092615260526532549153914391a971a9519251903150212130 box18909_11_gram331_run0_eq (box18909_11_gram331_run32_eq)

def box18909_11_gram331 : Tree 12 := .close 59 0x634164316321432163902130321042962193926390636152605265326391923160316321502163902130321061942193609261526052653264a1a691a491a971a45192519051534150216390923021303210a19561957193219392536092615260526532549153914391a971a9519251903150212130
private theorem box18909_11_gram331_checked : box18909_11_gram331.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram330_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram331_run (by decide +kernel)

private def box18909_11_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram330_right.bind (run row18909Orientation.signs 32 0x40b8b496b9809840b06260529051605150212130b2a621939263506265326391a2616051a621632150213290213092a5619461526532a69164916391a971a261a951a2519051502132902130a195619461526532a6916391a97164519051502132902130619471936453925321536152653240316390329071946052549143919031))).map Grid.toRows)
private def box18909_11_gram332_run0 : Option (Grid 12) := box18909_11_gram332_run0Rows.map Grid.ofRows
private theorem box18909_11_gram332_run0_eq : (box18909_11_gram330_right.bind (run row18909Orientation.signs 32 0x40b8b496b9809840b06260529051605150212130b2a621939263506265326391a2616051a621632150213290213092a5619461526532a69164916391a971a261a951a2519051502132902130a195619461526532a6916391a97164519051502132902130619471936453925321536152653240316390329071946052549143919031)) = box18909_11_gram332_run0 := by decide +kernel

private def box18909_11_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram332_run0.bind (run row18909Orientation.signs 32 0x40b8b496b9809840b06260529051605150212130b2a621939263506265326391a2616051a621632150213290213092a5619461526532a69164916391a971a261a951))).map Grid.toRows)
private def box18909_11_gram332_run32 : Option (Grid 12) := box18909_11_gram332_run32Rows.map Grid.ofRows
private theorem box18909_11_gram332_run32_eq : (box18909_11_gram332_run0.bind (run row18909Orientation.signs 32 0x40b8b496b9809840b06260529051605150212130b2a621939263506265326391a2616051a621632150213290213092a5619461526532a69164916391a971a261a951)) = box18909_11_gram332_run32 := by decide +kernel

private def box18909_11_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram332_run32.bind (run row18909Orientation.signs 1 0x40b8))).map Grid.toRows)
private def box18909_11_gram332_run64 : Option (Grid 12) := box18909_11_gram332_run64Rows.map Grid.ofRows
private theorem box18909_11_gram332_run64_eq : (box18909_11_gram332_run32.bind (run row18909Orientation.signs 1 0x40b8)) = box18909_11_gram332_run64 := by decide +kernel

private theorem box18909_11_gram332_run : box18909_11_gram330_right.bind (run row18909Orientation.signs 65 0x40b8b496b9809840b06260529051605150212130b2a621939263506265326391a2616051a621632150213290213092a5619461526532a69164916391a971a261a951a2519051502132902130a195619461526532a6916391a97164519051502132902130619471936453925321536152653240316390329071946052549143919031) = box18909_11_gram332_run64 :=
  run_from_eq row18909Orientation.signs 32 33 0x40b8b496b9809840b06260529051605150212130b2a621939263506265326391a2616051a621632150213290213092a5619461526532a69164916391a971a261a951a2519051502132902130a195619461526532a6916391a97164519051502132902130619471936453925321536152653240316390329071946052549143919031 box18909_11_gram332_run0_eq (run_from_eq row18909Orientation.signs 32 1 0x40b8b496b9809840b06260529051605150212130b2a621939263506265326391a2616051a621632150213290213092a5619461526532a69164916391a971a261a951 box18909_11_gram332_run32_eq (box18909_11_gram332_run64_eq))

def box18909_11_gram332 : Tree 12 := .close 65 0x40b8b496b9809840b06260529051605150212130b2a621939263506265326391a2616051a621632150213290213092a5619461526532a69164916391a971a261a951a2519051502132902130a195619461526532a6916391a97164519051502132902130619471936453925321536152653240316390329071946052549143919031
private theorem box18909_11_gram332_checked : box18909_11_gram332.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram330_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram332_run (by decide +kernel)

def box18909_11_gram330 : Tree 12 := .split 29 0x3290905150212130639032909051502121303290a19590515021213021533290905150212130a9713290905150212130329063954395a1959051 1 9 (97996411221940) box18909_11_gram331 box18909_11_gram332
private theorem box18909_11_gram330_checked : box18909_11_gram330.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram329_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram330_run box18909_11_gram330_left_eq box18909_11_gram330_right_eq box18909_11_gram331_checked box18909_11_gram332_checked

private def box18909_11_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram329_right.bind (run row18909Orientation.signs 32 0xa941a9b0a4b0b980b4809840a495a1659165b065a973b562b0625062a3526152a052605265326391a26160514051a621a195b265b5625362506261526532a6916391a971a261a251905160516321502121303210a397a19521956194925361526532a691a971a9516451639021303210615260526532905150216390213032106395a19561952195549192519051))).map Grid.toRows)
private def box18909_11_gram333_run0 : Option (Grid 12) := box18909_11_gram333_run0Rows.map Grid.ofRows
private theorem box18909_11_gram333_run0_eq : (box18909_11_gram329_right.bind (run row18909Orientation.signs 32 0xa941a9b0a4b0b980b4809840a495a1659165b065a973b562b0625062a3526152a052605265326391a26160514051a621a195b265b5625362506261526532a6916391a971a261a251905160516321502121303210a397a19521956194925361526532a691a971a9516451639021303210615260526532905150216390213032106395a19561952195549192519051)) = box18909_11_gram333_run0 := by decide +kernel

private def box18909_11_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram333_run0.bind (run row18909Orientation.signs 32 0xa941a9b0a4b0b980b4809840a495a1659165b065a973b562b0625062a3526152a052605265326391a26160514051a621a195b265b5625362506261526532a6916391a971a261a251905160516321))).map Grid.toRows)
private def box18909_11_gram333_run32 : Option (Grid 12) := box18909_11_gram333_run32Rows.map Grid.ofRows
private theorem box18909_11_gram333_run32_eq : (box18909_11_gram333_run0.bind (run row18909Orientation.signs 32 0xa941a9b0a4b0b980b4809840a495a1659165b065a973b562b0625062a3526152a052605265326391a26160514051a621a195b265b5625362506261526532a6916391a971a261a251905160516321)) = box18909_11_gram333_run32 := by decide +kernel

private def box18909_11_gram333_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram333_run32.bind (run row18909Orientation.signs 7 0xa941a9b0a4b0b980b4809840a495))).map Grid.toRows)
private def box18909_11_gram333_run64 : Option (Grid 12) := box18909_11_gram333_run64Rows.map Grid.ofRows
private theorem box18909_11_gram333_run64_eq : (box18909_11_gram333_run32.bind (run row18909Orientation.signs 7 0xa941a9b0a4b0b980b4809840a495)) = box18909_11_gram333_run64 := by decide +kernel

private theorem box18909_11_gram333_run : box18909_11_gram329_right.bind (run row18909Orientation.signs 71 0xa941a9b0a4b0b980b4809840a495a1659165b065a973b562b0625062a3526152a052605265326391a26160514051a621a195b265b5625362506261526532a6916391a971a261a251905160516321502121303210a397a19521956194925361526532a691a971a9516451639021303210615260526532905150216390213032106395a19561952195549192519051) = box18909_11_gram333_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0xa941a9b0a4b0b980b4809840a495a1659165b065a973b562b0625062a3526152a052605265326391a26160514051a621a195b265b5625362506261526532a6916391a971a261a251905160516321502121303210a397a19521956194925361526532a691a971a9516451639021303210615260526532905150216390213032106395a19561952195549192519051 box18909_11_gram333_run0_eq (run_from_eq row18909Orientation.signs 32 7 0xa941a9b0a4b0b980b4809840a495a1659165b065a973b562b0625062a3526152a052605265326391a26160514051a621a195b265b5625362506261526532a6916391a971a261a251905160516321 box18909_11_gram333_run32_eq (box18909_11_gram333_run64_eq))

def box18909_11_gram333 : Tree 12 := .close 71 0xa941a9b0a4b0b980b4809840a495a1659165b065a973b562b0625062a3526152a052605265326391a26160514051a621a195b265b5625362506261526532a6916391a971a261a251905160516321502121303210a397a19521956194925361526532a691a971a9516451639021303210615260526532905150216390213032106395a19561952195549192519051
private theorem box18909_11_gram333_checked : box18909_11_gram333.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram329_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram333_run (by decide +kernel)

def box18909_11_gram329 : Tree 12 := .split 3 0x925398319031 5 9 (146887587047341) box18909_11_gram330 box18909_11_gram333
private theorem box18909_11_gram329_checked : box18909_11_gram329.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram328_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram329_run box18909_11_gram329_left_eq box18909_11_gram329_right_eq box18909_11_gram330_checked box18909_11_gram333_checked

private def box18909_11_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram328_right.bind (run row18909Orientation.signs 23 0x43212130321042966493219363929251923163902130321021936052439192515021213032104395219392539031))).map Grid.toRows)
private def box18909_11_gram334_run0 : Option (Grid 12) := box18909_11_gram334_run0Rows.map Grid.ofRows
private theorem box18909_11_gram334_run0_eq : (box18909_11_gram328_right.bind (run row18909Orientation.signs 23 0x43212130321042966493219363929251923163902130321021936052439192515021213032104395219392539031)) = box18909_11_gram334_run0 := by decide +kernel

private theorem box18909_11_gram334_run : box18909_11_gram328_right.bind (run row18909Orientation.signs 23 0x43212130321042966493219363929251923163902130321021936052439192515021213032104395219392539031) = box18909_11_gram334_run0 :=
  box18909_11_gram334_run0_eq

def box18909_11_gram334 : Tree 12 := .close 23 0x43212130321042966493219363929251923163902130321021936052439192515021213032104395219392539031
private theorem box18909_11_gram334_checked : box18909_11_gram334.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram328_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram334_run (by decide +kernel)

def box18909_11_gram328 : Tree 12 := .split 1 0x5491 3 9 (-48336613357175) box18909_11_gram329 box18909_11_gram334
theorem box18909_11_gram328_checked : box18909_11_gram328.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram327_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram328_run box18909_11_gram328_left_eq box18909_11_gram328_right_eq box18909_11_gram329_checked box18909_11_gram334_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
