module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30323 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30323_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30323Pattern row30323Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30323_4_start : Option (Grid 12) := box30323_4_startRows.map Grid.ofRows
private theorem box30323_4_start_eq : (some (angleStart row30323Pattern row30323Cuts (208221114021707, 208590549928640))) = box30323_4_start := by decide +kernel

private def box30323_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_4_start.bind (run row30323Orientation.signs 29 0xa4b974a9b495b195719591b45471b1957195917591b4a4b954b992a571a5b495b195a19595ba72ba95b7a4b754b753a782a671b572a591b498a3))).map Grid.toRows)
private def box30323_4_gram0_run0 : Option (Grid 12) := box30323_4_gram0_run0Rows.map Grid.ofRows
private theorem box30323_4_gram0_run0_eq : (box30323_4_start.bind (run row30323Orientation.signs 29 0xa4b974a9b495b195719591b45471b1957195917591b4a4b954b992a571a5b495b195a19595ba72ba95b7a4b754b753a782a671b572a591b498a3)) = box30323_4_gram0_run0 := by decide +kernel

private theorem box30323_4_gram0_run : box30323_4_start.bind (run row30323Orientation.signs 29 0xa4b974a9b495b195719591b45471b1957195917591b4a4b954b992a571a5b495b195a19595ba72ba95b7a4b754b753a782a671b572a591b498a3) = box30323_4_gram0_run0 :=
  box30323_4_gram0_run0_eq

private def box30323_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_4_gram0_run0 0 0 8 9 (80735492289545) false).map Grid.toRows)
private def box30323_4_gram0_left : Option (Grid 12) := box30323_4_gram0_leftRows.map Grid.ofRows
private theorem box30323_4_gram0_left_eq : splitChild? row30323Orientation.signs box30323_4_gram0_run0 0 0 8 9 (80735492289545) false = box30323_4_gram0_left := by decide +kernel

private def box30323_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_4_gram0_run0 0 0 8 9 (80735492289545) true).map Grid.toRows)
private def box30323_4_gram0_right : Option (Grid 12) := box30323_4_gram0_rightRows.map Grid.ofRows
private theorem box30323_4_gram0_right_eq : splitChild? row30323Orientation.signs box30323_4_gram0_run0 0 0 8 9 (80735492289545) true = box30323_4_gram0_right := by decide +kernel

private def box30323_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_4_gram0_left.bind (run row30323Orientation.signs 25 0x82a6429692a581a5a28592857285a8b987b982a6b685a2859864a8b985b9649882a665949864a8b964989864649898646498))).map Grid.toRows)
private def box30323_4_gram1_run0 : Option (Grid 12) := box30323_4_gram1_run0Rows.map Grid.ofRows
private theorem box30323_4_gram1_run0_eq : (box30323_4_gram0_left.bind (run row30323Orientation.signs 25 0x82a6429692a581a5a28592857285a8b987b982a6b685a2859864a8b985b9649882a665949864a8b964989864649898646498)) = box30323_4_gram1_run0 := by decide +kernel

private theorem box30323_4_gram1_run : box30323_4_gram0_left.bind (run row30323Orientation.signs 25 0x82a6429692a581a5a28592857285a8b987b982a6b685a2859864a8b985b9649882a665949864a8b964989864649898646498) = box30323_4_gram1_run0 :=
  box30323_4_gram1_run0_eq

private def box30323_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_4_gram1_run0 0 0 8 9 (60687688377074) false).map Grid.toRows)
private def box30323_4_gram1_left : Option (Grid 12) := box30323_4_gram1_leftRows.map Grid.ofRows
private theorem box30323_4_gram1_left_eq : splitChild? row30323Orientation.signs box30323_4_gram1_run0 0 0 8 9 (60687688377074) false = box30323_4_gram1_left := by decide +kernel

private def box30323_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_4_gram1_run0 0 0 8 9 (60687688377074) true).map Grid.toRows)
private def box30323_4_gram1_right : Option (Grid 12) := box30323_4_gram1_rightRows.map Grid.ofRows
private theorem box30323_4_gram1_right_eq : splitChild? row30323Orientation.signs box30323_4_gram1_run0 0 0 8 9 (60687688377074) true = box30323_4_gram1_right := by decide +kernel

private def box30323_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_4_gram1_left.bind (run row30323Orientation.signs 1 0x9684))).map Grid.toRows)
private def box30323_4_gram2_run0 : Option (Grid 12) := box30323_4_gram2_run0Rows.map Grid.ofRows
private theorem box30323_4_gram2_run0_eq : (box30323_4_gram1_left.bind (run row30323Orientation.signs 1 0x9684)) = box30323_4_gram2_run0 := by decide +kernel

private theorem box30323_4_gram2_run : box30323_4_gram1_left.bind (run row30323Orientation.signs 1 0x9684) = box30323_4_gram2_run0 :=
  box30323_4_gram2_run0_eq

def box30323_4_gram2 : Tree 12 := .close 1 0x9684
private theorem box30323_4_gram2_checked : box30323_4_gram2.checkToFrom row30323Orientation.signs (fun _ => false) box30323_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30323_4_gram2_run (by decide +kernel)

private def box30323_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_4_gram1_right.bind (run row30323Orientation.signs 32 0x321032a8a3b731b7b3878296217692a5b19571957685a2859285728591b46594617482a3718331203210a8b987b985b954b976b832a8b6986598b4986498a3b731b7b38782968795a2859285819421747254))).map Grid.toRows)
private def box30323_4_gram3_run0 : Option (Grid 12) := box30323_4_gram3_run0Rows.map Grid.ofRows
private theorem box30323_4_gram3_run0_eq : (box30323_4_gram1_right.bind (run row30323Orientation.signs 32 0x321032a8a3b731b7b3878296217692a5b19571957685a2859285728591b46594617482a3718331203210a8b987b985b954b976b832a8b6986598b4986498a3b731b7b38782968795a2859285819421747254)) = box30323_4_gram3_run0 := by decide +kernel

private def box30323_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_4_gram3_run0.bind (run row30323Orientation.signs 9 0x321032a8a3b731b7b3878296217692a5b195))).map Grid.toRows)
private def box30323_4_gram3_run32 : Option (Grid 12) := box30323_4_gram3_run32Rows.map Grid.ofRows
private theorem box30323_4_gram3_run32_eq : (box30323_4_gram3_run0.bind (run row30323Orientation.signs 9 0x321032a8a3b731b7b3878296217692a5b195)) = box30323_4_gram3_run32 := by decide +kernel

private theorem box30323_4_gram3_run : box30323_4_gram1_right.bind (run row30323Orientation.signs 41 0x321032a8a3b731b7b3878296217692a5b19571957685a2859285728591b46594617482a3718331203210a8b987b985b954b976b832a8b6986598b4986498a3b731b7b38782968795a2859285819421747254) = box30323_4_gram3_run32 :=
  run_from_eq row30323Orientation.signs 32 9 0x321032a8a3b731b7b3878296217692a5b19571957685a2859285728591b46594617482a3718331203210a8b987b985b954b976b832a8b6986598b4986498a3b731b7b38782968795a2859285819421747254 box30323_4_gram3_run0_eq (box30323_4_gram3_run32_eq)

def box30323_4_gram3 : Tree 12 := .close 41 0x321032a8a3b731b7b3878296217692a5b19571957685a2859285728591b46594617482a3718331203210a8b987b985b954b976b832a8b6986598b4986498a3b731b7b38782968795a2859285819421747254
private theorem box30323_4_gram3_checked : box30323_4_gram3.checkToFrom row30323Orientation.signs (fun _ => false) box30323_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30323_4_gram3_run (by decide +kernel)

def box30323_4_gram1 : Tree 12 := .split 25 0x82a6429692a581a5a28592857285a8b987b982a6b685a2859864a8b985b9649882a665949864a8b964989864649898646498 8 9 (60687688377074) box30323_4_gram2 box30323_4_gram3
private theorem box30323_4_gram1_checked : box30323_4_gram1.checkToFrom row30323Orientation.signs (fun _ => false) box30323_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30323_4_gram1_run box30323_4_gram1_left_eq box30323_4_gram1_right_eq box30323_4_gram2_checked box30323_4_gram3_checked

private def box30323_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_4_gram0_right.bind (run row30323Orientation.signs 18 0xa4b974a993b753b7b495719591b45471a4b974a993a86498b3988296b495b19591b45471))).map Grid.toRows)
private def box30323_4_gram4_run0 : Option (Grid 12) := box30323_4_gram4_run0Rows.map Grid.ofRows
private theorem box30323_4_gram4_run0_eq : (box30323_4_gram0_right.bind (run row30323Orientation.signs 18 0xa4b974a993b753b7b495719591b45471a4b974a993a86498b3988296b495b19591b45471)) = box30323_4_gram4_run0 := by decide +kernel

private theorem box30323_4_gram4_run : box30323_4_gram0_right.bind (run row30323Orientation.signs 18 0xa4b974a993b753b7b495719591b45471a4b974a993a86498b3988296b495b19591b45471) = box30323_4_gram4_run0 :=
  box30323_4_gram4_run0_eq

private def box30323_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_4_gram4_run0 0 0 8 9 (107809157692088) false).map Grid.toRows)
private def box30323_4_gram4_left : Option (Grid 12) := box30323_4_gram4_leftRows.map Grid.ofRows
private theorem box30323_4_gram4_left_eq : splitChild? row30323Orientation.signs box30323_4_gram4_run0 0 0 8 9 (107809157692088) false = box30323_4_gram4_left := by decide +kernel

private def box30323_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_4_gram4_run0 0 0 8 9 (107809157692088) true).map Grid.toRows)
private def box30323_4_gram4_right : Option (Grid 12) := box30323_4_gram4_rightRows.map Grid.ofRows
private theorem box30323_4_gram4_right_eq : splitChild? row30323Orientation.signs box30323_4_gram4_run0 0 0 8 9 (107809157692088) true = box30323_4_gram4_right := by decide +kernel

private def box30323_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_4_gram4_left.bind (run row30323Orientation.signs 32 0xb910b0988096908680a3b0939063b0526052a05190515021213032a8829621b53195b285a2859285a17565a853a88296928591b46594a8b985b954b9b4986498))).map Grid.toRows)
private def box30323_4_gram5_run0 : Option (Grid 12) := box30323_4_gram5_run0Rows.map Grid.ofRows
private theorem box30323_4_gram5_run0_eq : (box30323_4_gram4_left.bind (run row30323Orientation.signs 32 0xb910b0988096908680a3b0939063b0526052a05190515021213032a8829621b53195b285a2859285a17565a853a88296928591b46594a8b985b954b9b4986498)) = box30323_4_gram5_run0 := by decide +kernel

private theorem box30323_4_gram5_run : box30323_4_gram4_left.bind (run row30323Orientation.signs 32 0xb910b0988096908680a3b0939063b0526052a05190515021213032a8829621b53195b285a2859285a17565a853a88296928591b46594a8b985b954b9b4986498) = box30323_4_gram5_run0 :=
  box30323_4_gram5_run0_eq

def box30323_4_gram5 : Tree 12 := .close 32 0xb910b0988096908680a3b0939063b0526052a05190515021213032a8829621b53195b285a2859285a17565a853a88296928591b46594a8b985b954b9b4986498
private theorem box30323_4_gram5_checked : box30323_4_gram5.checkToFrom row30323Orientation.signs (fun _ => false) box30323_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30323_4_gram5_run (by decide +kernel)

private def box30323_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_4_gram4_right.bind (run row30323Orientation.signs 32 0x432121303120321043a932a8a3b782a68296429621b5b2953195b28593759284a893a69342714251213053b931b993a863a872a832a86498b398a39882964296928687958594a8938593))).map Grid.toRows)
private def box30323_4_gram6_run0 : Option (Grid 12) := box30323_4_gram6_run0Rows.map Grid.ofRows
private theorem box30323_4_gram6_run0_eq : (box30323_4_gram4_right.bind (run row30323Orientation.signs 32 0x432121303120321043a932a8a3b782a68296429621b5b2953195b28593759284a893a69342714251213053b931b993a863a872a832a86498b398a39882964296928687958594a8938593)) = box30323_4_gram6_run0 := by decide +kernel

private def box30323_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_4_gram6_run0.bind (run row30323Orientation.signs 5 0x432121303120321043a9))).map Grid.toRows)
private def box30323_4_gram6_run32 : Option (Grid 12) := box30323_4_gram6_run32Rows.map Grid.ofRows
private theorem box30323_4_gram6_run32_eq : (box30323_4_gram6_run0.bind (run row30323Orientation.signs 5 0x432121303120321043a9)) = box30323_4_gram6_run32 := by decide +kernel

private theorem box30323_4_gram6_run : box30323_4_gram4_right.bind (run row30323Orientation.signs 37 0x432121303120321043a932a8a3b782a68296429621b5b2953195b28593759284a893a69342714251213053b931b993a863a872a832a86498b398a39882964296928687958594a8938593) = box30323_4_gram6_run32 :=
  run_from_eq row30323Orientation.signs 32 5 0x432121303120321043a932a8a3b782a68296429621b5b2953195b28593759284a893a69342714251213053b931b993a863a872a832a86498b398a39882964296928687958594a8938593 box30323_4_gram6_run0_eq (box30323_4_gram6_run32_eq)

def box30323_4_gram6 : Tree 12 := .close 37 0x432121303120321043a932a8a3b782a68296429621b5b2953195b28593759284a893a69342714251213053b931b993a863a872a832a86498b398a39882964296928687958594a8938593
private theorem box30323_4_gram6_checked : box30323_4_gram6.checkToFrom row30323Orientation.signs (fun _ => false) box30323_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box30323_4_gram6_run (by decide +kernel)

def box30323_4_gram4 : Tree 12 := .split 18 0xa4b974a993b753b7b495719591b45471a4b974a993a86498b3988296b495b19591b45471 8 9 (107809157692088) box30323_4_gram5 box30323_4_gram6
private theorem box30323_4_gram4_checked : box30323_4_gram4.checkToFrom row30323Orientation.signs (fun _ => false) box30323_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30323_4_gram4_run box30323_4_gram4_left_eq box30323_4_gram4_right_eq box30323_4_gram5_checked box30323_4_gram6_checked

def box30323_4_gram0 : Tree 12 := .split 29 0xa4b974a9b495b195719591b45471b1957195917591b4a4b954b992a571a5b495b195a19595ba72ba95b7a4b754b753a782a671b572a591b498a3 8 9 (80735492289545) box30323_4_gram1 box30323_4_gram4
private theorem box30323_4_gram0_checked : box30323_4_gram0.checkToFrom row30323Orientation.signs (fun _ => false) box30323_4_start = true :=
  Tree.checkToFrom_split_eq box30323_4_gram0_run box30323_4_gram0_left_eq box30323_4_gram0_right_eq box30323_4_gram1_checked box30323_4_gram4_checked

def box30323_4 : CoherenceTree 12 := .box box30323_4_gram0

theorem box30323_4_checked : box30323_4.withAngles row30323Pattern row30323Orientation.signs row30323Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30323Pattern) (s := row30323Orientation.signs) (cuts := row30323Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30323_4_gram0)
    box30323_4_start_eq box30323_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
