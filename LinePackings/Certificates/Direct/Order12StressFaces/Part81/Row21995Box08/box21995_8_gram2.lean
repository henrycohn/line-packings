module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_8_gram2_run : box21995_8_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram1_left

private def box21995_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram1_left 0 0 0 5 (164112083742768) false).map Grid.toRows)
private def box21995_8_gram2_left : Option (Grid 12) := box21995_8_gram2_leftRows.map Grid.ofRows
private theorem box21995_8_gram2_left_eq : splitChild? row21995Orientation.signs box21995_8_gram1_left 0 0 0 5 (164112083742768) false = box21995_8_gram2_left := by decide +kernel

private def box21995_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram1_left 0 0 0 5 (164112083742768) true).map Grid.toRows)
private def box21995_8_gram2_right : Option (Grid 12) := box21995_8_gram2_rightRows.map Grid.ofRows
private theorem box21995_8_gram2_right_eq : splitChild? row21995Orientation.signs box21995_8_gram1_left 0 0 0 5 (164112083742768) true = box21995_8_gram2_right := by decide +kernel

private def box21995_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram2_left.bind (run row21995Orientation.signs 22 0x5021215021303210215332515321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box21995_8_gram3_run0 : Option (Grid 12) := box21995_8_gram3_run0Rows.map Grid.ofRows
private theorem box21995_8_gram3_run0_eq : (box21995_8_gram2_left.bind (run row21995Orientation.signs 22 0x5021215021303210215332515321502121502130532032105021215021303210502121502130321050212150)) = box21995_8_gram3_run0 := by decide +kernel

private theorem box21995_8_gram3_run : box21995_8_gram2_left.bind (run row21995Orientation.signs 22 0x5021215021303210215332515321502121502130532032105021215021303210502121502130321050212150) = box21995_8_gram3_run0 :=
  box21995_8_gram3_run0_eq

def box21995_8_gram3 : Tree 12 := .close 22 0x5021215021303210215332515321502121502130532032105021215021303210502121502130321050212150
private theorem box21995_8_gram3_checked : box21995_8_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram3_run (by decide +kernel)

private def box21995_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram2_right.bind (run row21995Orientation.signs 3 0x213032102153))).map Grid.toRows)
private def box21995_8_gram4_run0 : Option (Grid 12) := box21995_8_gram4_run0Rows.map Grid.ofRows
private theorem box21995_8_gram4_run0_eq : (box21995_8_gram2_right.bind (run row21995Orientation.signs 3 0x213032102153)) = box21995_8_gram4_run0 := by decide +kernel

private theorem box21995_8_gram4_run : box21995_8_gram2_right.bind (run row21995Orientation.signs 3 0x213032102153) = box21995_8_gram4_run0 :=
  box21995_8_gram4_run0_eq

private def box21995_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram4_run0 0 0 1 11 (45341255885944) false).map Grid.toRows)
private def box21995_8_gram4_left : Option (Grid 12) := box21995_8_gram4_leftRows.map Grid.ofRows
private theorem box21995_8_gram4_left_eq : splitChild? row21995Orientation.signs box21995_8_gram4_run0 0 0 1 11 (45341255885944) false = box21995_8_gram4_left := by decide +kernel

private def box21995_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram4_run0 0 0 1 11 (45341255885944) true).map Grid.toRows)
private def box21995_8_gram4_right : Option (Grid 12) := box21995_8_gram4_rightRows.map Grid.ofRows
private theorem box21995_8_gram4_right_eq : splitChild? row21995Orientation.signs box21995_8_gram4_run0 0 0 1 11 (45341255885944) true = box21995_8_gram4_right := by decide +kernel

private def box21995_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram4_left.bind (run row21995Orientation.signs 22 0xa2b5a1b4a5b1b4a1a1b4b4a1a1b4b4a1a3b8a8b7b781b25121303210a1b8a8b7a1b571b5215354b1b781b751))).map Grid.toRows)
private def box21995_8_gram5_run0 : Option (Grid 12) := box21995_8_gram5_run0Rows.map Grid.ofRows
private theorem box21995_8_gram5_run0_eq : (box21995_8_gram4_left.bind (run row21995Orientation.signs 22 0xa2b5a1b4a5b1b4a1a1b4b4a1a1b4b4a1a3b8a8b7b781b25121303210a1b8a8b7a1b571b5215354b1b781b751)) = box21995_8_gram5_run0 := by decide +kernel

private theorem box21995_8_gram5_run : box21995_8_gram4_left.bind (run row21995Orientation.signs 22 0xa2b5a1b4a5b1b4a1a1b4b4a1a1b4b4a1a3b8a8b7b781b25121303210a1b8a8b7a1b571b5215354b1b781b751) = box21995_8_gram5_run0 :=
  box21995_8_gram5_run0_eq

private def box21995_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram5_run0 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box21995_8_gram5_left : Option (Grid 12) := box21995_8_gram5_leftRows.map Grid.ofRows
private theorem box21995_8_gram5_left_eq : splitChild? row21995Orientation.signs box21995_8_gram5_run0 0 0 0 5 (185612445021838) false = box21995_8_gram5_left := by decide +kernel

private def box21995_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram5_run0 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box21995_8_gram5_right : Option (Grid 12) := box21995_8_gram5_rightRows.map Grid.ofRows
private theorem box21995_8_gram5_right_eq : splitChild? row21995Orientation.signs box21995_8_gram5_run0 0 0 0 5 (185612445021838) true = box21995_8_gram5_right := by decide +kernel

private def box21995_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram5_left.bind (run row21995Orientation.signs 32 0xb19691a4a194a164916461b094a0b690a6909460a940b61061a4a094b061a051405194a0b690a6909460a1b561a4a094b052a532a5b15481b251a0514051a32191b094a0a69094602130321084a7a1b5b2838253b352b052a532a5b174b1b4a154a18451b251a0514051a321213054207120321084a7a2b5a1b5b28382537053b352a53274b1b2514051a3212130542071203210a2b5a1b57385a532b251b05170514051a321325021505310))).map Grid.toRows)
private def box21995_8_gram6_run0 : Option (Grid 12) := box21995_8_gram6_run0Rows.map Grid.ofRows
private theorem box21995_8_gram6_run0_eq : (box21995_8_gram5_left.bind (run row21995Orientation.signs 32 0xb19691a4a194a164916461b094a0b690a6909460a940b61061a4a094b061a051405194a0b690a6909460a1b561a4a094b052a532a5b15481b251a0514051a32191b094a0a69094602130321084a7a1b5b2838253b352b052a532a5b174b1b4a154a18451b251a0514051a321213054207120321084a7a2b5a1b5b28382537053b352a53274b1b2514051a3212130542071203210a2b5a1b57385a532b251b05170514051a321325021505310)) = box21995_8_gram6_run0 := by decide +kernel

private def box21995_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram6_run0.bind (run row21995Orientation.signs 32 0xb19691a4a194a164916461b094a0b690a6909460a940b61061a4a094b061a051405194a0b690a6909460a1b561a4a094b052a532a5b15481b251a0514051a32191b094a0a69094602130321084a7a1b5b2838253b352b052a532a5b174b1b4a154a18451b251a0514051a321))).map Grid.toRows)
private def box21995_8_gram6_run32 : Option (Grid 12) := box21995_8_gram6_run32Rows.map Grid.ofRows
private theorem box21995_8_gram6_run32_eq : (box21995_8_gram6_run0.bind (run row21995Orientation.signs 32 0xb19691a4a194a164916461b094a0b690a6909460a940b61061a4a094b061a051405194a0b690a6909460a1b561a4a094b052a532a5b15481b251a0514051a32191b094a0a69094602130321084a7a1b5b2838253b352b052a532a5b174b1b4a154a18451b251a0514051a321)) = box21995_8_gram6_run32 := by decide +kernel

private def box21995_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram6_run32.bind (run row21995Orientation.signs 22 0xb19691a4a194a164916461b094a0b690a6909460a940b61061a4a094b061a051405194a0b690a6909460a1b5))).map Grid.toRows)
private def box21995_8_gram6_run64 : Option (Grid 12) := box21995_8_gram6_run64Rows.map Grid.ofRows
private theorem box21995_8_gram6_run64_eq : (box21995_8_gram6_run32.bind (run row21995Orientation.signs 22 0xb19691a4a194a164916461b094a0b690a6909460a940b61061a4a094b061a051405194a0b690a6909460a1b5)) = box21995_8_gram6_run64 := by decide +kernel

private theorem box21995_8_gram6_run : box21995_8_gram5_left.bind (run row21995Orientation.signs 86 0xb19691a4a194a164916461b094a0b690a6909460a940b61061a4a094b061a051405194a0b690a6909460a1b561a4a094b052a532a5b15481b251a0514051a32191b094a0a69094602130321084a7a1b5b2838253b352b052a532a5b174b1b4a154a18451b251a0514051a321213054207120321084a7a2b5a1b5b28382537053b352a53274b1b2514051a3212130542071203210a2b5a1b57385a532b251b05170514051a321325021505310) = box21995_8_gram6_run64 :=
  run_from_eq row21995Orientation.signs 32 54 0xb19691a4a194a164916461b094a0b690a6909460a940b61061a4a094b061a051405194a0b690a6909460a1b561a4a094b052a532a5b15481b251a0514051a32191b094a0a69094602130321084a7a1b5b2838253b352b052a532a5b174b1b4a154a18451b251a0514051a321213054207120321084a7a2b5a1b5b28382537053b352a53274b1b2514051a3212130542071203210a2b5a1b57385a532b251b05170514051a321325021505310 box21995_8_gram6_run0_eq (run_from_eq row21995Orientation.signs 32 22 0xb19691a4a194a164916461b094a0b690a6909460a940b61061a4a094b061a051405194a0b690a6909460a1b561a4a094b052a532a5b15481b251a0514051a32191b094a0a69094602130321084a7a1b5b2838253b352b052a532a5b174b1b4a154a18451b251a0514051a321 box21995_8_gram6_run32_eq (box21995_8_gram6_run64_eq))

def box21995_8_gram6 : Tree 12 := .close 86 0xb19691a4a194a164916461b094a0b690a6909460a940b61061a4a094b061a051405194a0b690a6909460a1b561a4a094b052a532a5b15481b251a0514051a32191b094a0a69094602130321084a7a1b5b2838253b352b052a532a5b174b1b4a154a18451b251a0514051a321213054207120321084a7a2b5a1b5b28382537053b352a53274b1b2514051a3212130542071203210a2b5a1b57385a532b251b05170514051a321325021505310
private theorem box21995_8_gram6_checked : box21995_8_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram6_run (by decide +kernel)

private def box21995_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram5_right.bind (run row21995Orientation.signs 32 0x3210a2b5a1b52153a532a5b1a3213210a2b5a1b52153a532a5b1a321a1b5a5328451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1b251a32171203210a1b52153a5327051a3213210a2b52153b25121505310))).map Grid.toRows)
private def box21995_8_gram7_run0 : Option (Grid 12) := box21995_8_gram7_run0Rows.map Grid.ofRows
private theorem box21995_8_gram7_run0_eq : (box21995_8_gram5_right.bind (run row21995Orientation.signs 32 0x3210a2b5a1b52153a532a5b1a3213210a2b5a1b52153a532a5b1a321a1b5a5328451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1b251a32171203210a1b52153a5327051a3213210a2b52153b25121505310)) = box21995_8_gram7_run0 := by decide +kernel

private def box21995_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram7_run0.bind (run row21995Orientation.signs 9 0x3210a2b5a1b52153a532a5b1a3213210a2b5))).map Grid.toRows)
private def box21995_8_gram7_run32 : Option (Grid 12) := box21995_8_gram7_run32Rows.map Grid.ofRows
private theorem box21995_8_gram7_run32_eq : (box21995_8_gram7_run0.bind (run row21995Orientation.signs 9 0x3210a2b5a1b52153a532a5b1a3213210a2b5)) = box21995_8_gram7_run32 := by decide +kernel

private theorem box21995_8_gram7_run : box21995_8_gram5_right.bind (run row21995Orientation.signs 41 0x3210a2b5a1b52153a532a5b1a3213210a2b5a1b52153a532a5b1a321a1b5a5328451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1b251a32171203210a1b52153a5327051a3213210a2b52153b25121505310) = box21995_8_gram7_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x3210a2b5a1b52153a532a5b1a3213210a2b5a1b52153a532a5b1a321a1b5a5328451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1b251a32171203210a1b52153a5327051a3213210a2b52153b25121505310 box21995_8_gram7_run0_eq (box21995_8_gram7_run32_eq)

private def box21995_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram7_run32 0 0 1 11 (33786145142018) false).map Grid.toRows)
private def box21995_8_gram7_left : Option (Grid 12) := box21995_8_gram7_leftRows.map Grid.ofRows
private theorem box21995_8_gram7_left_eq : splitChild? row21995Orientation.signs box21995_8_gram7_run32 0 0 1 11 (33786145142018) false = box21995_8_gram7_left := by decide +kernel

private def box21995_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram7_run32 0 0 1 11 (33786145142018) true).map Grid.toRows)
private def box21995_8_gram7_right : Option (Grid 12) := box21995_8_gram7_rightRows.map Grid.ofRows
private theorem box21995_8_gram7_right_eq : splitChild? row21995Orientation.signs box21995_8_gram7_run32 0 0 1 11 (33786145142018) true = box21995_8_gram7_right := by decide +kernel

private def box21995_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram7_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251))).map Grid.toRows)
private def box21995_8_gram8_run0 : Option (Grid 12) := box21995_8_gram8_run0Rows.map Grid.ofRows
private theorem box21995_8_gram8_run0_eq : (box21995_8_gram7_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251)) = box21995_8_gram8_run0 := by decide +kernel

private theorem box21995_8_gram8_run : box21995_8_gram7_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251) = box21995_8_gram8_run0 :=
  box21995_8_gram8_run0_eq

def box21995_8_gram8 : Tree 12 := .close 3 0xb5a2a5b1b251
private theorem box21995_8_gram8_checked : box21995_8_gram8.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram8_run (by decide +kernel)

private def box21995_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram7_right.bind (run row21995Orientation.signs 32 0xa094a064a043904343a2a392a34240b1b481435194a09460a94084ba92a64296a096a2b5a06492a3a5b154b140b1b4815481a35194a0a690b4909460a640a3b843b884a7a2b5a1b5a532a8b1a5b184b174b1a0b140b1b4a1a051a32194a0b49094607120b310a1b8a2b5a1b5a532a5b1a0b170b140b1b4a1b251b051a051a321))).map Grid.toRows)
private def box21995_8_gram9_run0 : Option (Grid 12) := box21995_8_gram9_run0Rows.map Grid.ofRows
private theorem box21995_8_gram9_run0_eq : (box21995_8_gram7_right.bind (run row21995Orientation.signs 32 0xa094a064a043904343a2a392a34240b1b481435194a09460a94084ba92a64296a096a2b5a06492a3a5b154b140b1b4815481a35194a0a690b4909460a640a3b843b884a7a2b5a1b5a532a8b1a5b184b174b1a0b140b1b4a1a051a32194a0b49094607120b310a1b8a2b5a1b5a532a5b1a0b170b140b1b4a1b251b051a051a321)) = box21995_8_gram9_run0 := by decide +kernel

private def box21995_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram9_run0.bind (run row21995Orientation.signs 32 0xa094a064a043904343a2a392a34240b1b481435194a09460a94084ba92a64296a096a2b5a06492a3a5b154b140b1b4815481a35194a0a690b4909460a640a3b8))).map Grid.toRows)
private def box21995_8_gram9_run32 : Option (Grid 12) := box21995_8_gram9_run32Rows.map Grid.ofRows
private theorem box21995_8_gram9_run32_eq : (box21995_8_gram9_run0.bind (run row21995Orientation.signs 32 0xa094a064a043904343a2a392a34240b1b481435194a09460a94084ba92a64296a096a2b5a06492a3a5b154b140b1b4815481a35194a0a690b4909460a640a3b8)) = box21995_8_gram9_run32 := by decide +kernel

private theorem box21995_8_gram9_run : box21995_8_gram7_right.bind (run row21995Orientation.signs 64 0xa094a064a043904343a2a392a34240b1b481435194a09460a94084ba92a64296a096a2b5a06492a3a5b154b140b1b4815481a35194a0a690b4909460a640a3b843b884a7a2b5a1b5a532a8b1a5b184b174b1a0b140b1b4a1a051a32194a0b49094607120b310a1b8a2b5a1b5a532a5b1a0b170b140b1b4a1b251b051a051a321) = box21995_8_gram9_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xa094a064a043904343a2a392a34240b1b481435194a09460a94084ba92a64296a096a2b5a06492a3a5b154b140b1b4815481a35194a0a690b4909460a640a3b843b884a7a2b5a1b5a532a8b1a5b184b174b1a0b140b1b4a1a051a32194a0b49094607120b310a1b8a2b5a1b5a532a5b1a0b170b140b1b4a1b251b051a051a321 box21995_8_gram9_run0_eq (box21995_8_gram9_run32_eq)

def box21995_8_gram9 : Tree 12 := .close 64 0xa094a064a043904343a2a392a34240b1b481435194a09460a94084ba92a64296a096a2b5a06492a3a5b154b140b1b4815481a35194a0a690b4909460a640a3b843b884a7a2b5a1b5a532a8b1a5b184b174b1a0b140b1b4a1a051a32194a0b49094607120b310a1b8a2b5a1b5a532a5b1a0b170b140b1b4a1b251b051a051a321
private theorem box21995_8_gram9_checked : box21995_8_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram9_run (by decide +kernel)

def box21995_8_gram7 : Tree 12 := .split 41 0x3210a2b5a1b52153a532a5b1a3213210a2b5a1b52153a532a5b1a321a1b5a5328451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1b251a32171203210a1b52153a5327051a3213210a2b52153b25121505310 1 11 (33786145142018) box21995_8_gram8 box21995_8_gram9
private theorem box21995_8_gram7_checked : box21995_8_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram7_run box21995_8_gram7_left_eq box21995_8_gram7_right_eq box21995_8_gram8_checked box21995_8_gram9_checked

def box21995_8_gram5 : Tree 12 := .split 22 0xa2b5a1b4a5b1b4a1a1b4b4a1a1b4b4a1a3b8a8b7b781b25121303210a1b8a8b7a1b571b5215354b1b781b751 0 5 (185612445021838) box21995_8_gram6 box21995_8_gram7
private theorem box21995_8_gram5_checked : box21995_8_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram5_run box21995_8_gram5_left_eq box21995_8_gram5_right_eq box21995_8_gram6_checked box21995_8_gram7_checked

private theorem box21995_8_gram10_run : box21995_8_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram4_right

private def box21995_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram4_right 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box21995_8_gram10_left : Option (Grid 12) := box21995_8_gram10_leftRows.map Grid.ofRows
private theorem box21995_8_gram10_left_eq : splitChild? row21995Orientation.signs box21995_8_gram4_right 0 0 0 5 (185612445021838) false = box21995_8_gram10_left := by decide +kernel

private def box21995_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram4_right 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box21995_8_gram10_right : Option (Grid 12) := box21995_8_gram10_rightRows.map Grid.ofRows
private theorem box21995_8_gram10_right_eq : splitChild? row21995Orientation.signs box21995_8_gram4_right 0 0 0 5 (185612445021838) true = box21995_8_gram10_right := by decide +kernel

private def box21995_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram10_left.bind (run row21995Orientation.signs 16 0x21303210a8b7b781b75121307120715370537032b49032107385b05121505310))).map Grid.toRows)
private def box21995_8_gram11_run0 : Option (Grid 12) := box21995_8_gram11_run0Rows.map Grid.ofRows
private theorem box21995_8_gram11_run0_eq : (box21995_8_gram10_left.bind (run row21995Orientation.signs 16 0x21303210a8b7b781b75121307120715370537032b49032107385b05121505310)) = box21995_8_gram11_run0 := by decide +kernel

private theorem box21995_8_gram11_run : box21995_8_gram10_left.bind (run row21995Orientation.signs 16 0x21303210a8b7b781b75121307120715370537032b49032107385b05121505310) = box21995_8_gram11_run0 :=
  box21995_8_gram11_run0_eq

private def box21995_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram11_run0 0 0 1 11 (56896366629870) false).map Grid.toRows)
private def box21995_8_gram11_left : Option (Grid 12) := box21995_8_gram11_leftRows.map Grid.ofRows
private theorem box21995_8_gram11_left_eq : splitChild? row21995Orientation.signs box21995_8_gram11_run0 0 0 1 11 (56896366629870) false = box21995_8_gram11_left := by decide +kernel

private def box21995_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram11_run0 0 0 1 11 (56896366629870) true).map Grid.toRows)
private def box21995_8_gram11_right : Option (Grid 12) := box21995_8_gram11_rightRows.map Grid.ofRows
private theorem box21995_8_gram11_right_eq : splitChild? row21995Orientation.signs box21995_8_gram11_run0 0 0 1 11 (56896366629870) true = box21995_8_gram11_right := by decide +kernel

private def box21995_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram11_left.bind (run row21995Orientation.signs 30 0xb1a4b490946040b1b4a0b4909460a0b140b1b4a1a051b490a1b8a1b4a8b1a5b1b4a14051b4909460a1b454b14051b490b460a1b8a8b754b1b781b051))).map Grid.toRows)
private def box21995_8_gram12_run0 : Option (Grid 12) := box21995_8_gram12_run0Rows.map Grid.ofRows
private theorem box21995_8_gram12_run0_eq : (box21995_8_gram11_left.bind (run row21995Orientation.signs 30 0xb1a4b490946040b1b4a0b4909460a0b140b1b4a1a051b490a1b8a1b4a8b1a5b1b4a14051b4909460a1b454b14051b490b460a1b8a8b754b1b781b051)) = box21995_8_gram12_run0 := by decide +kernel

private theorem box21995_8_gram12_run : box21995_8_gram11_left.bind (run row21995Orientation.signs 30 0xb1a4b490946040b1b4a0b4909460a0b140b1b4a1a051b490a1b8a1b4a8b1a5b1b4a14051b4909460a1b454b14051b490b460a1b8a8b754b1b781b051) = box21995_8_gram12_run0 :=
  box21995_8_gram12_run0_eq

def box21995_8_gram12 : Tree 12 := .close 30 0xb1a4b490946040b1b4a0b4909460a0b140b1b4a1a051b490a1b8a1b4a8b1a5b1b4a14051b4909460a1b454b14051b490b460a1b8a8b754b1b781b051
private theorem box21995_8_gram12_checked : box21995_8_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram12_run (by decide +kernel)

private def box21995_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram11_right.bind (run row21995Orientation.signs 7 0xa1b4a5b154b1b460b690a1b8b051))).map Grid.toRows)
private def box21995_8_gram13_run0 : Option (Grid 12) := box21995_8_gram13_run0Rows.map Grid.ofRows
private theorem box21995_8_gram13_run0_eq : (box21995_8_gram11_right.bind (run row21995Orientation.signs 7 0xa1b4a5b154b1b460b690a1b8b051)) = box21995_8_gram13_run0 := by decide +kernel

private theorem box21995_8_gram13_run : box21995_8_gram11_right.bind (run row21995Orientation.signs 7 0xa1b4a5b154b1b460b690a1b8b051) = box21995_8_gram13_run0 :=
  box21995_8_gram13_run0_eq

private def box21995_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram13_run0 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box21995_8_gram13_left : Option (Grid 12) := box21995_8_gram13_leftRows.map Grid.ofRows
private theorem box21995_8_gram13_left_eq : splitChild? row21995Orientation.signs box21995_8_gram13_run0 0 0 0 5 (174862264382303) false = box21995_8_gram13_left := by decide +kernel

private def box21995_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram13_run0 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box21995_8_gram13_right : Option (Grid 12) := box21995_8_gram13_rightRows.map Grid.ofRows
private theorem box21995_8_gram13_right_eq : splitChild? row21995Orientation.signs box21995_8_gram13_run0 0 0 0 5 (174862264382303) true = box21995_8_gram13_right := by decide +kernel

private def box21995_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram13_left.bind (run row21995Orientation.signs 32 0xb162b681b261864184ba81ba61a4a164a6b0b4a0846084a7867565b286727532a8b186b176b174b1a0b1b4a1b781b251a0514051a5415421b460213071203210a1b8a8b7738561a4a16482537532713254b1b78140515421a6b061b0b690b49094602130321086b9738571538053a0b27532b251b051a0514051542121505310))).map Grid.toRows)
private def box21995_8_gram14_run0 : Option (Grid 12) := box21995_8_gram14_run0Rows.map Grid.ofRows
private theorem box21995_8_gram14_run0_eq : (box21995_8_gram13_left.bind (run row21995Orientation.signs 32 0xb162b681b261864184ba81ba61a4a164a6b0b4a0846084a7867565b286727532a8b186b176b174b1a0b1b4a1b781b251a0514051a5415421b460213071203210a1b8a8b7738561a4a16482537532713254b1b78140515421a6b061b0b690b49094602130321086b9738571538053a0b27532b251b051a0514051542121505310)) = box21995_8_gram14_run0 := by decide +kernel

private def box21995_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram14_run0.bind (run row21995Orientation.signs 32 0xb162b681b261864184ba81ba61a4a164a6b0b4a0846084a7867565b286727532a8b186b176b174b1a0b1b4a1b781b251a0514051a5415421b460213071203210))).map Grid.toRows)
private def box21995_8_gram14_run32 : Option (Grid 12) := box21995_8_gram14_run32Rows.map Grid.ofRows
private theorem box21995_8_gram14_run32_eq : (box21995_8_gram14_run0.bind (run row21995Orientation.signs 32 0xb162b681b261864184ba81ba61a4a164a6b0b4a0846084a7867565b286727532a8b186b176b174b1a0b1b4a1b781b251a0514051a5415421b460213071203210)) = box21995_8_gram14_run32 := by decide +kernel

private theorem box21995_8_gram14_run : box21995_8_gram13_left.bind (run row21995Orientation.signs 64 0xb162b681b261864184ba81ba61a4a164a6b0b4a0846084a7867565b286727532a8b186b176b174b1a0b1b4a1b781b251a0514051a5415421b460213071203210a1b8a8b7738561a4a16482537532713254b1b78140515421a6b061b0b690b49094602130321086b9738571538053a0b27532b251b051a0514051542121505310) = box21995_8_gram14_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xb162b681b261864184ba81ba61a4a164a6b0b4a0846084a7867565b286727532a8b186b176b174b1a0b1b4a1b781b251a0514051a5415421b460213071203210a1b8a8b7738561a4a16482537532713254b1b78140515421a6b061b0b690b49094602130321086b9738571538053a0b27532b251b051a0514051542121505310 box21995_8_gram14_run0_eq (box21995_8_gram14_run32_eq)

def box21995_8_gram14 : Tree 12 := .close 64 0xb162b681b261864184ba81ba61a4a164a6b0b4a0846084a7867565b286727532a8b186b176b174b1a0b1b4a1b781b251a0514051a5415421b460213071203210a1b8a8b7738561a4a16482537532713254b1b78140515421a6b061b0b690b49094602130321086b9738571538053a0b27532b251b051a0514051542121505310
private theorem box21995_8_gram14_checked : box21995_8_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram14_run (by decide +kernel)

private def box21995_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram13_right.bind (run row21995Orientation.signs 32 0x864184ba81baa1b486b1b481b460864084ba61a484b140b18451a6b0b4a0b46084a7a8b174b154b1a0b140b1b4a1a1b8a8b7a164b781a6b061b0b4607153a0b2a0b1b251b05121505310))).map Grid.toRows)
private def box21995_8_gram15_run0 : Option (Grid 12) := box21995_8_gram15_run0Rows.map Grid.ofRows
private theorem box21995_8_gram15_run0_eq : (box21995_8_gram13_right.bind (run row21995Orientation.signs 32 0x864184ba81baa1b486b1b481b460864084ba61a484b140b18451a6b0b4a0b46084a7a8b174b154b1a0b140b1b4a1a1b8a8b7a164b781a6b061b0b4607153a0b2a0b1b251b05121505310)) = box21995_8_gram15_run0 := by decide +kernel

private def box21995_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram15_run0.bind (run row21995Orientation.signs 5 0x864184ba81baa1b486b1))).map Grid.toRows)
private def box21995_8_gram15_run32 : Option (Grid 12) := box21995_8_gram15_run32Rows.map Grid.ofRows
private theorem box21995_8_gram15_run32_eq : (box21995_8_gram15_run0.bind (run row21995Orientation.signs 5 0x864184ba81baa1b486b1)) = box21995_8_gram15_run32 := by decide +kernel

private theorem box21995_8_gram15_run : box21995_8_gram13_right.bind (run row21995Orientation.signs 37 0x864184ba81baa1b486b1b481b460864084ba61a484b140b18451a6b0b4a0b46084a7a8b174b154b1a0b140b1b4a1a1b8a8b7a164b781a6b061b0b4607153a0b2a0b1b251b05121505310) = box21995_8_gram15_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x864184ba81baa1b486b1b481b460864084ba61a484b140b18451a6b0b4a0b46084a7a8b174b154b1a0b140b1b4a1a1b8a8b7a164b781a6b061b0b4607153a0b2a0b1b251b05121505310 box21995_8_gram15_run0_eq (box21995_8_gram15_run32_eq)

def box21995_8_gram15 : Tree 12 := .close 37 0x864184ba81baa1b486b1b481b460864084ba61a484b140b18451a6b0b4a0b46084a7a8b174b154b1a0b140b1b4a1a1b8a8b7a164b781a6b061b0b4607153a0b2a0b1b251b05121505310
private theorem box21995_8_gram15_checked : box21995_8_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram15_run (by decide +kernel)

def box21995_8_gram13 : Tree 12 := .split 7 0xa1b4a5b154b1b460b690a1b8b051 0 5 (174862264382303) box21995_8_gram14 box21995_8_gram15
private theorem box21995_8_gram13_checked : box21995_8_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram13_run box21995_8_gram13_left_eq box21995_8_gram13_right_eq box21995_8_gram14_checked box21995_8_gram15_checked

def box21995_8_gram11 : Tree 12 := .split 16 0x21303210a8b7b781b75121307120715370537032b49032107385b05121505310 1 11 (56896366629870) box21995_8_gram12 box21995_8_gram13
private theorem box21995_8_gram11_checked : box21995_8_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram11_run box21995_8_gram11_left_eq box21995_8_gram11_right_eq box21995_8_gram12_checked box21995_8_gram13_checked

private theorem box21995_8_gram16_run : box21995_8_gram10_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram10_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram10_right

private def box21995_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram10_right 0 0 1 11 (56896366629870) false).map Grid.toRows)
private def box21995_8_gram16_left : Option (Grid 12) := box21995_8_gram16_leftRows.map Grid.ofRows
private theorem box21995_8_gram16_left_eq : splitChild? row21995Orientation.signs box21995_8_gram10_right 0 0 1 11 (56896366629870) false = box21995_8_gram16_left := by decide +kernel

private def box21995_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram10_right 0 0 1 11 (56896366629870) true).map Grid.toRows)
private def box21995_8_gram16_right : Option (Grid 12) := box21995_8_gram16_rightRows.map Grid.ofRows
private theorem box21995_8_gram16_right_eq : splitChild? row21995Orientation.signs box21995_8_gram10_right 0 0 1 11 (56896366629870) true = box21995_8_gram16_right := by decide +kernel

private def box21995_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram16_left.bind (run row21995Orientation.signs 5 0xb310a1b8a8b2b251b051))).map Grid.toRows)
private def box21995_8_gram17_run0 : Option (Grid 12) := box21995_8_gram17_run0Rows.map Grid.ofRows
private theorem box21995_8_gram17_run0_eq : (box21995_8_gram16_left.bind (run row21995Orientation.signs 5 0xb310a1b8a8b2b251b051)) = box21995_8_gram17_run0 := by decide +kernel

private theorem box21995_8_gram17_run : box21995_8_gram16_left.bind (run row21995Orientation.signs 5 0xb310a1b8a8b2b251b051) = box21995_8_gram17_run0 :=
  box21995_8_gram17_run0_eq

private def box21995_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram17_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box21995_8_gram17_left : Option (Grid 12) := box21995_8_gram17_leftRows.map Grid.ofRows
private theorem box21995_8_gram17_left_eq : splitChild? row21995Orientation.signs box21995_8_gram17_run0 0 0 0 5 (196362625661373) false = box21995_8_gram17_left := by decide +kernel

private def box21995_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram17_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box21995_8_gram17_right : Option (Grid 12) := box21995_8_gram17_rightRows.map Grid.ofRows
private theorem box21995_8_gram17_right_eq : splitChild? row21995Orientation.signs box21995_8_gram17_run0 0 0 0 5 (196362625661373) true = box21995_8_gram17_right := by decide +kernel

private def box21995_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram17_left.bind (run row21995Orientation.signs 17 0xb1a4a164b46040b1a6b0b4a0a0b1b4a161b0b690a1b8a1b5a8b2a0b2b251b0512150))).map Grid.toRows)
private def box21995_8_gram18_run0 : Option (Grid 12) := box21995_8_gram18_run0Rows.map Grid.ofRows
private theorem box21995_8_gram18_run0_eq : (box21995_8_gram17_left.bind (run row21995Orientation.signs 17 0xb1a4a164b46040b1a6b0b4a0a0b1b4a161b0b690a1b8a1b5a8b2a0b2b251b0512150)) = box21995_8_gram18_run0 := by decide +kernel

private theorem box21995_8_gram18_run : box21995_8_gram17_left.bind (run row21995Orientation.signs 17 0xb1a4a164b46040b1a6b0b4a0a0b1b4a161b0b690a1b8a1b5a8b2a0b2b251b0512150) = box21995_8_gram18_run0 :=
  box21995_8_gram18_run0_eq

def box21995_8_gram18 : Tree 12 := .close 17 0xb1a4a164b46040b1a6b0b4a0a0b1b4a161b0b690a1b8a1b5a8b2a0b2b251b0512150
private theorem box21995_8_gram18_checked : box21995_8_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram18_run (by decide +kernel)

private def box21995_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram17_right.bind (run row21995Orientation.signs 32 0xa164a693619363a2a3424351a6403210429692a342a32153a34254b142b140b1435143b0b4a094a0b4603210a3b8a2b5a8b1a5b154b1a0b140b1b4a1b251a051b46063b9a1b5b2a32153a53291b0b690b3103210a3b8a1b82153a8b2a3b2a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram19_run0 : Option (Grid 12) := box21995_8_gram19_run0Rows.map Grid.ofRows
private theorem box21995_8_gram19_run0_eq : (box21995_8_gram17_right.bind (run row21995Orientation.signs 32 0xa164a693619363a2a3424351a6403210429692a342a32153a34254b142b140b1435143b0b4a094a0b4603210a3b8a2b5a8b1a5b154b1a0b140b1b4a1b251a051b46063b9a1b5b2a32153a53291b0b690b3103210a3b8a1b82153a8b2a3b2a2b1b351b251b051325021505310)) = box21995_8_gram19_run0 := by decide +kernel

private def box21995_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram19_run0.bind (run row21995Orientation.signs 22 0xa164a693619363a2a3424351a6403210429692a342a32153a34254b142b140b1435143b0b4a094a0b4603210))).map Grid.toRows)
private def box21995_8_gram19_run32 : Option (Grid 12) := box21995_8_gram19_run32Rows.map Grid.ofRows
private theorem box21995_8_gram19_run32_eq : (box21995_8_gram19_run0.bind (run row21995Orientation.signs 22 0xa164a693619363a2a3424351a6403210429692a342a32153a34254b142b140b1435143b0b4a094a0b4603210)) = box21995_8_gram19_run32 := by decide +kernel

private theorem box21995_8_gram19_run : box21995_8_gram17_right.bind (run row21995Orientation.signs 54 0xa164a693619363a2a3424351a6403210429692a342a32153a34254b142b140b1435143b0b4a094a0b4603210a3b8a2b5a8b1a5b154b1a0b140b1b4a1b251a051b46063b9a1b5b2a32153a53291b0b690b3103210a3b8a1b82153a8b2a3b2a2b1b351b251b051325021505310) = box21995_8_gram19_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0xa164a693619363a2a3424351a6403210429692a342a32153a34254b142b140b1435143b0b4a094a0b4603210a3b8a2b5a8b1a5b154b1a0b140b1b4a1b251a051b46063b9a1b5b2a32153a53291b0b690b3103210a3b8a1b82153a8b2a3b2a2b1b351b251b051325021505310 box21995_8_gram19_run0_eq (box21995_8_gram19_run32_eq)

def box21995_8_gram19 : Tree 12 := .close 54 0xa164a693619363a2a3424351a6403210429692a342a32153a34254b142b140b1435143b0b4a094a0b4603210a3b8a2b5a8b1a5b154b1a0b140b1b4a1b251a051b46063b9a1b5b2a32153a53291b0b690b3103210a3b8a1b82153a8b2a3b2a2b1b351b251b051325021505310
private theorem box21995_8_gram19_checked : box21995_8_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram19_run (by decide +kernel)

def box21995_8_gram17 : Tree 12 := .split 5 0xb310a1b8a8b2b251b051 0 5 (196362625661373) box21995_8_gram18 box21995_8_gram19
private theorem box21995_8_gram17_checked : box21995_8_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram17_run box21995_8_gram17_left_eq box21995_8_gram17_right_eq box21995_8_gram18_checked box21995_8_gram19_checked

private theorem box21995_8_gram20_run : box21995_8_gram16_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram16_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram16_right

private def box21995_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram16_right 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box21995_8_gram20_left : Option (Grid 12) := box21995_8_gram20_leftRows.map Grid.ofRows
private theorem box21995_8_gram20_left_eq : splitChild? row21995Orientation.signs box21995_8_gram16_right 0 0 0 5 (196362625661373) false = box21995_8_gram20_left := by decide +kernel

private def box21995_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram16_right 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box21995_8_gram20_right : Option (Grid 12) := box21995_8_gram20_rightRows.map Grid.ofRows
private theorem box21995_8_gram20_right_eq : splitChild? row21995Orientation.signs box21995_8_gram16_right 0 0 0 5 (196362625661373) true = box21995_8_gram20_right := by decide +kernel

private def box21995_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram20_left.bind (run row21995Orientation.signs 10 0xb460a1b8a8b2b6908253b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram21_run0 : Option (Grid 12) := box21995_8_gram21_run0Rows.map Grid.ofRows
private theorem box21995_8_gram21_run0_eq : (box21995_8_gram20_left.bind (run row21995Orientation.signs 10 0xb460a1b8a8b2b6908253b251b051325021505310)) = box21995_8_gram21_run0 := by decide +kernel

private theorem box21995_8_gram21_run : box21995_8_gram20_left.bind (run row21995Orientation.signs 10 0xb460a1b8a8b2b6908253b251b051325021505310) = box21995_8_gram21_run0 :=
  box21995_8_gram21_run0_eq

private def box21995_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram21_run0 0 0 1 11 (62673922001833) false).map Grid.toRows)
private def box21995_8_gram21_left : Option (Grid 12) := box21995_8_gram21_leftRows.map Grid.ofRows
private theorem box21995_8_gram21_left_eq : splitChild? row21995Orientation.signs box21995_8_gram21_run0 0 0 1 11 (62673922001833) false = box21995_8_gram21_left := by decide +kernel

private def box21995_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram21_run0 0 0 1 11 (62673922001833) true).map Grid.toRows)
private def box21995_8_gram21_right : Option (Grid 12) := box21995_8_gram21_rightRows.map Grid.ofRows
private theorem box21995_8_gram21_right_eq : splitChild? row21995Orientation.signs box21995_8_gram21_run0 0 0 1 11 (62673922001833) true = box21995_8_gram21_right := by decide +kernel

private def box21995_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram21_left.bind (run row21995Orientation.signs 32 0xa094a084a9649064a8b1a6b184b140b1b4a18491a641803194b0b4a0b460946084ba81baa1b861a4a16498b38493a8b198b1a0b140b14391a6b094b091b061b0b4a0b690b460b310a1b8a1b4a8b2a0b2a0b1b251b051))).map Grid.toRows)
private def box21995_8_gram22_run0 : Option (Grid 12) := box21995_8_gram22_run0Rows.map Grid.ofRows
private theorem box21995_8_gram22_run0_eq : (box21995_8_gram21_left.bind (run row21995Orientation.signs 32 0xa094a084a9649064a8b1a6b184b140b1b4a18491a641803194b0b4a0b460946084ba81baa1b861a4a16498b38493a8b198b1a0b140b14391a6b094b091b061b0b4a0b690b460b310a1b8a1b4a8b2a0b2a0b1b251b051)) = box21995_8_gram22_run0 := by decide +kernel

private def box21995_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram22_run0.bind (run row21995Orientation.signs 11 0xa094a084a9649064a8b1a6b184b140b1b4a18491a641))).map Grid.toRows)
private def box21995_8_gram22_run32 : Option (Grid 12) := box21995_8_gram22_run32Rows.map Grid.ofRows
private theorem box21995_8_gram22_run32_eq : (box21995_8_gram22_run0.bind (run row21995Orientation.signs 11 0xa094a084a9649064a8b1a6b184b140b1b4a18491a641)) = box21995_8_gram22_run32 := by decide +kernel

private theorem box21995_8_gram22_run : box21995_8_gram21_left.bind (run row21995Orientation.signs 43 0xa094a084a9649064a8b1a6b184b140b1b4a18491a641803194b0b4a0b460946084ba81baa1b861a4a16498b38493a8b198b1a0b140b14391a6b094b091b061b0b4a0b690b460b310a1b8a1b4a8b2a0b2a0b1b251b051) = box21995_8_gram22_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa094a084a9649064a8b1a6b184b140b1b4a18491a641803194b0b4a0b460946084ba81baa1b861a4a16498b38493a8b198b1a0b140b14391a6b094b091b061b0b4a0b690b460b310a1b8a1b4a8b2a0b2a0b1b251b051 box21995_8_gram22_run0_eq (box21995_8_gram22_run32_eq)

def box21995_8_gram22 : Tree 12 := .close 43 0xa094a084a9649064a8b1a6b184b140b1b4a18491a641803194b0b4a0b460946084ba81baa1b861a4a16498b38493a8b198b1a0b140b14391a6b094b091b061b0b4a0b690b460b310a1b8a1b4a8b2a0b2a0b1b251b051
private theorem box21995_8_gram22_checked : box21995_8_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram22_run (by decide +kernel)

private def box21995_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram21_right.bind (run row21995Orientation.signs 32 0x41baa1b881a4a194a164a8b184b18451a6b094b0b4a0b460946084baa164a064849398b154b1a0b140b14391a641a6b094b091b061b0b4a0b690b460a1b8a8b2a0b2a0b1b251b051))).map Grid.toRows)
private def box21995_8_gram23_run0 : Option (Grid 12) := box21995_8_gram23_run0Rows.map Grid.ofRows
private theorem box21995_8_gram23_run0_eq : (box21995_8_gram21_right.bind (run row21995Orientation.signs 32 0x41baa1b881a4a194a164a8b184b18451a6b094b0b4a0b460946084baa164a064849398b154b1a0b140b14391a641a6b094b091b061b0b4a0b690b460a1b8a8b2a0b2a0b1b251b051)) = box21995_8_gram23_run0 := by decide +kernel

private def box21995_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram23_run0.bind (run row21995Orientation.signs 4 0x41baa1b881a4a194))).map Grid.toRows)
private def box21995_8_gram23_run32 : Option (Grid 12) := box21995_8_gram23_run32Rows.map Grid.ofRows
private theorem box21995_8_gram23_run32_eq : (box21995_8_gram23_run0.bind (run row21995Orientation.signs 4 0x41baa1b881a4a194)) = box21995_8_gram23_run32 := by decide +kernel

private theorem box21995_8_gram23_run : box21995_8_gram21_right.bind (run row21995Orientation.signs 36 0x41baa1b881a4a194a164a8b184b18451a6b094b0b4a0b460946084baa164a064849398b154b1a0b140b14391a641a6b094b091b061b0b4a0b690b460a1b8a8b2a0b2a0b1b251b051) = box21995_8_gram23_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x41baa1b881a4a194a164a8b184b18451a6b094b0b4a0b460946084baa164a064849398b154b1a0b140b14391a641a6b094b091b061b0b4a0b690b460a1b8a8b2a0b2a0b1b251b051 box21995_8_gram23_run0_eq (box21995_8_gram23_run32_eq)

def box21995_8_gram23 : Tree 12 := .close 36 0x41baa1b881a4a194a164a8b184b18451a6b094b0b4a0b460946084baa164a064849398b154b1a0b140b14391a641a6b094b091b061b0b4a0b690b460a1b8a8b2a0b2a0b1b251b051
private theorem box21995_8_gram23_checked : box21995_8_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram23_run (by decide +kernel)

def box21995_8_gram21 : Tree 12 := .split 10 0xb460a1b8a8b2b6908253b251b051325021505310 1 11 (62673922001833) box21995_8_gram22 box21995_8_gram23
private theorem box21995_8_gram21_checked : box21995_8_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram21_run box21995_8_gram21_left_eq box21995_8_gram21_right_eq box21995_8_gram22_checked box21995_8_gram23_checked

private def box21995_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram20_right.bind (run row21995Orientation.signs 11 0xb460b690a1b821538053a8b2b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram24_run0 : Option (Grid 12) := box21995_8_gram24_run0Rows.map Grid.ofRows
private theorem box21995_8_gram24_run0_eq : (box21995_8_gram20_right.bind (run row21995Orientation.signs 11 0xb460b690a1b821538053a8b2b251b051325021505310)) = box21995_8_gram24_run0 := by decide +kernel

private theorem box21995_8_gram24_run : box21995_8_gram20_right.bind (run row21995Orientation.signs 11 0xb460b690a1b821538053a8b2b251b051325021505310) = box21995_8_gram24_run0 :=
  box21995_8_gram24_run0_eq

private def box21995_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram24_run0 0 0 1 11 (62673922001833) false).map Grid.toRows)
private def box21995_8_gram24_left : Option (Grid 12) := box21995_8_gram24_leftRows.map Grid.ofRows
private theorem box21995_8_gram24_left_eq : splitChild? row21995Orientation.signs box21995_8_gram24_run0 0 0 1 11 (62673922001833) false = box21995_8_gram24_left := by decide +kernel

private def box21995_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram24_run0 0 0 1 11 (62673922001833) true).map Grid.toRows)
private def box21995_8_gram24_right : Option (Grid 12) := box21995_8_gram24_rightRows.map Grid.ofRows
private theorem box21995_8_gram24_right_eq : splitChild? row21995Orientation.signs box21995_8_gram24_run0 0 0 1 11 (62673922001833) true = box21995_8_gram24_right := by decide +kernel

private def box21995_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram24_left.bind (run row21995Orientation.signs 27 0xa094a0649064908340b1a6b094b0b4a0b490946098b3908398b1a0b140b1a64191b061b0b4a0b310a1b8a1b4a8b2a0b2a0b1b251b051))).map Grid.toRows)
private def box21995_8_gram25_run0 : Option (Grid 12) := box21995_8_gram25_run0Rows.map Grid.ofRows
private theorem box21995_8_gram25_run0_eq : (box21995_8_gram24_left.bind (run row21995Orientation.signs 27 0xa094a0649064908340b1a6b094b0b4a0b490946098b3908398b1a0b140b1a64191b061b0b4a0b310a1b8a1b4a8b2a0b2a0b1b251b051)) = box21995_8_gram25_run0 := by decide +kernel

private theorem box21995_8_gram25_run : box21995_8_gram24_left.bind (run row21995Orientation.signs 27 0xa094a0649064908340b1a6b094b0b4a0b490946098b3908398b1a0b140b1a64191b061b0b4a0b310a1b8a1b4a8b2a0b2a0b1b251b051) = box21995_8_gram25_run0 :=
  box21995_8_gram25_run0_eq

def box21995_8_gram25 : Tree 12 := .close 27 0xa094a0649064908340b1a6b094b0b4a0b490946098b3908398b1a0b140b1a64191b061b0b4a0b310a1b8a1b4a8b2a0b2a0b1b251b051
private theorem box21995_8_gram25_checked : box21995_8_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram25_run (by decide +kernel)

private def box21995_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram24_right.bind (run row21995Orientation.signs 32 0xa094a96490649083a0b140b1b4a1803194b0b4a0a690b4609460b640a64081baa1b8a164a064a8b1a0b140b1a6b061b0b4a0b690a1649083a0b1a6b061b0b690a1b898b3a8b2a0b2a0b180b1b351b251b051))).map Grid.toRows)
private def box21995_8_gram26_run0 : Option (Grid 12) := box21995_8_gram26_run0Rows.map Grid.ofRows
private theorem box21995_8_gram26_run0_eq : (box21995_8_gram24_right.bind (run row21995Orientation.signs 32 0xa094a96490649083a0b140b1b4a1803194b0b4a0a690b4609460b640a64081baa1b8a164a064a8b1a0b140b1a6b061b0b4a0b690a1649083a0b1a6b061b0b690a1b898b3a8b2a0b2a0b180b1b351b251b051)) = box21995_8_gram26_run0 := by decide +kernel

private def box21995_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram26_run0.bind (run row21995Orientation.signs 9 0xa094a96490649083a0b140b1b4a1803194b0))).map Grid.toRows)
private def box21995_8_gram26_run32 : Option (Grid 12) := box21995_8_gram26_run32Rows.map Grid.ofRows
private theorem box21995_8_gram26_run32_eq : (box21995_8_gram26_run0.bind (run row21995Orientation.signs 9 0xa094a96490649083a0b140b1b4a1803194b0)) = box21995_8_gram26_run32 := by decide +kernel

private theorem box21995_8_gram26_run : box21995_8_gram24_right.bind (run row21995Orientation.signs 41 0xa094a96490649083a0b140b1b4a1803194b0b4a0a690b4609460b640a64081baa1b8a164a064a8b1a0b140b1a6b061b0b4a0b690a1649083a0b1a6b061b0b690a1b898b3a8b2a0b2a0b180b1b351b251b051) = box21995_8_gram26_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xa094a96490649083a0b140b1b4a1803194b0b4a0a690b4609460b640a64081baa1b8a164a064a8b1a0b140b1a6b061b0b4a0b690a1649083a0b1a6b061b0b690a1b898b3a8b2a0b2a0b180b1b351b251b051 box21995_8_gram26_run0_eq (box21995_8_gram26_run32_eq)

def box21995_8_gram26 : Tree 12 := .close 41 0xa094a96490649083a0b140b1b4a1803194b0b4a0a690b4609460b640a64081baa1b8a164a064a8b1a0b140b1a6b061b0b4a0b690a1649083a0b1a6b061b0b690a1b898b3a8b2a0b2a0b180b1b351b251b051
private theorem box21995_8_gram26_checked : box21995_8_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram26_run (by decide +kernel)

def box21995_8_gram24 : Tree 12 := .split 11 0xb460b690a1b821538053a8b2b251b051325021505310 1 11 (62673922001833) box21995_8_gram25 box21995_8_gram26
private theorem box21995_8_gram24_checked : box21995_8_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram24_run box21995_8_gram24_left_eq box21995_8_gram24_right_eq box21995_8_gram25_checked box21995_8_gram26_checked

def box21995_8_gram20 : Tree 12 := .split 0 0x0 0 5 (196362625661373) box21995_8_gram21 box21995_8_gram24
private theorem box21995_8_gram20_checked : box21995_8_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram20_run box21995_8_gram20_left_eq box21995_8_gram20_right_eq box21995_8_gram21_checked box21995_8_gram24_checked

def box21995_8_gram16 : Tree 12 := .split 0 0x0 1 11 (56896366629870) box21995_8_gram17 box21995_8_gram20
private theorem box21995_8_gram16_checked : box21995_8_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram16_run box21995_8_gram16_left_eq box21995_8_gram16_right_eq box21995_8_gram17_checked box21995_8_gram20_checked

def box21995_8_gram10 : Tree 12 := .split 0 0x0 0 5 (185612445021838) box21995_8_gram11 box21995_8_gram16
private theorem box21995_8_gram10_checked : box21995_8_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram10_run box21995_8_gram10_left_eq box21995_8_gram10_right_eq box21995_8_gram11_checked box21995_8_gram16_checked

def box21995_8_gram4 : Tree 12 := .split 3 0x213032102153 1 11 (45341255885944) box21995_8_gram5 box21995_8_gram10
private theorem box21995_8_gram4_checked : box21995_8_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram4_run box21995_8_gram4_left_eq box21995_8_gram4_right_eq box21995_8_gram5_checked box21995_8_gram10_checked

def box21995_8_gram2 : Tree 12 := .split 0 0x0 0 5 (164112083742768) box21995_8_gram3 box21995_8_gram4
theorem box21995_8_gram2_checked : box21995_8_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram2_run box21995_8_gram2_left_eq box21995_8_gram2_right_eq box21995_8_gram3_checked box21995_8_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
