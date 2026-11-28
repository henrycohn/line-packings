module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17151 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17151_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17151Pattern row17151Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box17151_4_start : Option (Grid 12) := box17151_4_startRows.map Grid.ofRows
private theorem box17151_4_start_eq : (some (angleStart row17151Pattern row17151Cuts (206373934487043, 206743370393976))) = box17151_4_start := by decide +kernel

private def box17151_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_4_start.bind (run row17151Orientation.signs 21 0x74a6428676a4928384b2321074a6428676a484b2214074a6428684b2846276424021214082b6b2864286))).map Grid.toRows)
private def box17151_4_gram0_run0 : Option (Grid 12) := box17151_4_gram0_run0Rows.map Grid.ofRows
private theorem box17151_4_gram0_run0_eq : (box17151_4_start.bind (run row17151Orientation.signs 21 0x74a6428676a4928384b2321074a6428676a484b2214074a6428684b2846276424021214082b6b2864286)) = box17151_4_gram0_run0 := by decide +kernel

private theorem box17151_4_gram0_run : box17151_4_start.bind (run row17151Orientation.signs 21 0x74a6428676a4928384b2321074a6428676a484b2214074a6428684b2846276424021214082b6b2864286) = box17151_4_gram0_run0 :=
  box17151_4_gram0_run0_eq

private def box17151_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_4_gram0_run0 0 0 2 9 (-115202011967203) false).map Grid.toRows)
private def box17151_4_gram0_left : Option (Grid 12) := box17151_4_gram0_leftRows.map Grid.ofRows
private theorem box17151_4_gram0_left_eq : splitChild? row17151Orientation.signs box17151_4_gram0_run0 0 0 2 9 (-115202011967203) false = box17151_4_gram0_left := by decide +kernel

private def box17151_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_4_gram0_run0 0 0 2 9 (-115202011967203) true).map Grid.toRows)
private def box17151_4_gram0_right : Option (Grid 12) := box17151_4_gram0_rightRows.map Grid.ofRows
private theorem box17151_4_gram0_right_eq : splitChild? row17151Orientation.signs box17151_4_gram0_run0 0 0 2 9 (-115202011967203) true = box17151_4_gram0_right := by decide +kernel

private def box17151_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_4_gram0_left.bind (run row17151Orientation.signs 32 0xa130a310a387a064735454b34031a8212140431040a6a094945340314310a0b44072ba62b042a281403121404310a0977092a072407274a9a29794b6b29592837092b9823290))).map Grid.toRows)
private def box17151_4_gram1_run0 : Option (Grid 12) := box17151_4_gram1_run0Rows.map Grid.ofRows
private theorem box17151_4_gram1_run0_eq : (box17151_4_gram0_left.bind (run row17151Orientation.signs 32 0xa130a310a387a064735454b34031a8212140431040a6a094945340314310a0b44072ba62b042a281403121404310a0977092a072407274a9a29794b6b29592837092b9823290)) = box17151_4_gram1_run0 := by decide +kernel

private def box17151_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_4_gram1_run0.bind (run row17151Orientation.signs 3 0xa130a310a387))).map Grid.toRows)
private def box17151_4_gram1_run32 : Option (Grid 12) := box17151_4_gram1_run32Rows.map Grid.ofRows
private theorem box17151_4_gram1_run32_eq : (box17151_4_gram1_run0.bind (run row17151Orientation.signs 3 0xa130a310a387)) = box17151_4_gram1_run32 := by decide +kernel

private theorem box17151_4_gram1_run : box17151_4_gram0_left.bind (run row17151Orientation.signs 35 0xa130a310a387a064735454b34031a8212140431040a6a094945340314310a0b44072ba62b042a281403121404310a0977092a072407274a9a29794b6b29592837092b9823290) = box17151_4_gram1_run32 :=
  run_from_eq row17151Orientation.signs 32 3 0xa130a310a387a064735454b34031a8212140431040a6a094945340314310a0b44072ba62b042a281403121404310a0977092a072407274a9a29794b6b29592837092b9823290 box17151_4_gram1_run0_eq (box17151_4_gram1_run32_eq)

def box17151_4_gram1 : Tree 12 := .close 35 0xa130a310a387a064735454b34031a8212140431040a6a094945340314310a0b44072ba62b042a281403121404310a0977092a072407274a9a29794b6b29592837092b9823290
private theorem box17151_4_gram1_checked : box17151_4_gram1.checkToFrom row17151Orientation.signs (fun _ => false) box17151_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box17151_4_gram1_run (by decide +kernel)

private def box17151_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_4_gram0_right.bind (run row17151Orientation.signs 5 0x74a974a676a494629452))).map Grid.toRows)
private def box17151_4_gram2_run0 : Option (Grid 12) := box17151_4_gram2_run0Rows.map Grid.ofRows
private theorem box17151_4_gram2_run0_eq : (box17151_4_gram0_right.bind (run row17151Orientation.signs 5 0x74a974a676a494629452)) = box17151_4_gram2_run0 := by decide +kernel

private theorem box17151_4_gram2_run : box17151_4_gram0_right.bind (run row17151Orientation.signs 5 0x74a974a676a494629452) = box17151_4_gram2_run0 :=
  box17151_4_gram2_run0_eq

private def box17151_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_4_gram2_run0 0 0 2 3 (83200851939506) false).map Grid.toRows)
private def box17151_4_gram2_left : Option (Grid 12) := box17151_4_gram2_leftRows.map Grid.ofRows
private theorem box17151_4_gram2_left_eq : splitChild? row17151Orientation.signs box17151_4_gram2_run0 0 0 2 3 (83200851939506) false = box17151_4_gram2_left := by decide +kernel

private def box17151_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_4_gram2_run0 0 0 2 3 (83200851939506) true).map Grid.toRows)
private def box17151_4_gram2_right : Option (Grid 12) := box17151_4_gram2_rightRows.map Grid.ofRows
private theorem box17151_4_gram2_right_eq : splitChild? row17151Orientation.signs box17151_4_gram2_run0 0 0 2 3 (83200851939506) true = box17151_4_gram2_right := by decide +kernel

private def box17151_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_4_gram2_left.bind (run row17151Orientation.signs 32 0x407270324031431040727342703240314310407273427032403143104072734270324310407273427032403143104072734270324031431040727342703240314310734240314310403143104031431074a99462403143109283438240212130))).map Grid.toRows)
private def box17151_4_gram3_run0 : Option (Grid 12) := box17151_4_gram3_run0Rows.map Grid.ofRows
private theorem box17151_4_gram3_run0_eq : (box17151_4_gram2_left.bind (run row17151Orientation.signs 32 0x407270324031431040727342703240314310407273427032403143104072734270324310407273427032403143104072734270324031431040727342703240314310734240314310403143104031431074a99462403143109283438240212130)) = box17151_4_gram3_run0 := by decide +kernel

private def box17151_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_4_gram3_run0.bind (run row17151Orientation.signs 16 0x4072703240314310407273427032403143104072734270324031431040727342))).map Grid.toRows)
private def box17151_4_gram3_run32 : Option (Grid 12) := box17151_4_gram3_run32Rows.map Grid.ofRows
private theorem box17151_4_gram3_run32_eq : (box17151_4_gram3_run0.bind (run row17151Orientation.signs 16 0x4072703240314310407273427032403143104072734270324031431040727342)) = box17151_4_gram3_run32 := by decide +kernel

private theorem box17151_4_gram3_run : box17151_4_gram2_left.bind (run row17151Orientation.signs 48 0x407270324031431040727342703240314310407273427032403143104072734270324310407273427032403143104072734270324031431040727342703240314310734240314310403143104031431074a99462403143109283438240212130) = box17151_4_gram3_run32 :=
  run_from_eq row17151Orientation.signs 32 16 0x407270324031431040727342703240314310407273427032403143104072734270324310407273427032403143104072734270324031431040727342703240314310734240314310403143104031431074a99462403143109283438240212130 box17151_4_gram3_run0_eq (box17151_4_gram3_run32_eq)

private def box17151_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_4_gram3_run32 0 0 2 3 (52173726706143) false).map Grid.toRows)
private def box17151_4_gram3_left : Option (Grid 12) := box17151_4_gram3_leftRows.map Grid.ofRows
private theorem box17151_4_gram3_left_eq : splitChild? row17151Orientation.signs box17151_4_gram3_run32 0 0 2 3 (52173726706143) false = box17151_4_gram3_left := by decide +kernel

private def box17151_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_4_gram3_run32 0 0 2 3 (52173726706143) true).map Grid.toRows)
private def box17151_4_gram3_right : Option (Grid 12) := box17151_4_gram3_rightRows.map Grid.ofRows
private theorem box17151_4_gram3_right_eq : splitChild? row17151Orientation.signs box17151_4_gram3_run32 0 0 2 3 (52173726706143) true = box17151_4_gram3_right := by decide +kernel

private def box17151_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_4_gram3_left.bind (run row17151Orientation.signs 10 0x104343b2b39243924072b942b932943270324310))).map Grid.toRows)
private def box17151_4_gram4_run0 : Option (Grid 12) := box17151_4_gram4_run0Rows.map Grid.ofRows
private theorem box17151_4_gram4_run0_eq : (box17151_4_gram3_left.bind (run row17151Orientation.signs 10 0x104343b2b39243924072b942b932943270324310)) = box17151_4_gram4_run0 := by decide +kernel

private theorem box17151_4_gram4_run : box17151_4_gram3_left.bind (run row17151Orientation.signs 10 0x104343b2b39243924072b942b932943270324310) = box17151_4_gram4_run0 :=
  box17151_4_gram4_run0_eq

def box17151_4_gram4 : Tree 12 := .close 10 0x104343b2b39243924072b942b932943270324310
private theorem box17151_4_gram4_checked : box17151_4_gram4.checkToFrom row17151Orientation.signs (fun _ => false) box17151_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box17151_4_gram4_run (by decide +kernel)

private def box17151_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_4_gram3_right.bind (run row17151Orientation.signs 12 0x104343824072704274327032824132414231403143212130))).map Grid.toRows)
private def box17151_4_gram5_run0 : Option (Grid 12) := box17151_4_gram5_run0Rows.map Grid.ofRows
private theorem box17151_4_gram5_run0_eq : (box17151_4_gram3_right.bind (run row17151Orientation.signs 12 0x104343824072704274327032824132414231403143212130)) = box17151_4_gram5_run0 := by decide +kernel

private theorem box17151_4_gram5_run : box17151_4_gram3_right.bind (run row17151Orientation.signs 12 0x104343824072704274327032824132414231403143212130) = box17151_4_gram5_run0 :=
  box17151_4_gram5_run0_eq

def box17151_4_gram5 : Tree 12 := .close 12 0x104343824072704274327032824132414231403143212130
private theorem box17151_4_gram5_checked : box17151_4_gram5.checkToFrom row17151Orientation.signs (fun _ => false) box17151_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box17151_4_gram5_run (by decide +kernel)

def box17151_4_gram3 : Tree 12 := .split 48 0x407270324031431040727342703240314310407273427032403143104072734270324310407273427032403143104072734270324031431040727342703240314310734240314310403143104031431074a99462403143109283438240212130 2 3 (52173726706143) box17151_4_gram4 box17151_4_gram5
private theorem box17151_4_gram3_checked : box17151_4_gram3.checkToFrom row17151Orientation.signs (fun _ => false) box17151_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box17151_4_gram3_run box17151_4_gram3_left_eq box17151_4_gram3_right_eq box17151_4_gram4_checked box17151_4_gram5_checked

private def box17151_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_4_gram2_right.bind (run row17151Orientation.signs 20 0xa231a32121303210a387a28773b6b7847684a284a864a364826463b2438284628241a82184212130))).map Grid.toRows)
private def box17151_4_gram6_run0 : Option (Grid 12) := box17151_4_gram6_run0Rows.map Grid.ofRows
private theorem box17151_4_gram6_run0_eq : (box17151_4_gram2_right.bind (run row17151Orientation.signs 20 0xa231a32121303210a387a28773b6b7847684a284a864a364826463b2438284628241a82184212130)) = box17151_4_gram6_run0 := by decide +kernel

private theorem box17151_4_gram6_run : box17151_4_gram2_right.bind (run row17151Orientation.signs 20 0xa231a32121303210a387a28773b6b7847684a284a864a364826463b2438284628241a82184212130) = box17151_4_gram6_run0 :=
  box17151_4_gram6_run0_eq

def box17151_4_gram6 : Tree 12 := .close 20 0xa231a32121303210a387a28773b6b7847684a284a864a364826463b2438284628241a82184212130
private theorem box17151_4_gram6_checked : box17151_4_gram6.checkToFrom row17151Orientation.signs (fun _ => false) box17151_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box17151_4_gram6_run (by decide +kernel)

def box17151_4_gram2 : Tree 12 := .split 5 0x74a974a676a494629452 2 3 (83200851939506) box17151_4_gram3 box17151_4_gram6
private theorem box17151_4_gram2_checked : box17151_4_gram2.checkToFrom row17151Orientation.signs (fun _ => false) box17151_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box17151_4_gram2_run box17151_4_gram2_left_eq box17151_4_gram2_right_eq box17151_4_gram3_checked box17151_4_gram6_checked

def box17151_4_gram0 : Tree 12 := .split 21 0x74a6428676a4928384b2321074a6428676a484b2214074a6428684b2846276424021214082b6b2864286 2 9 (-115202011967203) box17151_4_gram1 box17151_4_gram2
private theorem box17151_4_gram0_checked : box17151_4_gram0.checkToFrom row17151Orientation.signs (fun _ => false) box17151_4_start = true :=
  Tree.checkToFrom_split_eq box17151_4_gram0_run box17151_4_gram0_left_eq box17151_4_gram0_right_eq box17151_4_gram1_checked box17151_4_gram2_checked

def box17151_4 : CoherenceTree 12 := .box box17151_4_gram0

theorem box17151_4_checked : box17151_4.withAngles row17151Pattern row17151Orientation.signs row17151Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17151Pattern) (s := row17151Orientation.signs) (cuts := row17151Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17151_4_gram0)
    box17151_4_start_eq box17151_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
