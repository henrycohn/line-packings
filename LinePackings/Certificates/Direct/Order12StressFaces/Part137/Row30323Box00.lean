module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30323 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30323_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30323Pattern row30323Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box30323_0_start : Option (Grid 12) := box30323_0_startRows.map Grid.ofRows
private theorem box30323_0_start_eq : (some (angleStart row30323Pattern row30323Cuts (203787883138514, 205265626766245))) = box30323_0_start := by decide +kernel

private def box30323_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_0_start.bind (run row30323Orientation.signs 21 0xb19591b4b19591b4b19591b4b195a195326095ba32a895b753a782a671b572a591b498a382a360323260))).map Grid.toRows)
private def box30323_0_gram0_run0 : Option (Grid 12) := box30323_0_gram0_run0Rows.map Grid.ofRows
private theorem box30323_0_gram0_run0_eq : (box30323_0_start.bind (run row30323Orientation.signs 21 0xb19591b4b19591b4b19591b4b195a195326095ba32a895b753a782a671b572a591b498a382a360323260)) = box30323_0_gram0_run0 := by decide +kernel

private theorem box30323_0_gram0_run : box30323_0_start.bind (run row30323Orientation.signs 21 0xb19591b4b19591b4b19591b4b195a195326095ba32a895b753a782a671b572a591b498a382a360323260) = box30323_0_gram0_run0 :=
  box30323_0_gram0_run0_eq

private def box30323_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_0_gram0_run0 0 0 8 9 (83551766265231) false).map Grid.toRows)
private def box30323_0_gram0_left : Option (Grid 12) := box30323_0_gram0_leftRows.map Grid.ofRows
private theorem box30323_0_gram0_left_eq : splitChild? row30323Orientation.signs box30323_0_gram0_run0 0 0 8 9 (83551766265231) false = box30323_0_gram0_left := by decide +kernel

private def box30323_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_0_gram0_run0 0 0 8 9 (83551766265231) true).map Grid.toRows)
private def box30323_0_gram0_right : Option (Grid 12) := box30323_0_gram0_rightRows.map Grid.ofRows
private theorem box30323_0_gram0_right_eq : splitChild? row30323Orientation.signs box30323_0_gram0_run0 0 0 8 9 (83551766265231) true = box30323_0_gram0_right := by decide +kernel

private def box30323_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_0_gram0_left.bind (run row30323Orientation.signs 32 0x321031b932a8b39821a68296a2859285a87598759375a175618482a385738753532021755021213087b931a68795819571957285a17591b4618487b985b981b964988795b195719591b48594))).map Grid.toRows)
private def box30323_0_gram1_run0 : Option (Grid 12) := box30323_0_gram1_run0Rows.map Grid.ofRows
private theorem box30323_0_gram1_run0_eq : (box30323_0_gram0_left.bind (run row30323Orientation.signs 32 0x321031b932a8b39821a68296a2859285a87598759375a175618482a385738753532021755021213087b931a68795819571957285a17591b4618487b985b981b964988795b195719591b48594)) = box30323_0_gram1_run0 := by decide +kernel

private def box30323_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_0_gram1_run0.bind (run row30323Orientation.signs 6 0x321031b932a8b39821a68296))).map Grid.toRows)
private def box30323_0_gram1_run32 : Option (Grid 12) := box30323_0_gram1_run32Rows.map Grid.ofRows
private theorem box30323_0_gram1_run32_eq : (box30323_0_gram1_run0.bind (run row30323Orientation.signs 6 0x321031b932a8b39821a68296)) = box30323_0_gram1_run32 := by decide +kernel

private theorem box30323_0_gram1_run : box30323_0_gram0_left.bind (run row30323Orientation.signs 38 0x321031b932a8b39821a68296a2859285a87598759375a175618482a385738753532021755021213087b931a68795819571957285a17591b4618487b985b981b964988795b195719591b48594) = box30323_0_gram1_run32 :=
  run_from_eq row30323Orientation.signs 32 6 0x321031b932a8b39821a68296a2859285a87598759375a175618482a385738753532021755021213087b931a68795819571957285a17591b4618487b985b981b964988795b195719591b48594 box30323_0_gram1_run0_eq (box30323_0_gram1_run32_eq)

def box30323_0_gram1 : Tree 12 := .close 38 0x321031b932a8b39821a68296a2859285a87598759375a175618482a385738753532021755021213087b931a68795819571957285a17591b4618487b985b981b964988795b195719591b48594
private theorem box30323_0_gram1_checked : box30323_0_gram1.checkToFrom row30323Orientation.signs (fun _ => false) box30323_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box30323_0_gram1_run (by decide +kernel)

private def box30323_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_0_gram0_right.bind (run row30323Orientation.signs 23 0x908680a36093906380526052a05190515021213031959375a17565a353205021213085b931b993a8b398719591b4))).map Grid.toRows)
private def box30323_0_gram2_run0 : Option (Grid 12) := box30323_0_gram2_run0Rows.map Grid.ofRows
private theorem box30323_0_gram2_run0_eq : (box30323_0_gram0_right.bind (run row30323Orientation.signs 23 0x908680a36093906380526052a05190515021213031959375a17565a353205021213085b931b993a8b398719591b4)) = box30323_0_gram2_run0 := by decide +kernel

private theorem box30323_0_gram2_run : box30323_0_gram0_right.bind (run row30323Orientation.signs 23 0x908680a36093906380526052a05190515021213031959375a17565a353205021213085b931b993a8b398719591b4) = box30323_0_gram2_run0 :=
  box30323_0_gram2_run0_eq

def box30323_0_gram2 : Tree 12 := .close 23 0x908680a36093906380526052a05190515021213031959375a17565a353205021213085b931b993a8b398719591b4
private theorem box30323_0_gram2_checked : box30323_0_gram2.checkToFrom row30323Orientation.signs (fun _ => false) box30323_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box30323_0_gram2_run (by decide +kernel)

def box30323_0_gram0 : Tree 12 := .split 21 0xb19591b4b19591b4b19591b4b195a195326095ba32a895b753a782a671b572a591b498a382a360323260 8 9 (83551766265231) box30323_0_gram1 box30323_0_gram2
private theorem box30323_0_gram0_checked : box30323_0_gram0.checkToFrom row30323Orientation.signs (fun _ => false) box30323_0_start = true :=
  Tree.checkToFrom_split_eq box30323_0_gram0_run box30323_0_gram0_left_eq box30323_0_gram0_right_eq box30323_0_gram1_checked box30323_0_gram2_checked

def box30323_0 : CoherenceTree 12 := .box box30323_0_gram0

theorem box30323_0_checked : box30323_0.withAngles row30323Pattern row30323Orientation.signs row30323Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30323Pattern) (s := row30323Orientation.signs) (cuts := row30323Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box30323_0_gram0)
    box30323_0_start_eq box30323_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
