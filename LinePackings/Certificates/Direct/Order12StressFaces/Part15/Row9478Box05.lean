module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9478 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9478_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9478Pattern row9478Cuts (208221114021707, 209698857649439)))).map Grid.toRows)
private def box9478_5_start : Option (Grid 12) := box9478_5_startRows.map Grid.ofRows
private theorem box9478_5_start_eq : (some (angleStart row9478Pattern row9478Cuts (208221114021707, 209698857649439))) = box9478_5_start := by decide +kernel

private def box9478_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_5_start.bind (run row9478Orientation.signs 32 0x7480a8b985b9b5a974a9a798a29590837083a7b987b9a8b798b793b785a7a397b987a8b9a7b987b9b798a798b498b398a8b798b793b7b987938792a5a295b183817387b985a9b798a798b398a8b798b793b7b397b987938792a5a2959275879351427261))).map Grid.toRows)
private def box9478_5_gram0_run0 : Option (Grid 12) := box9478_5_gram0_run0Rows.map Grid.ofRows
private theorem box9478_5_gram0_run0_eq : (box9478_5_start.bind (run row9478Orientation.signs 32 0x7480a8b985b9b5a974a9a798a29590837083a7b987b9a8b798b793b785a7a397b987a8b9a7b987b9b798a798b498b398a8b798b793b7b987938792a5a295b183817387b985a9b798a798b398a8b798b793b7b397b987938792a5a2959275879351427261)) = box9478_5_gram0_run0 := by decide +kernel

private def box9478_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_5_gram0_run0.bind (run row9478Orientation.signs 18 0x7480a8b985b9b5a974a9a798a29590837083a7b987b9a8b798b793b785a7a397b987a8b9))).map Grid.toRows)
private def box9478_5_gram0_run32 : Option (Grid 12) := box9478_5_gram0_run32Rows.map Grid.ofRows
private theorem box9478_5_gram0_run32_eq : (box9478_5_gram0_run0.bind (run row9478Orientation.signs 18 0x7480a8b985b9b5a974a9a798a29590837083a7b987b9a8b798b793b785a7a397b987a8b9)) = box9478_5_gram0_run32 := by decide +kernel

private theorem box9478_5_gram0_run : box9478_5_start.bind (run row9478Orientation.signs 50 0x7480a8b985b9b5a974a9a798a29590837083a7b987b9a8b798b793b785a7a397b987a8b9a7b987b9b798a798b498b398a8b798b793b7b987938792a5a295b183817387b985a9b798a798b398a8b798b793b7b397b987938792a5a2959275879351427261) = box9478_5_gram0_run32 :=
  run_from_eq row9478Orientation.signs 32 18 0x7480a8b985b9b5a974a9a798a29590837083a7b987b9a8b798b793b785a7a397b987a8b9a7b987b9b798a798b498b398a8b798b793b7b987938792a5a295b183817387b985a9b798a798b398a8b798b793b7b397b987938792a5a2959275879351427261 box9478_5_gram0_run0_eq (box9478_5_gram0_run32_eq)

private def box9478_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_5_gram0_run32 0 0 3 4 (107095080747157) false).map Grid.toRows)
private def box9478_5_gram0_left : Option (Grid 12) := box9478_5_gram0_leftRows.map Grid.ofRows
private theorem box9478_5_gram0_left_eq : splitChild? row9478Orientation.signs box9478_5_gram0_run32 0 0 3 4 (107095080747157) false = box9478_5_gram0_left := by decide +kernel

private def box9478_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_5_gram0_run32 0 0 3 4 (107095080747157) true).map Grid.toRows)
private def box9478_5_gram0_right : Option (Grid 12) := box9478_5_gram0_rightRows.map Grid.ofRows
private theorem box9478_5_gram0_right_eq : splitChild? row9478Orientation.signs box9478_5_gram0_run32 0 0 3 4 (107095080747157) true = box9478_5_gram0_right := by decide +kernel

private def box9478_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_5_gram0_left.bind (run row9478Orientation.signs 26 0x86b9214072984031438082414031438021404031438096a586759643403143808143657140314380321051b7b187408381432140))).map Grid.toRows)
private def box9478_5_gram1_run0 : Option (Grid 12) := box9478_5_gram1_run0Rows.map Grid.ofRows
private theorem box9478_5_gram1_run0_eq : (box9478_5_gram0_left.bind (run row9478Orientation.signs 26 0x86b9214072984031438082414031438021404031438096a586759643403143808143657140314380321051b7b187408381432140)) = box9478_5_gram1_run0 := by decide +kernel

private theorem box9478_5_gram1_run : box9478_5_gram0_left.bind (run row9478Orientation.signs 26 0x86b9214072984031438082414031438021404031438096a586759643403143808143657140314380321051b7b187408381432140) = box9478_5_gram1_run0 :=
  box9478_5_gram1_run0_eq

private def box9478_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_5_gram1_run0 0 0 4 7 (-128321362777186) false).map Grid.toRows)
private def box9478_5_gram1_left : Option (Grid 12) := box9478_5_gram1_leftRows.map Grid.ofRows
private theorem box9478_5_gram1_left_eq : splitChild? row9478Orientation.signs box9478_5_gram1_run0 0 0 4 7 (-128321362777186) false = box9478_5_gram1_left := by decide +kernel

private def box9478_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_5_gram1_run0 0 0 4 7 (-128321362777186) true).map Grid.toRows)
private def box9478_5_gram1_right : Option (Grid 12) := box9478_5_gram1_rightRows.map Grid.ofRows
private theorem box9478_5_gram1_right_eq : splitChild? row9478Orientation.signs box9478_5_gram1_run0 0 0 4 7 (-128321362777186) true = box9478_5_gram1_right := by decide +kernel

private def box9478_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_5_gram1_left.bind (run row9478Orientation.signs 32 0x824082b9b29842b6b2a540a5a295a09550845492509290824082b2718541829092ba82b9729882b642b6b2a5a2959042b271827092ba729842b6b2a5a29572a4b271827092ba729842b6a29572a4b271827092ba729842b6a29572a4b271827092ba7298a08742b6a29572a4a0735492a342b271827092ba7298a29572a4b271827092ba7298a295b271827192ba7298b184b271823154a7b487b18772a481743240))).map Grid.toRows)
private def box9478_5_gram2_run0 : Option (Grid 12) := box9478_5_gram2_run0Rows.map Grid.ofRows
private theorem box9478_5_gram2_run0_eq : (box9478_5_gram1_left.bind (run row9478Orientation.signs 32 0x824082b9b29842b6b2a540a5a295a09550845492509290824082b2718541829092ba82b9729882b642b6b2a5a2959042b271827092ba729842b6b2a5a29572a4b271827092ba729842b6a29572a4b271827092ba729842b6a29572a4b271827092ba7298a08742b6a29572a4a0735492a342b271827092ba7298a29572a4b271827092ba7298a295b271827192ba7298b184b271823154a7b487b18772a481743240)) = box9478_5_gram2_run0 := by decide +kernel

private def box9478_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_5_gram2_run0.bind (run row9478Orientation.signs 32 0x824082b9b29842b6b2a540a5a295a09550845492509290824082b2718541829092ba82b9729882b642b6b2a5a2959042b271827092ba729842b6b2a5a29572a4b271827092ba729842b6a29572a4b271827092ba729842b6a29572a4b271827092ba))).map Grid.toRows)
private def box9478_5_gram2_run32 : Option (Grid 12) := box9478_5_gram2_run32Rows.map Grid.ofRows
private theorem box9478_5_gram2_run32_eq : (box9478_5_gram2_run0.bind (run row9478Orientation.signs 32 0x824082b9b29842b6b2a540a5a295a09550845492509290824082b2718541829092ba82b9729882b642b6b2a5a2959042b271827092ba729842b6b2a5a29572a4b271827092ba729842b6a29572a4b271827092ba729842b6a29572a4b271827092ba)) = box9478_5_gram2_run32 := by decide +kernel

private def box9478_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_5_gram2_run32.bind (run row9478Orientation.signs 17 0x824082b9b29842b6b2a540a5a295a09550845492509290824082b2718541829092ba))).map Grid.toRows)
private def box9478_5_gram2_run64 : Option (Grid 12) := box9478_5_gram2_run64Rows.map Grid.ofRows
private theorem box9478_5_gram2_run64_eq : (box9478_5_gram2_run32.bind (run row9478Orientation.signs 17 0x824082b9b29842b6b2a540a5a295a09550845492509290824082b2718541829092ba)) = box9478_5_gram2_run64 := by decide +kernel

private theorem box9478_5_gram2_run : box9478_5_gram1_left.bind (run row9478Orientation.signs 81 0x824082b9b29842b6b2a540a5a295a09550845492509290824082b2718541829092ba82b9729882b642b6b2a5a2959042b271827092ba729842b6b2a5a29572a4b271827092ba729842b6a29572a4b271827092ba729842b6a29572a4b271827092ba7298a08742b6a29572a4a0735492a342b271827092ba7298a29572a4b271827092ba7298a295b271827192ba7298b184b271823154a7b487b18772a481743240) = box9478_5_gram2_run64 :=
  run_from_eq row9478Orientation.signs 32 49 0x824082b9b29842b6b2a540a5a295a09550845492509290824082b2718541829092ba82b9729882b642b6b2a5a2959042b271827092ba729842b6b2a5a29572a4b271827092ba729842b6a29572a4b271827092ba729842b6a29572a4b271827092ba7298a08742b6a29572a4a0735492a342b271827092ba7298a29572a4b271827092ba7298a295b271827192ba7298b184b271823154a7b487b18772a481743240 box9478_5_gram2_run0_eq (run_from_eq row9478Orientation.signs 32 17 0x824082b9b29842b6b2a540a5a295a09550845492509290824082b2718541829092ba82b9729882b642b6b2a5a2959042b271827092ba729842b6b2a5a29572a4b271827092ba729842b6a29572a4b271827092ba729842b6a29572a4b271827092ba box9478_5_gram2_run32_eq (box9478_5_gram2_run64_eq))

def box9478_5_gram2 : Tree 12 := .close 81 0x824082b9b29842b6b2a540a5a295a09550845492509290824082b2718541829092ba82b9729882b642b6b2a5a2959042b271827092ba729842b6b2a5a29572a4b271827092ba729842b6a29572a4b271827092ba729842b6a29572a4b271827092ba7298a08742b6a29572a4a0735492a342b271827092ba7298a29572a4b271827092ba7298a295b271827192ba7298b184b271823154a7b487b18772a481743240
private theorem box9478_5_gram2_checked : box9478_5_gram2.checkToFrom row9478Orientation.signs (fun _ => false) box9478_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box9478_5_gram2_run (by decide +kernel)

private def box9478_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_5_gram1_right.bind (run row9478Orientation.signs 32 0xb0656594b08450849674b574805460a2a6925492509290824082b062a042804260428231a2402130321092ba82b985a754a7a08782b621b6b29696a574a592a5a2954295b475a475b175746575a4659461846084a754a052504292ba86b954a7b497b596b296a2965476a29596749274a073a3423240))).map Grid.toRows)
private def box9478_5_gram3_run0 : Option (Grid 12) := box9478_5_gram3_run0Rows.map Grid.ofRows
private theorem box9478_5_gram3_run0_eq : (box9478_5_gram1_right.bind (run row9478Orientation.signs 32 0xb0656594b08450849674b574805460a2a6925492509290824082b062a042804260428231a2402130321092ba82b985a754a7a08782b621b6b29696a574a592a5a2954295b475a475b175746575a4659461846084a754a052504292ba86b954a7b497b596b296a2965476a29596749274a073a3423240)) = box9478_5_gram3_run0 := by decide +kernel

private def box9478_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_5_gram3_run0.bind (run row9478Orientation.signs 27 0xb0656594b08450849674b574805460a2a6925492509290824082b062a042804260428231a2402130321092ba82b985a754a7a08782b6))).map Grid.toRows)
private def box9478_5_gram3_run32 : Option (Grid 12) := box9478_5_gram3_run32Rows.map Grid.ofRows
private theorem box9478_5_gram3_run32_eq : (box9478_5_gram3_run0.bind (run row9478Orientation.signs 27 0xb0656594b08450849674b574805460a2a6925492509290824082b062a042804260428231a2402130321092ba82b985a754a7a08782b6)) = box9478_5_gram3_run32 := by decide +kernel

private theorem box9478_5_gram3_run : box9478_5_gram1_right.bind (run row9478Orientation.signs 59 0xb0656594b08450849674b574805460a2a6925492509290824082b062a042804260428231a2402130321092ba82b985a754a7a08782b621b6b29696a574a592a5a2954295b475a475b175746575a4659461846084a754a052504292ba86b954a7b497b596b296a2965476a29596749274a073a3423240) = box9478_5_gram3_run32 :=
  run_from_eq row9478Orientation.signs 32 27 0xb0656594b08450849674b574805460a2a6925492509290824082b062a042804260428231a2402130321092ba82b985a754a7a08782b621b6b29696a574a592a5a2954295b475a475b175746575a4659461846084a754a052504292ba86b954a7b497b596b296a2965476a29596749274a073a3423240 box9478_5_gram3_run0_eq (box9478_5_gram3_run32_eq)

def box9478_5_gram3 : Tree 12 := .close 59 0xb0656594b08450849674b574805460a2a6925492509290824082b062a042804260428231a2402130321092ba82b985a754a7a08782b621b6b29696a574a592a5a2954295b475a475b175746575a4659461846084a754a052504292ba86b954a7b497b596b296a2965476a29596749274a073a3423240
private theorem box9478_5_gram3_checked : box9478_5_gram3.checkToFrom row9478Orientation.signs (fun _ => false) box9478_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box9478_5_gram3_run (by decide +kernel)

def box9478_5_gram1 : Tree 12 := .split 26 0x86b9214072984031438082414031438021404031438096a586759643403143808143657140314380321051b7b187408381432140 4 7 (-128321362777186) box9478_5_gram2 box9478_5_gram3
private theorem box9478_5_gram1_checked : box9478_5_gram1.checkToFrom row9478Orientation.signs (fun _ => false) box9478_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box9478_5_gram1_run box9478_5_gram1_left_eq box9478_5_gram1_right_eq box9478_5_gram2_checked box9478_5_gram3_checked

private def box9478_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_5_gram0_right.bind (run row9478Orientation.signs 1 0x3041))).map Grid.toRows)
private def box9478_5_gram4_run0 : Option (Grid 12) := box9478_5_gram4_run0Rows.map Grid.ofRows
private theorem box9478_5_gram4_run0_eq : (box9478_5_gram0_right.bind (run row9478Orientation.signs 1 0x3041)) = box9478_5_gram4_run0 := by decide +kernel

private theorem box9478_5_gram4_run : box9478_5_gram0_right.bind (run row9478Orientation.signs 1 0x3041) = box9478_5_gram4_run0 :=
  box9478_5_gram4_run0_eq

def box9478_5_gram4 : Tree 12 := .close 1 0x3041
private theorem box9478_5_gram4_checked : box9478_5_gram4.checkToFrom row9478Orientation.signs (fun _ => false) box9478_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box9478_5_gram4_run (by decide +kernel)

def box9478_5_gram0 : Tree 12 := .split 50 0x7480a8b985b9b5a974a9a798a29590837083a7b987b9a8b798b793b785a7a397b987a8b9a7b987b9b798a798b498b398a8b798b793b7b987938792a5a295b183817387b985a9b798a798b398a8b798b793b7b397b987938792a5a2959275879351427261 3 4 (107095080747157) box9478_5_gram1 box9478_5_gram4
private theorem box9478_5_gram0_checked : box9478_5_gram0.checkToFrom row9478Orientation.signs (fun _ => false) box9478_5_start = true :=
  Tree.checkToFrom_split_eq box9478_5_gram0_run box9478_5_gram0_left_eq box9478_5_gram0_right_eq box9478_5_gram1_checked box9478_5_gram4_checked

def box9478_5 : CoherenceTree 12 := .box box9478_5_gram0

theorem box9478_5_checked : box9478_5.withAngles row9478Pattern row9478Orientation.signs row9478Cuts
    (fun _ _ => false) (208221114021707, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9478Pattern) (s := row9478Orientation.signs) (cuts := row9478Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 209698857649439)) (t := box9478_5_gram0)
    box9478_5_start_eq box9478_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
