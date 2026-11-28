module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box20212_5_start : Option (Grid 12) := box20212_5_startRows.map Grid.ofRows
private theorem box20212_5_start_eq : (some (angleStart row20212Pattern row20212Cuts (206004498580110, 206373934487043))) = box20212_5_start := by decide +kernel

private def box20212_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_5_start.bind (run row20212Orientation.signs 19 0x925332404051432150212130425343213240213032104321213032109385ba71214021303210))).map Grid.toRows)
private def box20212_5_gram0_run0 : Option (Grid 12) := box20212_5_gram0_run0Rows.map Grid.ofRows
private theorem box20212_5_gram0_run0_eq : (box20212_5_start.bind (run row20212Orientation.signs 19 0x925332404051432150212130425343213240213032104321213032109385ba71214021303210)) = box20212_5_gram0_run0 := by decide +kernel

private theorem box20212_5_gram0_run : box20212_5_start.bind (run row20212Orientation.signs 19 0x925332404051432150212130425343213240213032104321213032109385ba71214021303210) = box20212_5_gram0_run0 :=
  box20212_5_gram0_run0_eq

private def box20212_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_5_gram0_run0 0 0 5 6 (79186484574468) false).map Grid.toRows)
private def box20212_5_gram0_left : Option (Grid 12) := box20212_5_gram0_leftRows.map Grid.ofRows
private theorem box20212_5_gram0_left_eq : splitChild? row20212Orientation.signs box20212_5_gram0_run0 0 0 5 6 (79186484574468) false = box20212_5_gram0_left := by decide +kernel

private def box20212_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_5_gram0_run0 0 0 5 6 (79186484574468) true).map Grid.toRows)
private def box20212_5_gram0_right : Option (Grid 12) := box20212_5_gram0_rightRows.map Grid.ofRows
private theorem box20212_5_gram0_right_eq : splitChild? row20212Orientation.signs box20212_5_gram0_run0 0 0 5 6 (79186484574468) true = box20212_5_gram0_right := by decide +kernel

private def box20212_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_5_gram0_left.bind (run row20212Orientation.signs 22 0x9241914393424253934143212140213032404051432150212130324021404253405143215021214021309265))).map Grid.toRows)
private def box20212_5_gram1_run0 : Option (Grid 12) := box20212_5_gram1_run0Rows.map Grid.ofRows
private theorem box20212_5_gram1_run0_eq : (box20212_5_gram0_left.bind (run row20212Orientation.signs 22 0x9241914393424253934143212140213032404051432150212130324021404253405143215021214021309265)) = box20212_5_gram1_run0 := by decide +kernel

private theorem box20212_5_gram1_run : box20212_5_gram0_left.bind (run row20212Orientation.signs 22 0x9241914393424253934143212140213032404051432150212130324021404253405143215021214021309265) = box20212_5_gram1_run0 :=
  box20212_5_gram1_run0_eq

private def box20212_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_5_gram1_run0 0 0 5 6 (49625296330223) false).map Grid.toRows)
private def box20212_5_gram1_left : Option (Grid 12) := box20212_5_gram1_leftRows.map Grid.ofRows
private theorem box20212_5_gram1_left_eq : splitChild? row20212Orientation.signs box20212_5_gram1_run0 0 0 5 6 (49625296330223) false = box20212_5_gram1_left := by decide +kernel

private def box20212_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_5_gram1_run0 0 0 5 6 (49625296330223) true).map Grid.toRows)
private def box20212_5_gram1_right : Option (Grid 12) := box20212_5_gram1_rightRows.map Grid.ofRows
private theorem box20212_5_gram1_right_eq : splitChild? row20212Orientation.signs box20212_5_gram1_run0 0 0 5 6 (49625296330223) true = box20212_5_gram1_right := by decide +kernel

private def box20212_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_5_gram1_left.bind (run row20212Orientation.signs 7 0x9143904393429241914393429265))).map Grid.toRows)
private def box20212_5_gram2_run0 : Option (Grid 12) := box20212_5_gram2_run0Rows.map Grid.ofRows
private theorem box20212_5_gram2_run0_eq : (box20212_5_gram1_left.bind (run row20212Orientation.signs 7 0x9143904393429241914393429265)) = box20212_5_gram2_run0 := by decide +kernel

private theorem box20212_5_gram2_run : box20212_5_gram1_left.bind (run row20212Orientation.signs 7 0x9143904393429241914393429265) = box20212_5_gram2_run0 :=
  box20212_5_gram2_run0_eq

private def box20212_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_5_gram2_run0 0 0 1 2 (76921215810557) false).map Grid.toRows)
private def box20212_5_gram2_left : Option (Grid 12) := box20212_5_gram2_leftRows.map Grid.ofRows
private theorem box20212_5_gram2_left_eq : splitChild? row20212Orientation.signs box20212_5_gram2_run0 0 0 1 2 (76921215810557) false = box20212_5_gram2_left := by decide +kernel

private def box20212_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_5_gram2_run0 0 0 1 2 (76921215810557) true).map Grid.toRows)
private def box20212_5_gram2_right : Option (Grid 12) := box20212_5_gram2_rightRows.map Grid.ofRows
private theorem box20212_5_gram2_right_eq : splitChild? row20212Orientation.signs box20212_5_gram2_run0 0 0 1 2 (76921215810557) true = box20212_5_gram2_right := by decide +kernel

private def box20212_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_5_gram2_left.bind (run row20212Orientation.signs 14 0x95419560914060959065915490549562605291429042405192415021))).map Grid.toRows)
private def box20212_5_gram3_run0 : Option (Grid 12) := box20212_5_gram3_run0Rows.map Grid.ofRows
private theorem box20212_5_gram3_run0_eq : (box20212_5_gram2_left.bind (run row20212Orientation.signs 14 0x95419560914060959065915490549562605291429042405192415021)) = box20212_5_gram3_run0 := by decide +kernel

private theorem box20212_5_gram3_run : box20212_5_gram2_left.bind (run row20212Orientation.signs 14 0x95419560914060959065915490549562605291429042405192415021) = box20212_5_gram3_run0 :=
  box20212_5_gram3_run0_eq

def box20212_5_gram3 : Tree 12 := .close 14 0x95419560914060959065915490549562605291429042405192415021
private theorem box20212_5_gram3_checked : box20212_5_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box20212_5_gram3_run (by decide +kernel)

private def box20212_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_5_gram2_right.bind (run row20212Orientation.signs 32 0x53b6b37676b5b69563959365756363926372653272b1b6a176a1b2a1ba2163215321b9803240632093b872b5b965926561947563726380439062b3526152b0526052904265326432b6a176a1b2a17561a2616051924163214321502184902130b6956194804390626432603292418490b980324063206395425380436152b0526052b2a14051b9419341b4215321432150218490213063a7a296a942a3429042a2b1b2a1924190313240a29684534253a94291424051924143215021))).map Grid.toRows)
private def box20212_5_gram4_run0 : Option (Grid 12) := box20212_5_gram4_run0Rows.map Grid.ofRows
private theorem box20212_5_gram4_run0_eq : (box20212_5_gram2_right.bind (run row20212Orientation.signs 32 0x53b6b37676b5b69563959365756363926372653272b1b6a176a1b2a1ba2163215321b9803240632093b872b5b965926561947563726380439062b3526152b0526052904265326432b6a176a1b2a17561a2616051924163214321502184902130b6956194804390626432603292418490b980324063206395425380436152b0526052b2a14051b9419341b4215321432150218490213063a7a296a942a3429042a2b1b2a1924190313240a29684534253a94291424051924143215021)) = box20212_5_gram4_run0 := by decide +kernel

private def box20212_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_5_gram4_run0.bind (run row20212Orientation.signs 32 0x53b6b37676b5b69563959365756363926372653272b1b6a176a1b2a1ba2163215321b9803240632093b872b5b965926561947563726380439062b3526152b0526052904265326432b6a176a1b2a17561a2616051924163214321502184902130b6956194804390626432603292418490b98032406320639542538043))).map Grid.toRows)
private def box20212_5_gram4_run32 : Option (Grid 12) := box20212_5_gram4_run32Rows.map Grid.ofRows
private theorem box20212_5_gram4_run32_eq : (box20212_5_gram4_run0.bind (run row20212Orientation.signs 32 0x53b6b37676b5b69563959365756363926372653272b1b6a176a1b2a1ba2163215321b9803240632093b872b5b965926561947563726380439062b3526152b0526052904265326432b6a176a1b2a17561a2616051924163214321502184902130b6956194804390626432603292418490b98032406320639542538043)) = box20212_5_gram4_run32 := by decide +kernel

private def box20212_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_5_gram4_run32.bind (run row20212Orientation.signs 30 0x53b6b37676b5b69563959365756363926372653272b1b6a176a1b2a1ba2163215321b9803240632093b872b5b965926561947563726380439062b352))).map Grid.toRows)
private def box20212_5_gram4_run64 : Option (Grid 12) := box20212_5_gram4_run64Rows.map Grid.ofRows
private theorem box20212_5_gram4_run64_eq : (box20212_5_gram4_run32.bind (run row20212Orientation.signs 30 0x53b6b37676b5b69563959365756363926372653272b1b6a176a1b2a1ba2163215321b9803240632093b872b5b965926561947563726380439062b352)) = box20212_5_gram4_run64 := by decide +kernel

private theorem box20212_5_gram4_run : box20212_5_gram2_right.bind (run row20212Orientation.signs 94 0x53b6b37676b5b69563959365756363926372653272b1b6a176a1b2a1ba2163215321b9803240632093b872b5b965926561947563726380439062b3526152b0526052904265326432b6a176a1b2a17561a2616051924163214321502184902130b6956194804390626432603292418490b980324063206395425380436152b0526052b2a14051b9419341b4215321432150218490213063a7a296a942a3429042a2b1b2a1924190313240a29684534253a94291424051924143215021) = box20212_5_gram4_run64 :=
  run_from_eq row20212Orientation.signs 32 62 0x53b6b37676b5b69563959365756363926372653272b1b6a176a1b2a1ba2163215321b9803240632093b872b5b965926561947563726380439062b3526152b0526052904265326432b6a176a1b2a17561a2616051924163214321502184902130b6956194804390626432603292418490b980324063206395425380436152b0526052b2a14051b9419341b4215321432150218490213063a7a296a942a3429042a2b1b2a1924190313240a29684534253a94291424051924143215021 box20212_5_gram4_run0_eq (run_from_eq row20212Orientation.signs 32 30 0x53b6b37676b5b69563959365756363926372653272b1b6a176a1b2a1ba2163215321b9803240632093b872b5b965926561947563726380439062b3526152b0526052904265326432b6a176a1b2a17561a2616051924163214321502184902130b6956194804390626432603292418490b98032406320639542538043 box20212_5_gram4_run32_eq (box20212_5_gram4_run64_eq))

def box20212_5_gram4 : Tree 12 := .close 94 0x53b6b37676b5b69563959365756363926372653272b1b6a176a1b2a1ba2163215321b9803240632093b872b5b965926561947563726380439062b3526152b0526052904265326432b6a176a1b2a17561a2616051924163214321502184902130b6956194804390626432603292418490b980324063206395425380436152b0526052b2a14051b9419341b4215321432150218490213063a7a296a942a3429042a2b1b2a1924190313240a29684534253a94291424051924143215021
private theorem box20212_5_gram4_checked : box20212_5_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box20212_5_gram4_run (by decide +kernel)

def box20212_5_gram2 : Tree 12 := .split 7 0x9143904393429241914393429265 1 2 (76921215810557) box20212_5_gram3 box20212_5_gram4
private theorem box20212_5_gram2_checked : box20212_5_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box20212_5_gram2_run box20212_5_gram2_left_eq box20212_5_gram2_right_eq box20212_5_gram3_checked box20212_5_gram4_checked

private def box20212_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_5_gram1_right.bind (run row20212Orientation.signs 8 0x20959265906592549054956290626052))).map Grid.toRows)
private def box20212_5_gram5_run0 : Option (Grid 12) := box20212_5_gram5_run0Rows.map Grid.ofRows
private theorem box20212_5_gram5_run0_eq : (box20212_5_gram1_right.bind (run row20212Orientation.signs 8 0x20959265906592549054956290626052)) = box20212_5_gram5_run0 := by decide +kernel

private theorem box20212_5_gram5_run : box20212_5_gram1_right.bind (run row20212Orientation.signs 8 0x20959265906592549054956290626052) = box20212_5_gram5_run0 :=
  box20212_5_gram5_run0_eq

def box20212_5_gram5 : Tree 12 := .close 8 0x20959265906592549054956290626052
private theorem box20212_5_gram5_checked : box20212_5_gram5.checkToFrom row20212Orientation.signs (fun _ => false) box20212_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_5_gram5_run (by decide +kernel)

def box20212_5_gram1 : Tree 12 := .split 22 0x9241914393424253934143212140213032404051432150212130324021404253405143215021214021309265 5 6 (49625296330223) box20212_5_gram2 box20212_5_gram5
private theorem box20212_5_gram1_checked : box20212_5_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_5_gram1_run box20212_5_gram1_left_eq box20212_5_gram1_right_eq box20212_5_gram2_checked box20212_5_gram5_checked

private def box20212_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_5_gram0_right.bind (run row20212Orientation.signs 1 0x9562))).map Grid.toRows)
private def box20212_5_gram6_run0 : Option (Grid 12) := box20212_5_gram6_run0Rows.map Grid.ofRows
private theorem box20212_5_gram6_run0_eq : (box20212_5_gram0_right.bind (run row20212Orientation.signs 1 0x9562)) = box20212_5_gram6_run0 := by decide +kernel

private theorem box20212_5_gram6_run : box20212_5_gram0_right.bind (run row20212Orientation.signs 1 0x9562) = box20212_5_gram6_run0 :=
  box20212_5_gram6_run0_eq

def box20212_5_gram6 : Tree 12 := .close 1 0x9562
private theorem box20212_5_gram6_checked : box20212_5_gram6.checkToFrom row20212Orientation.signs (fun _ => false) box20212_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_5_gram6_run (by decide +kernel)

def box20212_5_gram0 : Tree 12 := .split 19 0x925332404051432150212130425343213240213032104321213032109385ba71214021303210 5 6 (79186484574468) box20212_5_gram1 box20212_5_gram6
private theorem box20212_5_gram0_checked : box20212_5_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_5_start = true :=
  Tree.checkToFrom_split_eq box20212_5_gram0_run box20212_5_gram0_left_eq box20212_5_gram0_right_eq box20212_5_gram1_checked box20212_5_gram6_checked

def box20212_5 : CoherenceTree 12 := .box box20212_5_gram0

theorem box20212_5_checked : box20212_5.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box20212_5_gram0)
    box20212_5_start_eq box20212_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
