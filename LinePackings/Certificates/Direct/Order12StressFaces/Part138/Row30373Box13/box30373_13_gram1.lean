module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds

/-! # Gram checks for row 30373 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram0_left.bind (run row30373Orientation.signs 1 0x7093))).map Grid.toRows)
private def box30373_13_gram1_run0 : Option (Grid 12) := box30373_13_gram1_run0Rows.map Grid.ofRows
private theorem box30373_13_gram1_run0_eq : (box30373_13_gram0_left.bind (run row30373Orientation.signs 1 0x7093)) = box30373_13_gram1_run0 := by decide +kernel

private theorem box30373_13_gram1_run : box30373_13_gram0_left.bind (run row30373Orientation.signs 1 0x7093) = box30373_13_gram1_run0 :=
  box30373_13_gram1_run0_eq

private def box30373_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram1_run0 0 0 0 5 (73692223249688) false).map Grid.toRows)
private def box30373_13_gram1_left : Option (Grid 12) := box30373_13_gram1_leftRows.map Grid.ofRows
private theorem box30373_13_gram1_left_eq : splitChild? row30373Orientation.signs box30373_13_gram1_run0 0 0 0 5 (73692223249688) false = box30373_13_gram1_left := by decide +kernel

private def box30373_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram1_run0 0 0 0 5 (73692223249688) true).map Grid.toRows)
private def box30373_13_gram1_right : Option (Grid 12) := box30373_13_gram1_rightRows.map Grid.ofRows
private theorem box30373_13_gram1_right_eq : splitChild? row30373Orientation.signs box30373_13_gram1_run0 0 0 0 5 (73692223249688) true = box30373_13_gram1_right := by decide +kernel

private def box30373_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram1_left.bind (run row30373Orientation.signs 2 0x72307053))).map Grid.toRows)
private def box30373_13_gram2_run0 : Option (Grid 12) := box30373_13_gram2_run0Rows.map Grid.ofRows
private theorem box30373_13_gram2_run0_eq : (box30373_13_gram1_left.bind (run row30373Orientation.signs 2 0x72307053)) = box30373_13_gram2_run0 := by decide +kernel

private theorem box30373_13_gram2_run : box30373_13_gram1_left.bind (run row30373Orientation.signs 2 0x72307053) = box30373_13_gram2_run0 :=
  box30373_13_gram2_run0_eq

def box30373_13_gram2 : Tree 12 := .close 2 0x72307053
private theorem box30373_13_gram2_checked : box30373_13_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram2_run (by decide +kernel)

private def box30373_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram1_right.bind (run row30373Orientation.signs 13 0x821092b7b2973150215092305093958398703270807390537053))).map Grid.toRows)
private def box30373_13_gram3_run0 : Option (Grid 12) := box30373_13_gram3_run0Rows.map Grid.ofRows
private theorem box30373_13_gram3_run0_eq : (box30373_13_gram1_right.bind (run row30373Orientation.signs 13 0x821092b7b2973150215092305093958398703270807390537053)) = box30373_13_gram3_run0 := by decide +kernel

private theorem box30373_13_gram3_run : box30373_13_gram1_right.bind (run row30373Orientation.signs 13 0x821092b7b2973150215092305093958398703270807390537053) = box30373_13_gram3_run0 :=
  box30373_13_gram3_run0_eq

private def box30373_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram3_run0 0 0 0 9 (101385599203444) false).map Grid.toRows)
private def box30373_13_gram3_left : Option (Grid 12) := box30373_13_gram3_leftRows.map Grid.ofRows
private theorem box30373_13_gram3_left_eq : splitChild? row30373Orientation.signs box30373_13_gram3_run0 0 0 0 9 (101385599203444) false = box30373_13_gram3_left := by decide +kernel

private def box30373_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram3_run0 0 0 0 9 (101385599203444) true).map Grid.toRows)
private def box30373_13_gram3_right : Option (Grid 12) := box30373_13_gram3_rightRows.map Grid.ofRows
private theorem box30373_13_gram3_right_eq : splitChild? row30373Orientation.signs box30373_13_gram3_run0 0 0 0 9 (101385599203444) true = box30373_13_gram3_right := by decide +kernel

private def box30373_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram3_left.bind (run row30373Orientation.signs 32 0x7230729570939783958398b0b062b29760b56582b062b5809230321092b7b297b097728597839853825386b26072b062953292303120321092b7b297728597838073985382536072925032503150215095307230321092b77093509397839853319095309120))).map Grid.toRows)
private def box30373_13_gram4_run0 : Option (Grid 12) := box30373_13_gram4_run0Rows.map Grid.ofRows
private theorem box30373_13_gram4_run0_eq : (box30373_13_gram3_left.bind (run row30373Orientation.signs 32 0x7230729570939783958398b0b062b29760b56582b062b5809230321092b7b297b097728597839853825386b26072b062953292303120321092b7b297728597838073985382536072925032503150215095307230321092b77093509397839853319095309120)) = box30373_13_gram4_run0 := by decide +kernel

private def box30373_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram4_run0.bind (run row30373Orientation.signs 19 0x7230729570939783958398b0b062b29760b56582b062b5809230321092b7b297b09772859783))).map Grid.toRows)
private def box30373_13_gram4_run32 : Option (Grid 12) := box30373_13_gram4_run32Rows.map Grid.ofRows
private theorem box30373_13_gram4_run32_eq : (box30373_13_gram4_run0.bind (run row30373Orientation.signs 19 0x7230729570939783958398b0b062b29760b56582b062b5809230321092b7b297b09772859783)) = box30373_13_gram4_run32 := by decide +kernel

private theorem box30373_13_gram4_run : box30373_13_gram3_left.bind (run row30373Orientation.signs 51 0x7230729570939783958398b0b062b29760b56582b062b5809230321092b7b297b097728597839853825386b26072b062953292303120321092b7b297728597838073985382536072925032503150215095307230321092b77093509397839853319095309120) = box30373_13_gram4_run32 :=
  run_from_eq row30373Orientation.signs 32 19 0x7230729570939783958398b0b062b29760b56582b062b5809230321092b7b297b097728597839853825386b26072b062953292303120321092b7b297728597838073985382536072925032503150215095307230321092b77093509397839853319095309120 box30373_13_gram4_run0_eq (box30373_13_gram4_run32_eq)

def box30373_13_gram4 : Tree 12 := .close 51 0x7230729570939783958398b0b062b29760b56582b062b5809230321092b7b297b097728597839853825386b26072b062953292303120321092b7b297728597838073985382536072925032503150215095307230321092b77093509397839853319095309120
private theorem box30373_13_gram4_checked : box30373_13_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram4_run (by decide +kernel)

private def box30373_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram3_right.bind (run row30373Orientation.signs 1 0x9180))).map Grid.toRows)
private def box30373_13_gram5_run0 : Option (Grid 12) := box30373_13_gram5_run0Rows.map Grid.ofRows
private theorem box30373_13_gram5_run0_eq : (box30373_13_gram3_right.bind (run row30373Orientation.signs 1 0x9180)) = box30373_13_gram5_run0 := by decide +kernel

private theorem box30373_13_gram5_run : box30373_13_gram3_right.bind (run row30373Orientation.signs 1 0x9180) = box30373_13_gram5_run0 :=
  box30373_13_gram5_run0_eq

private def box30373_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram5_run0 0 0 0 5 (96584501561868) false).map Grid.toRows)
private def box30373_13_gram5_left : Option (Grid 12) := box30373_13_gram5_leftRows.map Grid.ofRows
private theorem box30373_13_gram5_left_eq : splitChild? row30373Orientation.signs box30373_13_gram5_run0 0 0 0 5 (96584501561868) false = box30373_13_gram5_left := by decide +kernel

private def box30373_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram5_run0 0 0 0 5 (96584501561868) true).map Grid.toRows)
private def box30373_13_gram5_right : Option (Grid 12) := box30373_13_gram5_rightRows.map Grid.ofRows
private theorem box30373_13_gram5_right_eq : splitChild? row30373Orientation.signs box30373_13_gram5_run0 0 0 0 5 (96584501561868) true = box30373_13_gram5_right := by decide +kernel

private def box30373_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram5_left.bind (run row30373Orientation.signs 32 0x7032a081405154908150923032106072953240515490315092303120728582533152847140515490718032503210b19780737053405154903190915021509530))).map Grid.toRows)
private def box30373_13_gram6_run0 : Option (Grid 12) := box30373_13_gram6_run0Rows.map Grid.ofRows
private theorem box30373_13_gram6_run0_eq : (box30373_13_gram5_left.bind (run row30373Orientation.signs 32 0x7032a081405154908150923032106072953240515490315092303120728582533152847140515490718032503210b19780737053405154903190915021509530)) = box30373_13_gram6_run0 := by decide +kernel

private theorem box30373_13_gram6_run : box30373_13_gram5_left.bind (run row30373Orientation.signs 32 0x7032a081405154908150923032106072953240515490315092303120728582533152847140515490718032503210b19780737053405154903190915021509530) = box30373_13_gram6_run0 :=
  box30373_13_gram6_run0_eq

private def box30373_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram6_run0 0 0 0 9 (114863136918582) false).map Grid.toRows)
private def box30373_13_gram6_left : Option (Grid 12) := box30373_13_gram6_leftRows.map Grid.ofRows
private theorem box30373_13_gram6_left_eq : splitChild? row30373Orientation.signs box30373_13_gram6_run0 0 0 0 9 (114863136918582) false = box30373_13_gram6_left := by decide +kernel

private def box30373_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram6_run0 0 0 0 9 (114863136918582) true).map Grid.toRows)
private def box30373_13_gram6_right : Option (Grid 12) := box30373_13_gram6_rightRows.map Grid.ofRows
private theorem box30373_13_gram6_right_eq : splitChild? row30373Orientation.signs box30373_13_gram6_run0 0 0 0 9 (114863136918582) true = box30373_13_gram6_right := by decide +kernel

private def box30373_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram6_left.bind (run row30373Orientation.signs 32 0x92b7b297b097b062b78092b7b297b097b062b78092b7b297b097b062b780b297b06260b565b2b580a184a084b172b062849092b7b297b09797839853b0629532405154909230))).map Grid.toRows)
private def box30373_13_gram7_run0 : Option (Grid 12) := box30373_13_gram7_run0Rows.map Grid.ofRows
private theorem box30373_13_gram7_run0_eq : (box30373_13_gram6_left.bind (run row30373Orientation.signs 32 0x92b7b297b097b062b78092b7b297b097b062b78092b7b297b097b062b780b297b06260b565b2b580a184a084b172b062849092b7b297b09797839853b0629532405154909230)) = box30373_13_gram7_run0 := by decide +kernel

private def box30373_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram7_run0.bind (run row30373Orientation.signs 3 0x92b7b297b097))).map Grid.toRows)
private def box30373_13_gram7_run32 : Option (Grid 12) := box30373_13_gram7_run32Rows.map Grid.ofRows
private theorem box30373_13_gram7_run32_eq : (box30373_13_gram7_run0.bind (run row30373Orientation.signs 3 0x92b7b297b097)) = box30373_13_gram7_run32 := by decide +kernel

private theorem box30373_13_gram7_run : box30373_13_gram6_left.bind (run row30373Orientation.signs 35 0x92b7b297b097b062b78092b7b297b097b062b78092b7b297b097b062b780b297b06260b565b2b580a184a084b172b062849092b7b297b09797839853b0629532405154909230) = box30373_13_gram7_run32 :=
  run_from_eq row30373Orientation.signs 32 3 0x92b7b297b097b062b78092b7b297b097b062b78092b7b297b097b062b780b297b06260b565b2b580a184a084b172b062849092b7b297b09797839853b0629532405154909230 box30373_13_gram7_run0_eq (box30373_13_gram7_run32_eq)

private def box30373_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram7_run32 0 0 0 5 (85138362405778) false).map Grid.toRows)
private def box30373_13_gram7_left : Option (Grid 12) := box30373_13_gram7_leftRows.map Grid.ofRows
private theorem box30373_13_gram7_left_eq : splitChild? row30373Orientation.signs box30373_13_gram7_run32 0 0 0 5 (85138362405778) false = box30373_13_gram7_left := by decide +kernel

private def box30373_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram7_run32 0 0 0 5 (85138362405778) true).map Grid.toRows)
private def box30373_13_gram7_right : Option (Grid 12) := box30373_13_gram7_rightRows.map Grid.ofRows
private theorem box30373_13_gram7_right_eq : splitChild? row30373Orientation.signs box30373_13_gram7_run32 0 0 0 5 (85138362405778) true = box30373_13_gram7_right := by decide +kernel

private def box30373_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram7_left.bind (run row30373Orientation.signs 32 0x42a7a29696b57492a972b5729572a94297324231b5809650923072302130312092b7a2b660b572859783807398538253705365b24392703242515490ba80b5803250315021509530))).map Grid.toRows)
private def box30373_13_gram8_run0 : Option (Grid 12) := box30373_13_gram8_run0Rows.map Grid.ofRows
private theorem box30373_13_gram8_run0_eq : (box30373_13_gram7_left.bind (run row30373Orientation.signs 32 0x42a7a29696b57492a972b5729572a94297324231b5809650923072302130312092b7a2b660b572859783807398538253705365b24392703242515490ba80b5803250315021509530)) = box30373_13_gram8_run0 := by decide +kernel

private def box30373_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram8_run0.bind (run row30373Orientation.signs 4 0x42a7a29696b57492))).map Grid.toRows)
private def box30373_13_gram8_run32 : Option (Grid 12) := box30373_13_gram8_run32Rows.map Grid.ofRows
private theorem box30373_13_gram8_run32_eq : (box30373_13_gram8_run0.bind (run row30373Orientation.signs 4 0x42a7a29696b57492)) = box30373_13_gram8_run32 := by decide +kernel

private theorem box30373_13_gram8_run : box30373_13_gram7_left.bind (run row30373Orientation.signs 36 0x42a7a29696b57492a972b5729572a94297324231b5809650923072302130312092b7a2b660b572859783807398538253705365b24392703242515490ba80b5803250315021509530) = box30373_13_gram8_run32 :=
  run_from_eq row30373Orientation.signs 32 4 0x42a7a29696b57492a972b5729572a94297324231b5809650923072302130312092b7a2b660b572859783807398538253705365b24392703242515490ba80b5803250315021509530 box30373_13_gram8_run0_eq (box30373_13_gram8_run32_eq)

def box30373_13_gram8 : Tree 12 := .close 36 0x42a7a29696b57492a972b5729572a94297324231b5809650923072302130312092b7a2b660b572859783807398538253705365b24392703242515490ba80b5803250315021509530
private theorem box30373_13_gram8_checked : box30373_13_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram8_run (by decide +kernel)

private def box30373_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram7_right.bind (run row30373Orientation.signs 32 0x71a6a19461a376926392a972a372637276a1a271612092b7a2b696b5a1949783985360b276a2ba72a972ba629532b780b580965092b7b297b097a2b660b56582ba62b062953286b1ba81b780b580b18071808150923091307130612092b7b297b097a2b660b57285a18497838073985382537053b062ba81b780b580b18032508150315021509530))).map Grid.toRows)
private def box30373_13_gram9_run0 : Option (Grid 12) := box30373_13_gram9_run0Rows.map Grid.ofRows
private theorem box30373_13_gram9_run0_eq : (box30373_13_gram7_right.bind (run row30373Orientation.signs 32 0x71a6a19461a376926392a972a372637276a1a271612092b7a2b696b5a1949783985360b276a2ba72a972ba629532b780b580965092b7b297b097a2b660b56582ba62b062953286b1ba81b780b580b18071808150923091307130612092b7b297b097a2b660b57285a18497838073985382537053b062ba81b780b580b18032508150315021509530)) = box30373_13_gram9_run0 := by decide +kernel

private def box30373_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram9_run0.bind (run row30373Orientation.signs 32 0x71a6a19461a376926392a972a372637276a1a271612092b7a2b696b5a1949783985360b276a2ba72a972ba629532b780b580965092b7b297b097a2b660b56582ba62b062953286b1))).map Grid.toRows)
private def box30373_13_gram9_run32 : Option (Grid 12) := box30373_13_gram9_run32Rows.map Grid.ofRows
private theorem box30373_13_gram9_run32_eq : (box30373_13_gram9_run0.bind (run row30373Orientation.signs 32 0x71a6a19461a376926392a972a372637276a1a271612092b7a2b696b5a1949783985360b276a2ba72a972ba629532b780b580965092b7b297b097a2b660b56582ba62b062953286b1)) = box30373_13_gram9_run32 := by decide +kernel

private def box30373_13_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram9_run32.bind (run row30373Orientation.signs 4 0x71a6a19461a37692))).map Grid.toRows)
private def box30373_13_gram9_run64 : Option (Grid 12) := box30373_13_gram9_run64Rows.map Grid.ofRows
private theorem box30373_13_gram9_run64_eq : (box30373_13_gram9_run32.bind (run row30373Orientation.signs 4 0x71a6a19461a37692)) = box30373_13_gram9_run64 := by decide +kernel

private theorem box30373_13_gram9_run : box30373_13_gram7_right.bind (run row30373Orientation.signs 68 0x71a6a19461a376926392a972a372637276a1a271612092b7a2b696b5a1949783985360b276a2ba72a972ba629532b780b580965092b7b297b097a2b660b56582ba62b062953286b1ba81b780b580b18071808150923091307130612092b7b297b097a2b660b57285a18497838073985382537053b062ba81b780b580b18032508150315021509530) = box30373_13_gram9_run64 :=
  run_from_eq row30373Orientation.signs 32 36 0x71a6a19461a376926392a972a372637276a1a271612092b7a2b696b5a1949783985360b276a2ba72a972ba629532b780b580965092b7b297b097a2b660b56582ba62b062953286b1ba81b780b580b18071808150923091307130612092b7b297b097a2b660b57285a18497838073985382537053b062ba81b780b580b18032508150315021509530 box30373_13_gram9_run0_eq (run_from_eq row30373Orientation.signs 32 4 0x71a6a19461a376926392a972a372637276a1a271612092b7a2b696b5a1949783985360b276a2ba72a972ba629532b780b580965092b7b297b097a2b660b56582ba62b062953286b1 box30373_13_gram9_run32_eq (box30373_13_gram9_run64_eq))

def box30373_13_gram9 : Tree 12 := .close 68 0x71a6a19461a376926392a972a372637276a1a271612092b7a2b696b5a1949783985360b276a2ba72a972ba629532b780b580965092b7b297b097a2b660b56582ba62b062953286b1ba81b780b580b18071808150923091307130612092b7b297b097a2b660b57285a18497838073985382537053b062ba81b780b580b18032508150315021509530
private theorem box30373_13_gram9_checked : box30373_13_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram9_run (by decide +kernel)

def box30373_13_gram7 : Tree 12 := .split 35 0x92b7b297b097b062b78092b7b297b097b062b78092b7b297b097b062b780b297b06260b565b2b580a184a084b172b062849092b7b297b09797839853b0629532405154909230 0 5 (85138362405778) box30373_13_gram8 box30373_13_gram9
private theorem box30373_13_gram7_checked : box30373_13_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram7_run box30373_13_gram7_left_eq box30373_13_gram7_right_eq box30373_13_gram8_checked box30373_13_gram9_checked

private def box30373_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram6_right.bind (run row30373Orientation.signs 32 0xb06260b5b062b58060b5b062b58060b5b062b58060b5b062b58060b5b062b58060b5b06260b5b580b06260b56582b062b580b29786b2b062849092b7b297b09797839853b0624051549043909530))).map Grid.toRows)
private def box30373_13_gram10_run0 : Option (Grid 12) := box30373_13_gram10_run0Rows.map Grid.ofRows
private theorem box30373_13_gram10_run0_eq : (box30373_13_gram6_right.bind (run row30373Orientation.signs 32 0xb06260b5b062b58060b5b062b58060b5b062b58060b5b062b58060b5b062b58060b5b06260b5b580b06260b56582b062b580b29786b2b062849092b7b297b09797839853b0624051549043909530)) = box30373_13_gram10_run0 := by decide +kernel

private def box30373_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram10_run0.bind (run row30373Orientation.signs 7 0xb06260b5b062b58060b5b062b580))).map Grid.toRows)
private def box30373_13_gram10_run32 : Option (Grid 12) := box30373_13_gram10_run32Rows.map Grid.ofRows
private theorem box30373_13_gram10_run32_eq : (box30373_13_gram10_run0.bind (run row30373Orientation.signs 7 0xb06260b5b062b58060b5b062b580)) = box30373_13_gram10_run32 := by decide +kernel

private theorem box30373_13_gram10_run : box30373_13_gram6_right.bind (run row30373Orientation.signs 39 0xb06260b5b062b58060b5b062b58060b5b062b58060b5b062b58060b5b062b58060b5b06260b5b580b06260b56582b062b580b29786b2b062849092b7b297b09797839853b0624051549043909530) = box30373_13_gram10_run32 :=
  run_from_eq row30373Orientation.signs 32 7 0xb06260b5b062b58060b5b062b58060b5b062b58060b5b062b58060b5b062b58060b5b06260b5b580b06260b56582b062b580b29786b2b062849092b7b297b09797839853b0624051549043909530 box30373_13_gram10_run0_eq (box30373_13_gram10_run32_eq)

private def box30373_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram10_run32 0 0 0 5 (85138362405778) false).map Grid.toRows)
private def box30373_13_gram10_left : Option (Grid 12) := box30373_13_gram10_leftRows.map Grid.ofRows
private theorem box30373_13_gram10_left_eq : splitChild? row30373Orientation.signs box30373_13_gram10_run32 0 0 0 5 (85138362405778) false = box30373_13_gram10_left := by decide +kernel

private def box30373_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram10_run32 0 0 0 5 (85138362405778) true).map Grid.toRows)
private def box30373_13_gram10_right : Option (Grid 12) := box30373_13_gram10_rightRows.map Grid.ofRows
private theorem box30373_13_gram10_right_eq : splitChild? row30373Orientation.signs box30373_13_gram10_run32 0 0 0 5 (85138362405778) true = box30373_13_gram10_right := by decide +kernel

private def box30373_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram10_left.bind (run row30373Orientation.signs 8 0x32103275723021303120705331502150))).map Grid.toRows)
private def box30373_13_gram11_run0 : Option (Grid 12) := box30373_13_gram11_run0Rows.map Grid.ofRows
private theorem box30373_13_gram11_run0_eq : (box30373_13_gram10_left.bind (run row30373Orientation.signs 8 0x32103275723021303120705331502150)) = box30373_13_gram11_run0 := by decide +kernel

private theorem box30373_13_gram11_run : box30373_13_gram10_left.bind (run row30373Orientation.signs 8 0x32103275723021303120705331502150) = box30373_13_gram11_run0 :=
  box30373_13_gram11_run0_eq

def box30373_13_gram11 : Tree 12 := .close 8 0x32103275723021303120705331502150
private theorem box30373_13_gram11_checked : box30373_13_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram11_run (by decide +kernel)

private def box30373_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram10_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972ba62a942ba81a871a271b18092b7b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b6a194a972b062ba81b780b180a97092b7b297b097a2b660b5a184a08497839853b172b06295328490ba80b7807180815092309130713092b7b297b09760b57285a08497838073985382537053a081405142315490b58032508150315021509530))).map Grid.toRows)
private def box30373_13_gram12_run0 : Option (Grid 12) := box30373_13_gram12_run0Rows.map Grid.ofRows
private theorem box30373_13_gram12_run0_eq : (box30373_13_gram10_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972ba62a942ba81a871a271b18092b7b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b6a194a972b062ba81b780b180a97092b7b297b097a2b660b5a184a08497839853b172b06295328490ba80b7807180815092309130713092b7b297b09760b57285a08497838073985382537053a081405142315490b58032508150315021509530)) = box30373_13_gram12_run0 := by decide +kernel

private def box30373_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram12_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972ba62a942ba81a871a271b18092b7b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b6a194a972b062ba81b780b180a97092b7b297b097a2b660b5a184a08497839853))).map Grid.toRows)
private def box30373_13_gram12_run32 : Option (Grid 12) := box30373_13_gram12_run32Rows.map Grid.ofRows
private theorem box30373_13_gram12_run32_eq : (box30373_13_gram12_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972ba62a942ba81a871a271b18092b7b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b6a194a972b062ba81b780b180a97092b7b297b097a2b660b5a184a08497839853)) = box30373_13_gram12_run32 := by decide +kernel

private def box30373_13_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram12_run32.bind (run row30373Orientation.signs 11 0x21a7a2b6b2a6a194a972ba62a942ba81a871a271b180))).map Grid.toRows)
private def box30373_13_gram12_run64 : Option (Grid 12) := box30373_13_gram12_run64Rows.map Grid.ofRows
private theorem box30373_13_gram12_run64_eq : (box30373_13_gram12_run32.bind (run row30373Orientation.signs 11 0x21a7a2b6b2a6a194a972ba62a942ba81a871a271b180)) = box30373_13_gram12_run64 := by decide +kernel

private theorem box30373_13_gram12_run : box30373_13_gram10_right.bind (run row30373Orientation.signs 75 0x21a7a2b6b2a6a194a972ba62a942ba81a871a271b18092b7b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b6a194a972b062ba81b780b180a97092b7b297b097a2b660b5a184a08497839853b172b06295328490ba80b7807180815092309130713092b7b297b09760b57285a08497838073985382537053a081405142315490b58032508150315021509530) = box30373_13_gram12_run64 :=
  run_from_eq row30373Orientation.signs 32 43 0x21a7a2b6b2a6a194a972ba62a942ba81a871a271b18092b7b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b6a194a972b062ba81b780b180a97092b7b297b097a2b660b5a184a08497839853b172b06295328490ba80b7807180815092309130713092b7b297b09760b57285a08497838073985382537053a081405142315490b58032508150315021509530 box30373_13_gram12_run0_eq (run_from_eq row30373Orientation.signs 32 11 0x21a7a2b6b2a6a194a972ba62a942ba81a871a271b18092b7b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b6a194a972b062ba81b780b180a97092b7b297b097a2b660b5a184a08497839853 box30373_13_gram12_run32_eq (box30373_13_gram12_run64_eq))

def box30373_13_gram12 : Tree 12 := .close 75 0x21a7a2b6b2a6a194a972ba62a942ba81a871a271b18092b7b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b6a194a972b062ba81b780b180a97092b7b297b097a2b660b5a184a08497839853b172b06295328490ba80b7807180815092309130713092b7b297b09760b57285a08497838073985382537053a081405142315490b58032508150315021509530
private theorem box30373_13_gram12_checked : box30373_13_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram12_run (by decide +kernel)

def box30373_13_gram10 : Tree 12 := .split 39 0xb06260b5b062b58060b5b062b58060b5b062b58060b5b062b58060b5b062b58060b5b06260b5b580b06260b56582b062b580b29786b2b062849092b7b297b09797839853b0624051549043909530 0 5 (85138362405778) box30373_13_gram11 box30373_13_gram12
private theorem box30373_13_gram10_checked : box30373_13_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram10_run box30373_13_gram10_left_eq box30373_13_gram10_right_eq box30373_13_gram11_checked box30373_13_gram12_checked

def box30373_13_gram6 : Tree 12 := .split 32 0x7032a081405154908150923032106072953240515490315092303120728582533152847140515490718032503210b19780737053405154903190915021509530 0 9 (114863136918582) box30373_13_gram7 box30373_13_gram10
private theorem box30373_13_gram6_checked : box30373_13_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram6_run box30373_13_gram6_left_eq box30373_13_gram6_right_eq box30373_13_gram7_checked box30373_13_gram10_checked

private def box30373_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram5_right.bind (run row30373Orientation.signs 32 0x92b7b297b097b780b072b780b297b097b0727285825332504051549092703270841092b7b2977285825363724051549092703270728540918250815091308210b197b097a19497838073985370539150315021509530))).map Grid.toRows)
private def box30373_13_gram13_run0 : Option (Grid 12) := box30373_13_gram13_run0Rows.map Grid.ofRows
private theorem box30373_13_gram13_run0_eq : (box30373_13_gram5_right.bind (run row30373Orientation.signs 32 0x92b7b297b097b780b072b780b297b097b0727285825332504051549092703270841092b7b2977285825363724051549092703270728540918250815091308210b197b097a19497838073985370539150315021509530)) = box30373_13_gram13_run0 := by decide +kernel

private def box30373_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram13_run0.bind (run row30373Orientation.signs 11 0x92b7b297b097b780b072b780b297b097b07272858253))).map Grid.toRows)
private def box30373_13_gram13_run32 : Option (Grid 12) := box30373_13_gram13_run32Rows.map Grid.ofRows
private theorem box30373_13_gram13_run32_eq : (box30373_13_gram13_run0.bind (run row30373Orientation.signs 11 0x92b7b297b097b780b072b780b297b097b07272858253)) = box30373_13_gram13_run32 := by decide +kernel

private theorem box30373_13_gram13_run : box30373_13_gram5_right.bind (run row30373Orientation.signs 43 0x92b7b297b097b780b072b780b297b097b0727285825332504051549092703270841092b7b2977285825363724051549092703270728540918250815091308210b197b097a19497838073985370539150315021509530) = box30373_13_gram13_run32 :=
  run_from_eq row30373Orientation.signs 32 11 0x92b7b297b097b780b072b780b297b097b0727285825332504051549092703270841092b7b2977285825363724051549092703270728540918250815091308210b197b097a19497838073985370539150315021509530 box30373_13_gram13_run0_eq (box30373_13_gram13_run32_eq)

private def box30373_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram13_run32 0 0 0 9 (114863136918582) false).map Grid.toRows)
private def box30373_13_gram13_left : Option (Grid 12) := box30373_13_gram13_leftRows.map Grid.ofRows
private theorem box30373_13_gram13_left_eq : splitChild? row30373Orientation.signs box30373_13_gram13_run32 0 0 0 9 (114863136918582) false = box30373_13_gram13_left := by decide +kernel

private def box30373_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram13_run32 0 0 0 9 (114863136918582) true).map Grid.toRows)
private def box30373_13_gram13_right : Option (Grid 12) := box30373_13_gram13_rightRows.map Grid.ofRows
private theorem box30373_13_gram13_right_eq : splitChild? row30373Orientation.signs box30373_13_gram13_run32 0 0 0 9 (114863136918582) true = box30373_13_gram13_right := by decide +kernel

private def box30373_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram13_left.bind (run row30373Orientation.signs 32 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a081408140514231849054904290b780b180925081503150215095309520b1206120321092b7b297b097a2b660b57285a1845093978380739853825365b24392b072ba814251405184905490b780b580b1809250325081503150215095309520b12092b7b297b097a18480937093509397839853b172b07240518490549071903190b780927095309520))).map Grid.toRows)
private def box30373_13_gram14_run0 : Option (Grid 12) := box30373_13_gram14_run0Rows.map Grid.ofRows
private theorem box30373_13_gram14_run0_eq : (box30373_13_gram13_left.bind (run row30373Orientation.signs 32 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a081408140514231849054904290b780b180925081503150215095309520b1206120321092b7b297b097a2b660b57285a1845093978380739853825365b24392b072ba814251405184905490b780b580b1809250325081503150215095309520b12092b7b297b097a18480937093509397839853b172b07240518490549071903190b780927095309520)) = box30373_13_gram14_run0 := by decide +kernel

private def box30373_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram14_run0.bind (run row30373Orientation.signs 32 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a081408140514231849054904290b780b180925081503150215095309520b1206120321092b7b297b097a2b660b57285a1845093978380739853825365b24392b072ba81425140518490))).map Grid.toRows)
private def box30373_13_gram14_run32 : Option (Grid 12) := box30373_13_gram14_run32Rows.map Grid.ofRows
private theorem box30373_13_gram14_run32_eq : (box30373_13_gram14_run0.bind (run row30373Orientation.signs 32 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a081408140514231849054904290b780b180925081503150215095309520b1206120321092b7b297b097a2b660b57285a1845093978380739853825365b24392b072ba81425140518490)) = box30373_13_gram14_run32 := by decide +kernel

private def box30373_13_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram14_run32.bind (run row30373Orientation.signs 32 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a0814081405142318490))).map Grid.toRows)
private def box30373_13_gram14_run64 : Option (Grid 12) := box30373_13_gram14_run64Rows.map Grid.ofRows
private theorem box30373_13_gram14_run64_eq : (box30373_13_gram14_run32.bind (run row30373Orientation.signs 32 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a0814081405142318490)) = box30373_13_gram14_run64 := by decide +kernel

private def box30373_13_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram14_run64.bind (run row30373Orientation.signs 10 0xa74374a243a27492a3924392a972a372a9424251))).map Grid.toRows)
private def box30373_13_gram14_run96 : Option (Grid 12) := box30373_13_gram14_run96Rows.map Grid.ofRows
private theorem box30373_13_gram14_run96_eq : (box30373_13_gram14_run64.bind (run row30373Orientation.signs 10 0xa74374a243a27492a3924392a972a372a9424251)) = box30373_13_gram14_run96 := by decide +kernel

private theorem box30373_13_gram14_run : box30373_13_gram13_left.bind (run row30373Orientation.signs 106 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a081408140514231849054904290b780b180925081503150215095309520b1206120321092b7b297b097a2b660b57285a1845093978380739853825365b24392b072ba814251405184905490b780b580b1809250325081503150215095309520b12092b7b297b097a18480937093509397839853b172b07240518490549071903190b780927095309520) = box30373_13_gram14_run96 :=
  run_from_eq row30373Orientation.signs 32 74 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a081408140514231849054904290b780b180925081503150215095309520b1206120321092b7b297b097a2b660b57285a1845093978380739853825365b24392b072ba814251405184905490b780b580b1809250325081503150215095309520b12092b7b297b097a18480937093509397839853b172b07240518490549071903190b780927095309520 box30373_13_gram14_run0_eq (run_from_eq row30373Orientation.signs 32 42 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a081408140514231849054904290b780b180925081503150215095309520b1206120321092b7b297b097a2b660b57285a1845093978380739853825365b24392b072ba81425140518490 box30373_13_gram14_run32_eq (run_from_eq row30373Orientation.signs 32 10 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a0814081405142318490 box30373_13_gram14_run64_eq (box30373_13_gram14_run96_eq)))

def box30373_13_gram14 : Tree 12 := .close 106 0xa74374a243a27492a3924392a972a372a94242515490a2709250325021509530952092b742a7b297a2b6a0867285a084709350939783985382539053805360b274925092ba6286b1ba81a081408140514231849054904290b780b180925081503150215095309520b1206120321092b7b297b097a2b660b57285a1845093978380739853825365b24392b072ba814251405184905490b780b580b1809250325081503150215095309520b12092b7b297b097a18480937093509397839853b172b07240518490549071903190b780927095309520
private theorem box30373_13_gram14_checked : box30373_13_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram14_run (by decide +kernel)

private def box30373_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram13_right.bind (run row30373Orientation.signs 13 0xb072b780b297b097b07284904390b78080934051549031909270))).map Grid.toRows)
private def box30373_13_gram15_run0 : Option (Grid 12) := box30373_13_gram15_run0Rows.map Grid.ofRows
private theorem box30373_13_gram15_run0_eq : (box30373_13_gram13_right.bind (run row30373Orientation.signs 13 0xb072b780b297b097b07284904390b78080934051549031909270)) = box30373_13_gram15_run0 := by decide +kernel

private theorem box30373_13_gram15_run : box30373_13_gram13_right.bind (run row30373Orientation.signs 13 0xb072b780b297b097b07284904390b78080934051549031909270) = box30373_13_gram15_run0 :=
  box30373_13_gram15_run0_eq

private def box30373_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram15_run0 0 0 0 5 (108030640717958) false).map Grid.toRows)
private def box30373_13_gram15_left : Option (Grid 12) := box30373_13_gram15_leftRows.map Grid.ofRows
private theorem box30373_13_gram15_left_eq : splitChild? row30373Orientation.signs box30373_13_gram15_run0 0 0 0 5 (108030640717958) false = box30373_13_gram15_left := by decide +kernel

private def box30373_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram15_run0 0 0 0 5 (108030640717958) true).map Grid.toRows)
private def box30373_13_gram15_right : Option (Grid 12) := box30373_13_gram15_rightRows.map Grid.ofRows
private theorem box30373_13_gram15_right_eq : splitChild? row30373Orientation.signs box30373_13_gram15_run0 0 0 0 5 (108030640717958) true = box30373_13_gram15_right := by decide +kernel

private def box30373_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram15_left.bind (run row30373Orientation.signs 32 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba6286b1a081ba71b780b580b180612092b742a7b297b097a2b660b5a19474926582a972b172b072ba62ba81b780b580b180927092b7b297b097a2b67285a1848253b172b0728490ba80b7807180927081509130321092b7b297b0977285a08497839853825371538053705386b2a081405142315490925032508150315021509530))).map Grid.toRows)
private def box30373_13_gram16_run0 : Option (Grid 12) := box30373_13_gram16_run0Rows.map Grid.ofRows
private theorem box30373_13_gram16_run0_eq : (box30373_13_gram15_left.bind (run row30373Orientation.signs 32 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba6286b1a081ba71b780b580b180612092b742a7b297b097a2b660b5a19474926582a972b172b072ba62ba81b780b580b180927092b7b297b097a2b67285a1848253b172b0728490ba80b7807180927081509130321092b7b297b0977285a08497839853825371538053705386b2a081405142315490925032508150315021509530)) = box30373_13_gram16_run0 := by decide +kernel

private def box30373_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram16_run0.bind (run row30373Orientation.signs 32 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba6286b1a081ba71b780b580b180612092b742a7b297b097a2b660b5a19474926582a972b172b072ba62ba81b780b580b180927092b7b297b097a2b67285a1848253))).map Grid.toRows)
private def box30373_13_gram16_run32 : Option (Grid 12) := box30373_13_gram16_run32Rows.map Grid.ofRows
private theorem box30373_13_gram16_run32_eq : (box30373_13_gram16_run0.bind (run row30373Orientation.signs 32 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba6286b1a081ba71b780b580b180612092b742a7b297b097a2b660b5a19474926582a972b172b072ba62ba81b780b580b180927092b7b297b097a2b67285a1848253)) = box30373_13_gram16_run32 := by decide +kernel

private def box30373_13_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram16_run32.bind (run row30373Orientation.signs 32 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba62))).map Grid.toRows)
private def box30373_13_gram16_run64 : Option (Grid 12) := box30373_13_gram16_run64Rows.map Grid.ofRows
private theorem box30373_13_gram16_run64_eq : (box30373_13_gram16_run32.bind (run row30373Orientation.signs 32 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba62)) = box30373_13_gram16_run64 := by decide +kernel

private def box30373_13_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram16_run64.bind (run row30373Orientation.signs 3 0xba83a873ba63))).map Grid.toRows)
private def box30373_13_gram16_run96 : Option (Grid 12) := box30373_13_gram16_run96Rows.map Grid.ofRows
private theorem box30373_13_gram16_run96_eq : (box30373_13_gram16_run64.bind (run row30373Orientation.signs 3 0xba83a873ba63)) = box30373_13_gram16_run96 := by decide +kernel

private theorem box30373_13_gram16_run : box30373_13_gram15_left.bind (run row30373Orientation.signs 99 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba6286b1a081ba71b780b580b180612092b742a7b297b097a2b660b5a19474926582a972b172b072ba62ba81b780b580b180927092b7b297b097a2b67285a1848253b172b0728490ba80b7807180927081509130321092b7b297b0977285a08497839853825371538053705386b2a081405142315490925032508150315021509530) = box30373_13_gram16_run96 :=
  run_from_eq row30373Orientation.signs 32 67 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba6286b1a081ba71b780b580b180612092b742a7b297b097a2b660b5a19474926582a972b172b072ba62ba81b780b580b180927092b7b297b097a2b67285a1848253b172b0728490ba80b7807180927081509130321092b7b297b0977285a08497839853825371538053705386b2a081405142315490925032508150315021509530 box30373_13_gram16_run0_eq (run_from_eq row30373Orientation.signs 32 35 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba6286b1a081ba71b780b580b180612092b742a7b297b097a2b660b5a19474926582a972b172b072ba62ba81b780b580b180927092b7b297b097a2b67285a1848253 box30373_13_gram16_run32_eq (run_from_eq row30373Orientation.signs 32 3 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba62 box30373_13_gram16_run64_eq (box30373_13_gram16_run96_eq)))

def box30373_13_gram16 : Tree 12 := .close 99 0xba83a873ba63b3a263a2a3726372ba62a862a34286b186a176a1a871a2716321b180a180a870612061a842a7b297b097a2b663b5b385a19460b276a274924392a972a072ba6286b1a081ba71b780b580b180612092b742a7b297b097a2b660b5a19474926582a972b172b072ba62ba81b780b580b180927092b7b297b097a2b67285a1848253b172b0728490ba80b7807180927081509130321092b7b297b0977285a08497839853825371538053705386b2a081405142315490925032508150315021509530
private theorem box30373_13_gram16_checked : box30373_13_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram16_run (by decide +kernel)

private def box30373_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram15_right.bind (run row30373Orientation.signs 32 0xa18661a4a194a873a972a372a172a34286b164818490b18071809120612092b764a742a7b297b097a2b660b5769576b27492439286b1ba814231b780b580b180927081509130b520b1206120321092b7b297b09760b57285a17480939783985382537153705365b274924392b172b05260524231b5807180925032508150315021509530))).map Grid.toRows)
private def box30373_13_gram17_run0 : Option (Grid 12) := box30373_13_gram17_run0Rows.map Grid.ofRows
private theorem box30373_13_gram17_run0_eq : (box30373_13_gram15_right.bind (run row30373Orientation.signs 32 0xa18661a4a194a873a972a372a172a34286b164818490b18071809120612092b764a742a7b297b097a2b660b5769576b27492439286b1ba814231b780b580b180927081509130b520b1206120321092b7b297b09760b57285a17480939783985382537153705365b274924392b172b05260524231b5807180925032508150315021509530)) = box30373_13_gram17_run0 := by decide +kernel

private def box30373_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram17_run0.bind (run row30373Orientation.signs 32 0xa18661a4a194a873a972a372a172a34286b164818490b18071809120612092b764a742a7b297b097a2b660b5769576b27492439286b1ba814231b780b580b18092708150))).map Grid.toRows)
private def box30373_13_gram17_run32 : Option (Grid 12) := box30373_13_gram17_run32Rows.map Grid.ofRows
private theorem box30373_13_gram17_run32_eq : (box30373_13_gram17_run0.bind (run row30373Orientation.signs 32 0xa18661a4a194a873a972a372a172a34286b164818490b18071809120612092b764a742a7b297b097a2b660b5769576b27492439286b1ba814231b780b580b18092708150)) = box30373_13_gram17_run32 := by decide +kernel

private def box30373_13_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram17_run32.bind (run row30373Orientation.signs 2 0xa18661a4))).map Grid.toRows)
private def box30373_13_gram17_run64 : Option (Grid 12) := box30373_13_gram17_run64Rows.map Grid.ofRows
private theorem box30373_13_gram17_run64_eq : (box30373_13_gram17_run32.bind (run row30373Orientation.signs 2 0xa18661a4)) = box30373_13_gram17_run64 := by decide +kernel

private theorem box30373_13_gram17_run : box30373_13_gram15_right.bind (run row30373Orientation.signs 66 0xa18661a4a194a873a972a372a172a34286b164818490b18071809120612092b764a742a7b297b097a2b660b5769576b27492439286b1ba814231b780b580b180927081509130b520b1206120321092b7b297b09760b57285a17480939783985382537153705365b274924392b172b05260524231b5807180925032508150315021509530) = box30373_13_gram17_run64 :=
  run_from_eq row30373Orientation.signs 32 34 0xa18661a4a194a873a972a372a172a34286b164818490b18071809120612092b764a742a7b297b097a2b660b5769576b27492439286b1ba814231b780b580b180927081509130b520b1206120321092b7b297b09760b57285a17480939783985382537153705365b274924392b172b05260524231b5807180925032508150315021509530 box30373_13_gram17_run0_eq (run_from_eq row30373Orientation.signs 32 2 0xa18661a4a194a873a972a372a172a34286b164818490b18071809120612092b764a742a7b297b097a2b660b5769576b27492439286b1ba814231b780b580b18092708150 box30373_13_gram17_run32_eq (box30373_13_gram17_run64_eq))

def box30373_13_gram17 : Tree 12 := .close 66 0xa18661a4a194a873a972a372a172a34286b164818490b18071809120612092b764a742a7b297b097a2b660b5769576b27492439286b1ba814231b780b580b180927081509130b520b1206120321092b7b297b09760b57285a17480939783985382537153705365b274924392b172b05260524231b5807180925032508150315021509530
private theorem box30373_13_gram17_checked : box30373_13_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram17_run (by decide +kernel)

def box30373_13_gram15 : Tree 12 := .split 13 0xb072b780b297b097b07284904390b78080934051549031909270 0 5 (108030640717958) box30373_13_gram16 box30373_13_gram17
private theorem box30373_13_gram15_checked : box30373_13_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram15_run box30373_13_gram15_left_eq box30373_13_gram15_right_eq box30373_13_gram16_checked box30373_13_gram17_checked

def box30373_13_gram13 : Tree 12 := .split 43 0x92b7b297b097b780b072b780b297b097b0727285825332504051549092703270841092b7b2977285825363724051549092703270728540918250815091308210b197b097a19497838073985370539150315021509530 0 9 (114863136918582) box30373_13_gram14 box30373_13_gram15
private theorem box30373_13_gram13_checked : box30373_13_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram13_run box30373_13_gram13_left_eq box30373_13_gram13_right_eq box30373_13_gram14_checked box30373_13_gram15_checked

def box30373_13_gram5 : Tree 12 := .split 1 0x9180 0 5 (96584501561868) box30373_13_gram6 box30373_13_gram13
private theorem box30373_13_gram5_checked : box30373_13_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram5_run box30373_13_gram5_left_eq box30373_13_gram5_right_eq box30373_13_gram6_checked box30373_13_gram13_checked

def box30373_13_gram3 : Tree 12 := .split 13 0x821092b7b2973150215092305093958398703270807390537053 0 9 (101385599203444) box30373_13_gram4 box30373_13_gram5
private theorem box30373_13_gram3_checked : box30373_13_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram3_run box30373_13_gram3_left_eq box30373_13_gram3_right_eq box30373_13_gram4_checked box30373_13_gram5_checked

def box30373_13_gram1 : Tree 12 := .split 1 0x7093 0 5 (73692223249688) box30373_13_gram2 box30373_13_gram3
theorem box30373_13_gram1_checked : box30373_13_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram1_run box30373_13_gram1_left_eq box30373_13_gram1_right_eq box30373_13_gram2_checked box30373_13_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
