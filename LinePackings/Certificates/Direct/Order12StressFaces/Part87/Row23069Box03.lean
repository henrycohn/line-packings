module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23069_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box23069_3_start : Option (Grid 12) := box23069_3_startRows.map Grid.ofRows
private theorem box23069_3_start_eq : (some (angleStart row23069Pattern row23069Cuts (206373934487043, 206743370393976))) = box23069_3_start := by decide +kernel

private def box23069_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_start.bind (run row23069Orientation.signs 28 0xa3b8b3a8718587a3215321303210a3b8b3a88051502121303210a3b895b742a67485b375718398738273a073875321535481327021303210))).map Grid.toRows)
private def box23069_3_gram0_run0 : Option (Grid 12) := box23069_3_gram0_run0Rows.map Grid.ofRows
private theorem box23069_3_gram0_run0_eq : (box23069_3_start.bind (run row23069Orientation.signs 28 0xa3b8b3a8718587a3215321303210a3b8b3a88051502121303210a3b895b742a67485b375718398738273a073875321535481327021303210)) = box23069_3_gram0_run0 := by decide +kernel

private theorem box23069_3_gram0_run : box23069_3_start.bind (run row23069Orientation.signs 28 0xa3b8b3a8718587a3215321303210a3b8b3a88051502121303210a3b895b742a67485b375718398738273a073875321535481327021303210) = box23069_3_gram0_run0 :=
  box23069_3_gram0_run0_eq

private def box23069_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram0_run0 0 0 8 9 (110329075833806) false).map Grid.toRows)
private def box23069_3_gram0_left : Option (Grid 12) := box23069_3_gram0_leftRows.map Grid.ofRows
private theorem box23069_3_gram0_left_eq : splitChild? row23069Orientation.signs box23069_3_gram0_run0 0 0 8 9 (110329075833806) false = box23069_3_gram0_left := by decide +kernel

private def box23069_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram0_run0 0 0 8 9 (110329075833806) true).map Grid.toRows)
private def box23069_3_gram0_right : Option (Grid 12) := box23069_3_gram0_rightRows.map Grid.ofRows
private theorem box23069_3_gram0_right_eq : splitChild? row23069Orientation.signs box23069_3_gram0_run0 0 0 8 9 (110329075833806) true = box23069_3_gram0_right := by decide +kernel

private def box23069_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram0_left.bind (run row23069Orientation.signs 16 0x7132213032102153213032102153213032102130321071949183a27321533210))).map Grid.toRows)
private def box23069_3_gram1_run0 : Option (Grid 12) := box23069_3_gram1_run0Rows.map Grid.ofRows
private theorem box23069_3_gram1_run0_eq : (box23069_3_gram0_left.bind (run row23069Orientation.signs 16 0x7132213032102153213032102153213032102130321071949183a27321533210)) = box23069_3_gram1_run0 := by decide +kernel

private theorem box23069_3_gram1_run : box23069_3_gram0_left.bind (run row23069Orientation.signs 16 0x7132213032102153213032102153213032102130321071949183a27321533210) = box23069_3_gram1_run0 :=
  box23069_3_gram1_run0_eq

private def box23069_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram1_run0 0 0 9 10 (97514254339392) false).map Grid.toRows)
private def box23069_3_gram1_left : Option (Grid 12) := box23069_3_gram1_leftRows.map Grid.ofRows
private theorem box23069_3_gram1_left_eq : splitChild? row23069Orientation.signs box23069_3_gram1_run0 0 0 9 10 (97514254339392) false = box23069_3_gram1_left := by decide +kernel

private def box23069_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram1_run0 0 0 9 10 (97514254339392) true).map Grid.toRows)
private def box23069_3_gram1_right : Option (Grid 12) := box23069_3_gram1_rightRows.map Grid.ofRows
private theorem box23069_3_gram1_right_eq : splitChild? row23069Orientation.signs box23069_3_gram1_run0 0 0 9 10 (97514254339392) true = box23069_3_gram1_right := by decide +kernel

private def box23069_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram1_left.bind (run row23069Orientation.signs 1 0x74a9))).map Grid.toRows)
private def box23069_3_gram2_run0 : Option (Grid 12) := box23069_3_gram2_run0Rows.map Grid.ofRows
private theorem box23069_3_gram2_run0_eq : (box23069_3_gram1_left.bind (run row23069Orientation.signs 1 0x74a9)) = box23069_3_gram2_run0 := by decide +kernel

private theorem box23069_3_gram2_run : box23069_3_gram1_left.bind (run row23069Orientation.signs 1 0x74a9) = box23069_3_gram2_run0 :=
  box23069_3_gram2_run0_eq

private def box23069_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram2_run0 0 0 8 9 (67932645598909) false).map Grid.toRows)
private def box23069_3_gram2_left : Option (Grid 12) := box23069_3_gram2_leftRows.map Grid.ofRows
private theorem box23069_3_gram2_left_eq : splitChild? row23069Orientation.signs box23069_3_gram2_run0 0 0 8 9 (67932645598909) false = box23069_3_gram2_left := by decide +kernel

private def box23069_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram2_run0 0 0 8 9 (67932645598909) true).map Grid.toRows)
private def box23069_3_gram2_right : Option (Grid 12) := box23069_3_gram2_rightRows.map Grid.ofRows
private theorem box23069_3_gram2_right_eq : splitChild? row23069Orientation.signs box23069_3_gram2_run0 0 0 8 9 (67932645598909) true = box23069_3_gram2_right := by decide +kernel

private def box23069_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram2_left.bind (run row23069Orientation.signs 5 0x97317321719491849183))).map Grid.toRows)
private def box23069_3_gram3_run0 : Option (Grid 12) := box23069_3_gram3_run0Rows.map Grid.ofRows
private theorem box23069_3_gram3_run0_eq : (box23069_3_gram2_left.bind (run row23069Orientation.signs 5 0x97317321719491849183)) = box23069_3_gram3_run0 := by decide +kernel

private theorem box23069_3_gram3_run : box23069_3_gram2_left.bind (run row23069Orientation.signs 5 0x97317321719491849183) = box23069_3_gram3_run0 :=
  box23069_3_gram3_run0_eq

def box23069_3_gram3 : Tree 12 := .close 5 0x97317321719491849183
private theorem box23069_3_gram3_checked : box23069_3_gram3.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box23069_3_gram3_run (by decide +kernel)

private def box23069_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram2_right.bind (run row23069Orientation.signs 21 0x732121702130321071949173217371327032327170317321213032102173713221303210217371949184))).map Grid.toRows)
private def box23069_3_gram4_run0 : Option (Grid 12) := box23069_3_gram4_run0Rows.map Grid.ofRows
private theorem box23069_3_gram4_run0_eq : (box23069_3_gram2_right.bind (run row23069Orientation.signs 21 0x732121702130321071949173217371327032327170317321213032102173713221303210217371949184)) = box23069_3_gram4_run0 := by decide +kernel

private theorem box23069_3_gram4_run : box23069_3_gram2_right.bind (run row23069Orientation.signs 21 0x732121702130321071949173217371327032327170317321213032102173713221303210217371949184) = box23069_3_gram4_run0 :=
  box23069_3_gram4_run0_eq

def box23069_3_gram4 : Tree 12 := .close 21 0x732121702130321071949173217371327032327170317321213032102173713221303210217371949184
private theorem box23069_3_gram4_checked : box23069_3_gram4.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box23069_3_gram4_run (by decide +kernel)

def box23069_3_gram2 : Tree 12 := .split 1 0x74a9 8 9 (67932645598909) box23069_3_gram3 box23069_3_gram4
private theorem box23069_3_gram2_checked : box23069_3_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box23069_3_gram2_run box23069_3_gram2_left_eq box23069_3_gram2_right_eq box23069_3_gram3_checked box23069_3_gram4_checked

private def box23069_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram1_right.bind (run row23069Orientation.signs 12 0xa197718591a4a194a13287a1a96091a7a29792a6a194a094))).map Grid.toRows)
private def box23069_3_gram5_run0 : Option (Grid 12) := box23069_3_gram5_run0Rows.map Grid.ofRows
private theorem box23069_3_gram5_run0_eq : (box23069_3_gram1_right.bind (run row23069Orientation.signs 12 0xa197718591a4a194a13287a1a96091a7a29792a6a194a094)) = box23069_3_gram5_run0 := by decide +kernel

private theorem box23069_3_gram5_run : box23069_3_gram1_right.bind (run row23069Orientation.signs 12 0xa197718591a4a194a13287a1a96091a7a29792a6a194a094) = box23069_3_gram5_run0 :=
  box23069_3_gram5_run0_eq

def box23069_3_gram5 : Tree 12 := .close 12 0xa197718591a4a194a13287a1a96091a7a29792a6a194a094
private theorem box23069_3_gram5_checked : box23069_3_gram5.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box23069_3_gram5_run (by decide +kernel)

def box23069_3_gram1 : Tree 12 := .split 16 0x7132213032102153213032102153213032102130321071949183a27321533210 9 10 (97514254339392) box23069_3_gram2 box23069_3_gram5
private theorem box23069_3_gram1_checked : box23069_3_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box23069_3_gram1_run box23069_3_gram1_left_eq box23069_3_gram1_right_eq box23069_3_gram2_checked box23069_3_gram5_checked

private def box23069_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram0_right.bind (run row23069Orientation.signs 32 0x2130321021537132703221303210215365402130321074859153215354624231502165402130321042a74385879471949184b9839583a2732153502121303210))).map Grid.toRows)
private def box23069_3_gram6_run0 : Option (Grid 12) := box23069_3_gram6_run0Rows.map Grid.ofRows
private theorem box23069_3_gram6_run0_eq : (box23069_3_gram0_right.bind (run row23069Orientation.signs 32 0x2130321021537132703221303210215365402130321074859153215354624231502165402130321042a74385879471949184b9839583a2732153502121303210)) = box23069_3_gram6_run0 := by decide +kernel

private theorem box23069_3_gram6_run : box23069_3_gram0_right.bind (run row23069Orientation.signs 32 0x2130321021537132703221303210215365402130321074859153215354624231502165402130321042a74385879471949184b9839583a2732153502121303210) = box23069_3_gram6_run0 :=
  box23069_3_gram6_run0_eq

private def box23069_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram6_run0 0 0 9 10 (73749682090380) false).map Grid.toRows)
private def box23069_3_gram6_left : Option (Grid 12) := box23069_3_gram6_leftRows.map Grid.ofRows
private theorem box23069_3_gram6_left_eq : splitChild? row23069Orientation.signs box23069_3_gram6_run0 0 0 9 10 (73749682090380) false = box23069_3_gram6_left := by decide +kernel

private def box23069_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram6_run0 0 0 9 10 (73749682090380) true).map Grid.toRows)
private def box23069_3_gram6_right : Option (Grid 12) := box23069_3_gram6_rightRows.map Grid.ofRows
private theorem box23069_3_gram6_right_eq : splitChild? row23069Orientation.signs box23069_3_gram6_run0 0 0 9 10 (73749682090380) true = box23069_3_gram6_right := by decide +kernel

private def box23069_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram6_left.bind (run row23069Orientation.signs 32 0x76a421732130321021732130321074a97194a97421732130321074a9a97421732130321074a92173213032107194a974217374a97194a974321074a9a97474a9a97474a9))).map Grid.toRows)
private def box23069_3_gram7_run0 : Option (Grid 12) := box23069_3_gram7_run0Rows.map Grid.ofRows
private theorem box23069_3_gram7_run0_eq : (box23069_3_gram6_left.bind (run row23069Orientation.signs 32 0x76a421732130321021732130321074a97194a97421732130321074a9a97421732130321074a92173213032107194a974217374a97194a974321074a9a97474a9a97474a9)) = box23069_3_gram7_run0 := by decide +kernel

private def box23069_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram7_run0.bind (run row23069Orientation.signs 2 0x76a42173))).map Grid.toRows)
private def box23069_3_gram7_run32 : Option (Grid 12) := box23069_3_gram7_run32Rows.map Grid.ofRows
private theorem box23069_3_gram7_run32_eq : (box23069_3_gram7_run0.bind (run row23069Orientation.signs 2 0x76a42173)) = box23069_3_gram7_run32 := by decide +kernel

private theorem box23069_3_gram7_run : box23069_3_gram6_left.bind (run row23069Orientation.signs 34 0x76a421732130321021732130321074a97194a97421732130321074a9a97421732130321074a92173213032107194a974217374a97194a974321074a9a97474a9a97474a9) = box23069_3_gram7_run32 :=
  run_from_eq row23069Orientation.signs 32 2 0x76a421732130321021732130321074a97194a97421732130321074a9a97421732130321074a92173213032107194a974217374a97194a974321074a9a97474a9a97474a9 box23069_3_gram7_run0_eq (box23069_3_gram7_run32_eq)

private def box23069_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram7_run32 0 0 8 9 (152725506068703) false).map Grid.toRows)
private def box23069_3_gram7_left : Option (Grid 12) := box23069_3_gram7_leftRows.map Grid.ofRows
private theorem box23069_3_gram7_left_eq : splitChild? row23069Orientation.signs box23069_3_gram7_run32 0 0 8 9 (152725506068703) false = box23069_3_gram7_left := by decide +kernel

private def box23069_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram7_run32 0 0 8 9 (152725506068703) true).map Grid.toRows)
private def box23069_3_gram7_right : Option (Grid 12) := box23069_3_gram7_rightRows.map Grid.ofRows
private theorem box23069_3_gram7_right_eq : splitChild? row23069Orientation.signs box23069_3_gram7_run32 0 0 8 9 (152725506068703) true = box23069_3_gram7_right := by decide +kernel

private def box23069_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram7_left.bind (run row23069Orientation.signs 32 0x4297218492832130321042978296869392832173825363528251321082648693217363522130321042977184217392532130321095b6b98687958693217363522130321095b6b98686932173635221303210659795b6b986927586932173635221303210659795b6b986869321732130321021736352213032102173213032107194217391532130321043a9b9839583217321303210))).map Grid.toRows)
private def box23069_3_gram8_run0 : Option (Grid 12) := box23069_3_gram8_run0Rows.map Grid.ofRows
private theorem box23069_3_gram8_run0_eq : (box23069_3_gram7_left.bind (run row23069Orientation.signs 32 0x4297218492832130321042978296869392832173825363528251321082648693217363522130321042977184217392532130321095b6b98687958693217363522130321095b6b98686932173635221303210659795b6b986927586932173635221303210659795b6b986869321732130321021736352213032102173213032107194217391532130321043a9b9839583217321303210)) = box23069_3_gram8_run0 := by decide +kernel

private def box23069_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram8_run0.bind (run row23069Orientation.signs 32 0x4297218492832130321042978296869392832173825363528251321082648693217363522130321042977184217392532130321095b6b98687958693217363522130321095b6b98686932173635221303210659795b6))).map Grid.toRows)
private def box23069_3_gram8_run32 : Option (Grid 12) := box23069_3_gram8_run32Rows.map Grid.ofRows
private theorem box23069_3_gram8_run32_eq : (box23069_3_gram8_run0.bind (run row23069Orientation.signs 32 0x4297218492832130321042978296869392832173825363528251321082648693217363522130321042977184217392532130321095b6b98687958693217363522130321095b6b98686932173635221303210659795b6)) = box23069_3_gram8_run32 := by decide +kernel

private def box23069_3_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram8_run32.bind (run row23069Orientation.signs 11 0x42972184928321303210429782968693928321738253))).map Grid.toRows)
private def box23069_3_gram8_run64 : Option (Grid 12) := box23069_3_gram8_run64Rows.map Grid.ofRows
private theorem box23069_3_gram8_run64_eq : (box23069_3_gram8_run32.bind (run row23069Orientation.signs 11 0x42972184928321303210429782968693928321738253)) = box23069_3_gram8_run64 := by decide +kernel

private theorem box23069_3_gram8_run : box23069_3_gram7_left.bind (run row23069Orientation.signs 75 0x4297218492832130321042978296869392832173825363528251321082648693217363522130321042977184217392532130321095b6b98687958693217363522130321095b6b98686932173635221303210659795b6b986927586932173635221303210659795b6b986869321732130321021736352213032102173213032107194217391532130321043a9b9839583217321303210) = box23069_3_gram8_run64 :=
  run_from_eq row23069Orientation.signs 32 43 0x4297218492832130321042978296869392832173825363528251321082648693217363522130321042977184217392532130321095b6b98687958693217363522130321095b6b98686932173635221303210659795b6b986927586932173635221303210659795b6b986869321732130321021736352213032102173213032107194217391532130321043a9b9839583217321303210 box23069_3_gram8_run0_eq (run_from_eq row23069Orientation.signs 32 11 0x4297218492832130321042978296869392832173825363528251321082648693217363522130321042977184217392532130321095b6b98687958693217363522130321095b6b98686932173635221303210659795b6 box23069_3_gram8_run32_eq (box23069_3_gram8_run64_eq))

private def box23069_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram8_run64 0 0 8 9 (131527290951254) false).map Grid.toRows)
private def box23069_3_gram8_left : Option (Grid 12) := box23069_3_gram8_leftRows.map Grid.ofRows
private theorem box23069_3_gram8_left_eq : splitChild? row23069Orientation.signs box23069_3_gram8_run64 0 0 8 9 (131527290951254) false = box23069_3_gram8_left := by decide +kernel

private def box23069_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_3_gram8_run64 0 0 8 9 (131527290951254) true).map Grid.toRows)
private def box23069_3_gram8_right : Option (Grid 12) := box23069_3_gram8_rightRows.map Grid.ofRows
private theorem box23069_3_gram8_right_eq : splitChild? row23069Orientation.signs box23069_3_gram8_run64 0 0 8 9 (131527290951254) true = box23069_3_gram8_right := by decide +kernel

private def box23069_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram8_left.bind (run row23069Orientation.signs 11 0x32747354437254627532428153418241432121303210))).map Grid.toRows)
private def box23069_3_gram9_run0 : Option (Grid 12) := box23069_3_gram9_run0Rows.map Grid.ofRows
private theorem box23069_3_gram9_run0_eq : (box23069_3_gram8_left.bind (run row23069Orientation.signs 11 0x32747354437254627532428153418241432121303210)) = box23069_3_gram9_run0 := by decide +kernel

private theorem box23069_3_gram9_run : box23069_3_gram8_left.bind (run row23069Orientation.signs 11 0x32747354437254627532428153418241432121303210) = box23069_3_gram9_run0 :=
  box23069_3_gram9_run0_eq

def box23069_3_gram9 : Tree 12 := .close 11 0x32747354437254627532428153418241432121303210
private theorem box23069_3_gram9_checked : box23069_3_gram9.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box23069_3_gram9_run (by decide +kernel)

private def box23069_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram8_right.bind (run row23069Orientation.signs 11 0x41939183914343728142843242818241432121303210))).map Grid.toRows)
private def box23069_3_gram10_run0 : Option (Grid 12) := box23069_3_gram10_run0Rows.map Grid.ofRows
private theorem box23069_3_gram10_run0_eq : (box23069_3_gram8_right.bind (run row23069Orientation.signs 11 0x41939183914343728142843242818241432121303210)) = box23069_3_gram10_run0 := by decide +kernel

private theorem box23069_3_gram10_run : box23069_3_gram8_right.bind (run row23069Orientation.signs 11 0x41939183914343728142843242818241432121303210) = box23069_3_gram10_run0 :=
  box23069_3_gram10_run0_eq

def box23069_3_gram10 : Tree 12 := .close 11 0x41939183914343728142843242818241432121303210
private theorem box23069_3_gram10_checked : box23069_3_gram10.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box23069_3_gram10_run (by decide +kernel)

def box23069_3_gram8 : Tree 12 := .split 75 0x4297218492832130321042978296869392832173825363528251321082648693217363522130321042977184217392532130321095b6b98687958693217363522130321095b6b98686932173635221303210659795b6b986927586932173635221303210659795b6b986869321732130321021736352213032102173213032107194217391532130321043a9b9839583217321303210 8 9 (131527290951254) box23069_3_gram9 box23069_3_gram10
private theorem box23069_3_gram8_checked : box23069_3_gram8.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box23069_3_gram8_run box23069_3_gram8_left_eq box23069_3_gram8_right_eq box23069_3_gram9_checked box23069_3_gram10_checked

private def box23069_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram7_right.bind (run row23069Orientation.signs 5 0x95b6b9868693b9836352))).map Grid.toRows)
private def box23069_3_gram11_run0 : Option (Grid 12) := box23069_3_gram11_run0Rows.map Grid.ofRows
private theorem box23069_3_gram11_run0_eq : (box23069_3_gram7_right.bind (run row23069Orientation.signs 5 0x95b6b9868693b9836352)) = box23069_3_gram11_run0 := by decide +kernel

private theorem box23069_3_gram11_run : box23069_3_gram7_right.bind (run row23069Orientation.signs 5 0x95b6b9868693b9836352) = box23069_3_gram11_run0 :=
  box23069_3_gram11_run0_eq

def box23069_3_gram11 : Tree 12 := .close 5 0x95b6b9868693b9836352
private theorem box23069_3_gram11_checked : box23069_3_gram11.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box23069_3_gram11_run (by decide +kernel)

def box23069_3_gram7 : Tree 12 := .split 34 0x76a421732130321021732130321074a97194a97421732130321074a9a97421732130321074a92173213032107194a974217374a97194a974321074a9a97474a9a97474a9 8 9 (152725506068703) box23069_3_gram8 box23069_3_gram11
private theorem box23069_3_gram7_checked : box23069_3_gram7.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box23069_3_gram7_run box23069_3_gram7_left_eq box23069_3_gram7_right_eq box23069_3_gram8_checked box23069_3_gram11_checked

private def box23069_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram6_right.bind (run row23069Orientation.signs 32 0x73212130321071a42184825384a2a182a14242818241a23021303210a3b8b398a2974297829692a4a094218482648693908398538253635280424281749021303210b9a8a297429795b6829686939283217398538253635270322130321085a9b9a8a59795b682957184826421739853b9a8429795b687957184985392537490b9a895b68795927570949853749085a9b9a8a59795b670948693b9839583908398536352a9b8b9a892a795b6a194b9a398a3))).map Grid.toRows)
private def box23069_3_gram12_run0 : Option (Grid 12) := box23069_3_gram12_run0Rows.map Grid.ofRows
private theorem box23069_3_gram12_run0_eq : (box23069_3_gram6_right.bind (run row23069Orientation.signs 32 0x73212130321071a42184825384a2a182a14242818241a23021303210a3b8b398a2974297829692a4a094218482648693908398538253635280424281749021303210b9a8a297429795b6829686939283217398538253635270322130321085a9b9a8a59795b682957184826421739853b9a8429795b687957184985392537490b9a895b68795927570949853749085a9b9a8a59795b670948693b9839583908398536352a9b8b9a892a795b6a194b9a398a3)) = box23069_3_gram12_run0 := by decide +kernel

private def box23069_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram12_run0.bind (run row23069Orientation.signs 32 0x73212130321071a42184825384a2a182a14242818241a23021303210a3b8b398a2974297829692a4a094218482648693908398538253635280424281749021303210b9a8a297429795b6829686939283217398538253635270322130321085a9b9a8a59795b682957184826421739853b9a8))).map Grid.toRows)
private def box23069_3_gram12_run32 : Option (Grid 12) := box23069_3_gram12_run32Rows.map Grid.ofRows
private theorem box23069_3_gram12_run32_eq : (box23069_3_gram12_run0.bind (run row23069Orientation.signs 32 0x73212130321071a42184825384a2a182a14242818241a23021303210a3b8b398a2974297829692a4a094218482648693908398538253635280424281749021303210b9a8a297429795b6829686939283217398538253635270322130321085a9b9a8a59795b682957184826421739853b9a8)) = box23069_3_gram12_run32 := by decide +kernel

private def box23069_3_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_3_gram12_run32.bind (run row23069Orientation.signs 25 0x73212130321071a42184825384a2a182a14242818241a23021303210a3b8b398a2974297829692a4a0942184826486939083))).map Grid.toRows)
private def box23069_3_gram12_run64 : Option (Grid 12) := box23069_3_gram12_run64Rows.map Grid.ofRows
private theorem box23069_3_gram12_run64_eq : (box23069_3_gram12_run32.bind (run row23069Orientation.signs 25 0x73212130321071a42184825384a2a182a14242818241a23021303210a3b8b398a2974297829692a4a0942184826486939083)) = box23069_3_gram12_run64 := by decide +kernel

private theorem box23069_3_gram12_run : box23069_3_gram6_right.bind (run row23069Orientation.signs 89 0x73212130321071a42184825384a2a182a14242818241a23021303210a3b8b398a2974297829692a4a094218482648693908398538253635280424281749021303210b9a8a297429795b6829686939283217398538253635270322130321085a9b9a8a59795b682957184826421739853b9a8429795b687957184985392537490b9a895b68795927570949853749085a9b9a8a59795b670948693b9839583908398536352a9b8b9a892a795b6a194b9a398a3) = box23069_3_gram12_run64 :=
  run_from_eq row23069Orientation.signs 32 57 0x73212130321071a42184825384a2a182a14242818241a23021303210a3b8b398a2974297829692a4a094218482648693908398538253635280424281749021303210b9a8a297429795b6829686939283217398538253635270322130321085a9b9a8a59795b682957184826421739853b9a8429795b687957184985392537490b9a895b68795927570949853749085a9b9a8a59795b670948693b9839583908398536352a9b8b9a892a795b6a194b9a398a3 box23069_3_gram12_run0_eq (run_from_eq row23069Orientation.signs 32 25 0x73212130321071a42184825384a2a182a14242818241a23021303210a3b8b398a2974297829692a4a094218482648693908398538253635280424281749021303210b9a8a297429795b6829686939283217398538253635270322130321085a9b9a8a59795b682957184826421739853b9a8 box23069_3_gram12_run32_eq (box23069_3_gram12_run64_eq))

def box23069_3_gram12 : Tree 12 := .close 89 0x73212130321071a42184825384a2a182a14242818241a23021303210a3b8b398a2974297829692a4a094218482648693908398538253635280424281749021303210b9a8a297429795b6829686939283217398538253635270322130321085a9b9a8a59795b682957184826421739853b9a8429795b687957184985392537490b9a895b68795927570949853749085a9b9a8a59795b670948693b9839583908398536352a9b8b9a892a795b6a194b9a398a3
private theorem box23069_3_gram12_checked : box23069_3_gram12.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box23069_3_gram12_run (by decide +kernel)

def box23069_3_gram6 : Tree 12 := .split 32 0x2130321021537132703221303210215365402130321074859153215354624231502165402130321042a74385879471949184b9839583a2732153502121303210 9 10 (73749682090380) box23069_3_gram7 box23069_3_gram12
private theorem box23069_3_gram6_checked : box23069_3_gram6.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23069_3_gram6_run box23069_3_gram6_left_eq box23069_3_gram6_right_eq box23069_3_gram7_checked box23069_3_gram12_checked

def box23069_3_gram0 : Tree 12 := .split 28 0xa3b8b3a8718587a3215321303210a3b8b3a88051502121303210a3b895b742a67485b375718398738273a073875321535481327021303210 8 9 (110329075833806) box23069_3_gram1 box23069_3_gram6
private theorem box23069_3_gram0_checked : box23069_3_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_3_start = true :=
  Tree.checkToFrom_split_eq box23069_3_gram0_run box23069_3_gram0_left_eq box23069_3_gram0_right_eq box23069_3_gram1_checked box23069_3_gram6_checked

def box23069_3 : CoherenceTree 12 := .box box23069_3_gram0

theorem box23069_3_checked : box23069_3.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23069_3_gram0)
    box23069_3_start_eq box23069_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
