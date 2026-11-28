module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.Bounds

/-! # Gram checks for row 22006 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22006_12_gram5_run : box22006_12_gram4_left.bind (run row22006Orientation.signs 0 0x0) = box22006_12_gram4_left :=
  run_from_zero row22006Orientation.signs 0 box22006_12_gram4_left

private def box22006_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram4_left 0 0 7 11 (-93302386778635) false).map Grid.toRows)
private def box22006_12_gram5_left : Option (Grid 12) := box22006_12_gram5_leftRows.map Grid.ofRows
private theorem box22006_12_gram5_left_eq : splitChild? row22006Orientation.signs box22006_12_gram4_left 0 0 7 11 (-93302386778635) false = box22006_12_gram5_left := by decide +kernel

private def box22006_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram4_left 0 0 7 11 (-93302386778635) true).map Grid.toRows)
private def box22006_12_gram5_right : Option (Grid 12) := box22006_12_gram5_rightRows.map Grid.ofRows
private theorem box22006_12_gram5_right_eq : splitChild? row22006Orientation.signs box22006_12_gram4_left 0 0 7 11 (-93302386778635) true = box22006_12_gram5_right := by decide +kernel

private def box22006_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram5_left.bind (run row22006Orientation.signs 9 0x92a3b083a132a3b8b38773b8a8b786b7b397))).map Grid.toRows)
private def box22006_12_gram6_run0 : Option (Grid 12) := box22006_12_gram6_run0Rows.map Grid.ofRows
private theorem box22006_12_gram6_run0_eq : (box22006_12_gram5_left.bind (run row22006Orientation.signs 9 0x92a3b083a132a3b8b38773b8a8b786b7b397)) = box22006_12_gram6_run0 := by decide +kernel

private theorem box22006_12_gram6_run : box22006_12_gram5_left.bind (run row22006Orientation.signs 9 0x92a3b083a132a3b8b38773b8a8b786b7b397) = box22006_12_gram6_run0 :=
  box22006_12_gram6_run0_eq

private def box22006_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram6_run0 0 0 6 11 (45539705961010) false).map Grid.toRows)
private def box22006_12_gram6_left : Option (Grid 12) := box22006_12_gram6_leftRows.map Grid.ofRows
private theorem box22006_12_gram6_left_eq : splitChild? row22006Orientation.signs box22006_12_gram6_run0 0 0 6 11 (45539705961010) false = box22006_12_gram6_left := by decide +kernel

private def box22006_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram6_run0 0 0 6 11 (45539705961010) true).map Grid.toRows)
private def box22006_12_gram6_right : Option (Grid 12) := box22006_12_gram6_rightRows.map Grid.ofRows
private theorem box22006_12_gram6_right_eq : splitChild? row22006Orientation.signs box22006_12_gram6_run0 0 0 6 11 (45539705961010) true = box22006_12_gram6_right := by decide +kernel

private def box22006_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram6_left.bind (run row22006Orientation.signs 32 0x826182418421213032102196618492a3918384212130321084a798b682b691b62196b18642766184846074ba86a784a774b691b680b6b18661a4b46074baa6b7b0869183b460a6b886b798b684b692b680b6b096b086b276))).map Grid.toRows)
private def box22006_12_gram7_run0 : Option (Grid 12) := box22006_12_gram7_run0Rows.map Grid.ofRows
private theorem box22006_12_gram7_run0_eq : (box22006_12_gram6_left.bind (run row22006Orientation.signs 32 0x826182418421213032102196618492a3918384212130321084a798b682b691b62196b18642766184846074ba86a784a774b691b680b6b18661a4b46074baa6b7b0869183b460a6b886b798b684b692b680b6b096b086b276)) = box22006_12_gram7_run0 := by decide +kernel

private def box22006_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram7_run0.bind (run row22006Orientation.signs 12 0x826182418421213032102196618492a39183842121303210))).map Grid.toRows)
private def box22006_12_gram7_run32 : Option (Grid 12) := box22006_12_gram7_run32Rows.map Grid.ofRows
private theorem box22006_12_gram7_run32_eq : (box22006_12_gram7_run0.bind (run row22006Orientation.signs 12 0x826182418421213032102196618492a39183842121303210)) = box22006_12_gram7_run32 := by decide +kernel

private theorem box22006_12_gram7_run : box22006_12_gram6_left.bind (run row22006Orientation.signs 44 0x826182418421213032102196618492a3918384212130321084a798b682b691b62196b18642766184846074ba86a784a774b691b680b6b18661a4b46074baa6b7b0869183b460a6b886b798b684b692b680b6b096b086b276) = box22006_12_gram7_run32 :=
  run_from_eq row22006Orientation.signs 32 12 0x826182418421213032102196618492a3918384212130321084a798b682b691b62196b18642766184846074ba86a784a774b691b680b6b18661a4b46074baa6b7b0869183b460a6b886b798b684b692b680b6b096b086b276 box22006_12_gram7_run0_eq (box22006_12_gram7_run32_eq)

def box22006_12_gram7 : Tree 12 := .close 44 0x826182418421213032102196618492a3918384212130321084a798b682b691b62196b18642766184846074ba86a784a774b691b680b6b18661a4b46074baa6b7b0869183b460a6b886b798b684b692b680b6b096b086b276
private theorem box22006_12_gram7_checked : box22006_12_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram7_run (by decide +kernel)

private def box22006_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram6_right.bind (run row22006Orientation.signs 2 0xa6b874b6))).map Grid.toRows)
private def box22006_12_gram8_run0 : Option (Grid 12) := box22006_12_gram8_run0Rows.map Grid.ofRows
private theorem box22006_12_gram8_run0_eq : (box22006_12_gram6_right.bind (run row22006Orientation.signs 2 0xa6b874b6)) = box22006_12_gram8_run0 := by decide +kernel

private theorem box22006_12_gram8_run : box22006_12_gram6_right.bind (run row22006Orientation.signs 2 0xa6b874b6) = box22006_12_gram8_run0 :=
  box22006_12_gram8_run0_eq

private def box22006_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram8_run0 0 0 7 11 (-104056390865289) false).map Grid.toRows)
private def box22006_12_gram8_left : Option (Grid 12) := box22006_12_gram8_leftRows.map Grid.ofRows
private theorem box22006_12_gram8_left_eq : splitChild? row22006Orientation.signs box22006_12_gram8_run0 0 0 7 11 (-104056390865289) false = box22006_12_gram8_left := by decide +kernel

private def box22006_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram8_run0 0 0 7 11 (-104056390865289) true).map Grid.toRows)
private def box22006_12_gram8_right : Option (Grid 12) := box22006_12_gram8_rightRows.map Grid.ofRows
private theorem box22006_12_gram8_right_eq : splitChild? row22006Orientation.signs box22006_12_gram8_run0 0 0 7 11 (-104056390865289) true = box22006_12_gram8_right := by decide +kernel

private def box22006_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram8_left.bind (run row22006Orientation.signs 23 0x432121303210427621a443a27462a13242312130321074a6a27621a4a16443a2a132a3b8a8b7a6b7b397b38774b6))).map Grid.toRows)
private def box22006_12_gram9_run0 : Option (Grid 12) := box22006_12_gram9_run0Rows.map Grid.ofRows
private theorem box22006_12_gram9_run0_eq : (box22006_12_gram8_left.bind (run row22006Orientation.signs 23 0x432121303210427621a443a27462a13242312130321074a6a27621a4a16443a2a132a3b8a8b7a6b7b397b38774b6)) = box22006_12_gram9_run0 := by decide +kernel

private theorem box22006_12_gram9_run : box22006_12_gram8_left.bind (run row22006Orientation.signs 23 0x432121303210427621a443a27462a13242312130321074a6a27621a4a16443a2a132a3b8a8b7a6b7b397b38774b6) = box22006_12_gram9_run0 :=
  box22006_12_gram9_run0_eq

def box22006_12_gram9 : Tree 12 := .close 23 0x432121303210427621a443a27462a13242312130321074a6a27621a4a16443a2a132a3b8a8b7a6b7b397b38774b6
private theorem box22006_12_gram9_checked : box22006_12_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram9_run (by decide +kernel)

private def box22006_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram8_right.bind (run row22006Orientation.signs 27 0x826182414231842121303210427661a421a484a774b682b6b486a1864276618443a2846086a784a774a6a276a164a3b8a8b7a6b7b276))).map Grid.toRows)
private def box22006_12_gram10_run0 : Option (Grid 12) := box22006_12_gram10_run0Rows.map Grid.ofRows
private theorem box22006_12_gram10_run0_eq : (box22006_12_gram8_right.bind (run row22006Orientation.signs 27 0x826182414231842121303210427661a421a484a774b682b6b486a1864276618443a2846086a784a774a6a276a164a3b8a8b7a6b7b276)) = box22006_12_gram10_run0 := by decide +kernel

private theorem box22006_12_gram10_run : box22006_12_gram8_right.bind (run row22006Orientation.signs 27 0x826182414231842121303210427661a421a484a774b682b6b486a1864276618443a2846086a784a774a6a276a164a3b8a8b7a6b7b276) = box22006_12_gram10_run0 :=
  box22006_12_gram10_run0_eq

def box22006_12_gram10 : Tree 12 := .close 27 0x826182414231842121303210427661a421a484a774b682b6b486a1864276618443a2846086a784a774a6a276a164a3b8a8b7a6b7b276
private theorem box22006_12_gram10_checked : box22006_12_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram10_run (by decide +kernel)

def box22006_12_gram8 : Tree 12 := .split 2 0xa6b874b6 7 11 (-104056390865289) box22006_12_gram9 box22006_12_gram10
private theorem box22006_12_gram8_checked : box22006_12_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram8_run box22006_12_gram8_left_eq box22006_12_gram8_right_eq box22006_12_gram9_checked box22006_12_gram10_checked

def box22006_12_gram6 : Tree 12 := .split 9 0x92a3b083a132a3b8b38773b8a8b786b7b397 6 11 (45539705961010) box22006_12_gram7 box22006_12_gram8
private theorem box22006_12_gram6_checked : box22006_12_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram6_run box22006_12_gram6_left_eq box22006_12_gram6_right_eq box22006_12_gram7_checked box22006_12_gram8_checked

private def box22006_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram5_right.bind (run row22006Orientation.signs 6 0xb062b052a6b8a8b786b7b276))).map Grid.toRows)
private def box22006_12_gram11_run0 : Option (Grid 12) := box22006_12_gram11_run0Rows.map Grid.ofRows
private theorem box22006_12_gram11_run0_eq : (box22006_12_gram5_right.bind (run row22006Orientation.signs 6 0xb062b052a6b8a8b786b7b276)) = box22006_12_gram11_run0 := by decide +kernel

private theorem box22006_12_gram11_run : box22006_12_gram5_right.bind (run row22006Orientation.signs 6 0xb062b052a6b8a8b786b7b276) = box22006_12_gram11_run0 :=
  box22006_12_gram11_run0_eq

private def box22006_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram11_run0 0 0 6 11 (45539705961010) false).map Grid.toRows)
private def box22006_12_gram11_left : Option (Grid 12) := box22006_12_gram11_leftRows.map Grid.ofRows
private theorem box22006_12_gram11_left_eq : splitChild? row22006Orientation.signs box22006_12_gram11_run0 0 0 6 11 (45539705961010) false = box22006_12_gram11_left := by decide +kernel

private def box22006_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram11_run0 0 0 6 11 (45539705961010) true).map Grid.toRows)
private def box22006_12_gram11_right : Option (Grid 12) := box22006_12_gram11_rightRows.map Grid.ofRows
private theorem box22006_12_gram11_right_eq : splitChild? row22006Orientation.signs box22006_12_gram11_run0 0 0 6 11 (45539705961010) true = box22006_12_gram11_right := by decide +kernel

private def box22006_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram11_left.bind (run row22006Orientation.signs 15 0x9183985386a798b695b665b26072b062a6b7a09792b670b6b096b086b276))).map Grid.toRows)
private def box22006_12_gram12_run0 : Option (Grid 12) := box22006_12_gram12_run0Rows.map Grid.ofRows
private theorem box22006_12_gram12_run0_eq : (box22006_12_gram11_left.bind (run row22006Orientation.signs 15 0x9183985386a798b695b665b26072b062a6b7a09792b670b6b096b086b276)) = box22006_12_gram12_run0 := by decide +kernel

private theorem box22006_12_gram12_run : box22006_12_gram11_left.bind (run row22006Orientation.signs 15 0x9183985386a798b695b665b26072b062a6b7a09792b670b6b096b086b276) = box22006_12_gram12_run0 :=
  box22006_12_gram12_run0_eq

private def box22006_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram12_run0 0 0 7 11 (-82548382691981) false).map Grid.toRows)
private def box22006_12_gram12_left : Option (Grid 12) := box22006_12_gram12_leftRows.map Grid.ofRows
private theorem box22006_12_gram12_left_eq : splitChild? row22006Orientation.signs box22006_12_gram12_run0 0 0 7 11 (-82548382691981) false = box22006_12_gram12_left := by decide +kernel

private def box22006_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram12_run0 0 0 7 11 (-82548382691981) true).map Grid.toRows)
private def box22006_12_gram12_right : Option (Grid 12) := box22006_12_gram12_rightRows.map Grid.ofRows
private theorem box22006_12_gram12_right_eq : splitChild? row22006Orientation.signs box22006_12_gram12_run0 0 0 7 11 (-82548382691981) true = box22006_12_gram12_right := by decide +kernel

private def box22006_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram12_left.bind (run row22006Orientation.signs 32 0xa382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a132a321213074207120321098b682b691b6b1862186427661a4a382a142a132a1902130742032b9a3b886a7b38782b674a6a2764276a06492a390832153a06274ba32b9a3b873b8a8b798b7a6b786b7b397b38797b674b680b6b096b276b460))).map Grid.toRows)
private def box22006_12_gram13_run0 : Option (Grid 12) := box22006_12_gram13_run0Rows.map Grid.ofRows
private theorem box22006_12_gram13_run0_eq : (box22006_12_gram12_left.bind (run row22006Orientation.signs 32 0xa382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a132a321213074207120321098b682b691b6b1862186427661a4a382a142a132a1902130742032b9a3b886a7b38782b674a6a2764276a06492a390832153a06274ba32b9a3b873b8a8b798b7a6b786b7b397b38797b674b680b6b096b276b460)) = box22006_12_gram13_run0 := by decide +kernel

private def box22006_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram13_run0.bind (run row22006Orientation.signs 32 0xa382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a132a321213074207120321098b682b691b6b1862186427661a4a382a142a132))).map Grid.toRows)
private def box22006_12_gram13_run32 : Option (Grid 12) := box22006_12_gram13_run32Rows.map Grid.ofRows
private theorem box22006_12_gram13_run32_eq : (box22006_12_gram13_run0.bind (run row22006Orientation.signs 32 0xa382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a132a321213074207120321098b682b691b6b1862186427661a4a382a142a132)) = box22006_12_gram13_run32 := by decide +kernel

private def box22006_12_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram13_run32.bind (run row22006Orientation.signs 6 0xa382a3428271423143212130))).map Grid.toRows)
private def box22006_12_gram13_run64 : Option (Grid 12) := box22006_12_gram13_run64Rows.map Grid.ofRows
private theorem box22006_12_gram13_run64_eq : (box22006_12_gram13_run32.bind (run row22006Orientation.signs 6 0xa382a3428271423143212130)) = box22006_12_gram13_run64 := by decide +kernel

private theorem box22006_12_gram13_run : box22006_12_gram12_left.bind (run row22006Orientation.signs 70 0xa382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a132a321213074207120321098b682b691b6b1862186427661a4a382a142a132a1902130742032b9a3b886a7b38782b674a6a2764276a06492a390832153a06274ba32b9a3b873b8a8b798b7a6b786b7b397b38797b674b680b6b096b276b460) = box22006_12_gram13_run64 :=
  run_from_eq row22006Orientation.signs 32 38 0xa382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a132a321213074207120321098b682b691b6b1862186427661a4a382a142a132a1902130742032b9a3b886a7b38782b674a6a2764276a06492a390832153a06274ba32b9a3b873b8a8b798b7a6b786b7b397b38797b674b680b6b096b276b460 box22006_12_gram13_run0_eq (run_from_eq row22006Orientation.signs 32 6 0xa382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a132a321213074207120321098b682b691b6b1862186427661a4a382a142a132 box22006_12_gram13_run32_eq (box22006_12_gram13_run64_eq))

def box22006_12_gram13 : Tree 12 := .close 70 0xa382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a132a321213074207120321098b682b691b6b1862186427661a4a382a142a132a1902130742032b9a3b886a7b38782b674a6a2764276a06492a390832153a06274ba32b9a3b873b8a8b798b7a6b786b7b397b38797b674b680b6b096b276b460
private theorem box22006_12_gram13_checked : box22006_12_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram13_run (by decide +kernel)

private def box22006_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram12_right.bind (run row22006Orientation.signs 32 0xa64343a2a3826372a342a6718271423173214321213071206310321071baa18771a6b18621864276b16561a4a16443a2a3826182a13221307420712032b986a774a6b1862186a276b36561a492a3a382a182213032b9a8b7a6b765b7b39797b692b682b6b276))).map Grid.toRows)
private def box22006_12_gram14_run0 : Option (Grid 12) := box22006_12_gram14_run0Rows.map Grid.ofRows
private theorem box22006_12_gram14_run0_eq : (box22006_12_gram12_right.bind (run row22006Orientation.signs 32 0xa64343a2a3826372a342a6718271423173214321213071206310321071baa18771a6b18621864276b16561a4a16443a2a3826182a13221307420712032b986a774a6b1862186a276b36561a492a3a382a182213032b9a8b7a6b765b7b39797b692b682b6b276)) = box22006_12_gram14_run0 := by decide +kernel

private def box22006_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram14_run0.bind (run row22006Orientation.signs 19 0xa64343a2a3826372a342a6718271423173214321213071206310321071baa18771a6b1862186))).map Grid.toRows)
private def box22006_12_gram14_run32 : Option (Grid 12) := box22006_12_gram14_run32Rows.map Grid.ofRows
private theorem box22006_12_gram14_run32_eq : (box22006_12_gram14_run0.bind (run row22006Orientation.signs 19 0xa64343a2a3826372a342a6718271423173214321213071206310321071baa18771a6b1862186)) = box22006_12_gram14_run32 := by decide +kernel

private theorem box22006_12_gram14_run : box22006_12_gram12_right.bind (run row22006Orientation.signs 51 0xa64343a2a3826372a342a6718271423173214321213071206310321071baa18771a6b18621864276b16561a4a16443a2a3826182a13221307420712032b986a774a6b1862186a276b36561a492a3a382a182213032b9a8b7a6b765b7b39797b692b682b6b276) = box22006_12_gram14_run32 :=
  run_from_eq row22006Orientation.signs 32 19 0xa64343a2a3826372a342a6718271423173214321213071206310321071baa18771a6b18621864276b16561a4a16443a2a3826182a13221307420712032b986a774a6b1862186a276b36561a492a3a382a182213032b9a8b7a6b765b7b39797b692b682b6b276 box22006_12_gram14_run0_eq (box22006_12_gram14_run32_eq)

def box22006_12_gram14 : Tree 12 := .close 51 0xa64343a2a3826372a342a6718271423173214321213071206310321071baa18771a6b18621864276b16561a4a16443a2a3826182a13221307420712032b986a774a6b1862186a276b36561a492a3a382a182213032b9a8b7a6b765b7b39797b692b682b6b276
private theorem box22006_12_gram14_checked : box22006_12_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram14_run (by decide +kernel)

def box22006_12_gram12 : Tree 12 := .split 15 0x9183985386a798b695b665b26072b062a6b7a09792b670b6b096b086b276 7 11 (-82548382691981) box22006_12_gram13 box22006_12_gram14
private theorem box22006_12_gram12_checked : box22006_12_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram12_run box22006_12_gram12_left_eq box22006_12_gram12_right_eq box22006_12_gram13_checked box22006_12_gram14_checked

private def box22006_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram11_right.bind (run row22006Orientation.signs 2 0xa09770b6))).map Grid.toRows)
private def box22006_12_gram15_run0 : Option (Grid 12) := box22006_12_gram15_run0Rows.map Grid.ofRows
private theorem box22006_12_gram15_run0_eq : (box22006_12_gram11_right.bind (run row22006Orientation.signs 2 0xa09770b6)) = box22006_12_gram15_run0 := by decide +kernel

private theorem box22006_12_gram15_run : box22006_12_gram11_right.bind (run row22006Orientation.signs 2 0xa09770b6) = box22006_12_gram15_run0 :=
  box22006_12_gram15_run0_eq

private def box22006_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram15_run0 0 0 7 11 (-82548382691981) false).map Grid.toRows)
private def box22006_12_gram15_left : Option (Grid 12) := box22006_12_gram15_leftRows.map Grid.ofRows
private theorem box22006_12_gram15_left_eq : splitChild? row22006Orientation.signs box22006_12_gram15_run0 0 0 7 11 (-82548382691981) false = box22006_12_gram15_left := by decide +kernel

private def box22006_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram15_run0 0 0 7 11 (-82548382691981) true).map Grid.toRows)
private def box22006_12_gram15_right : Option (Grid 12) := box22006_12_gram15_rightRows.map Grid.ofRows
private theorem box22006_12_gram15_right_eq : splitChild? row22006Orientation.signs box22006_12_gram15_run0 0 0 7 11 (-82548382691981) true = box22006_12_gram15_right := by decide +kernel

private def box22006_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram15_left.bind (run row22006Orientation.signs 23 0x2186618484a2427674b6b460846082b684a680a6b08686a774a6a276a064a062b052a8b798b7a6b798a797b6b276))).map Grid.toRows)
private def box22006_12_gram16_run0 : Option (Grid 12) := box22006_12_gram16_run0Rows.map Grid.ofRows
private theorem box22006_12_gram16_run0_eq : (box22006_12_gram15_left.bind (run row22006Orientation.signs 23 0x2186618484a2427674b6b460846082b684a680a6b08686a774a6a276a064a062b052a8b798b7a6b798a797b6b276)) = box22006_12_gram16_run0 := by decide +kernel

private theorem box22006_12_gram16_run : box22006_12_gram15_left.bind (run row22006Orientation.signs 23 0x2186618484a2427674b6b460846082b684a680a6b08686a774a6a276a064a062b052a8b798b7a6b798a797b6b276) = box22006_12_gram16_run0 :=
  box22006_12_gram16_run0_eq

private def box22006_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram16_run0 0 0 6 11 (53920377812160) false).map Grid.toRows)
private def box22006_12_gram16_left : Option (Grid 12) := box22006_12_gram16_leftRows.map Grid.ofRows
private theorem box22006_12_gram16_left_eq : splitChild? row22006Orientation.signs box22006_12_gram16_run0 0 0 6 11 (53920377812160) false = box22006_12_gram16_left := by decide +kernel

private def box22006_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram16_run0 0 0 6 11 (53920377812160) true).map Grid.toRows)
private def box22006_12_gram16_right : Option (Grid 12) := box22006_12_gram16_rightRows.map Grid.ofRows
private theorem box22006_12_gram16_right_eq : splitChild? row22006Orientation.signs box22006_12_gram16_run0 0 0 6 11 (53920377812160) true = box22006_12_gram16_right := by decide +kernel

private def box22006_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram16_left.bind (run row22006Orientation.signs 31 0xa382a3428241423143212130321021b6b186a2764276b16561a465b284a243a2a13221303210a3b8b398a6b7b39798b674b682b6b186b276b46021303210))).map Grid.toRows)
private def box22006_12_gram17_run0 : Option (Grid 12) := box22006_12_gram17_run0Rows.map Grid.ofRows
private theorem box22006_12_gram17_run0_eq : (box22006_12_gram16_left.bind (run row22006Orientation.signs 31 0xa382a3428241423143212130321021b6b186a2764276b16561a465b284a243a2a13221303210a3b8b398a6b7b39798b674b682b6b186b276b46021303210)) = box22006_12_gram17_run0 := by decide +kernel

private theorem box22006_12_gram17_run : box22006_12_gram16_left.bind (run row22006Orientation.signs 31 0xa382a3428241423143212130321021b6b186a2764276b16561a465b284a243a2a13221303210a3b8b398a6b7b39798b674b682b6b186b276b46021303210) = box22006_12_gram17_run0 :=
  box22006_12_gram17_run0_eq

def box22006_12_gram17 : Tree 12 := .close 31 0xa382a3428241423143212130321021b6b186a2764276b16561a465b284a243a2a13221303210a3b8b398a6b7b39798b674b682b6b186b276b46021303210
private theorem box22006_12_gram17_checked : box22006_12_gram17.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram17_run (by decide +kernel)

private def box22006_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram16_right.bind (run row22006Orientation.signs 32 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086a276427661a484a243a2a1322130321080a9a3b8b398a9b7a6b7b39798b674b682b6b27621303210))).map Grid.toRows)
private def box22006_12_gram18_run0 : Option (Grid 12) := box22006_12_gram18_run0Rows.map Grid.ofRows
private theorem box22006_12_gram18_run0_eq : (box22006_12_gram16_right.bind (run row22006Orientation.signs 32 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086a276427661a484a243a2a1322130321080a9a3b8b398a9b7a6b7b39798b674b682b6b27621303210)) = box22006_12_gram18_run0 := by decide +kernel

private def box22006_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram18_run0.bind (run row22006Orientation.signs 4 0xa083a04343a2a382))).map Grid.toRows)
private def box22006_12_gram18_run32 : Option (Grid 12) := box22006_12_gram18_run32Rows.map Grid.ofRows
private theorem box22006_12_gram18_run32_eq : (box22006_12_gram18_run0.bind (run row22006Orientation.signs 4 0xa083a04343a2a382)) = box22006_12_gram18_run32 := by decide +kernel

private theorem box22006_12_gram18_run : box22006_12_gram16_right.bind (run row22006Orientation.signs 36 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086a276427661a484a243a2a1322130321080a9a3b8b398a9b7a6b7b39798b674b682b6b27621303210) = box22006_12_gram18_run32 :=
  run_from_eq row22006Orientation.signs 32 4 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086a276427661a484a243a2a1322130321080a9a3b8b398a9b7a6b7b39798b674b682b6b27621303210 box22006_12_gram18_run0_eq (box22006_12_gram18_run32_eq)

def box22006_12_gram18 : Tree 12 := .close 36 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086a276427661a484a243a2a1322130321080a9a3b8b398a9b7a6b7b39798b674b682b6b27621303210
private theorem box22006_12_gram18_checked : box22006_12_gram18.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram18_run (by decide +kernel)

def box22006_12_gram16 : Tree 12 := .split 23 0x2186618484a2427674b6b460846082b684a680a6b08686a774a6a276a064a062b052a8b798b7a6b798a797b6b276 6 11 (53920377812160) box22006_12_gram17 box22006_12_gram18
private theorem box22006_12_gram16_checked : box22006_12_gram16.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram16_run box22006_12_gram16_left_eq box22006_12_gram16_right_eq box22006_12_gram17_checked box22006_12_gram18_checked

private def box22006_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram15_right.bind (run row22006Orientation.signs 32 0x84bab4a780a72186427661a4a064b4607420a187b086607270424031432121307120321071bab1862186b17561a443a2a382a142a1322130321071bab1862186b17561a4a382a142a1328061a3212130321071ba2186b17561a4a382a142a13221307120321071bab186218661a4a382a142a13221303210218661a4a382a13221303210a3822130321021866184a16484a261822130321082b621864276618484a2846086a770b674a6a276b06565b284a2a8b7a6b782b7b276))).map Grid.toRows)
private def box22006_12_gram19_run0 : Option (Grid 12) := box22006_12_gram19_run0Rows.map Grid.ofRows
private theorem box22006_12_gram19_run0_eq : (box22006_12_gram15_right.bind (run row22006Orientation.signs 32 0x84bab4a780a72186427661a4a064b4607420a187b086607270424031432121307120321071bab1862186b17561a443a2a382a142a1322130321071bab1862186b17561a4a382a142a1328061a3212130321071ba2186b17561a4a382a142a13221307120321071bab186218661a4a382a142a13221303210218661a4a382a13221303210a3822130321021866184a16484a261822130321082b621864276618484a2846086a770b674a6a276b06565b284a2a8b7a6b782b7b276)) = box22006_12_gram19_run0 := by decide +kernel

private def box22006_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram19_run0.bind (run row22006Orientation.signs 32 0x84bab4a780a72186427661a4a064b4607420a187b086607270424031432121307120321071bab1862186b17561a443a2a382a142a1322130321071bab1862186b17561a4a382a142a1328061a3212130321071ba2186b17561a4a382a142a13221307120321071bab186218661a4a382a142a132213032102186))).map Grid.toRows)
private def box22006_12_gram19_run32 : Option (Grid 12) := box22006_12_gram19_run32Rows.map Grid.ofRows
private theorem box22006_12_gram19_run32_eq : (box22006_12_gram19_run0.bind (run row22006Orientation.signs 32 0x84bab4a780a72186427661a4a064b4607420a187b086607270424031432121307120321071bab1862186b17561a443a2a382a142a1322130321071bab1862186b17561a4a382a142a1328061a3212130321071ba2186b17561a4a382a142a13221307120321071bab186218661a4a382a142a132213032102186)) = box22006_12_gram19_run32 := by decide +kernel

private def box22006_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram19_run32.bind (run row22006Orientation.signs 29 0x84bab4a780a72186427661a4a064b4607420a187b086607270424031432121307120321071bab1862186b17561a443a2a382a142a13221303210))).map Grid.toRows)
private def box22006_12_gram19_run64 : Option (Grid 12) := box22006_12_gram19_run64Rows.map Grid.ofRows
private theorem box22006_12_gram19_run64_eq : (box22006_12_gram19_run32.bind (run row22006Orientation.signs 29 0x84bab4a780a72186427661a4a064b4607420a187b086607270424031432121307120321071bab1862186b17561a443a2a382a142a13221303210)) = box22006_12_gram19_run64 := by decide +kernel

private theorem box22006_12_gram19_run : box22006_12_gram15_right.bind (run row22006Orientation.signs 93 0x84bab4a780a72186427661a4a064b4607420a187b086607270424031432121307120321071bab1862186b17561a443a2a382a142a1322130321071bab1862186b17561a4a382a142a1328061a3212130321071ba2186b17561a4a382a142a13221307120321071bab186218661a4a382a142a13221303210218661a4a382a13221303210a3822130321021866184a16484a261822130321082b621864276618484a2846086a770b674a6a276b06565b284a2a8b7a6b782b7b276) = box22006_12_gram19_run64 :=
  run_from_eq row22006Orientation.signs 32 61 0x84bab4a780a72186427661a4a064b4607420a187b086607270424031432121307120321071bab1862186b17561a443a2a382a142a1322130321071bab1862186b17561a4a382a142a1328061a3212130321071ba2186b17561a4a382a142a13221307120321071bab186218661a4a382a142a13221303210218661a4a382a13221303210a3822130321021866184a16484a261822130321082b621864276618484a2846086a770b674a6a276b06565b284a2a8b7a6b782b7b276 box22006_12_gram19_run0_eq (run_from_eq row22006Orientation.signs 32 29 0x84bab4a780a72186427661a4a064b4607420a187b086607270424031432121307120321071bab1862186b17561a443a2a382a142a1322130321071bab1862186b17561a4a382a142a1328061a3212130321071ba2186b17561a4a382a142a13221307120321071bab186218661a4a382a142a132213032102186 box22006_12_gram19_run32_eq (box22006_12_gram19_run64_eq))

private def box22006_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram19_run64 0 0 6 11 (53920377812160) false).map Grid.toRows)
private def box22006_12_gram19_left : Option (Grid 12) := box22006_12_gram19_leftRows.map Grid.ofRows
private theorem box22006_12_gram19_left_eq : splitChild? row22006Orientation.signs box22006_12_gram19_run64 0 0 6 11 (53920377812160) false = box22006_12_gram19_left := by decide +kernel

private def box22006_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram19_run64 0 0 6 11 (53920377812160) true).map Grid.toRows)
private def box22006_12_gram19_right : Option (Grid 12) := box22006_12_gram19_rightRows.map Grid.ofRows
private theorem box22006_12_gram19_right_eq : splitChild? row22006Orientation.signs box22006_12_gram19_run64 0 0 6 11 (53920377812160) true = box22006_12_gram19_right := by decide +kernel

private def box22006_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram19_left.bind (run row22006Orientation.signs 8 0x84324281824184214321823021303210))).map Grid.toRows)
private def box22006_12_gram20_run0 : Option (Grid 12) := box22006_12_gram20_run0Rows.map Grid.ofRows
private theorem box22006_12_gram20_run0_eq : (box22006_12_gram19_left.bind (run row22006Orientation.signs 8 0x84324281824184214321823021303210)) = box22006_12_gram20_run0 := by decide +kernel

private theorem box22006_12_gram20_run : box22006_12_gram19_left.bind (run row22006Orientation.signs 8 0x84324281824184214321823021303210) = box22006_12_gram20_run0 :=
  box22006_12_gram20_run0_eq

def box22006_12_gram20 : Tree 12 := .close 8 0x84324281824184214321823021303210
private theorem box22006_12_gram20_checked : box22006_12_gram20.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram20_run (by decide +kernel)

private def box22006_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram19_right.bind (run row22006Orientation.signs 8 0x84324281824184214321823021303210))).map Grid.toRows)
private def box22006_12_gram21_run0 : Option (Grid 12) := box22006_12_gram21_run0Rows.map Grid.ofRows
private theorem box22006_12_gram21_run0_eq : (box22006_12_gram19_right.bind (run row22006Orientation.signs 8 0x84324281824184214321823021303210)) = box22006_12_gram21_run0 := by decide +kernel

private theorem box22006_12_gram21_run : box22006_12_gram19_right.bind (run row22006Orientation.signs 8 0x84324281824184214321823021303210) = box22006_12_gram21_run0 :=
  box22006_12_gram21_run0_eq

def box22006_12_gram21 : Tree 12 := .close 8 0x84324281824184214321823021303210
private theorem box22006_12_gram21_checked : box22006_12_gram21.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram21_run (by decide +kernel)

def box22006_12_gram19 : Tree 12 := .split 93 0x84bab4a780a72186427661a4a064b4607420a187b086607270424031432121307120321071bab1862186b17561a443a2a382a142a1322130321071bab1862186b17561a4a382a142a1328061a3212130321071ba2186b17561a4a382a142a13221307120321071bab186218661a4a382a142a13221303210218661a4a382a13221303210a3822130321021866184a16484a261822130321082b621864276618484a2846086a770b674a6a276b06565b284a2a8b7a6b782b7b276 6 11 (53920377812160) box22006_12_gram20 box22006_12_gram21
private theorem box22006_12_gram19_checked : box22006_12_gram19.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram19_run box22006_12_gram19_left_eq box22006_12_gram19_right_eq box22006_12_gram20_checked box22006_12_gram21_checked

def box22006_12_gram15 : Tree 12 := .split 2 0xa09770b6 7 11 (-82548382691981) box22006_12_gram16 box22006_12_gram19
private theorem box22006_12_gram15_checked : box22006_12_gram15.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram15_run box22006_12_gram15_left_eq box22006_12_gram15_right_eq box22006_12_gram16_checked box22006_12_gram19_checked

def box22006_12_gram11 : Tree 12 := .split 6 0xb062b052a6b8a8b786b7b276 6 11 (45539705961010) box22006_12_gram12 box22006_12_gram15
private theorem box22006_12_gram11_checked : box22006_12_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram11_run box22006_12_gram11_left_eq box22006_12_gram11_right_eq box22006_12_gram12_checked box22006_12_gram15_checked

def box22006_12_gram5 : Tree 12 := .split 0 0x0 7 11 (-93302386778635) box22006_12_gram6 box22006_12_gram11
theorem box22006_12_gram5_checked : box22006_12_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram5_run box22006_12_gram5_left_eq box22006_12_gram5_right_eq box22006_12_gram6_checked box22006_12_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
