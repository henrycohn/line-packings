module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box8434_8_start : Option (Grid 12) := box8434_8_startRows.map Grid.ofRows
private theorem box8434_8_start_eq : (some (angleStart row8434Pattern row8434Cuts (206743370393976, 207112806300908))) = box8434_8_start := by decide +kernel

private def box8434_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_start.bind (run row8434Orientation.signs 18 0x213032102130321040312130321071434371213054b9648787a6b49576849874b3748174))).map Grid.toRows)
private def box8434_8_gram0_run0 : Option (Grid 12) := box8434_8_gram0_run0Rows.map Grid.ofRows
private theorem box8434_8_gram0_run0_eq : (box8434_8_start.bind (run row8434Orientation.signs 18 0x213032102130321040312130321071434371213054b9648787a6b49576849874b3748174)) = box8434_8_gram0_run0 := by decide +kernel

private theorem box8434_8_gram0_run : box8434_8_start.bind (run row8434Orientation.signs 18 0x213032102130321040312130321071434371213054b9648787a6b49576849874b3748174) = box8434_8_gram0_run0 :=
  box8434_8_gram0_run0_eq

private def box8434_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram0_run0 0 0 1 8 (134559762537680) false).map Grid.toRows)
private def box8434_8_gram0_left : Option (Grid 12) := box8434_8_gram0_leftRows.map Grid.ofRows
private theorem box8434_8_gram0_left_eq : splitChild? row8434Orientation.signs box8434_8_gram0_run0 0 0 1 8 (134559762537680) false = box8434_8_gram0_left := by decide +kernel

private def box8434_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram0_run0 0 0 1 8 (134559762537680) true).map Grid.toRows)
private def box8434_8_gram0_right : Option (Grid 12) := box8434_8_gram0_rightRows.map Grid.ofRows
private theorem box8434_8_gram0_right_eq : splitChild? row8434Orientation.signs box8434_8_gram0_run0 0 0 1 8 (134559762537680) true = box8434_8_gram0_right := by decide +kernel

private def box8434_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184))).map Grid.toRows)
private def box8434_8_gram1_run0 : Option (Grid 12) := box8434_8_gram1_run0Rows.map Grid.ofRows
private theorem box8434_8_gram1_run0_eq : (box8434_8_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184)) = box8434_8_gram1_run0 := by decide +kernel

private theorem box8434_8_gram1_run : box8434_8_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184) = box8434_8_gram1_run0 :=
  box8434_8_gram1_run0_eq

private def box8434_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram1_run0 0 0 1 7 (65784799815648) false).map Grid.toRows)
private def box8434_8_gram1_left : Option (Grid 12) := box8434_8_gram1_leftRows.map Grid.ofRows
private theorem box8434_8_gram1_left_eq : splitChild? row8434Orientation.signs box8434_8_gram1_run0 0 0 1 7 (65784799815648) false = box8434_8_gram1_left := by decide +kernel

private def box8434_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram1_run0 0 0 1 7 (65784799815648) true).map Grid.toRows)
private def box8434_8_gram1_right : Option (Grid 12) := box8434_8_gram1_rightRows.map Grid.ofRows
private theorem box8434_8_gram1_right_eq : splitChild? row8434Orientation.signs box8434_8_gram1_run0 0 0 1 7 (65784799815648) true = box8434_8_gram1_right := by decide +kernel

private def box8434_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram1_left.bind (run row8434Orientation.signs 6 0xa041904191a4a17440717031))).map Grid.toRows)
private def box8434_8_gram2_run0 : Option (Grid 12) := box8434_8_gram2_run0Rows.map Grid.ofRows
private theorem box8434_8_gram2_run0_eq : (box8434_8_gram1_left.bind (run row8434Orientation.signs 6 0xa041904191a4a17440717031)) = box8434_8_gram2_run0 := by decide +kernel

private theorem box8434_8_gram2_run : box8434_8_gram1_left.bind (run row8434Orientation.signs 6 0xa041904191a4a17440717031) = box8434_8_gram2_run0 :=
  box8434_8_gram2_run0_eq

private def box8434_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram2_run0 0 0 1 8 (98283240656066) false).map Grid.toRows)
private def box8434_8_gram2_left : Option (Grid 12) := box8434_8_gram2_leftRows.map Grid.ofRows
private theorem box8434_8_gram2_left_eq : splitChild? row8434Orientation.signs box8434_8_gram2_run0 0 0 1 8 (98283240656066) false = box8434_8_gram2_left := by decide +kernel

private def box8434_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram2_run0 0 0 1 8 (98283240656066) true).map Grid.toRows)
private def box8434_8_gram2_right : Option (Grid 12) := box8434_8_gram2_rightRows.map Grid.ofRows
private theorem box8434_8_gram2_right_eq : splitChild? row8434Orientation.signs box8434_8_gram2_run0 0 0 1 8 (98283240656066) true = box8434_8_gram2_right := by decide +kernel

private def box8434_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram2_left.bind (run row8434Orientation.signs 13 0x7296769460747691649176a864a872a861a8a894984187418041))).map Grid.toRows)
private def box8434_8_gram3_run0 : Option (Grid 12) := box8434_8_gram3_run0Rows.map Grid.ofRows
private theorem box8434_8_gram3_run0_eq : (box8434_8_gram2_left.bind (run row8434Orientation.signs 13 0x7296769460747691649176a864a872a861a8a894984187418041)) = box8434_8_gram3_run0 := by decide +kernel

private theorem box8434_8_gram3_run : box8434_8_gram2_left.bind (run row8434Orientation.signs 13 0x7296769460747691649176a864a872a861a8a894984187418041) = box8434_8_gram3_run0 :=
  box8434_8_gram3_run0_eq

private def box8434_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram3_run0 0 0 1 7 (44007917106870) false).map Grid.toRows)
private def box8434_8_gram3_left : Option (Grid 12) := box8434_8_gram3_leftRows.map Grid.ofRows
private theorem box8434_8_gram3_left_eq : splitChild? row8434Orientation.signs box8434_8_gram3_run0 0 0 1 7 (44007917106870) false = box8434_8_gram3_left := by decide +kernel

private def box8434_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram3_run0 0 0 1 7 (44007917106870) true).map Grid.toRows)
private def box8434_8_gram3_right : Option (Grid 12) := box8434_8_gram3_rightRows.map Grid.ofRows
private theorem box8434_8_gram3_right_eq : splitChild? row8434Orientation.signs box8434_8_gram3_run0 0 0 1 7 (44007917106870) true = box8434_8_gram3_right := by decide +kernel

private def box8434_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram3_left.bind (run row8434Orientation.signs 29 0x915251a02130321021989286506265918291a081617060a882968096928691a451a49874a174a074907470434371827180716071407187417031))).map Grid.toRows)
private def box8434_8_gram4_run0 : Option (Grid 12) := box8434_8_gram4_run0Rows.map Grid.ofRows
private theorem box8434_8_gram4_run0_eq : (box8434_8_gram3_left.bind (run row8434Orientation.signs 29 0x915251a02130321021989286506265918291a081617060a882968096928691a451a49874a174a074907470434371827180716071407187417031)) = box8434_8_gram4_run0 := by decide +kernel

private theorem box8434_8_gram4_run : box8434_8_gram3_left.bind (run row8434Orientation.signs 29 0x915251a02130321021989286506265918291a081617060a882968096928691a451a49874a174a074907470434371827180716071407187417031) = box8434_8_gram4_run0 :=
  box8434_8_gram4_run0_eq

def box8434_8_gram4 : Tree 12 := .close 29 0x915251a02130321021989286506265918291a081617060a882968096928691a451a49874a174a074907470434371827180716071407187417031
private theorem box8434_8_gram4_checked : box8434_8_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_8_gram4_run (by decide +kernel)

private def box8434_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram3_right.bind (run row8434Orientation.signs 8 0x90869874907480716071407187417031))).map Grid.toRows)
private def box8434_8_gram5_run0 : Option (Grid 12) := box8434_8_gram5_run0Rows.map Grid.ofRows
private theorem box8434_8_gram5_run0_eq : (box8434_8_gram3_right.bind (run row8434Orientation.signs 8 0x90869874907480716071407187417031)) = box8434_8_gram5_run0 := by decide +kernel

private theorem box8434_8_gram5_run : box8434_8_gram3_right.bind (run row8434Orientation.signs 8 0x90869874907480716071407187417031) = box8434_8_gram5_run0 :=
  box8434_8_gram5_run0_eq

def box8434_8_gram5 : Tree 12 := .close 8 0x90869874907480716071407187417031
private theorem box8434_8_gram5_checked : box8434_8_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_8_gram5_run (by decide +kernel)

def box8434_8_gram3 : Tree 12 := .split 13 0x7296769460747691649176a864a872a861a8a894984187418041 1 7 (44007917106870) box8434_8_gram4 box8434_8_gram5
private theorem box8434_8_gram3_checked : box8434_8_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_8_gram3_run box8434_8_gram3_left_eq box8434_8_gram3_right_eq box8434_8_gram4_checked box8434_8_gram5_checked

private def box8434_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841))).map Grid.toRows)
private def box8434_8_gram6_run0 : Option (Grid 12) := box8434_8_gram6_run0Rows.map Grid.ofRows
private theorem box8434_8_gram6_run0_eq : (box8434_8_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841)) = box8434_8_gram6_run0 := by decide +kernel

private theorem box8434_8_gram6_run : box8434_8_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841) = box8434_8_gram6_run0 :=
  box8434_8_gram6_run0_eq

private def box8434_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram6_run0 0 0 1 7 (44007917106870) false).map Grid.toRows)
private def box8434_8_gram6_left : Option (Grid 12) := box8434_8_gram6_leftRows.map Grid.ofRows
private theorem box8434_8_gram6_left_eq : splitChild? row8434Orientation.signs box8434_8_gram6_run0 0 0 1 7 (44007917106870) false = box8434_8_gram6_left := by decide +kernel

private def box8434_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram6_run0 0 0 1 7 (44007917106870) true).map Grid.toRows)
private def box8434_8_gram6_right : Option (Grid 12) := box8434_8_gram6_rightRows.map Grid.ofRows
private theorem box8434_8_gram6_right_eq : splitChild? row8434Orientation.signs box8434_8_gram6_run0 0 0 1 7 (44007917106870) true = box8434_8_gram6_right := by decide +kernel

private def box8434_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram6_left.bind (run row8434Orientation.signs 32 0x50744053506260526591607151a061707540534053b754a7b395a074507470545062605275405340652065a754a7507454a350627691607161707540534053b765a754a750627691659160716170754053205062769165916071617061a87691617091a451a4a8949874b3749374a1747043769143716071407187417031))).map Grid.toRows)
private def box8434_8_gram7_run0 : Option (Grid 12) := box8434_8_gram7_run0Rows.map Grid.ofRows
private theorem box8434_8_gram7_run0_eq : (box8434_8_gram6_left.bind (run row8434Orientation.signs 32 0x50744053506260526591607151a061707540534053b754a7b395a074507470545062605275405340652065a754a7507454a350627691607161707540534053b765a754a750627691659160716170754053205062769165916071617061a87691617091a451a4a8949874b3749374a1747043769143716071407187417031)) = box8434_8_gram7_run0 := by decide +kernel

private def box8434_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram7_run0.bind (run row8434Orientation.signs 31 0x50744053506260526591607151a061707540534053b754a7b395a074507470545062605275405340652065a754a7507454a3506276916071617075405340))).map Grid.toRows)
private def box8434_8_gram7_run32 : Option (Grid 12) := box8434_8_gram7_run32Rows.map Grid.ofRows
private theorem box8434_8_gram7_run32_eq : (box8434_8_gram7_run0.bind (run row8434Orientation.signs 31 0x50744053506260526591607151a061707540534053b754a7b395a074507470545062605275405340652065a754a7507454a3506276916071617075405340)) = box8434_8_gram7_run32 := by decide +kernel

private theorem box8434_8_gram7_run : box8434_8_gram6_left.bind (run row8434Orientation.signs 63 0x50744053506260526591607151a061707540534053b754a7b395a074507470545062605275405340652065a754a7507454a350627691607161707540534053b765a754a750627691659160716170754053205062769165916071617061a87691617091a451a4a8949874b3749374a1747043769143716071407187417031) = box8434_8_gram7_run32 :=
  run_from_eq row8434Orientation.signs 32 31 0x50744053506260526591607151a061707540534053b754a7b395a074507470545062605275405340652065a754a7507454a350627691607161707540534053b765a754a750627691659160716170754053205062769165916071617061a87691617091a451a4a8949874b3749374a1747043769143716071407187417031 box8434_8_gram7_run0_eq (box8434_8_gram7_run32_eq)

def box8434_8_gram7 : Tree 12 := .close 63 0x50744053506260526591607151a061707540534053b754a7b395a074507470545062605275405340652065a754a7507454a350627691607161707540534053b765a754a750627691659160716170754053205062769165916071617061a87691617091a451a4a8949874b3749374a1747043769143716071407187417031
private theorem box8434_8_gram7_checked : box8434_8_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box8434_8_gram7_run (by decide +kernel)

private def box8434_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram6_right.bind (run row8434Orientation.signs 25 0x54a0547075405062605250a16591607151a0617061a860a891a451a4a8949874a174a0745074506280716071407187417031))).map Grid.toRows)
private def box8434_8_gram8_run0 : Option (Grid 12) := box8434_8_gram8_run0Rows.map Grid.ofRows
private theorem box8434_8_gram8_run0_eq : (box8434_8_gram6_right.bind (run row8434Orientation.signs 25 0x54a0547075405062605250a16591607151a0617061a860a891a451a4a8949874a174a0745074506280716071407187417031)) = box8434_8_gram8_run0 := by decide +kernel

private theorem box8434_8_gram8_run : box8434_8_gram6_right.bind (run row8434Orientation.signs 25 0x54a0547075405062605250a16591607151a0617061a860a891a451a4a8949874a174a0745074506280716071407187417031) = box8434_8_gram8_run0 :=
  box8434_8_gram8_run0_eq

def box8434_8_gram8 : Tree 12 := .close 25 0x54a0547075405062605250a16591607151a0617061a860a891a451a4a8949874a174a0745074506280716071407187417031
private theorem box8434_8_gram8_checked : box8434_8_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_8_gram8_run (by decide +kernel)

def box8434_8_gram6 : Tree 12 := .split 4 0x769161a8a8949841 1 7 (44007917106870) box8434_8_gram7 box8434_8_gram8
private theorem box8434_8_gram6_checked : box8434_8_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_8_gram6_run box8434_8_gram6_left_eq box8434_8_gram6_right_eq box8434_8_gram7_checked box8434_8_gram8_checked

def box8434_8_gram2 : Tree 12 := .split 6 0xa041904191a4a17440717031 1 8 (98283240656066) box8434_8_gram3 box8434_8_gram6
private theorem box8434_8_gram2_checked : box8434_8_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_8_gram2_run box8434_8_gram2_left_eq box8434_8_gram2_right_eq box8434_8_gram3_checked box8434_8_gram6_checked

private def box8434_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram1_right.bind (run row8434Orientation.signs 12 0xa894714398a143719041a17491748174a073714343717031))).map Grid.toRows)
private def box8434_8_gram9_run0 : Option (Grid 12) := box8434_8_gram9_run0Rows.map Grid.ofRows
private theorem box8434_8_gram9_run0_eq : (box8434_8_gram1_right.bind (run row8434Orientation.signs 12 0xa894714398a143719041a17491748174a073714343717031)) = box8434_8_gram9_run0 := by decide +kernel

private theorem box8434_8_gram9_run : box8434_8_gram1_right.bind (run row8434Orientation.signs 12 0xa894714398a143719041a17491748174a073714343717031) = box8434_8_gram9_run0 :=
  box8434_8_gram9_run0_eq

private def box8434_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram9_run0 0 0 1 8 (112710846540495) false).map Grid.toRows)
private def box8434_8_gram9_left : Option (Grid 12) := box8434_8_gram9_leftRows.map Grid.ofRows
private theorem box8434_8_gram9_left_eq : splitChild? row8434Orientation.signs box8434_8_gram9_run0 0 0 1 8 (112710846540495) false = box8434_8_gram9_left := by decide +kernel

private def box8434_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram9_run0 0 0 1 8 (112710846540495) true).map Grid.toRows)
private def box8434_8_gram9_right : Option (Grid 12) := box8434_8_gram9_rightRows.map Grid.ofRows
private theorem box8434_8_gram9_right_eq : splitChild? row8434Orientation.signs box8434_8_gram9_run0 0 0 1 8 (112710846540495) true = box8434_8_gram9_right := by decide +kernel

private def box8434_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram9_left.bind (run row8434Orientation.signs 19 0x9210219892869086987482919071807160718741703161a88296928691a4a184718498748741))).map Grid.toRows)
private def box8434_8_gram10_run0 : Option (Grid 12) := box8434_8_gram10_run0Rows.map Grid.ofRows
private theorem box8434_8_gram10_run0_eq : (box8434_8_gram9_left.bind (run row8434Orientation.signs 19 0x9210219892869086987482919071807160718741703161a88296928691a4a184718498748741)) = box8434_8_gram10_run0 := by decide +kernel

private theorem box8434_8_gram10_run : box8434_8_gram9_left.bind (run row8434Orientation.signs 19 0x9210219892869086987482919071807160718741703161a88296928691a4a184718498748741) = box8434_8_gram10_run0 :=
  box8434_8_gram10_run0_eq

def box8434_8_gram10 : Tree 12 := .close 19 0x9210219892869086987482919071807160718741703161a88296928691a4a184718498748741
private theorem box8434_8_gram10_checked : box8434_8_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box8434_8_gram10_run (by decide +kernel)

private def box8434_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram9_right.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_8_gram11_run0 : Option (Grid 12) := box8434_8_gram11_run0Rows.map Grid.ofRows
private theorem box8434_8_gram11_run0_eq : (box8434_8_gram9_right.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_8_gram11_run0 := by decide +kernel

private theorem box8434_8_gram11_run : box8434_8_gram9_right.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_8_gram11_run0 :=
  box8434_8_gram11_run0_eq

private def box8434_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram11_run0 0 0 1 7 (85037072633173) false).map Grid.toRows)
private def box8434_8_gram11_left : Option (Grid 12) := box8434_8_gram11_leftRows.map Grid.ofRows
private theorem box8434_8_gram11_left_eq : splitChild? row8434Orientation.signs box8434_8_gram11_run0 0 0 1 7 (85037072633173) false = box8434_8_gram11_left := by decide +kernel

private def box8434_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram11_run0 0 0 1 7 (85037072633173) true).map Grid.toRows)
private def box8434_8_gram11_right : Option (Grid 12) := box8434_8_gram11_rightRows.map Grid.ofRows
private theorem box8434_8_gram11_right_eq : splitChild? row8434Orientation.signs box8434_8_gram11_run0 0 0 1 7 (85037072633173) true = box8434_8_gram11_right := by decide +kernel

private def box8434_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram11_left.bind (run row8434Orientation.signs 20 0x60526591509151a061a860a891a451a4a8949874a174a07490745074506280716071407187417031))).map Grid.toRows)
private def box8434_8_gram12_run0 : Option (Grid 12) := box8434_8_gram12_run0Rows.map Grid.ofRows
private theorem box8434_8_gram12_run0_eq : (box8434_8_gram11_left.bind (run row8434Orientation.signs 20 0x60526591509151a061a860a891a451a4a8949874a174a07490745074506280716071407187417031)) = box8434_8_gram12_run0 := by decide +kernel

private theorem box8434_8_gram12_run : box8434_8_gram11_left.bind (run row8434Orientation.signs 20 0x60526591509151a061a860a891a451a4a8949874a174a07490745074506280716071407187417031) = box8434_8_gram12_run0 :=
  box8434_8_gram12_run0_eq

def box8434_8_gram12 : Tree 12 := .close 20 0x60526591509151a061a860a891a451a4a8949874a174a07490745074506280716071407187417031
private theorem box8434_8_gram12_checked : box8434_8_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_8_gram12_run (by decide +kernel)

private def box8434_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram11_right.bind (run row8434Orientation.signs 22 0x605265916091509190716071703151a061a8a09791a451a4a8949874a174a074714343719071407187417031))).map Grid.toRows)
private def box8434_8_gram13_run0 : Option (Grid 12) := box8434_8_gram13_run0Rows.map Grid.ofRows
private theorem box8434_8_gram13_run0_eq : (box8434_8_gram11_right.bind (run row8434Orientation.signs 22 0x605265916091509190716071703151a061a8a09791a451a4a8949874a174a074714343719071407187417031)) = box8434_8_gram13_run0 := by decide +kernel

private theorem box8434_8_gram13_run : box8434_8_gram11_right.bind (run row8434Orientation.signs 22 0x605265916091509190716071703151a061a8a09791a451a4a8949874a174a074714343719071407187417031) = box8434_8_gram13_run0 :=
  box8434_8_gram13_run0_eq

def box8434_8_gram13 : Tree 12 := .close 22 0x605265916091509190716071703151a061a8a09791a451a4a8949874a174a074714343719071407187417031
private theorem box8434_8_gram13_checked : box8434_8_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_8_gram13_run (by decide +kernel)

def box8434_8_gram11 : Tree 12 := .split 2 0x769161a8 1 7 (85037072633173) box8434_8_gram12 box8434_8_gram13
private theorem box8434_8_gram11_checked : box8434_8_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box8434_8_gram11_run box8434_8_gram11_left_eq box8434_8_gram11_right_eq box8434_8_gram12_checked box8434_8_gram13_checked

def box8434_8_gram9 : Tree 12 := .split 12 0xa894714398a143719041a17491748174a073714343717031 1 8 (112710846540495) box8434_8_gram10 box8434_8_gram11
private theorem box8434_8_gram9_checked : box8434_8_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_8_gram9_run box8434_8_gram9_left_eq box8434_8_gram9_right_eq box8434_8_gram10_checked box8434_8_gram11_checked

def box8434_8_gram1 : Tree 12 := .split 2 0xa1846184 1 7 (65784799815648) box8434_8_gram2 box8434_8_gram9
private theorem box8434_8_gram1_checked : box8434_8_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_8_gram1_run box8434_8_gram1_left_eq box8434_8_gram1_right_eq box8434_8_gram2_checked box8434_8_gram9_checked

private def box8434_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184))).map Grid.toRows)
private def box8434_8_gram14_run0 : Option (Grid 12) := box8434_8_gram14_run0Rows.map Grid.ofRows
private theorem box8434_8_gram14_run0_eq : (box8434_8_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184)) = box8434_8_gram14_run0 := by decide +kernel

private theorem box8434_8_gram14_run : box8434_8_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184) = box8434_8_gram14_run0 :=
  box8434_8_gram14_run0_eq

private def box8434_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram14_run0 0 0 1 7 (68785793450538) false).map Grid.toRows)
private def box8434_8_gram14_left : Option (Grid 12) := box8434_8_gram14_leftRows.map Grid.ofRows
private theorem box8434_8_gram14_left_eq : splitChild? row8434Orientation.signs box8434_8_gram14_run0 0 0 1 7 (68785793450538) false = box8434_8_gram14_left := by decide +kernel

private def box8434_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram14_run0 0 0 1 7 (68785793450538) true).map Grid.toRows)
private def box8434_8_gram14_right : Option (Grid 12) := box8434_8_gram14_rightRows.map Grid.ofRows
private theorem box8434_8_gram14_right_eq : splitChild? row8434Orientation.signs box8434_8_gram14_run0 0 0 1 7 (68785793450538) true = box8434_8_gram14_right := by decide +kernel

private def box8434_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram14_left.bind (run row8434Orientation.signs 7 0xa04161a991a4a1749041a1979174))).map Grid.toRows)
private def box8434_8_gram15_run0 : Option (Grid 12) := box8434_8_gram15_run0Rows.map Grid.ofRows
private theorem box8434_8_gram15_run0_eq : (box8434_8_gram14_left.bind (run row8434Orientation.signs 7 0xa04161a991a4a1749041a1979174)) = box8434_8_gram15_run0 := by decide +kernel

private theorem box8434_8_gram15_run : box8434_8_gram14_left.bind (run row8434Orientation.signs 7 0xa04161a991a4a1749041a1979174) = box8434_8_gram15_run0 :=
  box8434_8_gram15_run0_eq

private def box8434_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram15_run0 0 0 1 8 (170836284419294) false).map Grid.toRows)
private def box8434_8_gram15_left : Option (Grid 12) := box8434_8_gram15_leftRows.map Grid.ofRows
private theorem box8434_8_gram15_left_eq : splitChild? row8434Orientation.signs box8434_8_gram15_run0 0 0 1 8 (170836284419294) false = box8434_8_gram15_left := by decide +kernel

private def box8434_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram15_run0 0 0 1 8 (170836284419294) true).map Grid.toRows)
private def box8434_8_gram15_right : Option (Grid 12) := box8434_8_gram15_rightRows.map Grid.ofRows
private theorem box8434_8_gram15_right_eq : splitChild? row8434Orientation.signs box8434_8_gram15_run0 0 0 1 8 (170836284419294) true = box8434_8_gram15_right := by decide +kernel

private theorem box8434_8_gram16_run : box8434_8_gram15_left.bind (run row8434Orientation.signs 0 0x0) = box8434_8_gram15_left :=
  run_from_zero row8434Orientation.signs 0 box8434_8_gram15_left

private def box8434_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram15_left 0 0 1 7 (45508413924315) false).map Grid.toRows)
private def box8434_8_gram16_left : Option (Grid 12) := box8434_8_gram16_leftRows.map Grid.ofRows
private theorem box8434_8_gram16_left_eq : splitChild? row8434Orientation.signs box8434_8_gram15_left 0 0 1 7 (45508413924315) false = box8434_8_gram16_left := by decide +kernel

private def box8434_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram15_left 0 0 1 7 (45508413924315) true).map Grid.toRows)
private def box8434_8_gram16_right : Option (Grid 12) := box8434_8_gram16_rightRows.map Grid.ofRows
private theorem box8434_8_gram16_right_eq : splitChild? row8434Orientation.signs box8434_8_gram15_left 0 0 1 7 (45508413924315) true = box8434_8_gram16_right := by decide +kernel

private def box8434_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram16_left.bind (run row8434Orientation.signs 11 0xb174a074b48791a451a4a17470434371407187417031))).map Grid.toRows)
private def box8434_8_gram17_run0 : Option (Grid 12) := box8434_8_gram17_run0Rows.map Grid.ofRows
private theorem box8434_8_gram17_run0_eq : (box8434_8_gram16_left.bind (run row8434Orientation.signs 11 0xb174a074b48791a451a4a17470434371407187417031)) = box8434_8_gram17_run0 := by decide +kernel

private theorem box8434_8_gram17_run : box8434_8_gram16_left.bind (run row8434Orientation.signs 11 0xb174a074b48791a451a4a17470434371407187417031) = box8434_8_gram17_run0 :=
  box8434_8_gram17_run0_eq

private def box8434_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram17_run0 0 0 1 8 (152698023478487) false).map Grid.toRows)
private def box8434_8_gram17_left : Option (Grid 12) := box8434_8_gram17_leftRows.map Grid.ofRows
private theorem box8434_8_gram17_left_eq : splitChild? row8434Orientation.signs box8434_8_gram17_run0 0 0 1 8 (152698023478487) false = box8434_8_gram17_left := by decide +kernel

private def box8434_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram17_run0 0 0 1 8 (152698023478487) true).map Grid.toRows)
private def box8434_8_gram17_right : Option (Grid 12) := box8434_8_gram17_rightRows.map Grid.ofRows
private theorem box8434_8_gram17_right_eq : splitChild? row8434Orientation.signs box8434_8_gram17_run0 0 0 1 8 (152698023478487) true = box8434_8_gram17_right := by decide +kernel

private def box8434_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram17_left.bind (run row8434Orientation.signs 23 0x70b880b7b0a5ba745062605250a1ba916591b481b971b0716071b04151b9b187b174769161a8b4878071a8418741))).map Grid.toRows)
private def box8434_8_gram18_run0 : Option (Grid 12) := box8434_8_gram18_run0Rows.map Grid.ofRows
private theorem box8434_8_gram18_run0_eq : (box8434_8_gram17_left.bind (run row8434Orientation.signs 23 0x70b880b7b0a5ba745062605250a1ba916591b481b971b0716071b04151b9b187b174769161a8b4878071a8418741)) = box8434_8_gram18_run0 := by decide +kernel

private theorem box8434_8_gram18_run : box8434_8_gram17_left.bind (run row8434Orientation.signs 23 0x70b880b7b0a5ba745062605250a1ba916591b481b971b0716071b04151b9b187b174769161a8b4878071a8418741) = box8434_8_gram18_run0 :=
  box8434_8_gram18_run0_eq

def box8434_8_gram18 : Tree 12 := .close 23 0x70b880b7b0a5ba745062605250a1ba916591b481b971b0716071b04151b9b187b174769161a8b4878071a8418741
private theorem box8434_8_gram18_checked : box8434_8_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box8434_8_gram18_run (by decide +kernel)

private def box8434_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram17_right.bind (run row8434Orientation.signs 5 0xb184b471b187b1848741))).map Grid.toRows)
private def box8434_8_gram19_run0 : Option (Grid 12) := box8434_8_gram19_run0Rows.map Grid.ofRows
private theorem box8434_8_gram19_run0_eq : (box8434_8_gram17_right.bind (run row8434Orientation.signs 5 0xb184b471b187b1848741)) = box8434_8_gram19_run0 := by decide +kernel

private theorem box8434_8_gram19_run : box8434_8_gram17_right.bind (run row8434Orientation.signs 5 0xb184b471b187b1848741) = box8434_8_gram19_run0 :=
  box8434_8_gram19_run0_eq

def box8434_8_gram19 : Tree 12 := .close 5 0xb184b471b187b1848741
private theorem box8434_8_gram19_checked : box8434_8_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box8434_8_gram19_run (by decide +kernel)

def box8434_8_gram17 : Tree 12 := .split 11 0xb174a074b48791a451a4a17470434371407187417031 1 8 (152698023478487) box8434_8_gram18 box8434_8_gram19
private theorem box8434_8_gram17_checked : box8434_8_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box8434_8_gram17_run box8434_8_gram17_left_eq box8434_8_gram17_right_eq box8434_8_gram18_checked box8434_8_gram19_checked

private def box8434_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram16_right.bind (run row8434Orientation.signs 32 0x7054506260526591607154a051a061707540506250a176916591607151a06170506250a176916071617061a876916071a84161a891a451a4a174a07440717031))).map Grid.toRows)
private def box8434_8_gram20_run0 : Option (Grid 12) := box8434_8_gram20_run0Rows.map Grid.ofRows
private theorem box8434_8_gram20_run0_eq : (box8434_8_gram16_right.bind (run row8434Orientation.signs 32 0x7054506260526591607154a051a061707540506250a176916591607151a06170506250a176916071617061a876916071a84161a891a451a4a174a07440717031)) = box8434_8_gram20_run0 := by decide +kernel

private theorem box8434_8_gram20_run : box8434_8_gram16_right.bind (run row8434Orientation.signs 32 0x7054506260526591607154a051a061707540506250a176916591607151a06170506250a176916071617061a876916071a84161a891a451a4a174a07440717031) = box8434_8_gram20_run0 :=
  box8434_8_gram20_run0_eq

def box8434_8_gram20 : Tree 12 := .close 32 0x7054506260526591607154a051a061707540506250a176916591607151a06170506250a176916071617061a876916071a84161a891a451a4a174a07440717031
private theorem box8434_8_gram20_checked : box8434_8_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box8434_8_gram20_run (by decide +kernel)

def box8434_8_gram16 : Tree 12 := .split 0 0x0 1 7 (45508413924315) box8434_8_gram17 box8434_8_gram20
private theorem box8434_8_gram16_checked : box8434_8_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box8434_8_gram16_run box8434_8_gram16_left_eq box8434_8_gram16_right_eq box8434_8_gram17_checked box8434_8_gram20_checked

private def box8434_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram15_right.bind (run row8434Orientation.signs 8 0x7691b1846174769161a8b48764878741))).map Grid.toRows)
private def box8434_8_gram21_run0 : Option (Grid 12) := box8434_8_gram21_run0Rows.map Grid.ofRows
private theorem box8434_8_gram21_run0_eq : (box8434_8_gram15_right.bind (run row8434Orientation.signs 8 0x7691b1846174769161a8b48764878741)) = box8434_8_gram21_run0 := by decide +kernel

private theorem box8434_8_gram21_run : box8434_8_gram15_right.bind (run row8434Orientation.signs 8 0x7691b1846174769161a8b48764878741) = box8434_8_gram21_run0 :=
  box8434_8_gram21_run0_eq

private def box8434_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram21_run0 0 0 1 7 (45508413924315) false).map Grid.toRows)
private def box8434_8_gram21_left : Option (Grid 12) := box8434_8_gram21_leftRows.map Grid.ofRows
private theorem box8434_8_gram21_left_eq : splitChild? row8434Orientation.signs box8434_8_gram21_run0 0 0 1 7 (45508413924315) false = box8434_8_gram21_left := by decide +kernel

private def box8434_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram21_run0 0 0 1 7 (45508413924315) true).map Grid.toRows)
private def box8434_8_gram21_right : Option (Grid 12) := box8434_8_gram21_rightRows.map Grid.ofRows
private theorem box8434_8_gram21_right_eq : splitChild? row8434Orientation.signs box8434_8_gram21_run0 0 0 1 7 (45508413924315) true = box8434_8_gram21_right := by decide +kernel

private def box8434_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram21_left.bind (run row8434Orientation.signs 7 0xb184b471b18787b4b174b4878741))).map Grid.toRows)
private def box8434_8_gram22_run0 : Option (Grid 12) := box8434_8_gram22_run0Rows.map Grid.ofRows
private theorem box8434_8_gram22_run0_eq : (box8434_8_gram21_left.bind (run row8434Orientation.signs 7 0xb184b471b18787b4b174b4878741)) = box8434_8_gram22_run0 := by decide +kernel

private theorem box8434_8_gram22_run : box8434_8_gram21_left.bind (run row8434Orientation.signs 7 0xb184b471b18787b4b174b4878741) = box8434_8_gram22_run0 :=
  box8434_8_gram22_run0_eq

def box8434_8_gram22 : Tree 12 := .close 7 0xb184b471b18787b4b174b4878741
private theorem box8434_8_gram22_checked : box8434_8_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box8434_8_gram22_run (by decide +kernel)

private def box8434_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram21_right.bind (run row8434Orientation.signs 32 0xb09550626052659151a0b0876174b0746074b043506250a17691659151b961a8b487648791a451a4a1746174a07490746074b07364714371b0718071407187417031))).map Grid.toRows)
private def box8434_8_gram23_run0 : Option (Grid 12) := box8434_8_gram23_run0Rows.map Grid.ofRows
private theorem box8434_8_gram23_run0_eq : (box8434_8_gram21_right.bind (run row8434Orientation.signs 32 0xb09550626052659151a0b0876174b0746074b043506250a17691659151b961a8b487648791a451a4a1746174a07490746074b07364714371b0718071407187417031)) = box8434_8_gram23_run0 := by decide +kernel

private def box8434_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram23_run0.bind (run row8434Orientation.signs 1 0xb095))).map Grid.toRows)
private def box8434_8_gram23_run32 : Option (Grid 12) := box8434_8_gram23_run32Rows.map Grid.ofRows
private theorem box8434_8_gram23_run32_eq : (box8434_8_gram23_run0.bind (run row8434Orientation.signs 1 0xb095)) = box8434_8_gram23_run32 := by decide +kernel

private theorem box8434_8_gram23_run : box8434_8_gram21_right.bind (run row8434Orientation.signs 33 0xb09550626052659151a0b0876174b0746074b043506250a17691659151b961a8b487648791a451a4a1746174a07490746074b07364714371b0718071407187417031) = box8434_8_gram23_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0xb09550626052659151a0b0876174b0746074b043506250a17691659151b961a8b487648791a451a4a1746174a07490746074b07364714371b0718071407187417031 box8434_8_gram23_run0_eq (box8434_8_gram23_run32_eq)

def box8434_8_gram23 : Tree 12 := .close 33 0xb09550626052659151a0b0876174b0746074b043506250a17691659151b961a8b487648791a451a4a1746174a07490746074b07364714371b0718071407187417031
private theorem box8434_8_gram23_checked : box8434_8_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box8434_8_gram23_run (by decide +kernel)

def box8434_8_gram21 : Tree 12 := .split 8 0x7691b1846174769161a8b48764878741 1 7 (45508413924315) box8434_8_gram22 box8434_8_gram23
private theorem box8434_8_gram21_checked : box8434_8_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_8_gram21_run box8434_8_gram21_left_eq box8434_8_gram21_right_eq box8434_8_gram22_checked box8434_8_gram23_checked

def box8434_8_gram15 : Tree 12 := .split 7 0xa04161a991a4a1749041a1979174 1 8 (170836284419294) box8434_8_gram16 box8434_8_gram21
private theorem box8434_8_gram15_checked : box8434_8_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box8434_8_gram15_run box8434_8_gram15_left_eq box8434_8_gram15_right_eq box8434_8_gram16_checked box8434_8_gram21_checked

private def box8434_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram14_right.bind (run row8434Orientation.signs 32 0x51a4a1745074b073714343719071a03151b953a9a3976397a09791a49374a17490744071703140317143437171434371907171434371904170314031a19793a4b174917471434371))).map Grid.toRows)
private def box8434_8_gram24_run0 : Option (Grid 12) := box8434_8_gram24_run0Rows.map Grid.ofRows
private theorem box8434_8_gram24_run0_eq : (box8434_8_gram14_right.bind (run row8434Orientation.signs 32 0x51a4a1745074b073714343719071a03151b953a9a3976397a09791a49374a17490744071703140317143437171434371907171434371904170314031a19793a4b174917471434371)) = box8434_8_gram24_run0 := by decide +kernel

private def box8434_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram24_run0.bind (run row8434Orientation.signs 4 0x51a4a1745074b073))).map Grid.toRows)
private def box8434_8_gram24_run32 : Option (Grid 12) := box8434_8_gram24_run32Rows.map Grid.ofRows
private theorem box8434_8_gram24_run32_eq : (box8434_8_gram24_run0.bind (run row8434Orientation.signs 4 0x51a4a1745074b073)) = box8434_8_gram24_run32 := by decide +kernel

private theorem box8434_8_gram24_run : box8434_8_gram14_right.bind (run row8434Orientation.signs 36 0x51a4a1745074b073714343719071a03151b953a9a3976397a09791a49374a17490744071703140317143437171434371907171434371904170314031a19793a4b174917471434371) = box8434_8_gram24_run32 :=
  run_from_eq row8434Orientation.signs 32 4 0x51a4a1745074b073714343719071a03151b953a9a3976397a09791a49374a17490744071703140317143437171434371907171434371904170314031a19793a4b174917471434371 box8434_8_gram24_run0_eq (box8434_8_gram24_run32_eq)

private def box8434_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram24_run32 0 0 1 8 (170836284419294) false).map Grid.toRows)
private def box8434_8_gram24_left : Option (Grid 12) := box8434_8_gram24_leftRows.map Grid.ofRows
private theorem box8434_8_gram24_left_eq : splitChild? row8434Orientation.signs box8434_8_gram24_run32 0 0 1 8 (170836284419294) false = box8434_8_gram24_left := by decide +kernel

private def box8434_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram24_run32 0 0 1 8 (170836284419294) true).map Grid.toRows)
private def box8434_8_gram24_right : Option (Grid 12) := box8434_8_gram24_rightRows.map Grid.ofRows
private theorem box8434_8_gram24_right_eq : splitChild? row8434Orientation.signs box8434_8_gram24_run32 0 0 1 8 (170836284419294) true = box8434_8_gram24_right := by decide +kernel

private def box8434_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_8_gram25_run0 : Option (Grid 12) := box8434_8_gram25_run0Rows.map Grid.ofRows
private theorem box8434_8_gram25_run0_eq : (box8434_8_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_8_gram25_run0 := by decide +kernel

private theorem box8434_8_gram25_run : box8434_8_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_8_gram25_run0 :=
  box8434_8_gram25_run0_eq

private def box8434_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram25_run0 0 0 1 8 (152698023478487) false).map Grid.toRows)
private def box8434_8_gram25_left : Option (Grid 12) := box8434_8_gram25_leftRows.map Grid.ofRows
private theorem box8434_8_gram25_left_eq : splitChild? row8434Orientation.signs box8434_8_gram25_run0 0 0 1 8 (152698023478487) false = box8434_8_gram25_left := by decide +kernel

private def box8434_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram25_run0 0 0 1 8 (152698023478487) true).map Grid.toRows)
private def box8434_8_gram25_right : Option (Grid 12) := box8434_8_gram25_rightRows.map Grid.ofRows
private theorem box8434_8_gram25_right_eq : splitChild? row8434Orientation.signs box8434_8_gram25_run0 0 0 1 8 (152698023478487) true = box8434_8_gram25_right := by decide +kernel

private def box8434_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram25_left.bind (run row8434Orientation.signs 16 0x5470754054a3506260526591607151a05320506276916591607161a8a89498a1))).map Grid.toRows)
private def box8434_8_gram26_run0 : Option (Grid 12) := box8434_8_gram26_run0Rows.map Grid.ofRows
private theorem box8434_8_gram26_run0_eq : (box8434_8_gram25_left.bind (run row8434Orientation.signs 16 0x5470754054a3506260526591607151a05320506276916591607161a8a89498a1)) = box8434_8_gram26_run0 := by decide +kernel

private theorem box8434_8_gram26_run : box8434_8_gram25_left.bind (run row8434Orientation.signs 16 0x5470754054a3506260526591607151a05320506276916591607161a8a89498a1) = box8434_8_gram26_run0 :=
  box8434_8_gram26_run0_eq

def box8434_8_gram26 : Tree 12 := .close 16 0x5470754054a3506260526591607151a05320506276916591607161a8a89498a1
private theorem box8434_8_gram26_checked : box8434_8_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box8434_8_gram26_run (by decide +kernel)

private def box8434_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram25_right.bind (run row8434Orientation.signs 22 0x705454a35062659151905310507454a35062659151a0754053205062659151a0506260717691659161a8a841))).map Grid.toRows)
private def box8434_8_gram27_run0 : Option (Grid 12) := box8434_8_gram27_run0Rows.map Grid.ofRows
private theorem box8434_8_gram27_run0_eq : (box8434_8_gram25_right.bind (run row8434Orientation.signs 22 0x705454a35062659151905310507454a35062659151a0754053205062659151a0506260717691659161a8a841)) = box8434_8_gram27_run0 := by decide +kernel

private theorem box8434_8_gram27_run : box8434_8_gram25_right.bind (run row8434Orientation.signs 22 0x705454a35062659151905310507454a35062659151a0754053205062659151a0506260717691659161a8a841) = box8434_8_gram27_run0 :=
  box8434_8_gram27_run0_eq

def box8434_8_gram27 : Tree 12 := .close 22 0x705454a35062659151905310507454a35062659151a0754053205062659151a0506260717691659161a8a841
private theorem box8434_8_gram27_checked : box8434_8_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box8434_8_gram27_run (by decide +kernel)

def box8434_8_gram25 : Tree 12 := .split 2 0x769161a8 1 8 (152698023478487) box8434_8_gram26 box8434_8_gram27
private theorem box8434_8_gram25_checked : box8434_8_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box8434_8_gram25_run box8434_8_gram25_left_eq box8434_8_gram25_right_eq box8434_8_gram26_checked box8434_8_gram27_checked

private def box8434_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184))).map Grid.toRows)
private def box8434_8_gram28_run0 : Option (Grid 12) := box8434_8_gram28_run0Rows.map Grid.ofRows
private theorem box8434_8_gram28_run0_eq : (box8434_8_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184)) = box8434_8_gram28_run0 := by decide +kernel

private theorem box8434_8_gram28_run : box8434_8_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184) = box8434_8_gram28_run0 :=
  box8434_8_gram28_run0_eq

private def box8434_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram28_run0 0 0 1 8 (188974545360101) false).map Grid.toRows)
private def box8434_8_gram28_left : Option (Grid 12) := box8434_8_gram28_leftRows.map Grid.ofRows
private theorem box8434_8_gram28_left_eq : splitChild? row8434Orientation.signs box8434_8_gram28_run0 0 0 1 8 (188974545360101) false = box8434_8_gram28_left := by decide +kernel

private def box8434_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram28_run0 0 0 1 8 (188974545360101) true).map Grid.toRows)
private def box8434_8_gram28_right : Option (Grid 12) := box8434_8_gram28_rightRows.map Grid.ofRows
private theorem box8434_8_gram28_right_eq : splitChild? row8434Orientation.signs box8434_8_gram28_run0 0 0 1 8 (188974545360101) true = box8434_8_gram28_right := by decide +kernel

private def box8434_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram28_left.bind (run row8434Orientation.signs 6 0x7691659161a898a1a8418341))).map Grid.toRows)
private def box8434_8_gram29_run0 : Option (Grid 12) := box8434_8_gram29_run0Rows.map Grid.ofRows
private theorem box8434_8_gram29_run0_eq : (box8434_8_gram28_left.bind (run row8434Orientation.signs 6 0x7691659161a898a1a8418341)) = box8434_8_gram29_run0 := by decide +kernel

private theorem box8434_8_gram29_run : box8434_8_gram28_left.bind (run row8434Orientation.signs 6 0x7691659161a898a1a8418341) = box8434_8_gram29_run0 :=
  box8434_8_gram29_run0_eq

private def box8434_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram29_run0 0 0 1 7 (86075473384303) false).map Grid.toRows)
private def box8434_8_gram29_left : Option (Grid 12) := box8434_8_gram29_leftRows.map Grid.ofRows
private theorem box8434_8_gram29_left_eq : splitChild? row8434Orientation.signs box8434_8_gram29_run0 0 0 1 7 (86075473384303) false = box8434_8_gram29_left := by decide +kernel

private def box8434_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram29_run0 0 0 1 7 (86075473384303) true).map Grid.toRows)
private def box8434_8_gram29_right : Option (Grid 12) := box8434_8_gram29_rightRows.map Grid.ofRows
private theorem box8434_8_gram29_right_eq : splitChild? row8434Orientation.signs box8434_8_gram29_run0 0 0 1 7 (86075473384303) true = box8434_8_gram29_right := by decide +kernel

private def box8434_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram29_left.bind (run row8434Orientation.signs 29 0x50435362506254a16591607151a053b961a8b38791a451a4a8946384987493746374a174a0745074506276916471837143716071407187417031))).map Grid.toRows)
private def box8434_8_gram30_run0 : Option (Grid 12) := box8434_8_gram30_run0Rows.map Grid.ofRows
private theorem box8434_8_gram30_run0_eq : (box8434_8_gram29_left.bind (run row8434Orientation.signs 29 0x50435362506254a16591607151a053b961a8b38791a451a4a8946384987493746374a174a0745074506276916471837143716071407187417031)) = box8434_8_gram30_run0 := by decide +kernel

private theorem box8434_8_gram30_run : box8434_8_gram29_left.bind (run row8434Orientation.signs 29 0x50435362506254a16591607151a053b961a8b38791a451a4a8946384987493746374a174a0745074506276916471837143716071407187417031) = box8434_8_gram30_run0 :=
  box8434_8_gram30_run0_eq

def box8434_8_gram30 : Tree 12 := .close 29 0x50435362506254a16591607151a053b961a8b38791a451a4a8946384987493746374a174a0745074506276916471837143716071407187417031
private theorem box8434_8_gram30_checked : box8434_8_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box8434_8_gram30_run (by decide +kernel)

private def box8434_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram29_right.bind (run row8434Orientation.signs 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031))).map Grid.toRows)
private def box8434_8_gram31_run0 : Option (Grid 12) := box8434_8_gram31_run0Rows.map Grid.ofRows
private theorem box8434_8_gram31_run0_eq : (box8434_8_gram29_right.bind (run row8434Orientation.signs 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031)) = box8434_8_gram31_run0 := by decide +kernel

private theorem box8434_8_gram31_run : box8434_8_gram29_right.bind (run row8434Orientation.signs 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031) = box8434_8_gram31_run0 :=
  box8434_8_gram31_run0_eq

def box8434_8_gram31 : Tree 12 := .close 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031
private theorem box8434_8_gram31_checked : box8434_8_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box8434_8_gram31_run (by decide +kernel)

def box8434_8_gram29 : Tree 12 := .split 6 0x7691659161a898a1a8418341 1 7 (86075473384303) box8434_8_gram30 box8434_8_gram31
private theorem box8434_8_gram29_checked : box8434_8_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box8434_8_gram29_run box8434_8_gram29_left_eq box8434_8_gram29_right_eq box8434_8_gram30_checked box8434_8_gram31_checked

private def box8434_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram28_right.bind (run row8434Orientation.signs 7 0x51b963a883a6b184769161a88341))).map Grid.toRows)
private def box8434_8_gram32_run0 : Option (Grid 12) := box8434_8_gram32_run0Rows.map Grid.ofRows
private theorem box8434_8_gram32_run0_eq : (box8434_8_gram28_right.bind (run row8434Orientation.signs 7 0x51b963a883a6b184769161a88341)) = box8434_8_gram32_run0 := by decide +kernel

private theorem box8434_8_gram32_run : box8434_8_gram28_right.bind (run row8434Orientation.signs 7 0x51b963a883a6b184769161a88341) = box8434_8_gram32_run0 :=
  box8434_8_gram32_run0_eq

private def box8434_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram32_run0 0 0 1 7 (86075473384303) false).map Grid.toRows)
private def box8434_8_gram32_left : Option (Grid 12) := box8434_8_gram32_leftRows.map Grid.ofRows
private theorem box8434_8_gram32_left_eq : splitChild? row8434Orientation.signs box8434_8_gram32_run0 0 0 1 7 (86075473384303) false = box8434_8_gram32_left := by decide +kernel

private def box8434_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_8_gram32_run0 0 0 1 7 (86075473384303) true).map Grid.toRows)
private def box8434_8_gram32_right : Option (Grid 12) := box8434_8_gram32_rightRows.map Grid.ofRows
private theorem box8434_8_gram32_right_eq : splitChild? row8434Orientation.signs box8434_8_gram32_run0 0 0 1 7 (86075473384303) true = box8434_8_gram32_right := by decide +kernel

private def box8434_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram32_left.bind (run row8434Orientation.signs 20 0x90b5b095b0745062659151a0b48791a451a4a1746174a07490746074507476916471407187417031))).map Grid.toRows)
private def box8434_8_gram33_run0 : Option (Grid 12) := box8434_8_gram33_run0Rows.map Grid.ofRows
private theorem box8434_8_gram33_run0_eq : (box8434_8_gram32_left.bind (run row8434Orientation.signs 20 0x90b5b095b0745062659151a0b48791a451a4a1746174a07490746074507476916471407187417031)) = box8434_8_gram33_run0 := by decide +kernel

private theorem box8434_8_gram33_run : box8434_8_gram32_left.bind (run row8434Orientation.signs 20 0x90b5b095b0745062659151a0b48791a451a4a1746174a07490746074507476916471407187417031) = box8434_8_gram33_run0 :=
  box8434_8_gram33_run0_eq

def box8434_8_gram33 : Tree 12 := .close 20 0x90b5b095b0745062659151a0b48791a451a4a1746174a07490746074507476916471407187417031
private theorem box8434_8_gram33_checked : box8434_8_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box8434_8_gram33_run (by decide +kernel)

private def box8434_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram32_right.bind (run row8434Orientation.signs 32 0x507454a3536250627591659160914371907140717031403151a063a861a8a397a09791a451a493746374a174907464a3a84371435091837143719071407187417031))).map Grid.toRows)
private def box8434_8_gram34_run0 : Option (Grid 12) := box8434_8_gram34_run0Rows.map Grid.ofRows
private theorem box8434_8_gram34_run0_eq : (box8434_8_gram32_right.bind (run row8434Orientation.signs 32 0x507454a3536250627591659160914371907140717031403151a063a861a8a397a09791a451a493746374a174907464a3a84371435091837143719071407187417031)) = box8434_8_gram34_run0 := by decide +kernel

private def box8434_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_8_gram34_run0.bind (run row8434Orientation.signs 1 0x5074))).map Grid.toRows)
private def box8434_8_gram34_run32 : Option (Grid 12) := box8434_8_gram34_run32Rows.map Grid.ofRows
private theorem box8434_8_gram34_run32_eq : (box8434_8_gram34_run0.bind (run row8434Orientation.signs 1 0x5074)) = box8434_8_gram34_run32 := by decide +kernel

private theorem box8434_8_gram34_run : box8434_8_gram32_right.bind (run row8434Orientation.signs 33 0x507454a3536250627591659160914371907140717031403151a063a861a8a397a09791a451a493746374a174907464a3a84371435091837143719071407187417031) = box8434_8_gram34_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0x507454a3536250627591659160914371907140717031403151a063a861a8a397a09791a451a493746374a174907464a3a84371435091837143719071407187417031 box8434_8_gram34_run0_eq (box8434_8_gram34_run32_eq)

def box8434_8_gram34 : Tree 12 := .close 33 0x507454a3536250627591659160914371907140717031403151a063a861a8a397a09791a451a493746374a174907464a3a84371435091837143719071407187417031
private theorem box8434_8_gram34_checked : box8434_8_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box8434_8_gram34_run (by decide +kernel)

def box8434_8_gram32 : Tree 12 := .split 7 0x51b963a883a6b184769161a88341 1 7 (86075473384303) box8434_8_gram33 box8434_8_gram34
private theorem box8434_8_gram32_checked : box8434_8_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box8434_8_gram32_run box8434_8_gram32_left_eq box8434_8_gram32_right_eq box8434_8_gram33_checked box8434_8_gram34_checked

def box8434_8_gram28 : Tree 12 := .split 2 0x51b9b184 1 8 (188974545360101) box8434_8_gram29 box8434_8_gram32
private theorem box8434_8_gram28_checked : box8434_8_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box8434_8_gram28_run box8434_8_gram28_left_eq box8434_8_gram28_right_eq box8434_8_gram29_checked box8434_8_gram32_checked

def box8434_8_gram24 : Tree 12 := .split 36 0x51a4a1745074b073714343719071a03151b953a9a3976397a09791a49374a17490744071703140317143437171434371907171434371904170314031a19793a4b174917471434371 1 8 (170836284419294) box8434_8_gram25 box8434_8_gram28
private theorem box8434_8_gram24_checked : box8434_8_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box8434_8_gram24_run box8434_8_gram24_left_eq box8434_8_gram24_right_eq box8434_8_gram25_checked box8434_8_gram28_checked

def box8434_8_gram14 : Tree 12 := .split 2 0xb1846184 1 7 (68785793450538) box8434_8_gram15 box8434_8_gram24
private theorem box8434_8_gram14_checked : box8434_8_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_8_gram14_run box8434_8_gram14_left_eq box8434_8_gram14_right_eq box8434_8_gram15_checked box8434_8_gram24_checked

def box8434_8_gram0 : Tree 12 := .split 18 0x213032102130321040312130321071434371213054b9648787a6b49576849874b3748174 1 8 (134559762537680) box8434_8_gram1 box8434_8_gram14
private theorem box8434_8_gram0_checked : box8434_8_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_8_start = true :=
  Tree.checkToFrom_split_eq box8434_8_gram0_run box8434_8_gram0_left_eq box8434_8_gram0_right_eq box8434_8_gram1_checked box8434_8_gram14_checked

def box8434_8 : CoherenceTree 12 := .box box8434_8_gram0

theorem box8434_8_checked : box8434_8.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box8434_8_gram0)
    box8434_8_start_eq box8434_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
