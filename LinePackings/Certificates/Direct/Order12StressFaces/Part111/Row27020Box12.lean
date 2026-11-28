module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27020_12_start : Option (Grid 12) := box27020_12_startRows.map Grid.ofRows
private theorem box27020_12_start_eq : (some (angleStart row27020Pattern row27020Cuts (208221114021707, 208590549928640))) = box27020_12_start := by decide +kernel

private def box27020_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_start.bind (run row27020Orientation.signs 26 0x5041502121509154705254915041541096a791545491a781502121505410b5977395b19571959275915497535043a15254915021))).map Grid.toRows)
private def box27020_12_gram0_run0 : Option (Grid 12) := box27020_12_gram0_run0Rows.map Grid.ofRows
private theorem box27020_12_gram0_run0_eq : (box27020_12_start.bind (run row27020Orientation.signs 26 0x5041502121509154705254915041541096a791545491a781502121505410b5977395b19571959275915497535043a15254915021)) = box27020_12_gram0_run0 := by decide +kernel

private theorem box27020_12_gram0_run : box27020_12_start.bind (run row27020Orientation.signs 26 0x5041502121509154705254915041541096a791545491a781502121505410b5977395b19571959275915497535043a15254915021) = box27020_12_gram0_run0 :=
  box27020_12_gram0_run0_eq

private def box27020_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram0_run0 0 0 1 7 (-115357041484986) false).map Grid.toRows)
private def box27020_12_gram0_left : Option (Grid 12) := box27020_12_gram0_leftRows.map Grid.ofRows
private theorem box27020_12_gram0_left_eq : splitChild? row27020Orientation.signs box27020_12_gram0_run0 0 0 1 7 (-115357041484986) false = box27020_12_gram0_left := by decide +kernel

private def box27020_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram0_run0 0 0 1 7 (-115357041484986) true).map Grid.toRows)
private def box27020_12_gram0_right : Option (Grid 12) := box27020_12_gram0_rightRows.map Grid.ofRows
private theorem box27020_12_gram0_right_eq : splitChild? row27020Orientation.signs box27020_12_gram0_run0 0 0 1 7 (-115357041484986) true = box27020_12_gram0_right := by decide +kernel

private def box27020_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram0_left.bind (run row27020Orientation.signs 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130))).map Grid.toRows)
private def box27020_12_gram1_run0 : Option (Grid 12) := box27020_12_gram1_run0Rows.map Grid.ofRows
private theorem box27020_12_gram1_run0_eq : (box27020_12_gram0_left.bind (run row27020Orientation.signs 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130)) = box27020_12_gram1_run0 := by decide +kernel

private theorem box27020_12_gram1_run : box27020_12_gram0_left.bind (run row27020Orientation.signs 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130) = box27020_12_gram1_run0 :=
  box27020_12_gram1_run0_eq

def box27020_12_gram1 : Tree 12 := .close 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130
private theorem box27020_12_gram1_checked : box27020_12_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_12_gram1_run (by decide +kernel)

private def box27020_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram0_right.bind (run row27020Orientation.signs 5 0x7495b175215054103210))).map Grid.toRows)
private def box27020_12_gram2_run0 : Option (Grid 12) := box27020_12_gram2_run0Rows.map Grid.ofRows
private theorem box27020_12_gram2_run0_eq : (box27020_12_gram0_right.bind (run row27020Orientation.signs 5 0x7495b175215054103210)) = box27020_12_gram2_run0 := by decide +kernel

private theorem box27020_12_gram2_run : box27020_12_gram0_right.bind (run row27020Orientation.signs 5 0x7495b175215054103210) = box27020_12_gram2_run0 :=
  box27020_12_gram2_run0_eq

private def box27020_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram2_run0 0 0 3 7 (97601671091274) false).map Grid.toRows)
private def box27020_12_gram2_left : Option (Grid 12) := box27020_12_gram2_leftRows.map Grid.ofRows
private theorem box27020_12_gram2_left_eq : splitChild? row27020Orientation.signs box27020_12_gram2_run0 0 0 3 7 (97601671091274) false = box27020_12_gram2_left := by decide +kernel

private def box27020_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram2_run0 0 0 3 7 (97601671091274) true).map Grid.toRows)
private def box27020_12_gram2_right : Option (Grid 12) := box27020_12_gram2_rightRows.map Grid.ofRows
private theorem box27020_12_gram2_right_eq : splitChild? row27020Orientation.signs box27020_12_gram2_run0 0 0 3 7 (97601671091274) true = box27020_12_gram2_right := by decide +kernel

private def box27020_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_12_gram3_run0 : Option (Grid 12) := box27020_12_gram3_run0Rows.map Grid.ofRows
private theorem box27020_12_gram3_run0_eq : (box27020_12_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_12_gram3_run0 := by decide +kernel

private theorem box27020_12_gram3_run : box27020_12_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_12_gram3_run0 :=
  box27020_12_gram3_run0_eq

private def box27020_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram3_run0 0 0 1 7 (-75058682487499) false).map Grid.toRows)
private def box27020_12_gram3_left : Option (Grid 12) := box27020_12_gram3_leftRows.map Grid.ofRows
private theorem box27020_12_gram3_left_eq : splitChild? row27020Orientation.signs box27020_12_gram3_run0 0 0 1 7 (-75058682487499) false = box27020_12_gram3_left := by decide +kernel

private def box27020_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram3_run0 0 0 1 7 (-75058682487499) true).map Grid.toRows)
private def box27020_12_gram3_right : Option (Grid 12) := box27020_12_gram3_rightRows.map Grid.ofRows
private theorem box27020_12_gram3_right_eq : splitChild? row27020Orientation.signs box27020_12_gram3_run0 0 0 1 7 (-75058682487499) true = box27020_12_gram3_right := by decide +kernel

private def box27020_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451))).map Grid.toRows)
private def box27020_12_gram4_run0 : Option (Grid 12) := box27020_12_gram4_run0Rows.map Grid.ofRows
private theorem box27020_12_gram4_run0_eq : (box27020_12_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451)) = box27020_12_gram4_run0 := by decide +kernel

private theorem box27020_12_gram4_run : box27020_12_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451) = box27020_12_gram4_run0 :=
  box27020_12_gram4_run0_eq

private def box27020_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram4_run0 0 0 3 7 (62094916287866) false).map Grid.toRows)
private def box27020_12_gram4_left : Option (Grid 12) := box27020_12_gram4_leftRows.map Grid.ofRows
private theorem box27020_12_gram4_left_eq : splitChild? row27020Orientation.signs box27020_12_gram4_run0 0 0 3 7 (62094916287866) false = box27020_12_gram4_left := by decide +kernel

private def box27020_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram4_run0 0 0 3 7 (62094916287866) true).map Grid.toRows)
private def box27020_12_gram4_right : Option (Grid 12) := box27020_12_gram4_rightRows.map Grid.ofRows
private theorem box27020_12_gram4_right_eq : splitChild? row27020Orientation.signs box27020_12_gram4_run0 0 0 3 7 (62094916287866) true = box27020_12_gram4_right := by decide +kernel

private def box27020_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_12_gram5_run0 : Option (Grid 12) := box27020_12_gram5_run0Rows.map Grid.ofRows
private theorem box27020_12_gram5_run0_eq : (box27020_12_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_12_gram5_run0 := by decide +kernel

private theorem box27020_12_gram5_run : box27020_12_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_12_gram5_run0 :=
  box27020_12_gram5_run0_eq

private def box27020_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram5_run0 0 0 1 7 (-95207861986243) false).map Grid.toRows)
private def box27020_12_gram5_left : Option (Grid 12) := box27020_12_gram5_leftRows.map Grid.ofRows
private theorem box27020_12_gram5_left_eq : splitChild? row27020Orientation.signs box27020_12_gram5_run0 0 0 1 7 (-95207861986243) false = box27020_12_gram5_left := by decide +kernel

private def box27020_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram5_run0 0 0 1 7 (-95207861986243) true).map Grid.toRows)
private def box27020_12_gram5_right : Option (Grid 12) := box27020_12_gram5_rightRows.map Grid.ofRows
private theorem box27020_12_gram5_right_eq : splitChild? row27020Orientation.signs box27020_12_gram5_run0 0 0 1 7 (-95207861986243) true = box27020_12_gram5_right := by decide +kernel

private def box27020_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram5_left.bind (run row27020Orientation.signs 32 0x312032b7b394b453b372935254915271934153212130321032b7b394b453b2539143b3729352213032b792b6b394b453b25354919341b597b394917497539352b471934192b6917497539352321096a7b18792b6b28621a5a175a7815471537182717431))).map Grid.toRows)
private def box27020_12_gram6_run0 : Option (Grid 12) := box27020_12_gram6_run0Rows.map Grid.ofRows
private theorem box27020_12_gram6_run0_eq : (box27020_12_gram5_left.bind (run row27020Orientation.signs 32 0x312032b7b394b453b372935254915271934153212130321032b7b394b453b2539143b3729352213032b792b6b394b453b25354919341b597b394917497539352b471934192b6917497539352321096a7b18792b6b28621a5a175a7815471537182717431)) = box27020_12_gram6_run0 := by decide +kernel

private def box27020_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram6_run0.bind (run row27020Orientation.signs 18 0x312032b7b394b453b372935254915271934153212130321032b7b394b453b2539143b372))).map Grid.toRows)
private def box27020_12_gram6_run32 : Option (Grid 12) := box27020_12_gram6_run32Rows.map Grid.ofRows
private theorem box27020_12_gram6_run32_eq : (box27020_12_gram6_run0.bind (run row27020Orientation.signs 18 0x312032b7b394b453b372935254915271934153212130321032b7b394b453b2539143b372)) = box27020_12_gram6_run32 := by decide +kernel

private theorem box27020_12_gram6_run : box27020_12_gram5_left.bind (run row27020Orientation.signs 50 0x312032b7b394b453b372935254915271934153212130321032b7b394b453b2539143b3729352213032b792b6b394b453b25354919341b597b394917497539352b471934192b6917497539352321096a7b18792b6b28621a5a175a7815471537182717431) = box27020_12_gram6_run32 :=
  run_from_eq row27020Orientation.signs 32 18 0x312032b7b394b453b372935254915271934153212130321032b7b394b453b2539143b3729352213032b792b6b394b453b25354919341b597b394917497539352b471934192b6917497539352321096a7b18792b6b28621a5a175a7815471537182717431 box27020_12_gram6_run0_eq (box27020_12_gram6_run32_eq)

def box27020_12_gram6 : Tree 12 := .close 50 0x312032b7b394b453b372935254915271934153212130321032b7b394b453b2539143b3729352213032b792b6b394b453b25354919341b597b394917497539352b471934192b6917497539352321096a7b18792b6b28621a5a175a7815471537182717431
private theorem box27020_12_gram6_checked : box27020_12_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27020_12_gram6_run (by decide +kernel)

private def box27020_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram5_right.bind (run row27020Orientation.signs 24 0x4173745154b0b450b540b597b054b0725491b281b4719751b05197415041b1749174b471547197517451974174317031))).map Grid.toRows)
private def box27020_12_gram7_run0 : Option (Grid 12) := box27020_12_gram7_run0Rows.map Grid.ofRows
private theorem box27020_12_gram7_run0_eq : (box27020_12_gram5_right.bind (run row27020Orientation.signs 24 0x4173745154b0b450b540b597b054b0725491b281b4719751b05197415041b1749174b471547197517451974174317031)) = box27020_12_gram7_run0 := by decide +kernel

private theorem box27020_12_gram7_run : box27020_12_gram5_right.bind (run row27020Orientation.signs 24 0x4173745154b0b450b540b597b054b0725491b281b4719751b05197415041b1749174b471547197517451974174317031) = box27020_12_gram7_run0 :=
  box27020_12_gram7_run0_eq

def box27020_12_gram7 : Tree 12 := .close 24 0x4173745154b0b450b540b597b054b0725491b281b4719751b05197415041b1749174b471547197517451974174317031
private theorem box27020_12_gram7_checked : box27020_12_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_12_gram7_run (by decide +kernel)

def box27020_12_gram5 : Tree 12 := .split 1 0xb387 1 7 (-95207861986243) box27020_12_gram6 box27020_12_gram7
private theorem box27020_12_gram5_checked : box27020_12_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_12_gram5_run box27020_12_gram5_left_eq box27020_12_gram5_right_eq box27020_12_gram6_checked box27020_12_gram7_checked

private theorem box27020_12_gram8_run : box27020_12_gram4_right.bind (run row27020Orientation.signs 0 0x0) = box27020_12_gram4_right :=
  run_from_zero row27020Orientation.signs 0 box27020_12_gram4_right

private def box27020_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram4_right 0 0 1 7 (-95207861986243) false).map Grid.toRows)
private def box27020_12_gram8_left : Option (Grid 12) := box27020_12_gram8_leftRows.map Grid.ofRows
private theorem box27020_12_gram8_left_eq : splitChild? row27020Orientation.signs box27020_12_gram4_right 0 0 1 7 (-95207861986243) false = box27020_12_gram8_left := by decide +kernel

private def box27020_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram4_right 0 0 1 7 (-95207861986243) true).map Grid.toRows)
private def box27020_12_gram8_right : Option (Grid 12) := box27020_12_gram8_rightRows.map Grid.ofRows
private theorem box27020_12_gram8_right_eq : splitChild? row27020Orientation.signs box27020_12_gram4_right 0 0 1 7 (-95207861986243) true = box27020_12_gram8_right := by decide +kernel

private def box27020_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram8_left.bind (run row27020Orientation.signs 31 0x3194937292712130321092b69753b2539253914393529341534121305410321092b6b253504150212130321096a7b37591542173a7815471327174517431))).map Grid.toRows)
private def box27020_12_gram9_run0 : Option (Grid 12) := box27020_12_gram9_run0Rows.map Grid.ofRows
private theorem box27020_12_gram9_run0_eq : (box27020_12_gram8_left.bind (run row27020Orientation.signs 31 0x3194937292712130321092b69753b2539253914393529341534121305410321092b6b253504150212130321096a7b37591542173a7815471327174517431)) = box27020_12_gram9_run0 := by decide +kernel

private theorem box27020_12_gram9_run : box27020_12_gram8_left.bind (run row27020Orientation.signs 31 0x3194937292712130321092b69753b2539253914393529341534121305410321092b6b253504150212130321096a7b37591542173a7815471327174517431) = box27020_12_gram9_run0 :=
  box27020_12_gram9_run0_eq

def box27020_12_gram9 : Tree 12 := .close 31 0x3194937292712130321092b69753b2539253914393529341534121305410321092b6b253504150212130321096a7b37591542173a7815471327174517431
private theorem box27020_12_gram9_checked : box27020_12_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27020_12_gram9_run (by decide +kernel)

private def box27020_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram8_right.bind (run row27020Orientation.signs 25 0xb59792b6b375b1759753b2539352b59792b6b3759753b2539352b59792b6b3759753b2539352b59792b69753b2533210b375))).map Grid.toRows)
private def box27020_12_gram10_run0 : Option (Grid 12) := box27020_12_gram10_run0Rows.map Grid.ofRows
private theorem box27020_12_gram10_run0_eq : (box27020_12_gram8_right.bind (run row27020Orientation.signs 25 0xb59792b6b375b1759753b2539352b59792b6b3759753b2539352b59792b6b3759753b2539352b59792b69753b2533210b375)) = box27020_12_gram10_run0 := by decide +kernel

private theorem box27020_12_gram10_run : box27020_12_gram8_right.bind (run row27020Orientation.signs 25 0xb59792b6b375b1759753b2539352b59792b6b3759753b2539352b59792b6b3759753b2539352b59792b69753b2533210b375) = box27020_12_gram10_run0 :=
  box27020_12_gram10_run0_eq

private def box27020_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram10_run0 0 0 3 7 (79848293689570) false).map Grid.toRows)
private def box27020_12_gram10_left : Option (Grid 12) := box27020_12_gram10_leftRows.map Grid.ofRows
private theorem box27020_12_gram10_left_eq : splitChild? row27020Orientation.signs box27020_12_gram10_run0 0 0 3 7 (79848293689570) false = box27020_12_gram10_left := by decide +kernel

private def box27020_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram10_run0 0 0 3 7 (79848293689570) true).map Grid.toRows)
private def box27020_12_gram10_right : Option (Grid 12) := box27020_12_gram10_rightRows.map Grid.ofRows
private theorem box27020_12_gram10_right_eq : splitChild? row27020Orientation.signs box27020_12_gram10_run0 0 0 3 7 (79848293689570) true = box27020_12_gram10_right := by decide +kernel

private def box27020_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram10_left.bind (run row27020Orientation.signs 32 0xb094b054b0729072b4527042b28192718271905142319721213042b732b792b63295b394b17491749753b453b2539253b352935254919341b597b38792b69174428381739753b2539352b47184715471537174317031))).map Grid.toRows)
private def box27020_12_gram11_run0 : Option (Grid 12) := box27020_12_gram11_run0Rows.map Grid.ofRows
private theorem box27020_12_gram11_run0_eq : (box27020_12_gram10_left.bind (run row27020Orientation.signs 32 0xb094b054b0729072b4527042b28192718271905142319721213042b732b792b63295b394b17491749753b453b2539253b352935254919341b597b38792b69174428381739753b2539352b47184715471537174317031)) = box27020_12_gram11_run0 := by decide +kernel

private def box27020_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram11_run0.bind (run row27020Orientation.signs 11 0xb094b054b0729072b4527042b2819271827190514231))).map Grid.toRows)
private def box27020_12_gram11_run32 : Option (Grid 12) := box27020_12_gram11_run32Rows.map Grid.ofRows
private theorem box27020_12_gram11_run32_eq : (box27020_12_gram11_run0.bind (run row27020Orientation.signs 11 0xb094b054b0729072b4527042b2819271827190514231)) = box27020_12_gram11_run32 := by decide +kernel

private theorem box27020_12_gram11_run : box27020_12_gram10_left.bind (run row27020Orientation.signs 43 0xb094b054b0729072b4527042b28192718271905142319721213042b732b792b63295b394b17491749753b453b2539253b352935254919341b597b38792b69174428381739753b2539352b47184715471537174317031) = box27020_12_gram11_run32 :=
  run_from_eq row27020Orientation.signs 32 11 0xb094b054b0729072b4527042b28192718271905142319721213042b732b792b63295b394b17491749753b453b2539253b352935254919341b597b38792b69174428381739753b2539352b47184715471537174317031 box27020_12_gram11_run0_eq (box27020_12_gram11_run32_eq)

def box27020_12_gram11 : Tree 12 := .close 43 0xb094b054b0729072b4527042b28192718271905142319721213042b732b792b63295b394b17491749753b453b2539253b352935254919341b597b38792b69174428381739753b2539352b47184715471537174317031
private theorem box27020_12_gram11_checked : box27020_12_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_12_gram11_run (by decide +kernel)

private def box27020_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram10_right.bind (run row27020Orientation.signs 32 0x312032b7b394b45393729271934121303210b59792b6b39491749753b4539253b35293525491b28193412130321092b6b4959174827321739753b253b372b37132717431))).map Grid.toRows)
private def box27020_12_gram12_run0 : Option (Grid 12) := box27020_12_gram12_run0Rows.map Grid.ofRows
private theorem box27020_12_gram12_run0_eq : (box27020_12_gram10_right.bind (run row27020Orientation.signs 32 0x312032b7b394b45393729271934121303210b59792b6b39491749753b4539253b35293525491b28193412130321092b6b4959174827321739753b253b372b37132717431)) = box27020_12_gram12_run0 := by decide +kernel

private def box27020_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram12_run0.bind (run row27020Orientation.signs 2 0x312032b7))).map Grid.toRows)
private def box27020_12_gram12_run32 : Option (Grid 12) := box27020_12_gram12_run32Rows.map Grid.ofRows
private theorem box27020_12_gram12_run32_eq : (box27020_12_gram12_run0.bind (run row27020Orientation.signs 2 0x312032b7)) = box27020_12_gram12_run32 := by decide +kernel

private theorem box27020_12_gram12_run : box27020_12_gram10_right.bind (run row27020Orientation.signs 34 0x312032b7b394b45393729271934121303210b59792b6b39491749753b4539253b35293525491b28193412130321092b6b4959174827321739753b253b372b37132717431) = box27020_12_gram12_run32 :=
  run_from_eq row27020Orientation.signs 32 2 0x312032b7b394b45393729271934121303210b59792b6b39491749753b4539253b35293525491b28193412130321092b6b4959174827321739753b253b372b37132717431 box27020_12_gram12_run0_eq (box27020_12_gram12_run32_eq)

def box27020_12_gram12 : Tree 12 := .close 34 0x312032b7b394b45393729271934121303210b59792b6b39491749753b4539253b35293525491b28193412130321092b6b4959174827321739753b253b372b37132717431
private theorem box27020_12_gram12_checked : box27020_12_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27020_12_gram12_run (by decide +kernel)

def box27020_12_gram10 : Tree 12 := .split 25 0xb59792b6b375b1759753b2539352b59792b6b3759753b2539352b59792b6b3759753b2539352b59792b69753b2533210b375 3 7 (79848293689570) box27020_12_gram11 box27020_12_gram12
private theorem box27020_12_gram10_checked : box27020_12_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27020_12_gram10_run box27020_12_gram10_left_eq box27020_12_gram10_right_eq box27020_12_gram11_checked box27020_12_gram12_checked

def box27020_12_gram8 : Tree 12 := .split 0 0x0 1 7 (-95207861986243) box27020_12_gram9 box27020_12_gram10
private theorem box27020_12_gram8_checked : box27020_12_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_12_gram8_run box27020_12_gram8_left_eq box27020_12_gram8_right_eq box27020_12_gram9_checked box27020_12_gram10_checked

def box27020_12_gram4 : Tree 12 := .split 5 0x96a7b187a78182717451 3 7 (62094916287866) box27020_12_gram5 box27020_12_gram8
private theorem box27020_12_gram4_checked : box27020_12_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_12_gram4_run box27020_12_gram4_left_eq box27020_12_gram4_right_eq box27020_12_gram5_checked box27020_12_gram8_checked

private def box27020_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram3_right.bind (run row27020Orientation.signs 32 0xb094b054b453b0729072b0519231903170319721932150212130321021b7b175b1949174b3543254b573b45342537092b3527052905173415341504142319031502121304210321042b7b59732959253b372549197519051934192b69174b25374515341b3945491937197519341b597b49591745471975174517431))).map Grid.toRows)
private def box27020_12_gram13_run0 : Option (Grid 12) := box27020_12_gram13_run0Rows.map Grid.ofRows
private theorem box27020_12_gram13_run0_eq : (box27020_12_gram3_right.bind (run row27020Orientation.signs 32 0xb094b054b453b0729072b0519231903170319721932150212130321021b7b175b1949174b3543254b573b45342537092b3527052905173415341504142319031502121304210321042b7b59732959253b372549197519051934192b69174b25374515341b3945491937197519341b597b49591745471975174517431)) = box27020_12_gram13_run0 := by decide +kernel

private def box27020_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram13_run0.bind (run row27020Orientation.signs 30 0xb094b054b453b0729072b0519231903170319721932150212130321021b7b175b1949174b3543254b573b45342537092b35270529051734153415041))).map Grid.toRows)
private def box27020_12_gram13_run32 : Option (Grid 12) := box27020_12_gram13_run32Rows.map Grid.ofRows
private theorem box27020_12_gram13_run32_eq : (box27020_12_gram13_run0.bind (run row27020Orientation.signs 30 0xb094b054b453b0729072b0519231903170319721932150212130321021b7b175b1949174b3543254b573b45342537092b35270529051734153415041)) = box27020_12_gram13_run32 := by decide +kernel

private theorem box27020_12_gram13_run : box27020_12_gram3_right.bind (run row27020Orientation.signs 62 0xb094b054b453b0729072b0519231903170319721932150212130321021b7b175b1949174b3543254b573b45342537092b3527052905173415341504142319031502121304210321042b7b59732959253b372549197519051934192b69174b25374515341b3945491937197519341b597b49591745471975174517431) = box27020_12_gram13_run32 :=
  run_from_eq row27020Orientation.signs 32 30 0xb094b054b453b0729072b0519231903170319721932150212130321021b7b175b1949174b3543254b573b45342537092b3527052905173415341504142319031502121304210321042b7b59732959253b372549197519051934192b69174b25374515341b3945491937197519341b597b49591745471975174517431 box27020_12_gram13_run0_eq (box27020_12_gram13_run32_eq)

def box27020_12_gram13 : Tree 12 := .close 62 0xb094b054b453b0729072b0519231903170319721932150212130321021b7b175b1949174b3543254b573b45342537092b3527052905173415341504142319031502121304210321042b7b59732959253b372549197519051934192b69174b25374515341b3945491937197519341b597b49591745471975174517431
private theorem box27020_12_gram13_checked : box27020_12_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box27020_12_gram13_run (by decide +kernel)

def box27020_12_gram3 : Tree 12 := .split 1 0xb387 1 7 (-75058682487499) box27020_12_gram4 box27020_12_gram13
private theorem box27020_12_gram3_checked : box27020_12_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_12_gram3_run box27020_12_gram3_left_eq box27020_12_gram3_right_eq box27020_12_gram4_checked box27020_12_gram13_checked

private def box27020_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram2_right.bind (run row27020Orientation.signs 3 0x96a79375a753))).map Grid.toRows)
private def box27020_12_gram14_run0 : Option (Grid 12) := box27020_12_gram14_run0Rows.map Grid.ofRows
private theorem box27020_12_gram14_run0_eq : (box27020_12_gram2_right.bind (run row27020Orientation.signs 3 0x96a79375a753)) = box27020_12_gram14_run0 := by decide +kernel

private theorem box27020_12_gram14_run : box27020_12_gram2_right.bind (run row27020Orientation.signs 3 0x96a79375a753) = box27020_12_gram14_run0 :=
  box27020_12_gram14_run0_eq

private def box27020_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram14_run0 0 0 1 7 (-75058682487499) false).map Grid.toRows)
private def box27020_12_gram14_left : Option (Grid 12) := box27020_12_gram14_leftRows.map Grid.ofRows
private theorem box27020_12_gram14_left_eq : splitChild? row27020Orientation.signs box27020_12_gram14_run0 0 0 1 7 (-75058682487499) false = box27020_12_gram14_left := by decide +kernel

private def box27020_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram14_run0 0 0 1 7 (-75058682487499) true).map Grid.toRows)
private def box27020_12_gram14_right : Option (Grid 12) := box27020_12_gram14_rightRows.map Grid.ofRows
private theorem box27020_12_gram14_right_eq : splitChild? row27020Orientation.signs box27020_12_gram14_run0 0 0 1 7 (-75058682487499) true = box27020_12_gram14_right := by decide +kernel

private def box27020_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram14_left.bind (run row27020Orientation.signs 18 0x319491729352713292719231932153212130321092b69753b2812130b187827382713271))).map Grid.toRows)
private def box27020_12_gram15_run0 : Option (Grid 12) := box27020_12_gram15_run0Rows.map Grid.ofRows
private theorem box27020_12_gram15_run0_eq : (box27020_12_gram14_left.bind (run row27020Orientation.signs 18 0x319491729352713292719231932153212130321092b69753b2812130b187827382713271)) = box27020_12_gram15_run0 := by decide +kernel

private theorem box27020_12_gram15_run : box27020_12_gram14_left.bind (run row27020Orientation.signs 18 0x319491729352713292719231932153212130321092b69753b2812130b187827382713271) = box27020_12_gram15_run0 :=
  box27020_12_gram15_run0_eq

def box27020_12_gram15 : Tree 12 := .close 18 0x319491729352713292719231932153212130321092b69753b2812130b187827382713271
private theorem box27020_12_gram15_checked : box27020_12_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27020_12_gram15_run (by decide +kernel)

private def box27020_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram14_right.bind (run row27020Orientation.signs 7 0x9253b375b175b597975193419175))).map Grid.toRows)
private def box27020_12_gram16_run0 : Option (Grid 12) := box27020_12_gram16_run0Rows.map Grid.ofRows
private theorem box27020_12_gram16_run0_eq : (box27020_12_gram14_right.bind (run row27020Orientation.signs 7 0x9253b375b175b597975193419175)) = box27020_12_gram16_run0 := by decide +kernel

private theorem box27020_12_gram16_run : box27020_12_gram14_right.bind (run row27020Orientation.signs 7 0x9253b375b175b597975193419175) = box27020_12_gram16_run0 :=
  box27020_12_gram16_run0_eq

private def box27020_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram16_run0 0 0 3 7 (133108425894682) false).map Grid.toRows)
private def box27020_12_gram16_left : Option (Grid 12) := box27020_12_gram16_leftRows.map Grid.ofRows
private theorem box27020_12_gram16_left_eq : splitChild? row27020Orientation.signs box27020_12_gram16_run0 0 0 3 7 (133108425894682) false = box27020_12_gram16_left := by decide +kernel

private def box27020_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_12_gram16_run0 0 0 3 7 (133108425894682) true).map Grid.toRows)
private def box27020_12_gram16_right : Option (Grid 12) := box27020_12_gram16_rightRows.map Grid.ofRows
private theorem box27020_12_gram16_right_eq : splitChild? row27020Orientation.signs box27020_12_gram16_run0 0 0 3 7 (133108425894682) true = box27020_12_gram16_right := by decide +kernel

private def box27020_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram16_left.bind (run row27020Orientation.signs 15 0x3120329721973295975392539352321021b792b6b253b182b372b2818273))).map Grid.toRows)
private def box27020_12_gram17_run0 : Option (Grid 12) := box27020_12_gram17_run0Rows.map Grid.ofRows
private theorem box27020_12_gram17_run0_eq : (box27020_12_gram16_left.bind (run row27020Orientation.signs 15 0x3120329721973295975392539352321021b792b6b253b182b372b2818273)) = box27020_12_gram17_run0 := by decide +kernel

private theorem box27020_12_gram17_run : box27020_12_gram16_left.bind (run row27020Orientation.signs 15 0x3120329721973295975392539352321021b792b6b253b182b372b2818273) = box27020_12_gram17_run0 :=
  box27020_12_gram17_run0_eq

def box27020_12_gram17 : Tree 12 := .close 15 0x3120329721973295975392539352321021b792b6b253b182b372b2818273
private theorem box27020_12_gram17_checked : box27020_12_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box27020_12_gram17_run (by decide +kernel)

private def box27020_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_12_gram16_right.bind (run row27020Orientation.signs 13 0x973292712130321092b7329792a69375a27532752173a7539753))).map Grid.toRows)
private def box27020_12_gram18_run0 : Option (Grid 12) := box27020_12_gram18_run0Rows.map Grid.ofRows
private theorem box27020_12_gram18_run0_eq : (box27020_12_gram16_right.bind (run row27020Orientation.signs 13 0x973292712130321092b7329792a69375a27532752173a7539753)) = box27020_12_gram18_run0 := by decide +kernel

private theorem box27020_12_gram18_run : box27020_12_gram16_right.bind (run row27020Orientation.signs 13 0x973292712130321092b7329792a69375a27532752173a7539753) = box27020_12_gram18_run0 :=
  box27020_12_gram18_run0_eq

def box27020_12_gram18 : Tree 12 := .close 13 0x973292712130321092b7329792a69375a27532752173a7539753
private theorem box27020_12_gram18_checked : box27020_12_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box27020_12_gram18_run (by decide +kernel)

def box27020_12_gram16 : Tree 12 := .split 7 0x9253b375b175b597975193419175 3 7 (133108425894682) box27020_12_gram17 box27020_12_gram18
private theorem box27020_12_gram16_checked : box27020_12_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box27020_12_gram16_run box27020_12_gram16_left_eq box27020_12_gram16_right_eq box27020_12_gram17_checked box27020_12_gram18_checked

def box27020_12_gram14 : Tree 12 := .split 3 0x96a79375a753 1 7 (-75058682487499) box27020_12_gram15 box27020_12_gram16
private theorem box27020_12_gram14_checked : box27020_12_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_12_gram14_run box27020_12_gram14_left_eq box27020_12_gram14_right_eq box27020_12_gram15_checked box27020_12_gram16_checked

def box27020_12_gram2 : Tree 12 := .split 5 0x7495b175215054103210 3 7 (97601671091274) box27020_12_gram3 box27020_12_gram14
private theorem box27020_12_gram2_checked : box27020_12_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_12_gram2_run box27020_12_gram2_left_eq box27020_12_gram2_right_eq box27020_12_gram3_checked box27020_12_gram14_checked

def box27020_12_gram0 : Tree 12 := .split 26 0x5041502121509154705254915041541096a791545491a781502121505410b5977395b19571959275915497535043a15254915021 1 7 (-115357041484986) box27020_12_gram1 box27020_12_gram2
private theorem box27020_12_gram0_checked : box27020_12_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_12_start = true :=
  Tree.checkToFrom_split_eq box27020_12_gram0_run box27020_12_gram0_left_eq box27020_12_gram0_right_eq box27020_12_gram1_checked box27020_12_gram2_checked

def box27020_12 : CoherenceTree 12 := .box box27020_12_gram0

theorem box27020_12_checked : box27020_12.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27020_12_gram0)
    box27020_12_start_eq box27020_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
