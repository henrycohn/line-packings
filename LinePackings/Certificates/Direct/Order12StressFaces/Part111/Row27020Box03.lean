module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27020_3_start : Option (Grid 12) := box27020_3_startRows.map Grid.ofRows
private theorem box27020_3_start_eq : (some (angleStart row27020Pattern row27020Cuts (204896190859312, 205265626766245))) = box27020_3_start := by decide +kernel

private def box27020_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_start.bind (run row27020Orientation.signs 32 0x934121509154504150212150541054915041915454915021215054109154504150212150541098a1549150415021215096b5b495b1959275b2659154a15261525491))).map Grid.toRows)
private def box27020_3_gram0_run0 : Option (Grid 12) := box27020_3_gram0_run0Rows.map Grid.ofRows
private theorem box27020_3_gram0_run0_eq : (box27020_3_start.bind (run row27020Orientation.signs 32 0x934121509154504150212150541054915041915454915021215054109154504150212150541098a1549150415021215096b5b495b1959275b2659154a15261525491)) = box27020_3_gram0_run0 := by decide +kernel

private def box27020_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram0_run0.bind (run row27020Orientation.signs 1 0x9341))).map Grid.toRows)
private def box27020_3_gram0_run32 : Option (Grid 12) := box27020_3_gram0_run32Rows.map Grid.ofRows
private theorem box27020_3_gram0_run32_eq : (box27020_3_gram0_run0.bind (run row27020Orientation.signs 1 0x9341)) = box27020_3_gram0_run32 := by decide +kernel

private theorem box27020_3_gram0_run : box27020_3_start.bind (run row27020Orientation.signs 33 0x934121509154504150212150541054915041915454915021215054109154504150212150541098a1549150415021215096b5b495b1959275b2659154a15261525491) = box27020_3_gram0_run32 :=
  run_from_eq row27020Orientation.signs 32 1 0x934121509154504150212150541054915041915454915021215054109154504150212150541098a1549150415021215096b5b495b1959275b2659154a15261525491 box27020_3_gram0_run0_eq (box27020_3_gram0_run32_eq)

private def box27020_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram0_run32 0 0 1 7 (-111046945961444) false).map Grid.toRows)
private def box27020_3_gram0_left : Option (Grid 12) := box27020_3_gram0_leftRows.map Grid.ofRows
private theorem box27020_3_gram0_left_eq : splitChild? row27020Orientation.signs box27020_3_gram0_run32 0 0 1 7 (-111046945961444) false = box27020_3_gram0_left := by decide +kernel

private def box27020_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram0_run32 0 0 1 7 (-111046945961444) true).map Grid.toRows)
private def box27020_3_gram0_right : Option (Grid 12) := box27020_3_gram0_rightRows.map Grid.ofRows
private theorem box27020_3_gram0_right_eq : splitChild? row27020Orientation.signs box27020_3_gram0_run32 0 0 1 7 (-111046945961444) true = box27020_3_gram0_right := by decide +kernel

private def box27020_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram0_left.bind (run row27020Orientation.signs 32 0x312021a992b632959253914393529681a28193412130321092b63295b2539143b3729352934121303210b5973295b3949753b25391439352934121303210b4953295b394914393412130329591439341b597b387914393529341734192a6a175914393527451713061b896a7a287b18792a6a286a781827170413210))).map Grid.toRows)
private def box27020_3_gram1_run0 : Option (Grid 12) := box27020_3_gram1_run0Rows.map Grid.ofRows
private theorem box27020_3_gram1_run0_eq : (box27020_3_gram0_left.bind (run row27020Orientation.signs 32 0x312021a992b632959253914393529681a28193412130321092b63295b2539143b3729352934121303210b5973295b3949753b25391439352934121303210b4953295b394914393412130329591439341b597b387914393529341734192a6a175914393527451713061b896a7a287b18792a6a286a781827170413210)) = box27020_3_gram1_run0 := by decide +kernel

private def box27020_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram1_run0.bind (run row27020Orientation.signs 30 0x312021a992b632959253914393529681a28193412130321092b63295b2539143b3729352934121303210b5973295b3949753b2539143935293412130))).map Grid.toRows)
private def box27020_3_gram1_run32 : Option (Grid 12) := box27020_3_gram1_run32Rows.map Grid.ofRows
private theorem box27020_3_gram1_run32_eq : (box27020_3_gram1_run0.bind (run row27020Orientation.signs 30 0x312021a992b632959253914393529681a28193412130321092b63295b2539143b3729352934121303210b5973295b3949753b2539143935293412130)) = box27020_3_gram1_run32 := by decide +kernel

private theorem box27020_3_gram1_run : box27020_3_gram0_left.bind (run row27020Orientation.signs 62 0x312021a992b632959253914393529681a28193412130321092b63295b2539143b3729352934121303210b5973295b3949753b25391439352934121303210b4953295b394914393412130329591439341b597b387914393529341734192a6a175914393527451713061b896a7a287b18792a6a286a781827170413210) = box27020_3_gram1_run32 :=
  run_from_eq row27020Orientation.signs 32 30 0x312021a992b632959253914393529681a28193412130321092b63295b2539143b3729352934121303210b5973295b3949753b25391439352934121303210b4953295b394914393412130329591439341b597b387914393529341734192a6a175914393527451713061b896a7a287b18792a6a286a781827170413210 box27020_3_gram1_run0_eq (box27020_3_gram1_run32_eq)

def box27020_3_gram1 : Tree 12 := .close 62 0x312021a992b632959253914393529681a28193412130321092b63295b2539143b3729352934121303210b5973295b3949753b25391439352934121303210b4953295b394914393412130329591439341b597b387914393529341734192a6a175914393527451713061b896a7a287b18792a6a286a781827170413210
private theorem box27020_3_gram1_checked : box27020_3_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_3_gram1_run (by decide +kernel)

private def box27020_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram0_right.bind (run row27020Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27020_3_gram2_run0 : Option (Grid 12) := box27020_3_gram2_run0Rows.map Grid.ofRows
private theorem box27020_3_gram2_run0_eq : (box27020_3_gram0_right.bind (run row27020Orientation.signs 1 0x3210)) = box27020_3_gram2_run0 := by decide +kernel

private theorem box27020_3_gram2_run : box27020_3_gram0_right.bind (run row27020Orientation.signs 1 0x3210) = box27020_3_gram2_run0 :=
  box27020_3_gram2_run0_eq

private def box27020_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram2_run0 0 0 3 7 (101299225974199) false).map Grid.toRows)
private def box27020_3_gram2_left : Option (Grid 12) := box27020_3_gram2_leftRows.map Grid.ofRows
private theorem box27020_3_gram2_left_eq : splitChild? row27020Orientation.signs box27020_3_gram2_run0 0 0 3 7 (101299225974199) false = box27020_3_gram2_left := by decide +kernel

private def box27020_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram2_run0 0 0 3 7 (101299225974199) true).map Grid.toRows)
private def box27020_3_gram2_right : Option (Grid 12) := box27020_3_gram2_rightRows.map Grid.ofRows
private theorem box27020_3_gram2_right_eq : splitChild? row27020Orientation.signs box27020_3_gram2_run0 0 0 3 7 (101299225974199) true = box27020_3_gram2_right := by decide +kernel

private def box27020_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_3_gram3_run0 : Option (Grid 12) := box27020_3_gram3_run0Rows.map Grid.ofRows
private theorem box27020_3_gram3_run0_eq : (box27020_3_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_3_gram3_run0 := by decide +kernel

private theorem box27020_3_gram3_run : box27020_3_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_3_gram3_run0 :=
  box27020_3_gram3_run0_eq

private def box27020_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram3_run0 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27020_3_gram3_left : Option (Grid 12) := box27020_3_gram3_leftRows.map Grid.ofRows
private theorem box27020_3_gram3_left_eq : splitChild? row27020Orientation.signs box27020_3_gram3_run0 0 0 1 7 (-63937605559043) false = box27020_3_gram3_left := by decide +kernel

private def box27020_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram3_run0 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27020_3_gram3_right : Option (Grid 12) := box27020_3_gram3_rightRows.map Grid.ofRows
private theorem box27020_3_gram3_right_eq : splitChild? row27020Orientation.signs box27020_3_gram3_run0 0 0 1 7 (-63937605559043) true = box27020_3_gram3_right := by decide +kernel

private def box27020_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram3_left.bind (run row27020Orientation.signs 2 0x82717451))).map Grid.toRows)
private def box27020_3_gram4_run0 : Option (Grid 12) := box27020_3_gram4_run0Rows.map Grid.ofRows
private theorem box27020_3_gram4_run0_eq : (box27020_3_gram3_left.bind (run row27020Orientation.signs 2 0x82717451)) = box27020_3_gram4_run0 := by decide +kernel

private theorem box27020_3_gram4_run : box27020_3_gram3_left.bind (run row27020Orientation.signs 2 0x82717451) = box27020_3_gram4_run0 :=
  box27020_3_gram4_run0_eq

private def box27020_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram4_run0 0 0 3 7 (59063745565420) false).map Grid.toRows)
private def box27020_3_gram4_left : Option (Grid 12) := box27020_3_gram4_leftRows.map Grid.ofRows
private theorem box27020_3_gram4_left_eq : splitChild? row27020Orientation.signs box27020_3_gram4_run0 0 0 3 7 (59063745565420) false = box27020_3_gram4_left := by decide +kernel

private def box27020_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram4_run0 0 0 3 7 (59063745565420) true).map Grid.toRows)
private def box27020_3_gram4_right : Option (Grid 12) := box27020_3_gram4_rightRows.map Grid.ofRows
private theorem box27020_3_gram4_right_eq : splitChild? row27020Orientation.signs box27020_3_gram4_run0 0 0 3 7 (59063745565420) true = box27020_3_gram4_right := by decide +kernel

private def box27020_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_3_gram5_run0 : Option (Grid 12) := box27020_3_gram5_run0Rows.map Grid.ofRows
private theorem box27020_3_gram5_run0_eq : (box27020_3_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_3_gram5_run0 := by decide +kernel

private theorem box27020_3_gram5_run : box27020_3_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_3_gram5_run0 :=
  box27020_3_gram5_run0_eq

private def box27020_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram5_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27020_3_gram5_left : Option (Grid 12) := box27020_3_gram5_leftRows.map Grid.ofRows
private theorem box27020_3_gram5_left_eq : splitChild? row27020Orientation.signs box27020_3_gram5_run0 0 0 1 7 (-87492275760244) false = box27020_3_gram5_left := by decide +kernel

private def box27020_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram5_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27020_3_gram5_right : Option (Grid 12) := box27020_3_gram5_rightRows.map Grid.ofRows
private theorem box27020_3_gram5_right_eq : splitChild? row27020Orientation.signs box27020_3_gram5_run0 0 0 1 7 (-87492275760244) true = box27020_3_gram5_right := by decide +kernel

private def box27020_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram5_left.bind (run row27020Orientation.signs 7 0x96a7b187b174a781547197417431))).map Grid.toRows)
private def box27020_3_gram6_run0 : Option (Grid 12) := box27020_3_gram6_run0Rows.map Grid.ofRows
private theorem box27020_3_gram6_run0_eq : (box27020_3_gram5_left.bind (run row27020Orientation.signs 7 0x96a7b187b174a781547197417431)) = box27020_3_gram6_run0 := by decide +kernel

private theorem box27020_3_gram6_run : box27020_3_gram5_left.bind (run row27020Orientation.signs 7 0x96a7b187b174a781547197417431) = box27020_3_gram6_run0 :=
  box27020_3_gram6_run0_eq

private def box27020_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram6_run0 0 0 3 7 (37946005361031) false).map Grid.toRows)
private def box27020_3_gram6_left : Option (Grid 12) := box27020_3_gram6_leftRows.map Grid.ofRows
private theorem box27020_3_gram6_left_eq : splitChild? row27020Orientation.signs box27020_3_gram6_run0 0 0 3 7 (37946005361031) false = box27020_3_gram6_left := by decide +kernel

private def box27020_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram6_run0 0 0 3 7 (37946005361031) true).map Grid.toRows)
private def box27020_3_gram6_right : Option (Grid 12) := box27020_3_gram6_rightRows.map Grid.ofRows
private theorem box27020_3_gram6_right_eq : splitChild? row27020Orientation.signs box27020_3_gram6_run0 0 0 3 7 (37946005361031) true = box27020_3_gram6_right := by decide +kernel

private def box27020_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram6_left.bind (run row27020Orientation.signs 21 0x32b7b394b2539352b34193415341327092b7b597b184b174915484739753b47154715371974174317031))).map Grid.toRows)
private def box27020_3_gram7_run0 : Option (Grid 12) := box27020_3_gram7_run0Rows.map Grid.ofRows
private theorem box27020_3_gram7_run0_eq : (box27020_3_gram6_left.bind (run row27020Orientation.signs 21 0x32b7b394b2539352b34193415341327092b7b597b184b174915484739753b47154715371974174317031)) = box27020_3_gram7_run0 := by decide +kernel

private theorem box27020_3_gram7_run : box27020_3_gram6_left.bind (run row27020Orientation.signs 21 0x32b7b394b2539352b34193415341327092b7b597b184b174915484739753b47154715371974174317031) = box27020_3_gram7_run0 :=
  box27020_3_gram7_run0_eq

def box27020_3_gram7 : Tree 12 := .close 21 0x32b7b394b2539352b34193415341327092b7b597b184b174915484739753b47154715371974174317031
private theorem box27020_3_gram7_checked : box27020_3_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27020_3_gram7_run (by decide +kernel)

private def box27020_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram6_right.bind (run row27020Orientation.signs 29 0x321032b721b7b175b394b2539352b54092b6b054b573b453b253b072b3525491b281b371b05193413270b597b17491749753b471537174317031))).map Grid.toRows)
private def box27020_3_gram8_run0 : Option (Grid 12) := box27020_3_gram8_run0Rows.map Grid.ofRows
private theorem box27020_3_gram8_run0_eq : (box27020_3_gram6_right.bind (run row27020Orientation.signs 29 0x321032b721b7b175b394b2539352b54092b6b054b573b453b253b072b3525491b281b371b05193413270b597b17491749753b471537174317031)) = box27020_3_gram8_run0 := by decide +kernel

private theorem box27020_3_gram8_run : box27020_3_gram6_right.bind (run row27020Orientation.signs 29 0x321032b721b7b175b394b2539352b54092b6b054b573b453b253b072b3525491b281b371b05193413270b597b17491749753b471537174317031) = box27020_3_gram8_run0 :=
  box27020_3_gram8_run0_eq

def box27020_3_gram8 : Tree 12 := .close 29 0x321032b721b7b175b394b2539352b54092b6b054b573b453b253b072b3525491b281b371b05193413270b597b17491749753b471537174317031
private theorem box27020_3_gram8_checked : box27020_3_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27020_3_gram8_run (by decide +kernel)

def box27020_3_gram6 : Tree 12 := .split 7 0x96a7b187b174a781547197417431 3 7 (37946005361031) box27020_3_gram7 box27020_3_gram8
private theorem box27020_3_gram6_checked : box27020_3_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27020_3_gram6_run box27020_3_gram6_left_eq box27020_3_gram6_right_eq box27020_3_gram7_checked box27020_3_gram8_checked

private def box27020_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram5_right.bind (run row27020Orientation.signs 28 0x42b992b742b7b475b593b25392534253b35293525491b37197514251974193415341327092b7b597b1749174547197517451974174317031))).map Grid.toRows)
private def box27020_3_gram9_run0 : Option (Grid 12) := box27020_3_gram9_run0Rows.map Grid.ofRows
private theorem box27020_3_gram9_run0_eq : (box27020_3_gram5_right.bind (run row27020Orientation.signs 28 0x42b992b742b7b475b593b25392534253b35293525491b37197514251974193415341327092b7b597b1749174547197517451974174317031)) = box27020_3_gram9_run0 := by decide +kernel

private theorem box27020_3_gram9_run : box27020_3_gram5_right.bind (run row27020Orientation.signs 28 0x42b992b742b7b475b593b25392534253b35293525491b37197514251974193415341327092b7b597b1749174547197517451974174317031) = box27020_3_gram9_run0 :=
  box27020_3_gram9_run0_eq

def box27020_3_gram9 : Tree 12 := .close 28 0x42b992b742b7b475b593b25392534253b35293525491b37197514251974193415341327092b7b597b1749174547197517451974174317031
private theorem box27020_3_gram9_checked : box27020_3_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_3_gram9_run (by decide +kernel)

def box27020_3_gram5 : Tree 12 := .split 1 0xb387 1 7 (-87492275760244) box27020_3_gram6 box27020_3_gram9
private theorem box27020_3_gram5_checked : box27020_3_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_3_gram5_run box27020_3_gram5_left_eq box27020_3_gram5_right_eq box27020_3_gram6_checked box27020_3_gram9_checked

private def box27020_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753))).map Grid.toRows)
private def box27020_3_gram10_run0 : Option (Grid 12) := box27020_3_gram10_run0Rows.map Grid.ofRows
private theorem box27020_3_gram10_run0_eq : (box27020_3_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753)) = box27020_3_gram10_run0 := by decide +kernel

private theorem box27020_3_gram10_run : box27020_3_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753) = box27020_3_gram10_run0 :=
  box27020_3_gram10_run0_eq

private def box27020_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram10_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27020_3_gram10_left : Option (Grid 12) := box27020_3_gram10_leftRows.map Grid.ofRows
private theorem box27020_3_gram10_left_eq : splitChild? row27020Orientation.signs box27020_3_gram10_run0 0 0 1 7 (-87492275760244) false = box27020_3_gram10_left := by decide +kernel

private def box27020_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram10_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27020_3_gram10_right : Option (Grid 12) := box27020_3_gram10_rightRows.map Grid.ofRows
private theorem box27020_3_gram10_right_eq : splitChild? row27020Orientation.signs box27020_3_gram10_run0 0 0 1 7 (-87492275760244) true = box27020_3_gram10_right := by decide +kernel

private def box27020_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram10_left.bind (run row27020Orientation.signs 32 0xb3753210b59797539352745121305410321092b6b253502121303210b37521303210b59797539352423121304210321092b6b25360525041213096a7a7815471327174517431))).map Grid.toRows)
private def box27020_3_gram11_run0 : Option (Grid 12) := box27020_3_gram11_run0Rows.map Grid.ofRows
private theorem box27020_3_gram11_run0_eq : (box27020_3_gram10_left.bind (run row27020Orientation.signs 32 0xb3753210b59797539352745121305410321092b6b253502121303210b37521303210b59797539352423121304210321092b6b25360525041213096a7a7815471327174517431)) = box27020_3_gram11_run0 := by decide +kernel

private def box27020_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram11_run0.bind (run row27020Orientation.signs 3 0xb3753210b597))).map Grid.toRows)
private def box27020_3_gram11_run32 : Option (Grid 12) := box27020_3_gram11_run32Rows.map Grid.ofRows
private theorem box27020_3_gram11_run32_eq : (box27020_3_gram11_run0.bind (run row27020Orientation.signs 3 0xb3753210b597)) = box27020_3_gram11_run32 := by decide +kernel

private theorem box27020_3_gram11_run : box27020_3_gram10_left.bind (run row27020Orientation.signs 35 0xb3753210b59797539352745121305410321092b6b253502121303210b37521303210b59797539352423121304210321092b6b25360525041213096a7a7815471327174517431) = box27020_3_gram11_run32 :=
  run_from_eq row27020Orientation.signs 32 3 0xb3753210b59797539352745121305410321092b6b253502121303210b37521303210b59797539352423121304210321092b6b25360525041213096a7a7815471327174517431 box27020_3_gram11_run0_eq (box27020_3_gram11_run32_eq)

private def box27020_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram11_run32 0 0 3 7 (80181485769809) false).map Grid.toRows)
private def box27020_3_gram11_left : Option (Grid 12) := box27020_3_gram11_leftRows.map Grid.ofRows
private theorem box27020_3_gram11_left_eq : splitChild? row27020Orientation.signs box27020_3_gram11_run32 0 0 3 7 (80181485769809) false = box27020_3_gram11_left := by decide +kernel

private def box27020_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram11_run32 0 0 3 7 (80181485769809) true).map Grid.toRows)
private def box27020_3_gram11_right : Option (Grid 12) := box27020_3_gram11_rightRows.map Grid.ofRows
private theorem box27020_3_gram11_right_eq : splitChild? row27020Orientation.signs box27020_3_gram11_run32 0 0 3 7 (80181485769809) true = box27020_3_gram11_right := by decide +kernel

private def box27020_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram11_left.bind (run row27020Orientation.signs 32 0xb054b053b043b472b372b07270327421542132402140423042b732b7b394b453b253b352b39493529341b45092b6b086917480739753b253b372b072537174317031))).map Grid.toRows)
private def box27020_3_gram12_run0 : Option (Grid 12) := box27020_3_gram12_run0Rows.map Grid.ofRows
private theorem box27020_3_gram12_run0_eq : (box27020_3_gram11_left.bind (run row27020Orientation.signs 32 0xb054b053b043b472b372b07270327421542132402140423042b732b7b394b453b253b352b39493529341b45092b6b086917480739753b253b372b072537174317031)) = box27020_3_gram12_run0 := by decide +kernel

private def box27020_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram12_run0.bind (run row27020Orientation.signs 1 0xb054))).map Grid.toRows)
private def box27020_3_gram12_run32 : Option (Grid 12) := box27020_3_gram12_run32Rows.map Grid.ofRows
private theorem box27020_3_gram12_run32_eq : (box27020_3_gram12_run0.bind (run row27020Orientation.signs 1 0xb054)) = box27020_3_gram12_run32 := by decide +kernel

private theorem box27020_3_gram12_run : box27020_3_gram11_left.bind (run row27020Orientation.signs 33 0xb054b053b043b472b372b07270327421542132402140423042b732b7b394b453b253b352b39493529341b45092b6b086917480739753b253b372b072537174317031) = box27020_3_gram12_run32 :=
  run_from_eq row27020Orientation.signs 32 1 0xb054b053b043b472b372b07270327421542132402140423042b732b7b394b453b253b352b39493529341b45092b6b086917480739753b253b372b072537174317031 box27020_3_gram12_run0_eq (box27020_3_gram12_run32_eq)

def box27020_3_gram12 : Tree 12 := .close 33 0xb054b053b043b472b372b07270327421542132402140423042b732b7b394b453b253b352b39493529341b45092b6b086917480739753b253b372b072537174317031
private theorem box27020_3_gram12_checked : box27020_3_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box27020_3_gram12_run (by decide +kernel)

private def box27020_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram11_right.bind (run row27020Orientation.signs 25 0x312032b7b3949354b453b253b352935254717451532121305410321092b6b495b39493542173b2535043b372547132717431))).map Grid.toRows)
private def box27020_3_gram13_run0 : Option (Grid 12) := box27020_3_gram13_run0Rows.map Grid.ofRows
private theorem box27020_3_gram13_run0_eq : (box27020_3_gram11_right.bind (run row27020Orientation.signs 25 0x312032b7b3949354b453b253b352935254717451532121305410321092b6b495b39493542173b2535043b372547132717431)) = box27020_3_gram13_run0 := by decide +kernel

private theorem box27020_3_gram13_run : box27020_3_gram11_right.bind (run row27020Orientation.signs 25 0x312032b7b3949354b453b253b352935254717451532121305410321092b6b495b39493542173b2535043b372547132717431) = box27020_3_gram13_run0 :=
  box27020_3_gram13_run0_eq

def box27020_3_gram13 : Tree 12 := .close 25 0x312032b7b3949354b453b253b352935254717451532121305410321092b6b495b39493542173b2535043b372547132717431
private theorem box27020_3_gram13_checked : box27020_3_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box27020_3_gram13_run (by decide +kernel)

def box27020_3_gram11 : Tree 12 := .split 35 0xb3753210b59797539352745121305410321092b6b253502121303210b37521303210b59797539352423121304210321092b6b25360525041213096a7a7815471327174517431 3 7 (80181485769809) box27020_3_gram12 box27020_3_gram13
private theorem box27020_3_gram11_checked : box27020_3_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box27020_3_gram11_run box27020_3_gram11_left_eq box27020_3_gram11_right_eq box27020_3_gram12_checked box27020_3_gram13_checked

private def box27020_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram10_right.bind (run row27020Orientation.signs 2 0xb253b175))).map Grid.toRows)
private def box27020_3_gram14_run0 : Option (Grid 12) := box27020_3_gram14_run0Rows.map Grid.ofRows
private theorem box27020_3_gram14_run0_eq : (box27020_3_gram10_right.bind (run row27020Orientation.signs 2 0xb253b175)) = box27020_3_gram14_run0 := by decide +kernel

private theorem box27020_3_gram14_run : box27020_3_gram10_right.bind (run row27020Orientation.signs 2 0xb253b175) = box27020_3_gram14_run0 :=
  box27020_3_gram14_run0_eq

private def box27020_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram14_run0 0 0 3 7 (80181485769809) false).map Grid.toRows)
private def box27020_3_gram14_left : Option (Grid 12) := box27020_3_gram14_leftRows.map Grid.ofRows
private theorem box27020_3_gram14_left_eq : splitChild? row27020Orientation.signs box27020_3_gram14_run0 0 0 3 7 (80181485769809) false = box27020_3_gram14_left := by decide +kernel

private def box27020_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram14_run0 0 0 3 7 (80181485769809) true).map Grid.toRows)
private def box27020_3_gram14_right : Option (Grid 12) := box27020_3_gram14_rightRows.map Grid.ofRows
private theorem box27020_3_gram14_right_eq : splitChild? row27020Orientation.signs box27020_3_gram14_run0 0 0 3 7 (80181485769809) true = box27020_3_gram14_right := by decide +kernel

private def box27020_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram14_left.bind (run row27020Orientation.signs 24 0x321032b721b732b5b394b173b253b3529352b371934153413270b45092b7b387b1749174b0725471b071974174317031))).map Grid.toRows)
private def box27020_3_gram15_run0 : Option (Grid 12) := box27020_3_gram15_run0Rows.map Grid.ofRows
private theorem box27020_3_gram15_run0_eq : (box27020_3_gram14_left.bind (run row27020Orientation.signs 24 0x321032b721b732b5b394b173b253b3529352b371934153413270b45092b7b387b1749174b0725471b071974174317031)) = box27020_3_gram15_run0 := by decide +kernel

private theorem box27020_3_gram15_run : box27020_3_gram14_left.bind (run row27020Orientation.signs 24 0x321032b721b732b5b394b173b253b3529352b371934153413270b45092b7b387b1749174b0725471b071974174317031) = box27020_3_gram15_run0 :=
  box27020_3_gram15_run0_eq

def box27020_3_gram15 : Tree 12 := .close 24 0x321032b721b732b5b394b173b253b3529352b371934153413270b45092b7b387b1749174b0725471b071974174317031
private theorem box27020_3_gram15_checked : box27020_3_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27020_3_gram15_run (by decide +kernel)

private def box27020_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram14_right.bind (run row27020Orientation.signs 32 0x312032b732b5b3949352934192b696b59174b5739753b453b3529352b450321092b6b253b372b072b281218096a7b375b075827381738073a7535371327174317031))).map Grid.toRows)
private def box27020_3_gram16_run0 : Option (Grid 12) := box27020_3_gram16_run0Rows.map Grid.ofRows
private theorem box27020_3_gram16_run0_eq : (box27020_3_gram14_right.bind (run row27020Orientation.signs 32 0x312032b732b5b3949352934192b696b59174b5739753b453b3529352b450321092b6b253b372b072b281218096a7b375b075827381738073a7535371327174317031)) = box27020_3_gram16_run0 := by decide +kernel

private def box27020_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram16_run0.bind (run row27020Orientation.signs 1 0x3120))).map Grid.toRows)
private def box27020_3_gram16_run32 : Option (Grid 12) := box27020_3_gram16_run32Rows.map Grid.ofRows
private theorem box27020_3_gram16_run32_eq : (box27020_3_gram16_run0.bind (run row27020Orientation.signs 1 0x3120)) = box27020_3_gram16_run32 := by decide +kernel

private theorem box27020_3_gram16_run : box27020_3_gram14_right.bind (run row27020Orientation.signs 33 0x312032b732b5b3949352934192b696b59174b5739753b453b3529352b450321092b6b253b372b072b281218096a7b375b075827381738073a7535371327174317031) = box27020_3_gram16_run32 :=
  run_from_eq row27020Orientation.signs 32 1 0x312032b732b5b3949352934192b696b59174b5739753b453b3529352b450321092b6b253b372b072b281218096a7b375b075827381738073a7535371327174317031 box27020_3_gram16_run0_eq (box27020_3_gram16_run32_eq)

def box27020_3_gram16 : Tree 12 := .close 33 0x312032b732b5b3949352934192b696b59174b5739753b453b3529352b450321092b6b253b372b072b281218096a7b375b075827381738073a7535371327174317031
private theorem box27020_3_gram16_checked : box27020_3_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27020_3_gram16_run (by decide +kernel)

def box27020_3_gram14 : Tree 12 := .split 2 0xb253b175 3 7 (80181485769809) box27020_3_gram15 box27020_3_gram16
private theorem box27020_3_gram14_checked : box27020_3_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box27020_3_gram14_run box27020_3_gram14_left_eq box27020_3_gram14_right_eq box27020_3_gram15_checked box27020_3_gram16_checked

def box27020_3_gram10 : Tree 12 := .split 3 0xb375b5979753 1 7 (-87492275760244) box27020_3_gram11 box27020_3_gram14
private theorem box27020_3_gram10_checked : box27020_3_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_3_gram10_run box27020_3_gram10_left_eq box27020_3_gram10_right_eq box27020_3_gram11_checked box27020_3_gram14_checked

def box27020_3_gram4 : Tree 12 := .split 2 0x82717451 3 7 (59063745565420) box27020_3_gram5 box27020_3_gram10
private theorem box27020_3_gram4_checked : box27020_3_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_3_gram4_run box27020_3_gram4_left_eq box27020_3_gram4_right_eq box27020_3_gram5_checked box27020_3_gram10_checked

private def box27020_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram3_right.bind (run row27020Orientation.signs 16 0x32107495b2532150705274515041b597b175b3945491937197519341b5979175))).map Grid.toRows)
private def box27020_3_gram17_run0 : Option (Grid 12) := box27020_3_gram17_run0Rows.map Grid.ofRows
private theorem box27020_3_gram17_run0_eq : (box27020_3_gram3_right.bind (run row27020Orientation.signs 16 0x32107495b2532150705274515041b597b175b3945491937197519341b5979175)) = box27020_3_gram17_run0 := by decide +kernel

private theorem box27020_3_gram17_run : box27020_3_gram3_right.bind (run row27020Orientation.signs 16 0x32107495b2532150705274515041b597b175b3945491937197519341b5979175) = box27020_3_gram17_run0 :=
  box27020_3_gram17_run0_eq

private def box27020_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram17_run0 0 0 3 7 (61766275598398) false).map Grid.toRows)
private def box27020_3_gram17_left : Option (Grid 12) := box27020_3_gram17_leftRows.map Grid.ofRows
private theorem box27020_3_gram17_left_eq : splitChild? row27020Orientation.signs box27020_3_gram17_run0 0 0 3 7 (61766275598398) false = box27020_3_gram17_left := by decide +kernel

private def box27020_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram17_run0 0 0 3 7 (61766275598398) true).map Grid.toRows)
private def box27020_3_gram17_right : Option (Grid 12) := box27020_3_gram17_rightRows.map Grid.ofRows
private theorem box27020_3_gram17_right_eq : splitChild? row27020Orientation.signs box27020_3_gram17_run0 0 0 3 7 (61766275598398) true = box27020_3_gram17_right := by decide +kernel

private def box27020_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram17_left.bind (run row27020Orientation.signs 3 0x417371437431))).map Grid.toRows)
private def box27020_3_gram18_run0 : Option (Grid 12) := box27020_3_gram18_run0Rows.map Grid.ofRows
private theorem box27020_3_gram18_run0_eq : (box27020_3_gram17_left.bind (run row27020Orientation.signs 3 0x417371437431)) = box27020_3_gram18_run0 := by decide +kernel

private theorem box27020_3_gram18_run : box27020_3_gram17_left.bind (run row27020Orientation.signs 3 0x417371437431) = box27020_3_gram18_run0 :=
  box27020_3_gram18_run0_eq

def box27020_3_gram18 : Tree 12 := .close 3 0x417371437431
private theorem box27020_3_gram18_checked : box27020_3_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box27020_3_gram18_run (by decide +kernel)

private def box27020_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram17_right.bind (run row27020Orientation.signs 32 0x4230321042b721b7b175b194325442535491b28182714251b4503250215042b79174b253b072b2818271975153415041b450b495b375b07591748273b072547174317031))).map Grid.toRows)
private def box27020_3_gram19_run0 : Option (Grid 12) := box27020_3_gram19_run0Rows.map Grid.ofRows
private theorem box27020_3_gram19_run0_eq : (box27020_3_gram17_right.bind (run row27020Orientation.signs 32 0x4230321042b721b7b175b194325442535491b28182714251b4503250215042b79174b253b072b2818271975153415041b450b495b375b07591748273b072547174317031)) = box27020_3_gram19_run0 := by decide +kernel

private def box27020_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram19_run0.bind (run row27020Orientation.signs 2 0x42303210))).map Grid.toRows)
private def box27020_3_gram19_run32 : Option (Grid 12) := box27020_3_gram19_run32Rows.map Grid.ofRows
private theorem box27020_3_gram19_run32_eq : (box27020_3_gram19_run0.bind (run row27020Orientation.signs 2 0x42303210)) = box27020_3_gram19_run32 := by decide +kernel

private theorem box27020_3_gram19_run : box27020_3_gram17_right.bind (run row27020Orientation.signs 34 0x4230321042b721b7b175b194325442535491b28182714251b4503250215042b79174b253b072b2818271975153415041b450b495b375b07591748273b072547174317031) = box27020_3_gram19_run32 :=
  run_from_eq row27020Orientation.signs 32 2 0x4230321042b721b7b175b194325442535491b28182714251b4503250215042b79174b253b072b2818271975153415041b450b495b375b07591748273b072547174317031 box27020_3_gram19_run0_eq (box27020_3_gram19_run32_eq)

def box27020_3_gram19 : Tree 12 := .close 34 0x4230321042b721b7b175b194325442535491b28182714251b4503250215042b79174b253b072b2818271975153415041b450b495b375b07591748273b072547174317031
private theorem box27020_3_gram19_checked : box27020_3_gram19.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box27020_3_gram19_run (by decide +kernel)

def box27020_3_gram17 : Tree 12 := .split 16 0x32107495b2532150705274515041b597b175b3945491937197519341b5979175 3 7 (61766275598398) box27020_3_gram18 box27020_3_gram19
private theorem box27020_3_gram17_checked : box27020_3_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box27020_3_gram17_run box27020_3_gram17_left_eq box27020_3_gram17_right_eq box27020_3_gram18_checked box27020_3_gram19_checked

def box27020_3_gram3 : Tree 12 := .split 1 0xb387 1 7 (-63937605559043) box27020_3_gram4 box27020_3_gram17
private theorem box27020_3_gram3_checked : box27020_3_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_3_gram3_run box27020_3_gram3_left_eq box27020_3_gram3_right_eq box27020_3_gram4_checked box27020_3_gram17_checked

private def box27020_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753))).map Grid.toRows)
private def box27020_3_gram20_run0 : Option (Grid 12) := box27020_3_gram20_run0Rows.map Grid.ofRows
private theorem box27020_3_gram20_run0_eq : (box27020_3_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753)) = box27020_3_gram20_run0 := by decide +kernel

private theorem box27020_3_gram20_run : box27020_3_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753) = box27020_3_gram20_run0 :=
  box27020_3_gram20_run0_eq

private def box27020_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram20_run0 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27020_3_gram20_left : Option (Grid 12) := box27020_3_gram20_leftRows.map Grid.ofRows
private theorem box27020_3_gram20_left_eq : splitChild? row27020Orientation.signs box27020_3_gram20_run0 0 0 1 7 (-63937605559043) false = box27020_3_gram20_left := by decide +kernel

private def box27020_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram20_run0 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27020_3_gram20_right : Option (Grid 12) := box27020_3_gram20_rightRows.map Grid.ofRows
private theorem box27020_3_gram20_right_eq : splitChild? row27020Orientation.signs box27020_3_gram20_run0 0 0 1 7 (-63937605559043) true = box27020_3_gram20_right := by decide +kernel

private def box27020_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram20_left.bind (run row27020Orientation.signs 20 0x31949352915221303210328792b682b6b253b372b281827173215321213032102130b187b1753271))).map Grid.toRows)
private def box27020_3_gram21_run0 : Option (Grid 12) := box27020_3_gram21_run0Rows.map Grid.ofRows
private theorem box27020_3_gram21_run0_eq : (box27020_3_gram20_left.bind (run row27020Orientation.signs 20 0x31949352915221303210328792b682b6b253b372b281827173215321213032102130b187b1753271)) = box27020_3_gram21_run0 := by decide +kernel

private theorem box27020_3_gram21_run : box27020_3_gram20_left.bind (run row27020Orientation.signs 20 0x31949352915221303210328792b682b6b253b372b281827173215321213032102130b187b1753271) = box27020_3_gram21_run0 :=
  box27020_3_gram21_run0_eq

def box27020_3_gram21 : Tree 12 := .close 20 0x31949352915221303210328792b682b6b253b372b281827173215321213032102130b187b1753271
private theorem box27020_3_gram21_checked : box27020_3_gram21.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box27020_3_gram21_run (by decide +kernel)

private def box27020_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram20_right.bind (run row27020Orientation.signs 9 0x32102150b375b1755041b597549197519175))).map Grid.toRows)
private def box27020_3_gram22_run0 : Option (Grid 12) := box27020_3_gram22_run0Rows.map Grid.ofRows
private theorem box27020_3_gram22_run0_eq : (box27020_3_gram20_right.bind (run row27020Orientation.signs 9 0x32102150b375b1755041b597549197519175)) = box27020_3_gram22_run0 := by decide +kernel

private theorem box27020_3_gram22_run : box27020_3_gram20_right.bind (run row27020Orientation.signs 9 0x32102150b375b1755041b597549197519175) = box27020_3_gram22_run0 :=
  box27020_3_gram22_run0_eq

private def box27020_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram22_run0 0 0 3 7 (143458095531677) false).map Grid.toRows)
private def box27020_3_gram22_left : Option (Grid 12) := box27020_3_gram22_leftRows.map Grid.ofRows
private theorem box27020_3_gram22_left_eq : splitChild? row27020Orientation.signs box27020_3_gram22_run0 0 0 3 7 (143458095531677) false = box27020_3_gram22_left := by decide +kernel

private def box27020_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_3_gram22_run0 0 0 3 7 (143458095531677) true).map Grid.toRows)
private def box27020_3_gram22_right : Option (Grid 12) := box27020_3_gram22_rightRows.map Grid.ofRows
private theorem box27020_3_gram22_right_eq : splitChild? row27020Orientation.signs box27020_3_gram22_run0 0 0 3 7 (143458095531677) true = box27020_3_gram22_right := by decide +kernel

private def box27020_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram22_left.bind (run row27020Orientation.signs 16 0xb862b281827121303210328782b6b28182712130328782b6b253b372b2818273))).map Grid.toRows)
private def box27020_3_gram23_run0 : Option (Grid 12) := box27020_3_gram23_run0Rows.map Grid.ofRows
private theorem box27020_3_gram23_run0_eq : (box27020_3_gram22_left.bind (run row27020Orientation.signs 16 0xb862b281827121303210328782b6b28182712130328782b6b253b372b2818273)) = box27020_3_gram23_run0 := by decide +kernel

private theorem box27020_3_gram23_run : box27020_3_gram22_left.bind (run row27020Orientation.signs 16 0xb862b281827121303210328782b6b28182712130328782b6b253b372b2818273) = box27020_3_gram23_run0 :=
  box27020_3_gram23_run0_eq

def box27020_3_gram23 : Tree 12 := .close 16 0xb862b281827121303210328782b6b28182712130328782b6b253b372b2818273
private theorem box27020_3_gram23_checked : box27020_3_gram23.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box27020_3_gram23_run (by decide +kernel)

private def box27020_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_3_gram22_right.bind (run row27020Orientation.signs 6 0xb86282b1b281827121303275))).map Grid.toRows)
private def box27020_3_gram24_run0 : Option (Grid 12) := box27020_3_gram24_run0Rows.map Grid.ofRows
private theorem box27020_3_gram24_run0_eq : (box27020_3_gram22_right.bind (run row27020Orientation.signs 6 0xb86282b1b281827121303275)) = box27020_3_gram24_run0 := by decide +kernel

private theorem box27020_3_gram24_run : box27020_3_gram22_right.bind (run row27020Orientation.signs 6 0xb86282b1b281827121303275) = box27020_3_gram24_run0 :=
  box27020_3_gram24_run0_eq

def box27020_3_gram24 : Tree 12 := .close 6 0xb86282b1b281827121303275
private theorem box27020_3_gram24_checked : box27020_3_gram24.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box27020_3_gram24_run (by decide +kernel)

def box27020_3_gram22 : Tree 12 := .split 9 0x32102150b375b1755041b597549197519175 3 7 (143458095531677) box27020_3_gram23 box27020_3_gram24
private theorem box27020_3_gram22_checked : box27020_3_gram22.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box27020_3_gram22_run box27020_3_gram22_left_eq box27020_3_gram22_right_eq box27020_3_gram23_checked box27020_3_gram24_checked

def box27020_3_gram20 : Tree 12 := .split 5 0xb37596a7b597a7539753 1 7 (-63937605559043) box27020_3_gram21 box27020_3_gram22
private theorem box27020_3_gram20_checked : box27020_3_gram20.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_3_gram20_run box27020_3_gram20_left_eq box27020_3_gram20_right_eq box27020_3_gram21_checked box27020_3_gram22_checked

def box27020_3_gram2 : Tree 12 := .split 1 0x3210 3 7 (101299225974199) box27020_3_gram3 box27020_3_gram20
private theorem box27020_3_gram2_checked : box27020_3_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_3_gram2_run box27020_3_gram2_left_eq box27020_3_gram2_right_eq box27020_3_gram3_checked box27020_3_gram20_checked

def box27020_3_gram0 : Tree 12 := .split 33 0x934121509154504150212150541054915041915454915021215054109154504150212150541098a1549150415021215096b5b495b1959275b2659154a15261525491 1 7 (-111046945961444) box27020_3_gram1 box27020_3_gram2
private theorem box27020_3_gram0_checked : box27020_3_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_3_start = true :=
  Tree.checkToFrom_split_eq box27020_3_gram0_run box27020_3_gram0_left_eq box27020_3_gram0_right_eq box27020_3_gram1_checked box27020_3_gram2_checked

def box27020_3 : CoherenceTree 12 := .box box27020_3_gram0

theorem box27020_3_checked : box27020_3.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27020_3_gram0)
    box27020_3_start_eq box27020_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
