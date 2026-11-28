module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box22938_1_start : Option (Grid 12) := box22938_1_startRows.map Grid.ofRows
private theorem box22938_1_start_eq : (some (angleStart row22938Pattern row22938Cuts (204157319045446, 204526754952379))) = box22938_1_start := by decide +kernel

private def box22938_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_start.bind (run row22938Orientation.signs 10 0x6152923021303210a28721656152648121602130))).map Grid.toRows)
private def box22938_1_gram0_run0 : Option (Grid 12) := box22938_1_gram0_run0Rows.map Grid.ofRows
private theorem box22938_1_gram0_run0_eq : (box22938_1_start.bind (run row22938Orientation.signs 10 0x6152923021303210a28721656152648121602130)) = box22938_1_gram0_run0 := by decide +kernel

private theorem box22938_1_gram0_run : box22938_1_start.bind (run row22938Orientation.signs 10 0x6152923021303210a28721656152648121602130) = box22938_1_gram0_run0 :=
  box22938_1_gram0_run0_eq

private def box22938_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram0_run0 0 0 4 5 (117553484021629) false).map Grid.toRows)
private def box22938_1_gram0_left : Option (Grid 12) := box22938_1_gram0_leftRows.map Grid.ofRows
private theorem box22938_1_gram0_left_eq : splitChild? row22938Orientation.signs box22938_1_gram0_run0 0 0 4 5 (117553484021629) false = box22938_1_gram0_left := by decide +kernel

private def box22938_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram0_run0 0 0 4 5 (117553484021629) true).map Grid.toRows)
private def box22938_1_gram0_right : Option (Grid 12) := box22938_1_gram0_rightRows.map Grid.ofRows
private theorem box22938_1_gram0_right_eq : splitChild? row22938Orientation.signs box22938_1_gram0_run0 0 0 4 5 (117553484021629) true = box22938_1_gram0_right := by decide +kernel

private def box22938_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram0_left.bind (run row22938Orientation.signs 12 0x635285325021649096402130321064514351954121303210))).map Grid.toRows)
private def box22938_1_gram1_run0 : Option (Grid 12) := box22938_1_gram1_run0Rows.map Grid.ofRows
private theorem box22938_1_gram1_run0_eq : (box22938_1_gram0_left.bind (run row22938Orientation.signs 12 0x635285325021649096402130321064514351954121303210)) = box22938_1_gram1_run0 := by decide +kernel

private theorem box22938_1_gram1_run : box22938_1_gram0_left.bind (run row22938Orientation.signs 12 0x635285325021649096402130321064514351954121303210) = box22938_1_gram1_run0 :=
  box22938_1_gram1_run0_eq

private def box22938_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram1_run0 0 0 4 5 (74066866909342) false).map Grid.toRows)
private def box22938_1_gram1_left : Option (Grid 12) := box22938_1_gram1_leftRows.map Grid.ofRows
private theorem box22938_1_gram1_left_eq : splitChild? row22938Orientation.signs box22938_1_gram1_run0 0 0 4 5 (74066866909342) false = box22938_1_gram1_left := by decide +kernel

private def box22938_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram1_run0 0 0 4 5 (74066866909342) true).map Grid.toRows)
private def box22938_1_gram1_right : Option (Grid 12) := box22938_1_gram1_rightRows.map Grid.ofRows
private theorem box22938_1_gram1_right_eq : splitChild? row22938Orientation.signs box22938_1_gram1_run0 0 0 4 5 (74066866909342) true = box22938_1_gram1_right := by decide +kernel

private def box22938_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram1_left.bind (run row22938Orientation.signs 9 0x43b9b386b485b875b8548754845143518541))).map Grid.toRows)
private def box22938_1_gram2_run0 : Option (Grid 12) := box22938_1_gram2_run0Rows.map Grid.ofRows
private theorem box22938_1_gram2_run0_eq : (box22938_1_gram1_left.bind (run row22938Orientation.signs 9 0x43b9b386b485b875b8548754845143518541)) = box22938_1_gram2_run0 := by decide +kernel

private theorem box22938_1_gram2_run : box22938_1_gram1_left.bind (run row22938Orientation.signs 9 0x43b9b386b485b875b8548754845143518541) = box22938_1_gram2_run0 :=
  box22938_1_gram2_run0_eq

def box22938_1_gram2 : Tree 12 := .close 9 0x43b9b386b485b875b8548754845143518541
private theorem box22938_1_gram2_checked : box22938_1_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_1_gram2_run (by decide +kernel)

private def box22938_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251))).map Grid.toRows)
private def box22938_1_gram3_run0 : Option (Grid 12) := box22938_1_gram3_run0Rows.map Grid.ofRows
private theorem box22938_1_gram3_run0_eq : (box22938_1_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251)) = box22938_1_gram3_run0 := by decide +kernel

private theorem box22938_1_gram3_run : box22938_1_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251) = box22938_1_gram3_run0 :=
  box22938_1_gram3_run0_eq

private def box22938_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram3_run0 0 0 0 5 (163547092179966) false).map Grid.toRows)
private def box22938_1_gram3_left : Option (Grid 12) := box22938_1_gram3_leftRows.map Grid.ofRows
private theorem box22938_1_gram3_left_eq : splitChild? row22938Orientation.signs box22938_1_gram3_run0 0 0 0 5 (163547092179966) false = box22938_1_gram3_left := by decide +kernel

private def box22938_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram3_run0 0 0 0 5 (163547092179966) true).map Grid.toRows)
private def box22938_1_gram3_right : Option (Grid 12) := box22938_1_gram3_rightRows.map Grid.ofRows
private theorem box22938_1_gram3_right_eq : splitChild? row22938Orientation.signs box22938_1_gram3_run0 0 0 0 5 (163547092179966) true = box22938_1_gram3_right := by decide +kernel

private def box22938_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram3_left.bind (run row22938Orientation.signs 31 0x40b5b065b094b4534382b462b0529052826140614351425192315021649042609160216064509540213061205310321092b6b25360524051502121505310))).map Grid.toRows)
private def box22938_1_gram4_run0 : Option (Grid 12) := box22938_1_gram4_run0Rows.map Grid.ofRows
private theorem box22938_1_gram4_run0_eq : (box22938_1_gram3_left.bind (run row22938Orientation.signs 31 0x40b5b065b094b4534382b462b0529052826140614351425192315021649042609160216064509540213061205310321092b6b25360524051502121505310)) = box22938_1_gram4_run0 := by decide +kernel

private theorem box22938_1_gram4_run : box22938_1_gram3_left.bind (run row22938Orientation.signs 31 0x40b5b065b094b4534382b462b0529052826140614351425192315021649042609160216064509540213061205310321092b6b25360524051502121505310) = box22938_1_gram4_run0 :=
  box22938_1_gram4_run0_eq

def box22938_1_gram4 : Tree 12 := .close 31 0x40b5b065b094b4534382b462b0529052826140614351425192315021649042609160216064509540213061205310321092b6b25360524051502121505310
private theorem box22938_1_gram4_checked : box22938_1_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_1_gram4_run (by decide +kernel)

private def box22938_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram3_right.bind (run row22938Orientation.signs 19 0x92a797b592539582985298328561923191602130321092a797b5615221609540605240515310))).map Grid.toRows)
private def box22938_1_gram5_run0 : Option (Grid 12) := box22938_1_gram5_run0Rows.map Grid.ofRows
private theorem box22938_1_gram5_run0_eq : (box22938_1_gram3_right.bind (run row22938Orientation.signs 19 0x92a797b592539582985298328561923191602130321092a797b5615221609540605240515310)) = box22938_1_gram5_run0 := by decide +kernel

private theorem box22938_1_gram5_run : box22938_1_gram3_right.bind (run row22938Orientation.signs 19 0x92a797b592539582985298328561923191602130321092a797b5615221609540605240515310) = box22938_1_gram5_run0 :=
  box22938_1_gram5_run0_eq

def box22938_1_gram5 : Tree 12 := .close 19 0x92a797b592539582985298328561923191602130321092a797b5615221609540605240515310
private theorem box22938_1_gram5_checked : box22938_1_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box22938_1_gram5_run (by decide +kernel)

def box22938_1_gram3 : Tree 12 := .split 3 0x964064324251 0 5 (163547092179966) box22938_1_gram4 box22938_1_gram5
private theorem box22938_1_gram3_checked : box22938_1_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_1_gram3_run box22938_1_gram3_left_eq box22938_1_gram3_right_eq box22938_1_gram4_checked box22938_1_gram5_checked

def box22938_1_gram1 : Tree 12 := .split 12 0x635285325021649096402130321064514351954121303210 4 5 (74066866909342) box22938_1_gram2 box22938_1_gram3
private theorem box22938_1_gram1_checked : box22938_1_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_1_gram1_run box22938_1_gram1_left_eq box22938_1_gram1_right_eq box22938_1_gram2_checked box22938_1_gram3_checked

private def box22938_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram0_right.bind (run row22938Orientation.signs 4 0x8561502121303210))).map Grid.toRows)
private def box22938_1_gram6_run0 : Option (Grid 12) := box22938_1_gram6_run0Rows.map Grid.ofRows
private theorem box22938_1_gram6_run0_eq : (box22938_1_gram0_right.bind (run row22938Orientation.signs 4 0x8561502121303210)) = box22938_1_gram6_run0 := by decide +kernel

private theorem box22938_1_gram6_run : box22938_1_gram0_right.bind (run row22938Orientation.signs 4 0x8561502121303210) = box22938_1_gram6_run0 :=
  box22938_1_gram6_run0_eq

private def box22938_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram6_run0 0 0 4 5 (161040119487004) false).map Grid.toRows)
private def box22938_1_gram6_left : Option (Grid 12) := box22938_1_gram6_leftRows.map Grid.ofRows
private theorem box22938_1_gram6_left_eq : splitChild? row22938Orientation.signs box22938_1_gram6_run0 0 0 4 5 (161040119487004) false = box22938_1_gram6_left := by decide +kernel

private def box22938_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram6_run0 0 0 4 5 (161040119487004) true).map Grid.toRows)
private def box22938_1_gram6_right : Option (Grid 12) := box22938_1_gram6_rightRows.map Grid.ofRows
private theorem box22938_1_gram6_right_eq : splitChild? row22938Orientation.signs box22938_1_gram6_run0 0 0 4 5 (161040119487004) true = box22938_1_gram6_right := by decide +kernel

private def box22938_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram6_left.bind (run row22938Orientation.signs 11 0x972070959582983292a797b595419231954091404051))).map Grid.toRows)
private def box22938_1_gram7_run0 : Option (Grid 12) := box22938_1_gram7_run0Rows.map Grid.ofRows
private theorem box22938_1_gram7_run0_eq : (box22938_1_gram6_left.bind (run row22938Orientation.signs 11 0x972070959582983292a797b595419231954091404051)) = box22938_1_gram7_run0 := by decide +kernel

private theorem box22938_1_gram7_run : box22938_1_gram6_left.bind (run row22938Orientation.signs 11 0x972070959582983292a797b595419231954091404051) = box22938_1_gram7_run0 :=
  box22938_1_gram7_run0_eq

def box22938_1_gram7 : Tree 12 := .close 11 0x972070959582983292a797b595419231954091404051
private theorem box22938_1_gram7_checked : box22938_1_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box22938_1_gram7_run (by decide +kernel)

private def box22938_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram6_right.bind (run row22938Orientation.signs 2 0x64514251))).map Grid.toRows)
private def box22938_1_gram8_run0 : Option (Grid 12) := box22938_1_gram8_run0Rows.map Grid.ofRows
private theorem box22938_1_gram8_run0_eq : (box22938_1_gram6_right.bind (run row22938Orientation.signs 2 0x64514251)) = box22938_1_gram8_run0 := by decide +kernel

private theorem box22938_1_gram8_run : box22938_1_gram6_right.bind (run row22938Orientation.signs 2 0x64514251) = box22938_1_gram8_run0 :=
  box22938_1_gram8_run0_eq

private def box22938_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram8_run0 0 0 0 5 (163547092179966) false).map Grid.toRows)
private def box22938_1_gram8_left : Option (Grid 12) := box22938_1_gram8_leftRows.map Grid.ofRows
private theorem box22938_1_gram8_left_eq : splitChild? row22938Orientation.signs box22938_1_gram8_run0 0 0 0 5 (163547092179966) false = box22938_1_gram8_left := by decide +kernel

private def box22938_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram8_run0 0 0 0 5 (163547092179966) true).map Grid.toRows)
private def box22938_1_gram8_right : Option (Grid 12) := box22938_1_gram8_rightRows.map Grid.ofRows
private theorem box22938_1_gram8_right_eq : splitChild? row22938Orientation.signs box22938_1_gram8_run0 0 0 0 5 (163547092179966) true = box22938_1_gram8_right := by decide +kernel

private def box22938_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram8_left.bind (run row22938Orientation.signs 19 0x92312130321092b6b25396329231916021609640213063105310321061526052405150212150))).map Grid.toRows)
private def box22938_1_gram9_run0 : Option (Grid 12) := box22938_1_gram9_run0Rows.map Grid.ofRows
private theorem box22938_1_gram9_run0_eq : (box22938_1_gram8_left.bind (run row22938Orientation.signs 19 0x92312130321092b6b25396329231916021609640213063105310321061526052405150212150)) = box22938_1_gram9_run0 := by decide +kernel

private theorem box22938_1_gram9_run : box22938_1_gram8_left.bind (run row22938Orientation.signs 19 0x92312130321092b6b25396329231916021609640213063105310321061526052405150212150) = box22938_1_gram9_run0 :=
  box22938_1_gram9_run0_eq

def box22938_1_gram9 : Tree 12 := .close 19 0x92312130321092b6b25396329231916021609640213063105310321061526052405150212150
private theorem box22938_1_gram9_checked : box22938_1_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box22938_1_gram9_run (by decide +kernel)

private def box22938_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram8_right.bind (run row22938Orientation.signs 12 0x803285618061923191609640615221303210216060525310))).map Grid.toRows)
private def box22938_1_gram10_run0 : Option (Grid 12) := box22938_1_gram10_run0Rows.map Grid.ofRows
private theorem box22938_1_gram10_run0_eq : (box22938_1_gram8_right.bind (run row22938Orientation.signs 12 0x803285618061923191609640615221303210216060525310)) = box22938_1_gram10_run0 := by decide +kernel

private theorem box22938_1_gram10_run : box22938_1_gram8_right.bind (run row22938Orientation.signs 12 0x803285618061923191609640615221303210216060525310) = box22938_1_gram10_run0 :=
  box22938_1_gram10_run0_eq

private def box22938_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram10_run0 0 0 4 5 (182783437219691) false).map Grid.toRows)
private def box22938_1_gram10_left : Option (Grid 12) := box22938_1_gram10_leftRows.map Grid.ofRows
private theorem box22938_1_gram10_left_eq : splitChild? row22938Orientation.signs box22938_1_gram10_run0 0 0 4 5 (182783437219691) false = box22938_1_gram10_left := by decide +kernel

private def box22938_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_1_gram10_run0 0 0 4 5 (182783437219691) true).map Grid.toRows)
private def box22938_1_gram10_right : Option (Grid 12) := box22938_1_gram10_rightRows.map Grid.ofRows
private theorem box22938_1_gram10_right_eq : splitChild? row22938Orientation.signs box22938_1_gram10_run0 0 0 4 5 (182783437219691) true = box22938_1_gram10_right := by decide +kernel

private def box22938_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram10_left.bind (run row22938Orientation.signs 28 0x60b9b098b09798b597b57095b875b0658792509296529052983285329541924142314390429096409520912092a797b54265405195419540))).map Grid.toRows)
private def box22938_1_gram11_run0 : Option (Grid 12) := box22938_1_gram11_run0Rows.map Grid.ofRows
private theorem box22938_1_gram11_run0_eq : (box22938_1_gram10_left.bind (run row22938Orientation.signs 28 0x60b9b098b09798b597b57095b875b0658792509296529052983285329541924142314390429096409520912092a797b54265405195419540)) = box22938_1_gram11_run0 := by decide +kernel

private theorem box22938_1_gram11_run : box22938_1_gram10_left.bind (run row22938Orientation.signs 28 0x60b9b098b09798b597b57095b875b0658792509296529052983285329541924142314390429096409520912092a797b54265405195419540) = box22938_1_gram11_run0 :=
  box22938_1_gram11_run0_eq

def box22938_1_gram11 : Tree 12 := .close 28 0x60b9b098b09798b597b57095b875b0658792509296529052983285329541924142314390429096409520912092a797b54265405195419540
private theorem box22938_1_gram11_checked : box22938_1_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box22938_1_gram11_run (by decide +kernel)

private def box22938_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_1_gram10_right.bind (run row22938Orientation.signs 31 0x312032b992b6b395b3659683b253215395436352983295415341923143909640324043104253914343515341423140314321439042536451405143214350))).map Grid.toRows)
private def box22938_1_gram12_run0 : Option (Grid 12) := box22938_1_gram12_run0Rows.map Grid.ofRows
private theorem box22938_1_gram12_run0_eq : (box22938_1_gram10_right.bind (run row22938Orientation.signs 31 0x312032b992b6b395b3659683b253215395436352983295415341923143909640324043104253914343515341423140314321439042536451405143214350)) = box22938_1_gram12_run0 := by decide +kernel

private theorem box22938_1_gram12_run : box22938_1_gram10_right.bind (run row22938Orientation.signs 31 0x312032b992b6b395b3659683b253215395436352983295415341923143909640324043104253914343515341423140314321439042536451405143214350) = box22938_1_gram12_run0 :=
  box22938_1_gram12_run0_eq

def box22938_1_gram12 : Tree 12 := .close 31 0x312032b992b6b395b3659683b253215395436352983295415341923143909640324043104253914343515341423140314321439042536451405143214350
private theorem box22938_1_gram12_checked : box22938_1_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box22938_1_gram12_run (by decide +kernel)

def box22938_1_gram10 : Tree 12 := .split 12 0x803285618061923191609640615221303210216060525310 4 5 (182783437219691) box22938_1_gram11 box22938_1_gram12
private theorem box22938_1_gram10_checked : box22938_1_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box22938_1_gram10_run box22938_1_gram10_left_eq box22938_1_gram10_right_eq box22938_1_gram11_checked box22938_1_gram12_checked

def box22938_1_gram8 : Tree 12 := .split 2 0x64514251 0 5 (163547092179966) box22938_1_gram9 box22938_1_gram10
private theorem box22938_1_gram8_checked : box22938_1_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box22938_1_gram8_run box22938_1_gram8_left_eq box22938_1_gram8_right_eq box22938_1_gram9_checked box22938_1_gram10_checked

def box22938_1_gram6 : Tree 12 := .split 4 0x8561502121303210 4 5 (161040119487004) box22938_1_gram7 box22938_1_gram8
private theorem box22938_1_gram6_checked : box22938_1_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_1_gram6_run box22938_1_gram6_left_eq box22938_1_gram6_right_eq box22938_1_gram7_checked box22938_1_gram8_checked

def box22938_1_gram0 : Tree 12 := .split 10 0x6152923021303210a28721656152648121602130 4 5 (117553484021629) box22938_1_gram1 box22938_1_gram6
private theorem box22938_1_gram0_checked : box22938_1_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_1_start = true :=
  Tree.checkToFrom_split_eq box22938_1_gram0_run box22938_1_gram0_left_eq box22938_1_gram0_right_eq box22938_1_gram1_checked box22938_1_gram6_checked

def box22938_1 : CoherenceTree 12 := .box box22938_1_gram0

theorem box22938_1_checked : box22938_1.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box22938_1_gram0)
    box22938_1_start_eq box22938_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
