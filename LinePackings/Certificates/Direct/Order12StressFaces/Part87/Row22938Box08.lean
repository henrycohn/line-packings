module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box22938_8_start : Option (Grid 12) := box22938_8_startRows.map Grid.ofRows
private theorem box22938_8_start_eq : (some (angleStart row22938Pattern row22938Cuts (206743370393976, 207112806300908))) = box22938_8_start := by decide +kernel

private def box22938_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_start.bind (run row22938Orientation.signs 4 0x6481216021303210))).map Grid.toRows)
private def box22938_8_gram0_run0 : Option (Grid 12) := box22938_8_gram0_run0Rows.map Grid.ofRows
private theorem box22938_8_gram0_run0_eq : (box22938_8_start.bind (run row22938Orientation.signs 4 0x6481216021303210)) = box22938_8_gram0_run0 := by decide +kernel

private theorem box22938_8_gram0_run : box22938_8_start.bind (run row22938Orientation.signs 4 0x6481216021303210) = box22938_8_gram0_run0 :=
  box22938_8_gram0_run0_eq

private def box22938_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram0_run0 0 0 4 5 (124690932558259) false).map Grid.toRows)
private def box22938_8_gram0_left : Option (Grid 12) := box22938_8_gram0_leftRows.map Grid.ofRows
private theorem box22938_8_gram0_left_eq : splitChild? row22938Orientation.signs box22938_8_gram0_run0 0 0 4 5 (124690932558259) false = box22938_8_gram0_left := by decide +kernel

private def box22938_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram0_run0 0 0 4 5 (124690932558259) true).map Grid.toRows)
private def box22938_8_gram0_right : Option (Grid 12) := box22938_8_gram0_rightRows.map Grid.ofRows
private theorem box22938_8_gram0_right_eq : splitChild? row22938Orientation.signs box22938_8_gram0_run0 0 0 4 5 (124690932558259) true = box22938_8_gram0_right := by decide +kernel

private def box22938_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram0_left.bind (run row22938Orientation.signs 14 0x54819541a28763528532502192302130321021303210435121303210))).map Grid.toRows)
private def box22938_8_gram1_run0 : Option (Grid 12) := box22938_8_gram1_run0Rows.map Grid.ofRows
private theorem box22938_8_gram1_run0_eq : (box22938_8_gram0_left.bind (run row22938Orientation.signs 14 0x54819541a28763528532502192302130321021303210435121303210)) = box22938_8_gram1_run0 := by decide +kernel

private theorem box22938_8_gram1_run : box22938_8_gram0_left.bind (run row22938Orientation.signs 14 0x54819541a28763528532502192302130321021303210435121303210) = box22938_8_gram1_run0 :=
  box22938_8_gram1_run0_eq

private def box22938_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram1_run0 0 0 4 5 (83480043519716) false).map Grid.toRows)
private def box22938_8_gram1_left : Option (Grid 12) := box22938_8_gram1_leftRows.map Grid.ofRows
private theorem box22938_8_gram1_left_eq : splitChild? row22938Orientation.signs box22938_8_gram1_run0 0 0 4 5 (83480043519716) false = box22938_8_gram1_left := by decide +kernel

private def box22938_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram1_run0 0 0 4 5 (83480043519716) true).map Grid.toRows)
private def box22938_8_gram1_right : Option (Grid 12) := box22938_8_gram1_rightRows.map Grid.ofRows
private theorem box22938_8_gram1_right_eq : splitChild? row22938Orientation.signs box22938_8_gram1_run0 0 0 4 5 (83480043519716) true = box22938_8_gram1_right := by decide +kernel

private def box22938_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram1_left.bind (run row22938Orientation.signs 17 0xb394b354b4535341b386b394b85443828432b4854285b87587548451435142518541))).map Grid.toRows)
private def box22938_8_gram2_run0 : Option (Grid 12) := box22938_8_gram2_run0Rows.map Grid.ofRows
private theorem box22938_8_gram2_run0_eq : (box22938_8_gram1_left.bind (run row22938Orientation.signs 17 0xb394b354b4535341b386b394b85443828432b4854285b87587548451435142518541)) = box22938_8_gram2_run0 := by decide +kernel

private theorem box22938_8_gram2_run : box22938_8_gram1_left.bind (run row22938Orientation.signs 17 0xb394b354b4535341b386b394b85443828432b4854285b87587548451435142518541) = box22938_8_gram2_run0 :=
  box22938_8_gram2_run0_eq

def box22938_8_gram2 : Tree 12 := .close 17 0xb394b354b4535341b386b394b85443828432b4854285b87587548451435142518541
private theorem box22938_8_gram2_checked : box22938_8_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_8_gram2_run (by decide +kernel)

private def box22938_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram1_right.bind (run row22938Orientation.signs 5 0x64909640643242514051))).map Grid.toRows)
private def box22938_8_gram3_run0 : Option (Grid 12) := box22938_8_gram3_run0Rows.map Grid.ofRows
private theorem box22938_8_gram3_run0_eq : (box22938_8_gram1_right.bind (run row22938Orientation.signs 5 0x64909640643242514051)) = box22938_8_gram3_run0 := by decide +kernel

private theorem box22938_8_gram3_run : box22938_8_gram1_right.bind (run row22938Orientation.signs 5 0x64909640643242514051) = box22938_8_gram3_run0 :=
  box22938_8_gram3_run0_eq

private def box22938_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram3_run0 0 0 0 5 (167282769042614) false).map Grid.toRows)
private def box22938_8_gram3_left : Option (Grid 12) := box22938_8_gram3_leftRows.map Grid.ofRows
private theorem box22938_8_gram3_left_eq : splitChild? row22938Orientation.signs box22938_8_gram3_run0 0 0 0 5 (167282769042614) false = box22938_8_gram3_left := by decide +kernel

private def box22938_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram3_run0 0 0 0 5 (167282769042614) true).map Grid.toRows)
private def box22938_8_gram3_right : Option (Grid 12) := box22938_8_gram3_rightRows.map Grid.ofRows
private theorem box22938_8_gram3_right_eq : splitChild? row22938Orientation.signs box22938_8_gram3_run0 0 0 0 5 (167282769042614) true = box22938_8_gram3_right := by decide +kernel

private def box22938_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram3_left.bind (run row22938Orientation.signs 23 0x952092a797b5956292315021916021609640954021306120321092b62165b2536152605240515021645021505310))).map Grid.toRows)
private def box22938_8_gram4_run0 : Option (Grid 12) := box22938_8_gram4_run0Rows.map Grid.ofRows
private theorem box22938_8_gram4_run0_eq : (box22938_8_gram3_left.bind (run row22938Orientation.signs 23 0x952092a797b5956292315021916021609640954021306120321092b62165b2536152605240515021645021505310)) = box22938_8_gram4_run0 := by decide +kernel

private theorem box22938_8_gram4_run : box22938_8_gram3_left.bind (run row22938Orientation.signs 23 0x952092a797b5956292315021916021609640954021306120321092b62165b2536152605240515021645021505310) = box22938_8_gram4_run0 :=
  box22938_8_gram4_run0_eq

def box22938_8_gram4 : Tree 12 := .close 23 0x952092a797b5956292315021916021609640954021306120321092b62165b2536152605240515021645021505310
private theorem box22938_8_gram4_checked : box22938_8_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_8_gram4_run (by decide +kernel)

private def box22938_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram3_right.bind (run row22938Orientation.signs 20 0x95415490952092a797b59582856195419182615298329231321092a797b521609540914060524051))).map Grid.toRows)
private def box22938_8_gram5_run0 : Option (Grid 12) := box22938_8_gram5_run0Rows.map Grid.ofRows
private theorem box22938_8_gram5_run0_eq : (box22938_8_gram3_right.bind (run row22938Orientation.signs 20 0x95415490952092a797b59582856195419182615298329231321092a797b521609540914060524051)) = box22938_8_gram5_run0 := by decide +kernel

private theorem box22938_8_gram5_run : box22938_8_gram3_right.bind (run row22938Orientation.signs 20 0x95415490952092a797b59582856195419182615298329231321092a797b521609540914060524051) = box22938_8_gram5_run0 :=
  box22938_8_gram5_run0_eq

def box22938_8_gram5 : Tree 12 := .close 20 0x95415490952092a797b59582856195419182615298329231321092a797b521609540914060524051
private theorem box22938_8_gram5_checked : box22938_8_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box22938_8_gram5_run (by decide +kernel)

def box22938_8_gram3 : Tree 12 := .split 5 0x64909640643242514051 0 5 (167282769042614) box22938_8_gram4 box22938_8_gram5
private theorem box22938_8_gram3_checked : box22938_8_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_8_gram3_run box22938_8_gram3_left_eq box22938_8_gram3_right_eq box22938_8_gram4_checked box22938_8_gram5_checked

def box22938_8_gram1 : Tree 12 := .split 14 0x54819541a28763528532502192302130321021303210435121303210 4 5 (83480043519716) box22938_8_gram2 box22938_8_gram3
private theorem box22938_8_gram1_checked : box22938_8_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_8_gram1_run box22938_8_gram1_left_eq box22938_8_gram1_right_eq box22938_8_gram2_checked box22938_8_gram3_checked

private def box22938_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram0_right.bind (run row22938Orientation.signs 8 0x92302130321050212130321021303210))).map Grid.toRows)
private def box22938_8_gram6_run0 : Option (Grid 12) := box22938_8_gram6_run0Rows.map Grid.ofRows
private theorem box22938_8_gram6_run0_eq : (box22938_8_gram0_right.bind (run row22938Orientation.signs 8 0x92302130321050212130321021303210)) = box22938_8_gram6_run0 := by decide +kernel

private theorem box22938_8_gram6_run : box22938_8_gram0_right.bind (run row22938Orientation.signs 8 0x92302130321050212130321021303210) = box22938_8_gram6_run0 :=
  box22938_8_gram6_run0_eq

private def box22938_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram6_run0 0 0 4 5 (165901869429583) false).map Grid.toRows)
private def box22938_8_gram6_left : Option (Grid 12) := box22938_8_gram6_leftRows.map Grid.ofRows
private theorem box22938_8_gram6_left_eq : splitChild? row22938Orientation.signs box22938_8_gram6_run0 0 0 4 5 (165901869429583) false = box22938_8_gram6_left := by decide +kernel

private def box22938_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram6_run0 0 0 4 5 (165901869429583) true).map Grid.toRows)
private def box22938_8_gram6_right : Option (Grid 12) := box22938_8_gram6_rightRows.map Grid.ofRows
private theorem box22938_8_gram6_right_eq : splitChild? row22938Orientation.signs box22938_8_gram6_run0 0 0 4 5 (165901869429583) true = box22938_8_gram6_right := by decide +kernel

private def box22938_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram6_left.bind (run row22938Orientation.signs 3 0x914040519541))).map Grid.toRows)
private def box22938_8_gram7_run0 : Option (Grid 12) := box22938_8_gram7_run0Rows.map Grid.ofRows
private theorem box22938_8_gram7_run0_eq : (box22938_8_gram6_left.bind (run row22938Orientation.signs 3 0x914040519541)) = box22938_8_gram7_run0 := by decide +kernel

private theorem box22938_8_gram7_run : box22938_8_gram6_left.bind (run row22938Orientation.signs 3 0x914040519541) = box22938_8_gram7_run0 :=
  box22938_8_gram7_run0_eq

private def box22938_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram7_run0 0 0 0 5 (167282769042614) false).map Grid.toRows)
private def box22938_8_gram7_left : Option (Grid 12) := box22938_8_gram7_leftRows.map Grid.ofRows
private theorem box22938_8_gram7_left_eq : splitChild? row22938Orientation.signs box22938_8_gram7_run0 0 0 0 5 (167282769042614) false = box22938_8_gram7_left := by decide +kernel

private def box22938_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram7_run0 0 0 0 5 (167282769042614) true).map Grid.toRows)
private def box22938_8_gram7_right : Option (Grid 12) := box22938_8_gram7_rightRows.map Grid.ofRows
private theorem box22938_8_gram7_right_eq : splitChild? row22938Orientation.signs box22938_8_gram7_run0 0 0 0 5 (167282769042614) true = box22938_8_gram7_right := by decide +kernel

private def box22938_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram7_left.bind (run row22938Orientation.signs 32 0x60b9b098b09798b597b57095b875b865b0658792965290529832953285328032856182618061923150212160213061205310321092a7a28797b5605221509540))).map Grid.toRows)
private def box22938_8_gram8_run0 : Option (Grid 12) := box22938_8_gram8_run0Rows.map Grid.ofRows
private theorem box22938_8_gram8_run0_eq : (box22938_8_gram7_left.bind (run row22938Orientation.signs 32 0x60b9b098b09798b597b57095b875b865b0658792965290529832953285328032856182618061923150212160213061205310321092a7a28797b5605221509540)) = box22938_8_gram8_run0 := by decide +kernel

private theorem box22938_8_gram8_run : box22938_8_gram7_left.bind (run row22938Orientation.signs 32 0x60b9b098b09798b597b57095b875b865b0658792965290529832953285328032856182618061923150212160213061205310321092a7a28797b5605221509540) = box22938_8_gram8_run0 :=
  box22938_8_gram8_run0_eq

def box22938_8_gram8 : Tree 12 := .close 32 0x60b9b098b09798b597b57095b875b865b0658792965290529832953285328032856182618061923150212160213061205310321092a7a28797b5605221509540
private theorem box22938_8_gram8_checked : box22938_8_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box22938_8_gram8_run (by decide +kernel)

private def box22938_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram7_right.bind (run row22938Orientation.signs 2 0x9231a287))).map Grid.toRows)
private def box22938_8_gram9_run0 : Option (Grid 12) := box22938_8_gram9_run0Rows.map Grid.ofRows
private theorem box22938_8_gram9_run0_eq : (box22938_8_gram7_right.bind (run row22938Orientation.signs 2 0x9231a287)) = box22938_8_gram9_run0 := by decide +kernel

private theorem box22938_8_gram9_run : box22938_8_gram7_right.bind (run row22938Orientation.signs 2 0x9231a287) = box22938_8_gram9_run0 :=
  box22938_8_gram9_run0_eq

private def box22938_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram9_run0 0 0 4 5 (145296400993921) false).map Grid.toRows)
private def box22938_8_gram9_left : Option (Grid 12) := box22938_8_gram9_leftRows.map Grid.ofRows
private theorem box22938_8_gram9_left_eq : splitChild? row22938Orientation.signs box22938_8_gram9_run0 0 0 4 5 (145296400993921) false = box22938_8_gram9_left := by decide +kernel

private def box22938_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram9_run0 0 0 4 5 (145296400993921) true).map Grid.toRows)
private def box22938_8_gram9_right : Option (Grid 12) := box22938_8_gram9_rightRows.map Grid.ofRows
private theorem box22938_8_gram9_right_eq : splitChild? row22938Orientation.signs box22938_8_gram9_run0 0 0 4 5 (145296400993921) true = box22938_8_gram9_right := by decide +kernel

private def box22938_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram9_left.bind (run row22938Orientation.signs 6 0x5092952092a797b595419540))).map Grid.toRows)
private def box22938_8_gram10_run0 : Option (Grid 12) := box22938_8_gram10_run0Rows.map Grid.ofRows
private theorem box22938_8_gram10_run0_eq : (box22938_8_gram9_left.bind (run row22938Orientation.signs 6 0x5092952092a797b595419540)) = box22938_8_gram10_run0 := by decide +kernel

private theorem box22938_8_gram10_run : box22938_8_gram9_left.bind (run row22938Orientation.signs 6 0x5092952092a797b595419540) = box22938_8_gram10_run0 :=
  box22938_8_gram10_run0_eq

def box22938_8_gram10 : Tree 12 := .close 6 0x5092952092a797b595419540
private theorem box22938_8_gram10_checked : box22938_8_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box22938_8_gram10_run (by decide +kernel)

private def box22938_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram9_right.bind (run row22938Orientation.signs 9 0x972092a797b57095952092a797b595419540))).map Grid.toRows)
private def box22938_8_gram11_run0 : Option (Grid 12) := box22938_8_gram11_run0Rows.map Grid.ofRows
private theorem box22938_8_gram11_run0_eq : (box22938_8_gram9_right.bind (run row22938Orientation.signs 9 0x972092a797b57095952092a797b595419540)) = box22938_8_gram11_run0 := by decide +kernel

private theorem box22938_8_gram11_run : box22938_8_gram9_right.bind (run row22938Orientation.signs 9 0x972092a797b57095952092a797b595419540) = box22938_8_gram11_run0 :=
  box22938_8_gram11_run0_eq

def box22938_8_gram11 : Tree 12 := .close 9 0x972092a797b57095952092a797b595419540
private theorem box22938_8_gram11_checked : box22938_8_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box22938_8_gram11_run (by decide +kernel)

def box22938_8_gram9 : Tree 12 := .split 2 0x9231a287 4 5 (145296400993921) box22938_8_gram10 box22938_8_gram11
private theorem box22938_8_gram9_checked : box22938_8_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box22938_8_gram9_run box22938_8_gram9_left_eq box22938_8_gram9_right_eq box22938_8_gram10_checked box22938_8_gram11_checked

def box22938_8_gram7 : Tree 12 := .split 3 0x914040519541 0 5 (167282769042614) box22938_8_gram8 box22938_8_gram9
private theorem box22938_8_gram7_checked : box22938_8_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box22938_8_gram7_run box22938_8_gram7_left_eq box22938_8_gram7_right_eq box22938_8_gram8_checked box22938_8_gram9_checked

private def box22938_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram6_right.bind (run row22938Orientation.signs 1 0x6451))).map Grid.toRows)
private def box22938_8_gram12_run0 : Option (Grid 12) := box22938_8_gram12_run0Rows.map Grid.ofRows
private theorem box22938_8_gram12_run0_eq : (box22938_8_gram6_right.bind (run row22938Orientation.signs 1 0x6451)) = box22938_8_gram12_run0 := by decide +kernel

private theorem box22938_8_gram12_run : box22938_8_gram6_right.bind (run row22938Orientation.signs 1 0x6451) = box22938_8_gram12_run0 :=
  box22938_8_gram12_run0_eq

private def box22938_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram12_run0 0 0 0 5 (167282769042614) false).map Grid.toRows)
private def box22938_8_gram12_left : Option (Grid 12) := box22938_8_gram12_leftRows.map Grid.ofRows
private theorem box22938_8_gram12_left_eq : splitChild? row22938Orientation.signs box22938_8_gram12_run0 0 0 0 5 (167282769042614) false = box22938_8_gram12_left := by decide +kernel

private def box22938_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram12_run0 0 0 0 5 (167282769042614) true).map Grid.toRows)
private def box22938_8_gram12_right : Option (Grid 12) := box22938_8_gram12_rightRows.map Grid.ofRows
private theorem box22938_8_gram12_right_eq : splitChild? row22938Orientation.signs box22938_8_gram12_run0 0 0 0 5 (167282769042614) true = box22938_8_gram12_right := by decide +kernel

private def box22938_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram12_left.bind (run row22938Orientation.signs 32 0xb5939532b3619541923153212160213053206310321092b62165b253b16261526052963292315021916021609640213063103210b165b25361526052502121505310))).map Grid.toRows)
private def box22938_8_gram13_run0 : Option (Grid 12) := box22938_8_gram13_run0Rows.map Grid.ofRows
private theorem box22938_8_gram13_run0_eq : (box22938_8_gram12_left.bind (run row22938Orientation.signs 32 0xb5939532b3619541923153212160213053206310321092b62165b253b16261526052963292315021916021609640213063103210b165b25361526052502121505310)) = box22938_8_gram13_run0 := by decide +kernel

private def box22938_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram13_run0.bind (run row22938Orientation.signs 1 0xb593))).map Grid.toRows)
private def box22938_8_gram13_run32 : Option (Grid 12) := box22938_8_gram13_run32Rows.map Grid.ofRows
private theorem box22938_8_gram13_run32_eq : (box22938_8_gram13_run0.bind (run row22938Orientation.signs 1 0xb593)) = box22938_8_gram13_run32 := by decide +kernel

private theorem box22938_8_gram13_run : box22938_8_gram12_left.bind (run row22938Orientation.signs 33 0xb5939532b3619541923153212160213053206310321092b62165b253b16261526052963292315021916021609640213063103210b165b25361526052502121505310) = box22938_8_gram13_run32 :=
  run_from_eq row22938Orientation.signs 32 1 0xb5939532b3619541923153212160213053206310321092b62165b253b16261526052963292315021916021609640213063103210b165b25361526052502121505310 box22938_8_gram13_run0_eq (box22938_8_gram13_run32_eq)

def box22938_8_gram13 : Tree 12 := .close 33 0xb5939532b3619541923153212160213053206310321092b62165b253b16261526052963292315021916021609640213063103210b165b25361526052502121505310
private theorem box22938_8_gram13_checked : box22938_8_gram13.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box22938_8_gram13_run (by decide +kernel)

private def box22938_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram12_right.bind (run row22938Orientation.signs 6 0x42513210a287216060525310))).map Grid.toRows)
private def box22938_8_gram14_run0 : Option (Grid 12) := box22938_8_gram14_run0Rows.map Grid.ofRows
private theorem box22938_8_gram14_run0_eq : (box22938_8_gram12_right.bind (run row22938Orientation.signs 6 0x42513210a287216060525310)) = box22938_8_gram14_run0 := by decide +kernel

private theorem box22938_8_gram14_run : box22938_8_gram12_right.bind (run row22938Orientation.signs 6 0x42513210a287216060525310) = box22938_8_gram14_run0 :=
  box22938_8_gram14_run0_eq

private def box22938_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram14_run0 0 0 4 5 (186507337865245) false).map Grid.toRows)
private def box22938_8_gram14_left : Option (Grid 12) := box22938_8_gram14_leftRows.map Grid.ofRows
private theorem box22938_8_gram14_left_eq : splitChild? row22938Orientation.signs box22938_8_gram14_run0 0 0 4 5 (186507337865245) false = box22938_8_gram14_left := by decide +kernel

private def box22938_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_8_gram14_run0 0 0 4 5 (186507337865245) true).map Grid.toRows)
private def box22938_8_gram14_right : Option (Grid 12) := box22938_8_gram14_rightRows.map Grid.ofRows
private theorem box22938_8_gram14_right_eq : splitChild? row22938Orientation.signs box22938_8_gram14_run0 0 0 4 5 (186507337865245) true = box22938_8_gram14_right := by decide +kernel

private def box22938_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram14_left.bind (run row22938Orientation.signs 24 0x907292313240972092a797b57095913243214290952092a797b595419231425391434351423143214390435042654051))).map Grid.toRows)
private def box22938_8_gram15_run0 : Option (Grid 12) := box22938_8_gram15_run0Rows.map Grid.ofRows
private theorem box22938_8_gram15_run0_eq : (box22938_8_gram14_left.bind (run row22938Orientation.signs 24 0x907292313240972092a797b57095913243214290952092a797b595419231425391434351423143214390435042654051)) = box22938_8_gram15_run0 := by decide +kernel

private theorem box22938_8_gram15_run : box22938_8_gram14_left.bind (run row22938Orientation.signs 24 0x907292313240972092a797b57095913243214290952092a797b595419231425391434351423143214390435042654051) = box22938_8_gram15_run0 :=
  box22938_8_gram15_run0_eq

def box22938_8_gram15 : Tree 12 := .close 24 0x907292313240972092a797b57095913243214290952092a797b595419231425391434351423143214390435042654051
private theorem box22938_8_gram15_checked : box22938_8_gram15.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box22938_8_gram15_run (by decide +kernel)

private def box22938_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_8_gram14_right.bind (run row22938Orientation.signs 17 0x40939041403143904310914390434031439043104031432143904253405143214350))).map Grid.toRows)
private def box22938_8_gram16_run0 : Option (Grid 12) := box22938_8_gram16_run0Rows.map Grid.ofRows
private theorem box22938_8_gram16_run0_eq : (box22938_8_gram14_right.bind (run row22938Orientation.signs 17 0x40939041403143904310914390434031439043104031432143904253405143214350)) = box22938_8_gram16_run0 := by decide +kernel

private theorem box22938_8_gram16_run : box22938_8_gram14_right.bind (run row22938Orientation.signs 17 0x40939041403143904310914390434031439043104031432143904253405143214350) = box22938_8_gram16_run0 :=
  box22938_8_gram16_run0_eq

def box22938_8_gram16 : Tree 12 := .close 17 0x40939041403143904310914390434031439043104031432143904253405143214350
private theorem box22938_8_gram16_checked : box22938_8_gram16.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box22938_8_gram16_run (by decide +kernel)

def box22938_8_gram14 : Tree 12 := .split 6 0x42513210a287216060525310 4 5 (186507337865245) box22938_8_gram15 box22938_8_gram16
private theorem box22938_8_gram14_checked : box22938_8_gram14.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box22938_8_gram14_run box22938_8_gram14_left_eq box22938_8_gram14_right_eq box22938_8_gram15_checked box22938_8_gram16_checked

def box22938_8_gram12 : Tree 12 := .split 1 0x6451 0 5 (167282769042614) box22938_8_gram13 box22938_8_gram14
private theorem box22938_8_gram12_checked : box22938_8_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box22938_8_gram12_run box22938_8_gram12_left_eq box22938_8_gram12_right_eq box22938_8_gram13_checked box22938_8_gram14_checked

def box22938_8_gram6 : Tree 12 := .split 8 0x92302130321050212130321021303210 4 5 (165901869429583) box22938_8_gram7 box22938_8_gram12
private theorem box22938_8_gram6_checked : box22938_8_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_8_gram6_run box22938_8_gram6_left_eq box22938_8_gram6_right_eq box22938_8_gram7_checked box22938_8_gram12_checked

def box22938_8_gram0 : Tree 12 := .split 4 0x6481216021303210 4 5 (124690932558259) box22938_8_gram1 box22938_8_gram6
private theorem box22938_8_gram0_checked : box22938_8_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_8_start = true :=
  Tree.checkToFrom_split_eq box22938_8_gram0_run box22938_8_gram0_left_eq box22938_8_gram0_right_eq box22938_8_gram1_checked box22938_8_gram6_checked

def box22938_8 : CoherenceTree 12 := .box box22938_8_gram0

theorem box22938_8_checked : box22938_8.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22938_8_gram0)
    box22938_8_start_eq box22938_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
