module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box22938_3_start : Option (Grid 12) := box22938_3_startRows.map Grid.ofRows
private theorem box22938_3_start_eq : (some (angleStart row22938Pattern row22938Cuts (204896190859312, 205265626766245))) = box22938_3_start := by decide +kernel

private def box22938_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_start.bind (run row22938Orientation.signs 8 0xb1656152923021303210648121602130))).map Grid.toRows)
private def box22938_3_gram0_run0 : Option (Grid 12) := box22938_3_gram0_run0Rows.map Grid.ofRows
private theorem box22938_3_gram0_run0_eq : (box22938_3_start.bind (run row22938Orientation.signs 8 0xb1656152923021303210648121602130)) = box22938_3_gram0_run0 := by decide +kernel

private theorem box22938_3_gram0_run : box22938_3_start.bind (run row22938Orientation.signs 8 0xb1656152923021303210648121602130) = box22938_3_gram0_run0 :=
  box22938_3_gram0_run0_eq

private def box22938_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram0_run0 0 0 4 5 (119566266894201) false).map Grid.toRows)
private def box22938_3_gram0_left : Option (Grid 12) := box22938_3_gram0_leftRows.map Grid.ofRows
private theorem box22938_3_gram0_left_eq : splitChild? row22938Orientation.signs box22938_3_gram0_run0 0 0 4 5 (119566266894201) false = box22938_3_gram0_left := by decide +kernel

private def box22938_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram0_run0 0 0 4 5 (119566266894201) true).map Grid.toRows)
private def box22938_3_gram0_right : Option (Grid 12) := box22938_3_gram0_rightRows.map Grid.ofRows
private theorem box22938_3_gram0_right_eq : splitChild? row22938Orientation.signs box22938_3_gram0_run0 0 0 4 5 (119566266894201) true = box22938_3_gram0_right := by decide +kernel

private def box22938_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram0_left.bind (run row22938Orientation.signs 17 0x5021213032106352548195412160321060528532502121303210a287435121303210))).map Grid.toRows)
private def box22938_3_gram1_run0 : Option (Grid 12) := box22938_3_gram1_run0Rows.map Grid.ofRows
private theorem box22938_3_gram1_run0_eq : (box22938_3_gram0_left.bind (run row22938Orientation.signs 17 0x5021213032106352548195412160321060528532502121303210a287435121303210)) = box22938_3_gram1_run0 := by decide +kernel

private theorem box22938_3_gram1_run : box22938_3_gram0_left.bind (run row22938Orientation.signs 17 0x5021213032106352548195412160321060528532502121303210a287435121303210) = box22938_3_gram1_run0 :=
  box22938_3_gram1_run0_eq

private def box22938_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram1_run0 0 0 4 5 (76716611108205) false).map Grid.toRows)
private def box22938_3_gram1_left : Option (Grid 12) := box22938_3_gram1_leftRows.map Grid.ofRows
private theorem box22938_3_gram1_left_eq : splitChild? row22938Orientation.signs box22938_3_gram1_run0 0 0 4 5 (76716611108205) false = box22938_3_gram1_left := by decide +kernel

private def box22938_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram1_run0 0 0 4 5 (76716611108205) true).map Grid.toRows)
private def box22938_3_gram1_right : Option (Grid 12) := box22938_3_gram1_rightRows.map Grid.ofRows
private theorem box22938_3_gram1_right_eq : splitChild? row22938Orientation.signs box22938_3_gram1_run0 0 0 4 5 (76716611108205) true = box22938_3_gram1_right := by decide +kernel

private def box22938_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram1_left.bind (run row22938Orientation.signs 13 0xb354b493b453543143b9b386b485b875b8548754845143518541))).map Grid.toRows)
private def box22938_3_gram2_run0 : Option (Grid 12) := box22938_3_gram2_run0Rows.map Grid.ofRows
private theorem box22938_3_gram2_run0_eq : (box22938_3_gram1_left.bind (run row22938Orientation.signs 13 0xb354b493b453543143b9b386b485b875b8548754845143518541)) = box22938_3_gram2_run0 := by decide +kernel

private theorem box22938_3_gram2_run : box22938_3_gram1_left.bind (run row22938Orientation.signs 13 0xb354b493b453543143b9b386b485b875b8548754845143518541) = box22938_3_gram2_run0 :=
  box22938_3_gram2_run0_eq

def box22938_3_gram2 : Tree 12 := .close 13 0xb354b493b453543143b9b386b485b875b8548754845143518541
private theorem box22938_3_gram2_checked : box22938_3_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_3_gram2_run (by decide +kernel)

private def box22938_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251))).map Grid.toRows)
private def box22938_3_gram3_run0 : Option (Grid 12) := box22938_3_gram3_run0Rows.map Grid.ofRows
private theorem box22938_3_gram3_run0_eq : (box22938_3_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251)) = box22938_3_gram3_run0 := by decide +kernel

private theorem box22938_3_gram3_run : box22938_3_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251) = box22938_3_gram3_run0 :=
  box22938_3_gram3_run0_eq

private def box22938_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram3_run0 0 0 0 5 (164616015295917) false).map Grid.toRows)
private def box22938_3_gram3_left : Option (Grid 12) := box22938_3_gram3_leftRows.map Grid.ofRows
private theorem box22938_3_gram3_left_eq : splitChild? row22938Orientation.signs box22938_3_gram3_run0 0 0 0 5 (164616015295917) false = box22938_3_gram3_left := by decide +kernel

private def box22938_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram3_run0 0 0 0 5 (164616015295917) true).map Grid.toRows)
private def box22938_3_gram3_right : Option (Grid 12) := box22938_3_gram3_rightRows.map Grid.ofRows
private theorem box22938_3_gram3_right_eq : splitChild? row22938Orientation.signs box22938_3_gram3_run0 0 0 0 5 (164616015295917) true = box22938_3_gram3_right := by decide +kernel

private def box22938_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram3_left.bind (run row22938Orientation.signs 25 0x31b6b3959562b1626152923191602160964095402130612063105310321092b62165b2536152605240515021645021505310))).map Grid.toRows)
private def box22938_3_gram4_run0 : Option (Grid 12) := box22938_3_gram4_run0Rows.map Grid.ofRows
private theorem box22938_3_gram4_run0_eq : (box22938_3_gram3_left.bind (run row22938Orientation.signs 25 0x31b6b3959562b1626152923191602160964095402130612063105310321092b62165b2536152605240515021645021505310)) = box22938_3_gram4_run0 := by decide +kernel

private theorem box22938_3_gram4_run : box22938_3_gram3_left.bind (run row22938Orientation.signs 25 0x31b6b3959562b1626152923191602160964095402130612063105310321092b62165b2536152605240515021645021505310) = box22938_3_gram4_run0 :=
  box22938_3_gram4_run0_eq

def box22938_3_gram4 : Tree 12 := .close 25 0x31b6b3959562b1626152923191602160964095402130612063105310321092b62165b2536152605240515021645021505310
private theorem box22938_3_gram4_checked : box22938_3_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_3_gram4_run (by decide +kernel)

private def box22938_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram3_right.bind (run row22938Orientation.signs 20 0x509295829832856192313210219391826152983292312130321092a797b521609540914060524051))).map Grid.toRows)
private def box22938_3_gram5_run0 : Option (Grid 12) := box22938_3_gram5_run0Rows.map Grid.ofRows
private theorem box22938_3_gram5_run0_eq : (box22938_3_gram3_right.bind (run row22938Orientation.signs 20 0x509295829832856192313210219391826152983292312130321092a797b521609540914060524051)) = box22938_3_gram5_run0 := by decide +kernel

private theorem box22938_3_gram5_run : box22938_3_gram3_right.bind (run row22938Orientation.signs 20 0x509295829832856192313210219391826152983292312130321092a797b521609540914060524051) = box22938_3_gram5_run0 :=
  box22938_3_gram5_run0_eq

def box22938_3_gram5 : Tree 12 := .close 20 0x509295829832856192313210219391826152983292312130321092a797b521609540914060524051
private theorem box22938_3_gram5_checked : box22938_3_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box22938_3_gram5_run (by decide +kernel)

def box22938_3_gram3 : Tree 12 := .split 3 0x964064324251 0 5 (164616015295917) box22938_3_gram4 box22938_3_gram5
private theorem box22938_3_gram3_checked : box22938_3_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_3_gram3_run box22938_3_gram3_left_eq box22938_3_gram3_right_eq box22938_3_gram4_checked box22938_3_gram5_checked

def box22938_3_gram1 : Tree 12 := .split 17 0x5021213032106352548195412160321060528532502121303210a287435121303210 4 5 (76716611108205) box22938_3_gram2 box22938_3_gram3
private theorem box22938_3_gram1_checked : box22938_3_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_3_gram1_run box22938_3_gram1_left_eq box22938_3_gram1_right_eq box22938_3_gram2_checked box22938_3_gram3_checked

private def box22938_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram0_right.bind (run row22938Orientation.signs 8 0x8561502121303210a287615221303210))).map Grid.toRows)
private def box22938_3_gram6_run0 : Option (Grid 12) := box22938_3_gram6_run0Rows.map Grid.ofRows
private theorem box22938_3_gram6_run0_eq : (box22938_3_gram0_right.bind (run row22938Orientation.signs 8 0x8561502121303210a287615221303210)) = box22938_3_gram6_run0 := by decide +kernel

private theorem box22938_3_gram6_run : box22938_3_gram0_right.bind (run row22938Orientation.signs 8 0x8561502121303210a287615221303210) = box22938_3_gram6_run0 :=
  box22938_3_gram6_run0_eq

private def box22938_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram6_run0 0 0 4 5 (162415946830223) false).map Grid.toRows)
private def box22938_3_gram6_left : Option (Grid 12) := box22938_3_gram6_leftRows.map Grid.ofRows
private theorem box22938_3_gram6_left_eq : splitChild? row22938Orientation.signs box22938_3_gram6_run0 0 0 4 5 (162415946830223) false = box22938_3_gram6_left := by decide +kernel

private def box22938_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram6_run0 0 0 4 5 (162415946830223) true).map Grid.toRows)
private def box22938_3_gram6_right : Option (Grid 12) := box22938_3_gram6_rightRows.map Grid.ofRows
private theorem box22938_3_gram6_right_eq : splitChild? row22938Orientation.signs box22938_3_gram6_run0 0 0 4 5 (162415946830223) true = box22938_3_gram6_right := by decide +kernel

private def box22938_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram6_left.bind (run row22938Orientation.signs 13 0x972092a797b570959582983292a797b595419231954091404051))).map Grid.toRows)
private def box22938_3_gram7_run0 : Option (Grid 12) := box22938_3_gram7_run0Rows.map Grid.ofRows
private theorem box22938_3_gram7_run0_eq : (box22938_3_gram6_left.bind (run row22938Orientation.signs 13 0x972092a797b570959582983292a797b595419231954091404051)) = box22938_3_gram7_run0 := by decide +kernel

private theorem box22938_3_gram7_run : box22938_3_gram6_left.bind (run row22938Orientation.signs 13 0x972092a797b570959582983292a797b595419231954091404051) = box22938_3_gram7_run0 :=
  box22938_3_gram7_run0_eq

def box22938_3_gram7 : Tree 12 := .close 13 0x972092a797b570959582983292a797b595419231954091404051
private theorem box22938_3_gram7_checked : box22938_3_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box22938_3_gram7_run (by decide +kernel)

private def box22938_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram6_right.bind (run row22938Orientation.signs 1 0x6451))).map Grid.toRows)
private def box22938_3_gram8_run0 : Option (Grid 12) := box22938_3_gram8_run0Rows.map Grid.ofRows
private theorem box22938_3_gram8_run0_eq : (box22938_3_gram6_right.bind (run row22938Orientation.signs 1 0x6451)) = box22938_3_gram8_run0 := by decide +kernel

private theorem box22938_3_gram8_run : box22938_3_gram6_right.bind (run row22938Orientation.signs 1 0x6451) = box22938_3_gram8_run0 :=
  box22938_3_gram8_run0_eq

private def box22938_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram8_run0 0 0 0 5 (164616015295917) false).map Grid.toRows)
private def box22938_3_gram8_left : Option (Grid 12) := box22938_3_gram8_leftRows.map Grid.ofRows
private theorem box22938_3_gram8_left_eq : splitChild? row22938Orientation.signs box22938_3_gram8_run0 0 0 0 5 (164616015295917) false = box22938_3_gram8_left := by decide +kernel

private def box22938_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram8_run0 0 0 0 5 (164616015295917) true).map Grid.toRows)
private def box22938_3_gram8_right : Option (Grid 12) := box22938_3_gram8_rightRows.map Grid.ofRows
private theorem box22938_3_gram8_right_eq : splitChild? row22938Orientation.signs box22938_3_gram8_run0 0 0 0 5 (164616015295917) true = box22938_3_gram8_right := by decide +kernel

private def box22938_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram8_left.bind (run row22938Orientation.signs 21 0x92312130321092b62165b253615296329231916021609640213063105310321061526052405150212150))).map Grid.toRows)
private def box22938_3_gram9_run0 : Option (Grid 12) := box22938_3_gram9_run0Rows.map Grid.ofRows
private theorem box22938_3_gram9_run0_eq : (box22938_3_gram8_left.bind (run row22938Orientation.signs 21 0x92312130321092b62165b253615296329231916021609640213063105310321061526052405150212150)) = box22938_3_gram9_run0 := by decide +kernel

private theorem box22938_3_gram9_run : box22938_3_gram8_left.bind (run row22938Orientation.signs 21 0x92312130321092b62165b253615296329231916021609640213063105310321061526052405150212150) = box22938_3_gram9_run0 :=
  box22938_3_gram9_run0_eq

def box22938_3_gram9 : Tree 12 := .close 21 0x92312130321092b62165b253615296329231916021609640213063105310321061526052405150212150
private theorem box22938_3_gram9_checked : box22938_3_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box22938_3_gram9_run (by decide +kernel)

private def box22938_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram8_right.bind (run row22938Orientation.signs 19 0x9160964061526451213032107082615221303210806142519231213032109160216060524051))).map Grid.toRows)
private def box22938_3_gram10_run0 : Option (Grid 12) := box22938_3_gram10_run0Rows.map Grid.ofRows
private theorem box22938_3_gram10_run0_eq : (box22938_3_gram8_right.bind (run row22938Orientation.signs 19 0x9160964061526451213032107082615221303210806142519231213032109160216060524051)) = box22938_3_gram10_run0 := by decide +kernel

private theorem box22938_3_gram10_run : box22938_3_gram8_right.bind (run row22938Orientation.signs 19 0x9160964061526451213032107082615221303210806142519231213032109160216060524051) = box22938_3_gram10_run0 :=
  box22938_3_gram10_run0_eq

private def box22938_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram10_run0 0 0 4 5 (183840786798234) false).map Grid.toRows)
private def box22938_3_gram10_left : Option (Grid 12) := box22938_3_gram10_leftRows.map Grid.ofRows
private theorem box22938_3_gram10_left_eq : splitChild? row22938Orientation.signs box22938_3_gram10_run0 0 0 4 5 (183840786798234) false = box22938_3_gram10_left := by decide +kernel

private def box22938_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_3_gram10_run0 0 0 4 5 (183840786798234) true).map Grid.toRows)
private def box22938_3_gram10_right : Option (Grid 12) := box22938_3_gram10_rightRows.map Grid.ofRows
private theorem box22938_3_gram10_right_eq : splitChild? row22938Orientation.signs box22938_3_gram10_run0 0 0 4 5 (183840786798234) true = box22938_3_gram10_right := by decide +kernel

private def box22938_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram10_left.bind (run row22938Orientation.signs 9 0x972092a797b57095952092a797b595419540))).map Grid.toRows)
private def box22938_3_gram11_run0 : Option (Grid 12) := box22938_3_gram11_run0Rows.map Grid.ofRows
private theorem box22938_3_gram11_run0_eq : (box22938_3_gram10_left.bind (run row22938Orientation.signs 9 0x972092a797b57095952092a797b595419540)) = box22938_3_gram11_run0 := by decide +kernel

private theorem box22938_3_gram11_run : box22938_3_gram10_left.bind (run row22938Orientation.signs 9 0x972092a797b57095952092a797b595419540) = box22938_3_gram11_run0 :=
  box22938_3_gram11_run0_eq

def box22938_3_gram11 : Tree 12 := .close 9 0x972092a797b57095952092a797b595419540
private theorem box22938_3_gram11_checked : box22938_3_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box22938_3_gram11_run (by decide +kernel)

private def box22938_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_3_gram10_right.bind (run row22938Orientation.signs 29 0xb490b460b4304310b395b075b365b065954390436352605295415341504140314390324043109143423140314321439042536451405143214350))).map Grid.toRows)
private def box22938_3_gram12_run0 : Option (Grid 12) := box22938_3_gram12_run0Rows.map Grid.ofRows
private theorem box22938_3_gram12_run0_eq : (box22938_3_gram10_right.bind (run row22938Orientation.signs 29 0xb490b460b4304310b395b075b365b065954390436352605295415341504140314390324043109143423140314321439042536451405143214350)) = box22938_3_gram12_run0 := by decide +kernel

private theorem box22938_3_gram12_run : box22938_3_gram10_right.bind (run row22938Orientation.signs 29 0xb490b460b4304310b395b075b365b065954390436352605295415341504140314390324043109143423140314321439042536451405143214350) = box22938_3_gram12_run0 :=
  box22938_3_gram12_run0_eq

def box22938_3_gram12 : Tree 12 := .close 29 0xb490b460b4304310b395b075b365b065954390436352605295415341504140314390324043109143423140314321439042536451405143214350
private theorem box22938_3_gram12_checked : box22938_3_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box22938_3_gram12_run (by decide +kernel)

def box22938_3_gram10 : Tree 12 := .split 19 0x9160964061526451213032107082615221303210806142519231213032109160216060524051 4 5 (183840786798234) box22938_3_gram11 box22938_3_gram12
private theorem box22938_3_gram10_checked : box22938_3_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box22938_3_gram10_run box22938_3_gram10_left_eq box22938_3_gram10_right_eq box22938_3_gram11_checked box22938_3_gram12_checked

def box22938_3_gram8 : Tree 12 := .split 1 0x6451 0 5 (164616015295917) box22938_3_gram9 box22938_3_gram10
private theorem box22938_3_gram8_checked : box22938_3_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box22938_3_gram8_run box22938_3_gram8_left_eq box22938_3_gram8_right_eq box22938_3_gram9_checked box22938_3_gram10_checked

def box22938_3_gram6 : Tree 12 := .split 8 0x8561502121303210a287615221303210 4 5 (162415946830223) box22938_3_gram7 box22938_3_gram8
private theorem box22938_3_gram6_checked : box22938_3_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_3_gram6_run box22938_3_gram6_left_eq box22938_3_gram6_right_eq box22938_3_gram7_checked box22938_3_gram8_checked

def box22938_3_gram0 : Tree 12 := .split 8 0xb1656152923021303210648121602130 4 5 (119566266894201) box22938_3_gram1 box22938_3_gram6
private theorem box22938_3_gram0_checked : box22938_3_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_3_start = true :=
  Tree.checkToFrom_split_eq box22938_3_gram0_run box22938_3_gram0_left_eq box22938_3_gram0_right_eq box22938_3_gram1_checked box22938_3_gram6_checked

def box22938_3 : CoherenceTree 12 := .box box22938_3_gram0

theorem box22938_3_checked : box22938_3.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box22938_3_gram0)
    box22938_3_start_eq box22938_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
