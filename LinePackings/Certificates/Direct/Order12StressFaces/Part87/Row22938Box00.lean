module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box22938_0_start : Option (Grid 12) := box22938_0_startRows.map Grid.ofRows
private theorem box22938_0_start_eq : (some (angleStart row22938Pattern row22938Cuts (203787883138514, 204157319045446))) = box22938_0_start := by decide +kernel

private def box22938_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_start.bind (run row22938Orientation.signs 13 0x923021303210a287b16561522130321076b52165615264812160))).map Grid.toRows)
private def box22938_0_gram0_run0 : Option (Grid 12) := box22938_0_gram0_run0Rows.map Grid.ofRows
private theorem box22938_0_gram0_run0_eq : (box22938_0_start.bind (run row22938Orientation.signs 13 0x923021303210a287b16561522130321076b52165615264812160)) = box22938_0_gram0_run0 := by decide +kernel

private theorem box22938_0_gram0_run : box22938_0_start.bind (run row22938Orientation.signs 13 0x923021303210a287b16561522130321076b52165615264812160) = box22938_0_gram0_run0 :=
  box22938_0_gram0_run0_eq

private def box22938_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram0_run0 0 0 4 5 (116555992331415) false).map Grid.toRows)
private def box22938_0_gram0_left : Option (Grid 12) := box22938_0_gram0_leftRows.map Grid.ofRows
private theorem box22938_0_gram0_left_eq : splitChild? row22938Orientation.signs box22938_0_gram0_run0 0 0 4 5 (116555992331415) false = box22938_0_gram0_left := by decide +kernel

private def box22938_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram0_run0 0 0 4 5 (116555992331415) true).map Grid.toRows)
private def box22938_0_gram0_right : Option (Grid 12) := box22938_0_gram0_rightRows.map Grid.ofRows
private theorem box22938_0_gram0_right_eq : splitChild? row22938Orientation.signs box22938_0_gram0_run0 0 0 4 5 (116555992331415) true = box22938_0_gram0_right := by decide +kernel

private def box22938_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram0_left.bind (run row22938Orientation.signs 13 0x6352853250216490964021303210b25364514351954121303210))).map Grid.toRows)
private def box22938_0_gram1_run0 : Option (Grid 12) := box22938_0_gram1_run0Rows.map Grid.ofRows
private theorem box22938_0_gram1_run0_eq : (box22938_0_gram0_left.bind (run row22938Orientation.signs 13 0x6352853250216490964021303210b25364514351954121303210)) = box22938_0_gram1_run0 := by decide +kernel

private theorem box22938_0_gram1_run : box22938_0_gram0_left.bind (run row22938Orientation.signs 13 0x6352853250216490964021303210b25364514351954121303210) = box22938_0_gram1_run0 :=
  box22938_0_gram1_run0_eq

private def box22938_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram1_run0 0 0 4 5 (72755344927098) false).map Grid.toRows)
private def box22938_0_gram1_left : Option (Grid 12) := box22938_0_gram1_leftRows.map Grid.ofRows
private theorem box22938_0_gram1_left_eq : splitChild? row22938Orientation.signs box22938_0_gram1_run0 0 0 4 5 (72755344927098) false = box22938_0_gram1_left := by decide +kernel

private def box22938_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram1_run0 0 0 4 5 (72755344927098) true).map Grid.toRows)
private def box22938_0_gram1_right : Option (Grid 12) := box22938_0_gram1_rightRows.map Grid.ofRows
private theorem box22938_0_gram1_right_eq : splitChild? row22938Orientation.signs box22938_0_gram1_run0 0 0 4 5 (72755344927098) true = box22938_0_gram1_right := by decide +kernel

private def box22938_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram1_left.bind (run row22938Orientation.signs 9 0x43b9b386b485b875b8548754845143518541))).map Grid.toRows)
private def box22938_0_gram2_run0 : Option (Grid 12) := box22938_0_gram2_run0Rows.map Grid.ofRows
private theorem box22938_0_gram2_run0_eq : (box22938_0_gram1_left.bind (run row22938Orientation.signs 9 0x43b9b386b485b875b8548754845143518541)) = box22938_0_gram2_run0 := by decide +kernel

private theorem box22938_0_gram2_run : box22938_0_gram1_left.bind (run row22938Orientation.signs 9 0x43b9b386b485b875b8548754845143518541) = box22938_0_gram2_run0 :=
  box22938_0_gram2_run0_eq

def box22938_0_gram2 : Tree 12 := .close 9 0x43b9b386b485b875b8548754845143518541
private theorem box22938_0_gram2_checked : box22938_0_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_0_gram2_run (by decide +kernel)

private def box22938_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251))).map Grid.toRows)
private def box22938_0_gram3_run0 : Option (Grid 12) := box22938_0_gram3_run0Rows.map Grid.ofRows
private theorem box22938_0_gram3_run0_eq : (box22938_0_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251)) = box22938_0_gram3_run0 := by decide +kernel

private theorem box22938_0_gram3_run : box22938_0_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251) = box22938_0_gram3_run0 :=
  box22938_0_gram3_run0_eq

private def box22938_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram3_run0 0 0 0 5 (163012176366796) false).map Grid.toRows)
private def box22938_0_gram3_left : Option (Grid 12) := box22938_0_gram3_leftRows.map Grid.ofRows
private theorem box22938_0_gram3_left_eq : splitChild? row22938Orientation.signs box22938_0_gram3_run0 0 0 0 5 (163012176366796) false = box22938_0_gram3_left := by decide +kernel

private def box22938_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram3_run0 0 0 0 5 (163012176366796) true).map Grid.toRows)
private def box22938_0_gram3_right : Option (Grid 12) := box22938_0_gram3_rightRows.map Grid.ofRows
private theorem box22938_0_gram3_right_eq : splitChild? row22938Orientation.signs box22938_0_gram3_run0 0 0 0 5 (163012176366796) true = box22938_0_gram3_right := by decide +kernel

private def box22938_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram3_left.bind (run row22938Orientation.signs 22 0xb5939532b3619231956091609640954063105310321092b62165b253b1626152605240515021645021505310))).map Grid.toRows)
private def box22938_0_gram4_run0 : Option (Grid 12) := box22938_0_gram4_run0Rows.map Grid.ofRows
private theorem box22938_0_gram4_run0_eq : (box22938_0_gram3_left.bind (run row22938Orientation.signs 22 0xb5939532b3619231956091609640954063105310321092b62165b253b1626152605240515021645021505310)) = box22938_0_gram4_run0 := by decide +kernel

private theorem box22938_0_gram4_run : box22938_0_gram3_left.bind (run row22938Orientation.signs 22 0xb5939532b3619231956091609640954063105310321092b62165b253b1626152605240515021645021505310) = box22938_0_gram4_run0 :=
  box22938_0_gram4_run0_eq

def box22938_0_gram4 : Tree 12 := .close 22 0xb5939532b3619231956091609640954063105310321092b62165b253b1626152605240515021645021505310
private theorem box22938_0_gram4_checked : box22938_0_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_0_gram4_run (by decide +kernel)

private def box22938_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram3_right.bind (run row22938Orientation.signs 23 0x209792b697b570b5b0957095b06550929582985296529832856192319160321092a797b561522160954060524051))).map Grid.toRows)
private def box22938_0_gram5_run0 : Option (Grid 12) := box22938_0_gram5_run0Rows.map Grid.ofRows
private theorem box22938_0_gram5_run0_eq : (box22938_0_gram3_right.bind (run row22938Orientation.signs 23 0x209792b697b570b5b0957095b06550929582985296529832856192319160321092a797b561522160954060524051)) = box22938_0_gram5_run0 := by decide +kernel

private theorem box22938_0_gram5_run : box22938_0_gram3_right.bind (run row22938Orientation.signs 23 0x209792b697b570b5b0957095b06550929582985296529832856192319160321092a797b561522160954060524051) = box22938_0_gram5_run0 :=
  box22938_0_gram5_run0_eq

def box22938_0_gram5 : Tree 12 := .close 23 0x209792b697b570b5b0957095b06550929582985296529832856192319160321092a797b561522160954060524051
private theorem box22938_0_gram5_checked : box22938_0_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box22938_0_gram5_run (by decide +kernel)

def box22938_0_gram3 : Tree 12 := .split 3 0x964064324251 0 5 (163012176366796) box22938_0_gram4 box22938_0_gram5
private theorem box22938_0_gram3_checked : box22938_0_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_0_gram3_run box22938_0_gram3_left_eq box22938_0_gram3_right_eq box22938_0_gram4_checked box22938_0_gram5_checked

def box22938_0_gram1 : Tree 12 := .split 13 0x6352853250216490964021303210b25364514351954121303210 4 5 (72755344927098) box22938_0_gram2 box22938_0_gram3
private theorem box22938_0_gram1_checked : box22938_0_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_0_gram1_run box22938_0_gram1_left_eq box22938_0_gram1_right_eq box22938_0_gram2_checked box22938_0_gram3_checked

private def box22938_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram0_right.bind (run row22938Orientation.signs 1 0x5021))).map Grid.toRows)
private def box22938_0_gram6_run0 : Option (Grid 12) := box22938_0_gram6_run0Rows.map Grid.ofRows
private theorem box22938_0_gram6_run0_eq : (box22938_0_gram0_right.bind (run row22938Orientation.signs 1 0x5021)) = box22938_0_gram6_run0 := by decide +kernel

private theorem box22938_0_gram6_run : box22938_0_gram0_right.bind (run row22938Orientation.signs 1 0x5021) = box22938_0_gram6_run0 :=
  box22938_0_gram6_run0_eq

private def box22938_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram6_run0 0 0 4 5 (160356655688430) false).map Grid.toRows)
private def box22938_0_gram6_left : Option (Grid 12) := box22938_0_gram6_leftRows.map Grid.ofRows
private theorem box22938_0_gram6_left_eq : splitChild? row22938Orientation.signs box22938_0_gram6_run0 0 0 4 5 (160356655688430) false = box22938_0_gram6_left := by decide +kernel

private def box22938_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram6_run0 0 0 4 5 (160356655688430) true).map Grid.toRows)
private def box22938_0_gram6_right : Option (Grid 12) := box22938_0_gram6_rightRows.map Grid.ofRows
private theorem box22938_0_gram6_right_eq : splitChild? row22938Orientation.signs box22938_0_gram6_run0 0 0 4 5 (160356655688430) true = box22938_0_gram6_right := by decide +kernel

private def box22938_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram6_left.bind (run row22938Orientation.signs 13 0x90757092956296529231912092a797b595419231954091404051))).map Grid.toRows)
private def box22938_0_gram7_run0 : Option (Grid 12) := box22938_0_gram7_run0Rows.map Grid.ofRows
private theorem box22938_0_gram7_run0_eq : (box22938_0_gram6_left.bind (run row22938Orientation.signs 13 0x90757092956296529231912092a797b595419231954091404051)) = box22938_0_gram7_run0 := by decide +kernel

private theorem box22938_0_gram7_run : box22938_0_gram6_left.bind (run row22938Orientation.signs 13 0x90757092956296529231912092a797b595419231954091404051) = box22938_0_gram7_run0 :=
  box22938_0_gram7_run0_eq

def box22938_0_gram7 : Tree 12 := .close 13 0x90757092956296529231912092a797b595419231954091404051
private theorem box22938_0_gram7_checked : box22938_0_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box22938_0_gram7_run (by decide +kernel)

private def box22938_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram6_right.bind (run row22938Orientation.signs 2 0x64514251))).map Grid.toRows)
private def box22938_0_gram8_run0 : Option (Grid 12) := box22938_0_gram8_run0Rows.map Grid.ofRows
private theorem box22938_0_gram8_run0_eq : (box22938_0_gram6_right.bind (run row22938Orientation.signs 2 0x64514251)) = box22938_0_gram8_run0 := by decide +kernel

private theorem box22938_0_gram8_run : box22938_0_gram6_right.bind (run row22938Orientation.signs 2 0x64514251) = box22938_0_gram8_run0 :=
  box22938_0_gram8_run0_eq

private def box22938_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram8_run0 0 0 0 5 (163012176366796) false).map Grid.toRows)
private def box22938_0_gram8_left : Option (Grid 12) := box22938_0_gram8_leftRows.map Grid.ofRows
private theorem box22938_0_gram8_left_eq : splitChild? row22938Orientation.signs box22938_0_gram8_run0 0 0 0 5 (163012176366796) false = box22938_0_gram8_left := by decide +kernel

private def box22938_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram8_run0 0 0 0 5 (163012176366796) true).map Grid.toRows)
private def box22938_0_gram8_right : Option (Grid 12) := box22938_0_gram8_rightRows.map Grid.ofRows
private theorem box22938_0_gram8_right_eq : splitChild? row22938Orientation.signs box22938_0_gram8_run0 0 0 0 5 (163012176366796) true = box22938_0_gram8_right := by decide +kernel

private def box22938_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram8_left.bind (run row22938Orientation.signs 21 0x92312130321092b62165b253615296329231916021609640213063105310321021656152605250212150))).map Grid.toRows)
private def box22938_0_gram9_run0 : Option (Grid 12) := box22938_0_gram9_run0Rows.map Grid.ofRows
private theorem box22938_0_gram9_run0_eq : (box22938_0_gram8_left.bind (run row22938Orientation.signs 21 0x92312130321092b62165b253615296329231916021609640213063105310321021656152605250212150)) = box22938_0_gram9_run0 := by decide +kernel

private theorem box22938_0_gram9_run : box22938_0_gram8_left.bind (run row22938Orientation.signs 21 0x92312130321092b62165b253615296329231916021609640213063105310321021656152605250212150) = box22938_0_gram9_run0 :=
  box22938_0_gram9_run0_eq

def box22938_0_gram9 : Tree 12 := .close 21 0x92312130321092b62165b253615296329231916021609640213063105310321021656152605250212150
private theorem box22938_0_gram9_checked : box22938_0_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box22938_0_gram9_run (by decide +kernel)

private def box22938_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram8_right.bind (run row22938Orientation.signs 24 0x914343514321425343214360321042536352645143602130321063526152213032102130321043902160605240515310))).map Grid.toRows)
private def box22938_0_gram10_run0 : Option (Grid 12) := box22938_0_gram10_run0Rows.map Grid.ofRows
private theorem box22938_0_gram10_run0_eq : (box22938_0_gram8_right.bind (run row22938Orientation.signs 24 0x914343514321425343214360321042536352645143602130321063526152213032102130321043902160605240515310)) = box22938_0_gram10_run0 := by decide +kernel

private theorem box22938_0_gram10_run : box22938_0_gram8_right.bind (run row22938Orientation.signs 24 0x914343514321425343214360321042536352645143602130321063526152213032102130321043902160605240515310) = box22938_0_gram10_run0 :=
  box22938_0_gram10_run0_eq

private def box22938_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram10_run0 0 0 4 5 (182256987366938) false).map Grid.toRows)
private def box22938_0_gram10_left : Option (Grid 12) := box22938_0_gram10_leftRows.map Grid.ofRows
private theorem box22938_0_gram10_left_eq : splitChild? row22938Orientation.signs box22938_0_gram10_run0 0 0 4 5 (182256987366938) false = box22938_0_gram10_left := by decide +kernel

private def box22938_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_0_gram10_run0 0 0 4 5 (182256987366938) true).map Grid.toRows)
private def box22938_0_gram10_right : Option (Grid 12) := box22938_0_gram10_rightRows.map Grid.ofRows
private theorem box22938_0_gram10_right_eq : splitChild? row22938Orientation.signs box22938_0_gram10_run0 0 0 4 5 (182256987366938) true = box22938_0_gram10_right := by decide +kernel

private def box22938_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram10_left.bind (run row22938Orientation.signs 11 0x91329241324142314390429092a797b5405195419231))).map Grid.toRows)
private def box22938_0_gram11_run0 : Option (Grid 12) := box22938_0_gram11_run0Rows.map Grid.ofRows
private theorem box22938_0_gram11_run0_eq : (box22938_0_gram10_left.bind (run row22938Orientation.signs 11 0x91329241324142314390429092a797b5405195419231)) = box22938_0_gram11_run0 := by decide +kernel

private theorem box22938_0_gram11_run : box22938_0_gram10_left.bind (run row22938Orientation.signs 11 0x91329241324142314390429092a797b5405195419231) = box22938_0_gram11_run0 :=
  box22938_0_gram11_run0_eq

def box22938_0_gram11 : Tree 12 := .close 11 0x91329241324142314390429092a797b5405195419231
private theorem box22938_0_gram11_checked : box22938_0_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box22938_0_gram11_run (by decide +kernel)

private def box22938_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_0_gram10_right.bind (run row22938Orientation.signs 11 0x9762965292317690964092a797b59543645143519541))).map Grid.toRows)
private def box22938_0_gram12_run0 : Option (Grid 12) := box22938_0_gram12_run0Rows.map Grid.ofRows
private theorem box22938_0_gram12_run0_eq : (box22938_0_gram10_right.bind (run row22938Orientation.signs 11 0x9762965292317690964092a797b59543645143519541)) = box22938_0_gram12_run0 := by decide +kernel

private theorem box22938_0_gram12_run : box22938_0_gram10_right.bind (run row22938Orientation.signs 11 0x9762965292317690964092a797b59543645143519541) = box22938_0_gram12_run0 :=
  box22938_0_gram12_run0_eq

def box22938_0_gram12 : Tree 12 := .close 11 0x9762965292317690964092a797b59543645143519541
private theorem box22938_0_gram12_checked : box22938_0_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box22938_0_gram12_run (by decide +kernel)

def box22938_0_gram10 : Tree 12 := .split 24 0x914343514321425343214360321042536352645143602130321063526152213032102130321043902160605240515310 4 5 (182256987366938) box22938_0_gram11 box22938_0_gram12
private theorem box22938_0_gram10_checked : box22938_0_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box22938_0_gram10_run box22938_0_gram10_left_eq box22938_0_gram10_right_eq box22938_0_gram11_checked box22938_0_gram12_checked

def box22938_0_gram8 : Tree 12 := .split 2 0x64514251 0 5 (163012176366796) box22938_0_gram9 box22938_0_gram10
private theorem box22938_0_gram8_checked : box22938_0_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box22938_0_gram8_run box22938_0_gram8_left_eq box22938_0_gram8_right_eq box22938_0_gram9_checked box22938_0_gram10_checked

def box22938_0_gram6 : Tree 12 := .split 1 0x5021 4 5 (160356655688430) box22938_0_gram7 box22938_0_gram8
private theorem box22938_0_gram6_checked : box22938_0_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_0_gram6_run box22938_0_gram6_left_eq box22938_0_gram6_right_eq box22938_0_gram7_checked box22938_0_gram8_checked

def box22938_0_gram0 : Tree 12 := .split 13 0x923021303210a287b16561522130321076b52165615264812160 4 5 (116555992331415) box22938_0_gram1 box22938_0_gram6
private theorem box22938_0_gram0_checked : box22938_0_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_0_start = true :=
  Tree.checkToFrom_split_eq box22938_0_gram0_run box22938_0_gram0_left_eq box22938_0_gram0_right_eq box22938_0_gram1_checked box22938_0_gram6_checked

def box22938_0 : CoherenceTree 12 := .box box22938_0_gram0

theorem box22938_0_checked : box22938_0.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box22938_0_gram0)
    box22938_0_start_eq box22938_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
