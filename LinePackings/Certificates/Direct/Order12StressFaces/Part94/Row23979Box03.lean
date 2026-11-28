module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23979 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23979_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23979Pattern row23979Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box23979_3_start : Option (Grid 12) := box23979_3_startRows.map Grid.ofRows
private theorem box23979_3_start_eq : (some (angleStart row23979Pattern row23979Cuts (207482242207841, 208221114021707))) = box23979_3_start := by decide +kernel

private def box23979_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_3_start.bind (run row23979Orientation.signs 32 0x4253405143215021324021402130405143215021324021402130425340514321502132402130405143215021324021304253405143215021324021304253432132402130425343213240213032104321213032107382214021303210))).map Grid.toRows)
private def box23979_3_gram0_run0 : Option (Grid 12) := box23979_3_gram0_run0Rows.map Grid.ofRows
private theorem box23979_3_gram0_run0_eq : (box23979_3_start.bind (run row23979Orientation.signs 32 0x4253405143215021324021402130405143215021324021402130425340514321502132402130405143215021324021304253405143215021324021304253432132402130425343213240213032104321213032107382214021303210)) = box23979_3_gram0_run0 := by decide +kernel

private def box23979_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_3_gram0_run0.bind (run row23979Orientation.signs 14 0x42534051432150213240214021304051432150213240214021304253))).map Grid.toRows)
private def box23979_3_gram0_run32 : Option (Grid 12) := box23979_3_gram0_run32Rows.map Grid.ofRows
private theorem box23979_3_gram0_run32_eq : (box23979_3_gram0_run0.bind (run row23979Orientation.signs 14 0x42534051432150213240214021304051432150213240214021304253)) = box23979_3_gram0_run32 := by decide +kernel

private theorem box23979_3_gram0_run : box23979_3_start.bind (run row23979Orientation.signs 46 0x4253405143215021324021402130405143215021324021402130425340514321502132402130405143215021324021304253405143215021324021304253432132402130425343213240213032104321213032107382214021303210) = box23979_3_gram0_run32 :=
  run_from_eq row23979Orientation.signs 32 14 0x4253405143215021324021402130405143215021324021402130425340514321502132402130405143215021324021304253405143215021324021304253432132402130425343213240213032104321213032107382214021303210 box23979_3_gram0_run0_eq (box23979_3_gram0_run32_eq)

private def box23979_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_3_gram0_run32 0 0 0 5 (175586552185613) false).map Grid.toRows)
private def box23979_3_gram0_left : Option (Grid 12) := box23979_3_gram0_leftRows.map Grid.ofRows
private theorem box23979_3_gram0_left_eq : splitChild? row23979Orientation.signs box23979_3_gram0_run32 0 0 0 5 (175586552185613) false = box23979_3_gram0_left := by decide +kernel

private def box23979_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_3_gram0_run32 0 0 0 5 (175586552185613) true).map Grid.toRows)
private def box23979_3_gram0_right : Option (Grid 12) := box23979_3_gram0_rightRows.map Grid.ofRows
private theorem box23979_3_gram0_right_eq : splitChild? row23979Orientation.signs box23979_3_gram0_run32 0 0 0 5 (175586552185613) true = box23979_3_gram0_right := by decide +kernel

private def box23979_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_3_gram0_left.bind (run row23979Orientation.signs 32 0xb382b372b2818261324021402130b2a773a5a395a3754253a24373826152ba42813287b1b2818261405153214321502132402140213053207120a3954253a243615281327132703282614051432150213240214021306120531073a5a3954253605281324051432150212150324021305310))).map Grid.toRows)
private def box23979_3_gram1_run0 : Option (Grid 12) := box23979_3_gram1_run0Rows.map Grid.ofRows
private theorem box23979_3_gram1_run0_eq : (box23979_3_gram0_left.bind (run row23979Orientation.signs 32 0xb382b372b2818261324021402130b2a773a5a395a3754253a24373826152ba42813287b1b2818261405153214321502132402140213053207120a3954253a243615281327132703282614051432150213240214021306120531073a5a3954253605281324051432150212150324021305310)) = box23979_3_gram1_run0 := by decide +kernel

private def box23979_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_3_gram1_run0.bind (run row23979Orientation.signs 25 0xb382b372b2818261324021402130b2a773a5a395a3754253a24373826152ba42813287b1b281826140515321432150213240))).map Grid.toRows)
private def box23979_3_gram1_run32 : Option (Grid 12) := box23979_3_gram1_run32Rows.map Grid.ofRows
private theorem box23979_3_gram1_run32_eq : (box23979_3_gram1_run0.bind (run row23979Orientation.signs 25 0xb382b372b2818261324021402130b2a773a5a395a3754253a24373826152ba42813287b1b281826140515321432150213240)) = box23979_3_gram1_run32 := by decide +kernel

private theorem box23979_3_gram1_run : box23979_3_gram0_left.bind (run row23979Orientation.signs 57 0xb382b372b2818261324021402130b2a773a5a395a3754253a24373826152ba42813287b1b2818261405153214321502132402140213053207120a3954253a243615281327132703282614051432150213240214021306120531073a5a3954253605281324051432150212150324021305310) = box23979_3_gram1_run32 :=
  run_from_eq row23979Orientation.signs 32 25 0xb382b372b2818261324021402130b2a773a5a395a3754253a24373826152ba42813287b1b2818261405153214321502132402140213053207120a3954253a243615281327132703282614051432150213240214021306120531073a5a3954253605281324051432150212150324021305310 box23979_3_gram1_run0_eq (box23979_3_gram1_run32_eq)

def box23979_3_gram1 : Tree 12 := .close 57 0xb382b372b2818261324021402130b2a773a5a395a3754253a24373826152ba42813287b1b2818261405153214321502132402140213053207120a3954253a243615281327132703282614051432150213240214021306120531073a5a3954253605281324051432150212150324021305310
private theorem box23979_3_gram1_checked : box23979_3_gram1.checkToFrom row23979Orientation.signs (fun _ => false) box23979_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box23979_3_gram1_run (by decide +kernel)

private def box23979_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_3_gram0_right.bind (run row23979Orientation.signs 9 0x87b42130742084327032324073a5a3954051))).map Grid.toRows)
private def box23979_3_gram2_run0 : Option (Grid 12) := box23979_3_gram2_run0Rows.map Grid.ofRows
private theorem box23979_3_gram2_run0_eq : (box23979_3_gram0_right.bind (run row23979Orientation.signs 9 0x87b42130742084327032324073a5a3954051)) = box23979_3_gram2_run0 := by decide +kernel

private theorem box23979_3_gram2_run : box23979_3_gram0_right.bind (run row23979Orientation.signs 9 0x87b42130742084327032324073a5a3954051) = box23979_3_gram2_run0 :=
  box23979_3_gram2_run0_eq

private def box23979_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_3_gram2_run0 0 0 0 5 (191903833103660) false).map Grid.toRows)
private def box23979_3_gram2_left : Option (Grid 12) := box23979_3_gram2_leftRows.map Grid.ofRows
private theorem box23979_3_gram2_left_eq : splitChild? row23979Orientation.signs box23979_3_gram2_run0 0 0 0 5 (191903833103660) false = box23979_3_gram2_left := by decide +kernel

private def box23979_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_3_gram2_run0 0 0 0 5 (191903833103660) true).map Grid.toRows)
private def box23979_3_gram2_right : Option (Grid 12) := box23979_3_gram2_rightRows.map Grid.ofRows
private theorem box23979_3_gram2_right_eq : splitChild? row23979Orientation.signs box23979_3_gram2_run0 0 0 0 5 (191903833103660) true = box23979_3_gram2_right := by decide +kernel

private def box23979_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_3_gram2_left.bind (run row23979Orientation.signs 32 0xb273b24343b2b3827382b34287b1826173a5b2734253b382738275328132713287b182613240b2a7a243738271826152ba42813287b1b281826143213240213071204253a243615281327132703243213240214073a5a39542534051432121505310))).map Grid.toRows)
private def box23979_3_gram3_run0 : Option (Grid 12) := box23979_3_gram3_run0Rows.map Grid.ofRows
private theorem box23979_3_gram3_run0_eq : (box23979_3_gram2_left.bind (run row23979Orientation.signs 32 0xb273b24343b2b3827382b34287b1826173a5b2734253b382738275328132713287b182613240b2a7a243738271826152ba42813287b1b281826143213240213071204253a243615281327132703243213240214073a5a39542534051432121505310)) = box23979_3_gram3_run0 := by decide +kernel

private def box23979_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_3_gram3_run0.bind (run row23979Orientation.signs 17 0xb273b24343b2b3827382b34287b1826173a5b2734253b382738275328132713287b1))).map Grid.toRows)
private def box23979_3_gram3_run32 : Option (Grid 12) := box23979_3_gram3_run32Rows.map Grid.ofRows
private theorem box23979_3_gram3_run32_eq : (box23979_3_gram3_run0.bind (run row23979Orientation.signs 17 0xb273b24343b2b3827382b34287b1826173a5b2734253b382738275328132713287b1)) = box23979_3_gram3_run32 := by decide +kernel

private theorem box23979_3_gram3_run : box23979_3_gram2_left.bind (run row23979Orientation.signs 49 0xb273b24343b2b3827382b34287b1826173a5b2734253b382738275328132713287b182613240b2a7a243738271826152ba42813287b1b281826143213240213071204253a243615281327132703243213240214073a5a39542534051432121505310) = box23979_3_gram3_run32 :=
  run_from_eq row23979Orientation.signs 32 17 0xb273b24343b2b3827382b34287b1826173a5b2734253b382738275328132713287b182613240b2a7a243738271826152ba42813287b1b281826143213240213071204253a243615281327132703243213240214073a5a39542534051432121505310 box23979_3_gram3_run0_eq (box23979_3_gram3_run32_eq)

def box23979_3_gram3 : Tree 12 := .close 49 0xb273b24343b2b3827382b34287b1826173a5b2734253b382738275328132713287b182613240b2a7a243738271826152ba42813287b1b281826143213240213071204253a243615281327132703243213240214073a5a39542534051432121505310
private theorem box23979_3_gram3_checked : box23979_3_gram3.checkToFrom row23979Orientation.signs (fun _ => false) box23979_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box23979_3_gram3_run (by decide +kernel)

private def box23979_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_3_gram2_right.bind (run row23979Orientation.signs 32 0x82b4b273b382738287b173a571a4b273b3827382718275328432743287b1b2a78296a243924373827182ba42813287b1b2817120829687b4986394534253a2439243a14381327132703232402140742063104310829673a5986394539253425363526052435140515310))).map Grid.toRows)
private def box23979_3_gram4_run0 : Option (Grid 12) := box23979_3_gram4_run0Rows.map Grid.ofRows
private theorem box23979_3_gram4_run0_eq : (box23979_3_gram2_right.bind (run row23979Orientation.signs 32 0x82b4b273b382738287b173a571a4b273b3827382718275328432743287b1b2a78296a243924373827182ba42813287b1b2817120829687b4986394534253a2439243a14381327132703232402140742063104310829673a5986394539253425363526052435140515310)) = box23979_3_gram4_run0 := by decide +kernel

private def box23979_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_3_gram4_run0.bind (run row23979Orientation.signs 21 0x82b4b273b382738287b173a571a4b273b3827382718275328432743287b1b2a78296a243924373827182))).map Grid.toRows)
private def box23979_3_gram4_run32 : Option (Grid 12) := box23979_3_gram4_run32Rows.map Grid.ofRows
private theorem box23979_3_gram4_run32_eq : (box23979_3_gram4_run0.bind (run row23979Orientation.signs 21 0x82b4b273b382738287b173a571a4b273b3827382718275328432743287b1b2a78296a243924373827182)) = box23979_3_gram4_run32 := by decide +kernel

private theorem box23979_3_gram4_run : box23979_3_gram2_right.bind (run row23979Orientation.signs 53 0x82b4b273b382738287b173a571a4b273b3827382718275328432743287b1b2a78296a243924373827182ba42813287b1b2817120829687b4986394534253a2439243a14381327132703232402140742063104310829673a5986394539253425363526052435140515310) = box23979_3_gram4_run32 :=
  run_from_eq row23979Orientation.signs 32 21 0x82b4b273b382738287b173a571a4b273b3827382718275328432743287b1b2a78296a243924373827182ba42813287b1b2817120829687b4986394534253a2439243a14381327132703232402140742063104310829673a5986394539253425363526052435140515310 box23979_3_gram4_run0_eq (box23979_3_gram4_run32_eq)

def box23979_3_gram4 : Tree 12 := .close 53 0x82b4b273b382738287b173a571a4b273b3827382718275328432743287b1b2a78296a243924373827182ba42813287b1b2817120829687b4986394534253a2439243a14381327132703232402140742063104310829673a5986394539253425363526052435140515310
private theorem box23979_3_gram4_checked : box23979_3_gram4.checkToFrom row23979Orientation.signs (fun _ => false) box23979_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box23979_3_gram4_run (by decide +kernel)

def box23979_3_gram2 : Tree 12 := .split 9 0x87b42130742084327032324073a5a3954051 0 5 (191903833103660) box23979_3_gram3 box23979_3_gram4
private theorem box23979_3_gram2_checked : box23979_3_gram2.checkToFrom row23979Orientation.signs (fun _ => false) box23979_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23979_3_gram2_run box23979_3_gram2_left_eq box23979_3_gram2_right_eq box23979_3_gram3_checked box23979_3_gram4_checked

def box23979_3_gram0 : Tree 12 := .split 46 0x4253405143215021324021402130405143215021324021402130425340514321502132402130405143215021324021304253405143215021324021304253432132402130425343213240213032104321213032107382214021303210 0 5 (175586552185613) box23979_3_gram1 box23979_3_gram2
private theorem box23979_3_gram0_checked : box23979_3_gram0.checkToFrom row23979Orientation.signs (fun _ => false) box23979_3_start = true :=
  Tree.checkToFrom_split_eq box23979_3_gram0_run box23979_3_gram0_left_eq box23979_3_gram0_right_eq box23979_3_gram1_checked box23979_3_gram2_checked

def box23979_3 : CoherenceTree 12 := .box box23979_3_gram0

theorem box23979_3_checked : box23979_3.withAngles row23979Pattern row23979Orientation.signs row23979Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23979Pattern) (s := row23979Orientation.signs) (cuts := row23979Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box23979_3_gram0)
    box23979_3_start_eq box23979_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
