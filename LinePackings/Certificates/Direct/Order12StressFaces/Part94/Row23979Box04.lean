module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23979 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23979_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23979Pattern row23979Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box23979_4_start : Option (Grid 12) := box23979_4_startRows.map Grid.ofRows
private theorem box23979_4_start_eq : (some (angleStart row23979Pattern row23979Cuts (208221114021707, 208590549928640))) = box23979_4_start := by decide +kernel

private def box23979_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_4_start.bind (run row23979Orientation.signs 32 0x4253405143215021324021402130405143215021324021304253405143215021324021402130405143215021324021304253432132402130405143215021324021304253324043212130321097a573a5a3957382214021303210))).map Grid.toRows)
private def box23979_4_gram0_run0 : Option (Grid 12) := box23979_4_gram0_run0Rows.map Grid.ofRows
private theorem box23979_4_gram0_run0_eq : (box23979_4_start.bind (run row23979Orientation.signs 32 0x4253405143215021324021402130405143215021324021304253405143215021324021402130405143215021324021304253432132402130405143215021324021304253324043212130321097a573a5a3957382214021303210)) = box23979_4_gram0_run0 := by decide +kernel

private def box23979_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_4_gram0_run0.bind (run row23979Orientation.signs 13 0x4253405143215021324021402130405143215021324021304253))).map Grid.toRows)
private def box23979_4_gram0_run32 : Option (Grid 12) := box23979_4_gram0_run32Rows.map Grid.ofRows
private theorem box23979_4_gram0_run32_eq : (box23979_4_gram0_run0.bind (run row23979Orientation.signs 13 0x4253405143215021324021402130405143215021324021304253)) = box23979_4_gram0_run32 := by decide +kernel

private theorem box23979_4_gram0_run : box23979_4_start.bind (run row23979Orientation.signs 45 0x4253405143215021324021402130405143215021324021304253405143215021324021402130405143215021324021304253432132402130405143215021324021304253324043212130321097a573a5a3957382214021303210) = box23979_4_gram0_run32 :=
  run_from_eq row23979Orientation.signs 32 13 0x4253405143215021324021402130405143215021324021304253405143215021324021402130405143215021324021304253432132402130405143215021324021304253324043212130321097a573a5a3957382214021303210 box23979_4_gram0_run0_eq (box23979_4_gram0_run32_eq)

private def box23979_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_4_gram0_run32 0 0 0 5 (178883678122744) false).map Grid.toRows)
private def box23979_4_gram0_left : Option (Grid 12) := box23979_4_gram0_leftRows.map Grid.ofRows
private theorem box23979_4_gram0_left_eq : splitChild? row23979Orientation.signs box23979_4_gram0_run32 0 0 0 5 (178883678122744) false = box23979_4_gram0_left := by decide +kernel

private def box23979_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_4_gram0_run32 0 0 0 5 (178883678122744) true).map Grid.toRows)
private def box23979_4_gram0_right : Option (Grid 12) := box23979_4_gram0_rightRows.map Grid.ofRows
private theorem box23979_4_gram0_right_eq : splitChild? row23979Orientation.signs box23979_4_gram0_run32 0 0 0 5 (178883678122744) true = box23979_4_gram0_right := by decide +kernel

private def box23979_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_4_gram0_left.bind (run row23979Orientation.signs 32 0x82b4b2734253b3827382843287b182615321432132402140213071205310b2a773a5a3954253a2436152ba42813271327032b28182614251405153214321502181603240214021306120531073a5a395a253425360528132803280614051432150212150324021305310))).map Grid.toRows)
private def box23979_4_gram1_run0 : Option (Grid 12) := box23979_4_gram1_run0Rows.map Grid.ofRows
private theorem box23979_4_gram1_run0_eq : (box23979_4_gram0_left.bind (run row23979Orientation.signs 32 0x82b4b2734253b3827382843287b182615321432132402140213071205310b2a773a5a3954253a2436152ba42813271327032b28182614251405153214321502181603240214021306120531073a5a395a253425360528132803280614051432150212150324021305310)) = box23979_4_gram1_run0 := by decide +kernel

private def box23979_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_4_gram1_run0.bind (run row23979Orientation.signs 21 0x82b4b2734253b3827382843287b182615321432132402140213071205310b2a773a5a3954253a2436152))).map Grid.toRows)
private def box23979_4_gram1_run32 : Option (Grid 12) := box23979_4_gram1_run32Rows.map Grid.ofRows
private theorem box23979_4_gram1_run32_eq : (box23979_4_gram1_run0.bind (run row23979Orientation.signs 21 0x82b4b2734253b3827382843287b182615321432132402140213071205310b2a773a5a3954253a2436152)) = box23979_4_gram1_run32 := by decide +kernel

private theorem box23979_4_gram1_run : box23979_4_gram0_left.bind (run row23979Orientation.signs 53 0x82b4b2734253b3827382843287b182615321432132402140213071205310b2a773a5a3954253a2436152ba42813271327032b28182614251405153214321502181603240214021306120531073a5a395a253425360528132803280614051432150212150324021305310) = box23979_4_gram1_run32 :=
  run_from_eq row23979Orientation.signs 32 21 0x82b4b2734253b3827382843287b182615321432132402140213071205310b2a773a5a3954253a2436152ba42813271327032b28182614251405153214321502181603240214021306120531073a5a395a253425360528132803280614051432150212150324021305310 box23979_4_gram1_run0_eq (box23979_4_gram1_run32_eq)

def box23979_4_gram1 : Tree 12 := .close 53 0x82b4b2734253b3827382843287b182615321432132402140213071205310b2a773a5a3954253a2436152ba42813271327032b28182614251405153214321502181603240214021306120531073a5a395a253425360528132803280614051432150212150324021305310
private theorem box23979_4_gram1_checked : box23979_4_gram1.checkToFrom row23979Orientation.signs (fun _ => false) box23979_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box23979_4_gram1_run (by decide +kernel)

private def box23979_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_4_gram0_right.bind (run row23979Orientation.signs 25 0x8296986342539243635243212130742087b49453425370324321324021407420631073a5a395605284327432703240515310))).map Grid.toRows)
private def box23979_4_gram2_run0 : Option (Grid 12) := box23979_4_gram2_run0Rows.map Grid.ofRows
private theorem box23979_4_gram2_run0_eq : (box23979_4_gram0_right.bind (run row23979Orientation.signs 25 0x8296986342539243635243212130742087b49453425370324321324021407420631073a5a395605284327432703240515310)) = box23979_4_gram2_run0 := by decide +kernel

private theorem box23979_4_gram2_run : box23979_4_gram0_right.bind (run row23979Orientation.signs 25 0x8296986342539243635243212130742087b49453425370324321324021407420631073a5a395605284327432703240515310) = box23979_4_gram2_run0 :=
  box23979_4_gram2_run0_eq

private def box23979_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_4_gram2_run0 0 0 0 5 (193737114025692) false).map Grid.toRows)
private def box23979_4_gram2_left : Option (Grid 12) := box23979_4_gram2_leftRows.map Grid.ofRows
private theorem box23979_4_gram2_left_eq : splitChild? row23979Orientation.signs box23979_4_gram2_run0 0 0 0 5 (193737114025692) false = box23979_4_gram2_left := by decide +kernel

private def box23979_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_4_gram2_run0 0 0 0 5 (193737114025692) true).map Grid.toRows)
private def box23979_4_gram2_right : Option (Grid 12) := box23979_4_gram2_rightRows.map Grid.ofRows
private theorem box23979_4_gram2_right_eq : splitChild? row23979Orientation.signs box23979_4_gram2_run0 0 0 0 5 (193737114025692) true = box23979_4_gram2_right := by decide +kernel

private def box23979_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_4_gram2_left.bind (run row23979Orientation.signs 32 0xb84384b2b382b342b2a78296ba95b584b983a2439243b382b972b34285328432b2812130b2a78296958692839863926394534253a2436352ba4285328132b28132402140631043108296a395986392534253a2436352605281324051432121505310))).map Grid.toRows)
private def box23979_4_gram3_run0 : Option (Grid 12) := box23979_4_gram3_run0Rows.map Grid.ofRows
private theorem box23979_4_gram3_run0_eq : (box23979_4_gram2_left.bind (run row23979Orientation.signs 32 0xb84384b2b382b342b2a78296ba95b584b983a2439243b382b972b34285328432b2812130b2a78296958692839863926394534253a2436352ba4285328132b28132402140631043108296a395986392534253a2436352605281324051432121505310)) = box23979_4_gram3_run0 := by decide +kernel

private def box23979_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_4_gram3_run0.bind (run row23979Orientation.signs 17 0xb84384b2b382b342b2a78296ba95b584b983a2439243b382b972b34285328432b281))).map Grid.toRows)
private def box23979_4_gram3_run32 : Option (Grid 12) := box23979_4_gram3_run32Rows.map Grid.ofRows
private theorem box23979_4_gram3_run32_eq : (box23979_4_gram3_run0.bind (run row23979Orientation.signs 17 0xb84384b2b382b342b2a78296ba95b584b983a2439243b382b972b34285328432b281)) = box23979_4_gram3_run32 := by decide +kernel

private theorem box23979_4_gram3_run : box23979_4_gram2_left.bind (run row23979Orientation.signs 49 0xb84384b2b382b342b2a78296ba95b584b983a2439243b382b972b34285328432b2812130b2a78296958692839863926394534253a2436352ba4285328132b28132402140631043108296a395986392534253a2436352605281324051432121505310) = box23979_4_gram3_run32 :=
  run_from_eq row23979Orientation.signs 32 17 0xb84384b2b382b342b2a78296ba95b584b983a2439243b382b972b34285328432b2812130b2a78296958692839863926394534253a2436352ba4285328132b28132402140631043108296a395986392534253a2436352605281324051432121505310 box23979_4_gram3_run0_eq (box23979_4_gram3_run32_eq)

def box23979_4_gram3 : Tree 12 := .close 49 0xb84384b2b382b342b2a78296ba95b584b983a2439243b382b972b34285328432b2812130b2a78296958692839863926394534253a2436352ba4285328132b28132402140631043108296a395986392534253a2436352605281324051432121505310
private theorem box23979_4_gram3_checked : box23979_4_gram3.checkToFrom row23979Orientation.signs (fun _ => false) box23979_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box23979_4_gram3_run (by decide +kernel)

private def box23979_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_4_gram2_right.bind (run row23979Orientation.signs 32 0x82b4b273b3827382843287b1b2a7829698634253a243924371826352ba42813287b1b281a24132402140712063104310829673a5a39571a4819398639263945342539153a14391436352605274324351405121505310))).map Grid.toRows)
private def box23979_4_gram4_run0 : Option (Grid 12) := box23979_4_gram4_run0Rows.map Grid.ofRows
private theorem box23979_4_gram4_run0_eq : (box23979_4_gram2_right.bind (run row23979Orientation.signs 32 0x82b4b273b3827382843287b1b2a7829698634253a243924371826352ba42813287b1b281a24132402140712063104310829673a5a39571a4819398639263945342539153a14391436352605274324351405121505310)) = box23979_4_gram4_run0 := by decide +kernel

private def box23979_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_4_gram4_run0.bind (run row23979Orientation.signs 11 0x82b4b273b3827382843287b1b2a7829698634253a243))).map Grid.toRows)
private def box23979_4_gram4_run32 : Option (Grid 12) := box23979_4_gram4_run32Rows.map Grid.ofRows
private theorem box23979_4_gram4_run32_eq : (box23979_4_gram4_run0.bind (run row23979Orientation.signs 11 0x82b4b273b3827382843287b1b2a7829698634253a243)) = box23979_4_gram4_run32 := by decide +kernel

private theorem box23979_4_gram4_run : box23979_4_gram2_right.bind (run row23979Orientation.signs 43 0x82b4b273b3827382843287b1b2a7829698634253a243924371826352ba42813287b1b281a24132402140712063104310829673a5a39571a4819398639263945342539153a14391436352605274324351405121505310) = box23979_4_gram4_run32 :=
  run_from_eq row23979Orientation.signs 32 11 0x82b4b273b3827382843287b1b2a7829698634253a243924371826352ba42813287b1b281a24132402140712063104310829673a5a39571a4819398639263945342539153a14391436352605274324351405121505310 box23979_4_gram4_run0_eq (box23979_4_gram4_run32_eq)

def box23979_4_gram4 : Tree 12 := .close 43 0x82b4b273b3827382843287b1b2a7829698634253a243924371826352ba42813287b1b281a24132402140712063104310829673a5a39571a4819398639263945342539153a14391436352605274324351405121505310
private theorem box23979_4_gram4_checked : box23979_4_gram4.checkToFrom row23979Orientation.signs (fun _ => false) box23979_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box23979_4_gram4_run (by decide +kernel)

def box23979_4_gram2 : Tree 12 := .split 25 0x8296986342539243635243212130742087b49453425370324321324021407420631073a5a395605284327432703240515310 0 5 (193737114025692) box23979_4_gram3 box23979_4_gram4
private theorem box23979_4_gram2_checked : box23979_4_gram2.checkToFrom row23979Orientation.signs (fun _ => false) box23979_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23979_4_gram2_run box23979_4_gram2_left_eq box23979_4_gram2_right_eq box23979_4_gram3_checked box23979_4_gram4_checked

def box23979_4_gram0 : Tree 12 := .split 45 0x4253405143215021324021402130405143215021324021304253405143215021324021402130405143215021324021304253432132402130405143215021324021304253324043212130321097a573a5a3957382214021303210 0 5 (178883678122744) box23979_4_gram1 box23979_4_gram2
private theorem box23979_4_gram0_checked : box23979_4_gram0.checkToFrom row23979Orientation.signs (fun _ => false) box23979_4_start = true :=
  Tree.checkToFrom_split_eq box23979_4_gram0_run box23979_4_gram0_left_eq box23979_4_gram0_right_eq box23979_4_gram1_checked box23979_4_gram2_checked

def box23979_4 : CoherenceTree 12 := .box box23979_4_gram0

theorem box23979_4_checked : box23979_4.withAngles row23979Pattern row23979Orientation.signs row23979Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23979Pattern) (s := row23979Orientation.signs) (cuts := row23979Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23979_4_gram0)
    box23979_4_start_eq box23979_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
