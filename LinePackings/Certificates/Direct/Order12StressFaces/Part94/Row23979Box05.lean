module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23979 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23979_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23979Pattern row23979Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box23979_5_start : Option (Grid 12) := box23979_5_startRows.map Grid.ofRows
private theorem box23979_5_start_eq : (some (angleStart row23979Pattern row23979Cuts (208590549928640, 208959985835573))) = box23979_5_start := by decide +kernel

private def box23979_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_5_start.bind (run row23979Orientation.signs 32 0x5021324021402130425340514321502132402140213042534051432150213240214021304051432150213240214021304253405143215021324021304253405143215021324021402130425340514321502132402130425343213240213032104321213032107382214021303210))).map Grid.toRows)
private def box23979_5_gram0_run0 : Option (Grid 12) := box23979_5_gram0_run0Rows.map Grid.ofRows
private theorem box23979_5_gram0_run0_eq : (box23979_5_start.bind (run row23979Orientation.signs 32 0x5021324021402130425340514321502132402140213042534051432150213240214021304051432150213240214021304253405143215021324021304253405143215021324021402130425340514321502132402130425343213240213032104321213032107382214021303210)) = box23979_5_gram0_run0 := by decide +kernel

private def box23979_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_5_gram0_run0.bind (run row23979Orientation.signs 23 0x50213240214021304253405143215021324021402130425340514321502132402140213040514321502132402140))).map Grid.toRows)
private def box23979_5_gram0_run32 : Option (Grid 12) := box23979_5_gram0_run32Rows.map Grid.ofRows
private theorem box23979_5_gram0_run32_eq : (box23979_5_gram0_run0.bind (run row23979Orientation.signs 23 0x50213240214021304253405143215021324021402130425340514321502132402140213040514321502132402140)) = box23979_5_gram0_run32 := by decide +kernel

private theorem box23979_5_gram0_run : box23979_5_start.bind (run row23979Orientation.signs 55 0x5021324021402130425340514321502132402140213042534051432150213240214021304051432150213240214021304253405143215021324021304253405143215021324021402130425340514321502132402130425343213240213032104321213032107382214021303210) = box23979_5_gram0_run32 :=
  run_from_eq row23979Orientation.signs 32 23 0x5021324021402130425340514321502132402140213042534051432150213240214021304051432150213240214021304253405143215021324021304253405143215021324021402130425340514321502132402130425343213240213032104321213032107382214021303210 box23979_5_gram0_run0_eq (box23979_5_gram0_run32_eq)

private def box23979_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_5_gram0_run32 0 0 0 5 (179344673447571) false).map Grid.toRows)
private def box23979_5_gram0_left : Option (Grid 12) := box23979_5_gram0_leftRows.map Grid.ofRows
private theorem box23979_5_gram0_left_eq : splitChild? row23979Orientation.signs box23979_5_gram0_run32 0 0 0 5 (179344673447571) false = box23979_5_gram0_left := by decide +kernel

private def box23979_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_5_gram0_run32 0 0 0 5 (179344673447571) true).map Grid.toRows)
private def box23979_5_gram0_right : Option (Grid 12) := box23979_5_gram0_rightRows.map Grid.ofRows
private theorem box23979_5_gram0_right_eq : splitChild? row23979Orientation.signs box23979_5_gram0_run32 0 0 0 5 (179344673447571) true = box23979_5_gram0_right := by decide +kernel

private def box23979_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_5_gram0_left.bind (run row23979Orientation.signs 32 0xa753a3827382a872a832753287b1826153213240214021305310a2b773a5a395a375b284a8934253a243738271826152ba42753284328132713287b1b28182614051842173215321432150213240214021307120531073a5a3954253a2436152813271327032826142514051872153214321502181603240214071206120531073a5a39542536052813280328061405143215021215021305310))).map Grid.toRows)
private def box23979_5_gram1_run0 : Option (Grid 12) := box23979_5_gram1_run0Rows.map Grid.ofRows
private theorem box23979_5_gram1_run0_eq : (box23979_5_gram0_left.bind (run row23979Orientation.signs 32 0xa753a3827382a872a832753287b1826153213240214021305310a2b773a5a395a375b284a8934253a243738271826152ba42753284328132713287b1b28182614051842173215321432150213240214021307120531073a5a3954253a2436152813271327032826142514051872153214321502181603240214071206120531073a5a39542536052813280328061405143215021215021305310)) = box23979_5_gram1_run0 := by decide +kernel

private def box23979_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_5_gram1_run0.bind (run row23979Orientation.signs 32 0xa753a3827382a872a832753287b1826153213240214021305310a2b773a5a395a375b284a8934253a243738271826152ba42753284328132713287b1b28182614051842173215321432150213240214021307120531073a5a395))).map Grid.toRows)
private def box23979_5_gram1_run32 : Option (Grid 12) := box23979_5_gram1_run32Rows.map Grid.ofRows
private theorem box23979_5_gram1_run32_eq : (box23979_5_gram1_run0.bind (run row23979Orientation.signs 32 0xa753a3827382a872a832753287b1826153213240214021305310a2b773a5a395a375b284a8934253a243738271826152ba42753284328132713287b1b28182614051842173215321432150213240214021307120531073a5a395)) = box23979_5_gram1_run32 := by decide +kernel

private def box23979_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_5_gram1_run32.bind (run row23979Orientation.signs 13 0xa753a3827382a872a832753287b1826153213240214021305310))).map Grid.toRows)
private def box23979_5_gram1_run64 : Option (Grid 12) := box23979_5_gram1_run64Rows.map Grid.ofRows
private theorem box23979_5_gram1_run64_eq : (box23979_5_gram1_run32.bind (run row23979Orientation.signs 13 0xa753a3827382a872a832753287b1826153213240214021305310)) = box23979_5_gram1_run64 := by decide +kernel

private theorem box23979_5_gram1_run : box23979_5_gram0_left.bind (run row23979Orientation.signs 77 0xa753a3827382a872a832753287b1826153213240214021305310a2b773a5a395a375b284a8934253a243738271826152ba42753284328132713287b1b28182614051842173215321432150213240214021307120531073a5a3954253a2436152813271327032826142514051872153214321502181603240214071206120531073a5a39542536052813280328061405143215021215021305310) = box23979_5_gram1_run64 :=
  run_from_eq row23979Orientation.signs 32 45 0xa753a3827382a872a832753287b1826153213240214021305310a2b773a5a395a375b284a8934253a243738271826152ba42753284328132713287b1b28182614051842173215321432150213240214021307120531073a5a3954253a2436152813271327032826142514051872153214321502181603240214071206120531073a5a39542536052813280328061405143215021215021305310 box23979_5_gram1_run0_eq (run_from_eq row23979Orientation.signs 32 13 0xa753a3827382a872a832753287b1826153213240214021305310a2b773a5a395a375b284a8934253a243738271826152ba42753284328132713287b1b28182614051842173215321432150213240214021307120531073a5a395 box23979_5_gram1_run32_eq (box23979_5_gram1_run64_eq))

def box23979_5_gram1 : Tree 12 := .close 77 0xa753a3827382a872a832753287b1826153213240214021305310a2b773a5a395a375b284a8934253a243738271826152ba42753284328132713287b1b28182614051842173215321432150213240214021307120531073a5a3954253a2436152813271327032826142514051872153214321502181603240214071206120531073a5a39542536052813280328061405143215021215021305310
private theorem box23979_5_gram1_checked : box23979_5_gram1.checkToFrom row23979Orientation.signs (fun _ => false) box23979_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box23979_5_gram1_run (by decide +kernel)

private def box23979_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_5_gram0_right.bind (run row23979Orientation.signs 9 0x87b48432743274207032324073a5a3954051))).map Grid.toRows)
private def box23979_5_gram2_run0 : Option (Grid 12) := box23979_5_gram2_run0Rows.map Grid.ofRows
private theorem box23979_5_gram2_run0_eq : (box23979_5_gram0_right.bind (run row23979Orientation.signs 9 0x87b48432743274207032324073a5a3954051)) = box23979_5_gram2_run0 := by decide +kernel

private theorem box23979_5_gram2_run : box23979_5_gram0_right.bind (run row23979Orientation.signs 9 0x87b48432743274207032324073a5a3954051) = box23979_5_gram2_run0 :=
  box23979_5_gram2_run0_eq

private def box23979_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_5_gram2_run0 0 0 0 5 (194152329641572) false).map Grid.toRows)
private def box23979_5_gram2_left : Option (Grid 12) := box23979_5_gram2_leftRows.map Grid.ofRows
private theorem box23979_5_gram2_left_eq : splitChild? row23979Orientation.signs box23979_5_gram2_run0 0 0 0 5 (194152329641572) false = box23979_5_gram2_left := by decide +kernel

private def box23979_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_5_gram2_run0 0 0 0 5 (194152329641572) true).map Grid.toRows)
private def box23979_5_gram2_right : Option (Grid 12) := box23979_5_gram2_rightRows.map Grid.ofRows
private theorem box23979_5_gram2_right_eq : splitChild? row23979Orientation.signs box23979_5_gram2_run0 0 0 0 5 (194152329641572) true = box23979_5_gram2_right := by decide +kernel

private def box23979_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_5_gram2_left.bind (run row23979Orientation.signs 32 0x218682b4b273b3827382843287b1b2a773a5a395a24371826152ba42813287b1b2812130712082969586986392634253a24363528532813271327032324021404310829673a5a395986392534253635240515310))).map Grid.toRows)
private def box23979_5_gram3_run0 : Option (Grid 12) := box23979_5_gram3_run0Rows.map Grid.ofRows
private theorem box23979_5_gram3_run0_eq : (box23979_5_gram2_left.bind (run row23979Orientation.signs 32 0x218682b4b273b3827382843287b1b2a773a5a395a24371826152ba42813287b1b2812130712082969586986392634253a24363528532813271327032324021404310829673a5a395986392534253635240515310)) = box23979_5_gram3_run0 := by decide +kernel

private def box23979_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_5_gram3_run0.bind (run row23979Orientation.signs 10 0x218682b4b273b3827382843287b1b2a773a5a395))).map Grid.toRows)
private def box23979_5_gram3_run32 : Option (Grid 12) := box23979_5_gram3_run32Rows.map Grid.ofRows
private theorem box23979_5_gram3_run32_eq : (box23979_5_gram3_run0.bind (run row23979Orientation.signs 10 0x218682b4b273b3827382843287b1b2a773a5a395)) = box23979_5_gram3_run32 := by decide +kernel

private theorem box23979_5_gram3_run : box23979_5_gram2_left.bind (run row23979Orientation.signs 42 0x218682b4b273b3827382843287b1b2a773a5a395a24371826152ba42813287b1b2812130712082969586986392634253a24363528532813271327032324021404310829673a5a395986392534253635240515310) = box23979_5_gram3_run32 :=
  run_from_eq row23979Orientation.signs 32 10 0x218682b4b273b3827382843287b1b2a773a5a395a24371826152ba42813287b1b2812130712082969586986392634253a24363528532813271327032324021404310829673a5a395986392534253635240515310 box23979_5_gram3_run0_eq (box23979_5_gram3_run32_eq)

def box23979_5_gram3 : Tree 12 := .close 42 0x218682b4b273b3827382843287b1b2a773a5a395a24371826152ba42813287b1b2812130712082969586986392634253a24363528532813271327032324021404310829673a5a395986392534253635240515310
private theorem box23979_5_gram3_checked : box23979_5_gram3.checkToFrom row23979Orientation.signs (fun _ => false) box23979_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box23979_5_gram3_run (by decide +kernel)

private def box23979_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_5_gram2_right.bind (run row23979Orientation.signs 32 0xb273b243b3827382b34287b1b2a7829673a5a395924371829562ba42b281a2412140829687b471a49863945342539243a14384327432813232402140742063104310829673a5a3959863926394539253425363526052435140515310))).map Grid.toRows)
private def box23979_5_gram4_run0 : Option (Grid 12) := box23979_5_gram4_run0Rows.map Grid.ofRows
private theorem box23979_5_gram4_run0_eq : (box23979_5_gram2_right.bind (run row23979Orientation.signs 32 0xb273b243b3827382b34287b1b2a7829673a5a395924371829562ba42b281a2412140829687b471a49863945342539243a14384327432813232402140742063104310829673a5a3959863926394539253425363526052435140515310)) = box23979_5_gram4_run0 := by decide +kernel

private def box23979_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_5_gram4_run0.bind (run row23979Orientation.signs 14 0xb273b243b3827382b34287b1b2a7829673a5a395924371829562ba42))).map Grid.toRows)
private def box23979_5_gram4_run32 : Option (Grid 12) := box23979_5_gram4_run32Rows.map Grid.ofRows
private theorem box23979_5_gram4_run32_eq : (box23979_5_gram4_run0.bind (run row23979Orientation.signs 14 0xb273b243b3827382b34287b1b2a7829673a5a395924371829562ba42)) = box23979_5_gram4_run32 := by decide +kernel

private theorem box23979_5_gram4_run : box23979_5_gram2_right.bind (run row23979Orientation.signs 46 0xb273b243b3827382b34287b1b2a7829673a5a395924371829562ba42b281a2412140829687b471a49863945342539243a14384327432813232402140742063104310829673a5a3959863926394539253425363526052435140515310) = box23979_5_gram4_run32 :=
  run_from_eq row23979Orientation.signs 32 14 0xb273b243b3827382b34287b1b2a7829673a5a395924371829562ba42b281a2412140829687b471a49863945342539243a14384327432813232402140742063104310829673a5a3959863926394539253425363526052435140515310 box23979_5_gram4_run0_eq (box23979_5_gram4_run32_eq)

def box23979_5_gram4 : Tree 12 := .close 46 0xb273b243b3827382b34287b1b2a7829673a5a395924371829562ba42b281a2412140829687b471a49863945342539243a14384327432813232402140742063104310829673a5a3959863926394539253425363526052435140515310
private theorem box23979_5_gram4_checked : box23979_5_gram4.checkToFrom row23979Orientation.signs (fun _ => false) box23979_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box23979_5_gram4_run (by decide +kernel)

def box23979_5_gram2 : Tree 12 := .split 9 0x87b48432743274207032324073a5a3954051 0 5 (194152329641572) box23979_5_gram3 box23979_5_gram4
private theorem box23979_5_gram2_checked : box23979_5_gram2.checkToFrom row23979Orientation.signs (fun _ => false) box23979_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23979_5_gram2_run box23979_5_gram2_left_eq box23979_5_gram2_right_eq box23979_5_gram3_checked box23979_5_gram4_checked

def box23979_5_gram0 : Tree 12 := .split 55 0x5021324021402130425340514321502132402140213042534051432150213240214021304051432150213240214021304253405143215021324021304253405143215021324021402130425340514321502132402130425343213240213032104321213032107382214021303210 0 5 (179344673447571) box23979_5_gram1 box23979_5_gram2
private theorem box23979_5_gram0_checked : box23979_5_gram0.checkToFrom row23979Orientation.signs (fun _ => false) box23979_5_start = true :=
  Tree.checkToFrom_split_eq box23979_5_gram0_run box23979_5_gram0_left_eq box23979_5_gram0_right_eq box23979_5_gram1_checked box23979_5_gram2_checked

def box23979_5 : CoherenceTree 12 := .box box23979_5_gram0

theorem box23979_5_checked : box23979_5.withAngles row23979Pattern row23979Orientation.signs row23979Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23979Pattern) (s := row23979Orientation.signs) (cuts := row23979Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23979_5_gram0)
    box23979_5_start_eq box23979_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
