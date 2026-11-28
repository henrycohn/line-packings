module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30555 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30555_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30555Pattern row30555Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box30555_2_start : Option (Grid 12) := box30555_2_startRows.map Grid.ofRows
private theorem box30555_2_start_eq : (some (angleStart row30555Pattern row30555Cuts (206743370393976, 207482242207841))) = box30555_2_start := by decide +kernel

private def box30555_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_2_start.bind (run row30555Orientation.signs 16 0x7194712094a7978370b2b07242b7549770b69875806387b286b2b0828762b062))).map Grid.toRows)
private def box30555_2_gram0_run0 : Option (Grid 12) := box30555_2_gram0_run0Rows.map Grid.ofRows
private theorem box30555_2_gram0_run0_eq : (box30555_2_start.bind (run row30555Orientation.signs 16 0x7194712094a7978370b2b07242b7549770b69875806387b286b2b0828762b062)) = box30555_2_gram0_run0 := by decide +kernel

private theorem box30555_2_gram0_run : box30555_2_start.bind (run row30555Orientation.signs 16 0x7194712094a7978370b2b07242b7549770b69875806387b286b2b0828762b062) = box30555_2_gram0_run0 :=
  box30555_2_gram0_run0_eq

private def box30555_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_2_gram0_run0 0 0 5 11 (103398892028445) false).map Grid.toRows)
private def box30555_2_gram0_left : Option (Grid 12) := box30555_2_gram0_leftRows.map Grid.ofRows
private theorem box30555_2_gram0_left_eq : splitChild? row30555Orientation.signs box30555_2_gram0_run0 0 0 5 11 (103398892028445) false = box30555_2_gram0_left := by decide +kernel

private def box30555_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_2_gram0_run0 0 0 5 11 (103398892028445) true).map Grid.toRows)
private def box30555_2_gram0_right : Option (Grid 12) := box30555_2_gram0_rightRows.map Grid.ofRows
private theorem box30555_2_gram0_right_eq : splitChild? row30555Orientation.signs box30555_2_gram0_run0 0 0 5 11 (103398892028445) true = box30555_2_gram0_right := by decide +kernel

private def box30555_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_2_gram0_left.bind (run row30555Orientation.signs 4 0x54717120215050b2))).map Grid.toRows)
private def box30555_2_gram1_run0 : Option (Grid 12) := box30555_2_gram1_run0Rows.map Grid.ofRows
private theorem box30555_2_gram1_run0_eq : (box30555_2_gram0_left.bind (run row30555Orientation.signs 4 0x54717120215050b2)) = box30555_2_gram1_run0 := by decide +kernel

private theorem box30555_2_gram1_run : box30555_2_gram0_left.bind (run row30555Orientation.signs 4 0x54717120215050b2) = box30555_2_gram1_run0 :=
  box30555_2_gram1_run0_eq

private def box30555_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_2_gram1_run0 0 0 5 11 (62814963213268) false).map Grid.toRows)
private def box30555_2_gram1_left : Option (Grid 12) := box30555_2_gram1_leftRows.map Grid.ofRows
private theorem box30555_2_gram1_left_eq : splitChild? row30555Orientation.signs box30555_2_gram1_run0 0 0 5 11 (62814963213268) false = box30555_2_gram1_left := by decide +kernel

private def box30555_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_2_gram1_run0 0 0 5 11 (62814963213268) true).map Grid.toRows)
private def box30555_2_gram1_right : Option (Grid 12) := box30555_2_gram1_rightRows.map Grid.ofRows
private theorem box30555_2_gram1_right_eq : splitChild? row30555Orientation.signs box30555_2_gram1_run0 0 0 5 11 (62814963213268) true = box30555_2_gram1_right := by decide +kernel

private def box30555_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_2_gram1_left.bind (run row30555Orientation.signs 19 0xb54154a7a59774b5b154978354b27562b1524251215054a7a59742b5987575b265b250b265b0))).map Grid.toRows)
private def box30555_2_gram2_run0 : Option (Grid 12) := box30555_2_gram2_run0Rows.map Grid.ofRows
private theorem box30555_2_gram2_run0_eq : (box30555_2_gram1_left.bind (run row30555Orientation.signs 19 0xb54154a7a59774b5b154978354b27562b1524251215054a7a59742b5987575b265b250b265b0)) = box30555_2_gram2_run0 := by decide +kernel

private theorem box30555_2_gram2_run : box30555_2_gram1_left.bind (run row30555Orientation.signs 19 0xb54154a7a59774b5b154978354b27562b1524251215054a7a59742b5987575b265b250b265b0) = box30555_2_gram2_run0 :=
  box30555_2_gram2_run0_eq

def box30555_2_gram2 : Tree 12 := .close 19 0xb54154a7a59774b5b154978354b27562b1524251215054a7a59742b5987575b265b250b265b0
private theorem box30555_2_gram2_checked : box30555_2_gram2.checkToFrom row30555Orientation.signs (fun _ => false) box30555_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30555_2_gram2_run (by decide +kernel)

private def box30555_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_2_gram1_right.bind (run row30555Orientation.signs 32 0x81757194758481548173874384b24372439194715471845174514251326081603160712021b961a996b794a754a7a59742b59175b1947194a574a17497836072756261525471712021b992b794a781b5b985a1759175b19471949874b154978387b265b284b24251712065b754a7a59782b5b985b97598759175217575b2))).map Grid.toRows)
private def box30555_2_gram3_run0 : Option (Grid 12) := box30555_2_gram3_run0Rows.map Grid.ofRows
private theorem box30555_2_gram3_run0_eq : (box30555_2_gram1_right.bind (run row30555Orientation.signs 32 0x81757194758481548173874384b24372439194715471845174514251326081603160712021b961a996b794a754a7a59742b59175b1947194a574a17497836072756261525471712021b992b794a781b5b985a1759175b19471949874b154978387b265b284b24251712065b754a7a59782b5b985b97598759175217575b2)) = box30555_2_gram3_run0 := by decide +kernel

private def box30555_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_2_gram3_run0.bind (run row30555Orientation.signs 31 0x81757194758481548173874384b24372439194715471845174514251326081603160712021b961a996b794a754a7a59742b59175b1947194a574a1749783))).map Grid.toRows)
private def box30555_2_gram3_run32 : Option (Grid 12) := box30555_2_gram3_run32Rows.map Grid.ofRows
private theorem box30555_2_gram3_run32_eq : (box30555_2_gram3_run0.bind (run row30555Orientation.signs 31 0x81757194758481548173874384b24372439194715471845174514251326081603160712021b961a996b794a754a7a59742b59175b1947194a574a1749783)) = box30555_2_gram3_run32 := by decide +kernel

private theorem box30555_2_gram3_run : box30555_2_gram1_right.bind (run row30555Orientation.signs 63 0x81757194758481548173874384b24372439194715471845174514251326081603160712021b961a996b794a754a7a59742b59175b1947194a574a17497836072756261525471712021b992b794a781b5b985a1759175b19471949874b154978387b265b284b24251712065b754a7a59782b5b985b97598759175217575b2) = box30555_2_gram3_run32 :=
  run_from_eq row30555Orientation.signs 32 31 0x81757194758481548173874384b24372439194715471845174514251326081603160712021b961a996b794a754a7a59742b59175b1947194a574a17497836072756261525471712021b992b794a781b5b985a1759175b19471949874b154978387b265b284b24251712065b754a7a59782b5b985b97598759175217575b2 box30555_2_gram3_run0_eq (box30555_2_gram3_run32_eq)

def box30555_2_gram3 : Tree 12 := .close 63 0x81757194758481548173874384b24372439194715471845174514251326081603160712021b961a996b794a754a7a59742b59175b1947194a574a17497836072756261525471712021b992b794a781b5b985a1759175b19471949874b154978387b265b284b24251712065b754a7a59782b5b985b97598759175217575b2
private theorem box30555_2_gram3_checked : box30555_2_gram3.checkToFrom row30555Orientation.signs (fun _ => false) box30555_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box30555_2_gram3_run (by decide +kernel)

def box30555_2_gram1 : Tree 12 := .split 4 0x54717120215050b2 5 11 (62814963213268) box30555_2_gram2 box30555_2_gram3
private theorem box30555_2_gram1_checked : box30555_2_gram1.checkToFrom row30555Orientation.signs (fun _ => false) box30555_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30555_2_gram1_run box30555_2_gram1_left_eq box30555_2_gram1_right_eq box30555_2_gram2_checked box30555_2_gram3_checked

private def box30555_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_2_gram0_right.bind (run row30555Orientation.signs 25 0x90b4405140b950b85497b985b09490b2405140b992b794a754a7b597a5974097b985978390b298b7b576b985b97565b250b2))).map Grid.toRows)
private def box30555_2_gram4_run0 : Option (Grid 12) := box30555_2_gram4_run0Rows.map Grid.ofRows
private theorem box30555_2_gram4_run0_eq : (box30555_2_gram0_right.bind (run row30555Orientation.signs 25 0x90b4405140b950b85497b985b09490b2405140b992b794a754a7b597a5974097b985978390b298b7b576b985b97565b250b2)) = box30555_2_gram4_run0 := by decide +kernel

private theorem box30555_2_gram4_run : box30555_2_gram0_right.bind (run row30555Orientation.signs 25 0x90b4405140b950b85497b985b09490b2405140b992b794a754a7b597a5974097b985978390b298b7b576b985b97565b250b2) = box30555_2_gram4_run0 :=
  box30555_2_gram4_run0_eq

def box30555_2_gram4 : Tree 12 := .close 25 0x90b4405140b950b85497b985b09490b2405140b992b794a754a7b597a5974097b985978390b298b7b576b985b97565b250b2
private theorem box30555_2_gram4_checked : box30555_2_gram4.checkToFrom row30555Orientation.signs (fun _ => false) box30555_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box30555_2_gram4_run (by decide +kernel)

def box30555_2_gram0 : Tree 12 := .split 16 0x7194712094a7978370b2b07242b7549770b69875806387b286b2b0828762b062 5 11 (103398892028445) box30555_2_gram1 box30555_2_gram4
private theorem box30555_2_gram0_checked : box30555_2_gram0.checkToFrom row30555Orientation.signs (fun _ => false) box30555_2_start = true :=
  Tree.checkToFrom_split_eq box30555_2_gram0_run box30555_2_gram0_left_eq box30555_2_gram0_right_eq box30555_2_gram1_checked box30555_2_gram4_checked

def box30555_2 : CoherenceTree 12 := .box box30555_2_gram0

theorem box30555_2_checked : box30555_2.withAngles row30555Pattern row30555Orientation.signs row30555Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30555Pattern) (s := row30555Orientation.signs) (cuts := row30555Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box30555_2_gram0)
    box30555_2_start_eq box30555_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
