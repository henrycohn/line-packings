module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27501 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27501_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27501Pattern row27501Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27501_0_start : Option (Grid 12) := box27501_0_startRows.map Grid.ofRows
private theorem box27501_0_start_eq : (some (angleStart row27501Pattern row27501Cuts (203787883138514, 204157319045446))) = box27501_0_start := by decide +kernel

private def box27501_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_0_start.bind (run row27501Orientation.signs 9 0x6095652150212150b0615021a2b57395b375))).map Grid.toRows)
private def box27501_0_gram0_run0 : Option (Grid 12) := box27501_0_gram0_run0Rows.map Grid.ofRows
private theorem box27501_0_gram0_run0_eq : (box27501_0_start.bind (run row27501Orientation.signs 9 0x6095652150212150b0615021a2b57395b375)) = box27501_0_gram0_run0 := by decide +kernel

private theorem box27501_0_gram0_run : box27501_0_start.bind (run row27501Orientation.signs 9 0x6095652150212150b0615021a2b57395b375) = box27501_0_gram0_run0 :=
  box27501_0_gram0_run0_eq

private def box27501_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_0_gram0_run0 0 0 0 7 (100142565606269) false).map Grid.toRows)
private def box27501_0_gram0_left : Option (Grid 12) := box27501_0_gram0_leftRows.map Grid.ofRows
private theorem box27501_0_gram0_left_eq : splitChild? row27501Orientation.signs box27501_0_gram0_run0 0 0 0 7 (100142565606269) false = box27501_0_gram0_left := by decide +kernel

private def box27501_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_0_gram0_run0 0 0 0 7 (100142565606269) true).map Grid.toRows)
private def box27501_0_gram0_right : Option (Grid 12) := box27501_0_gram0_rightRows.map Grid.ofRows
private theorem box27501_0_gram0_right_eq : splitChild? row27501Orientation.signs box27501_0_gram0_run0 0 0 0 7 (100142565606269) true = box27501_0_gram0_right := by decide +kernel

private def box27501_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_0_gram0_left.bind (run row27501Orientation.signs 7 0x652150212150321071b8b1655097))).map Grid.toRows)
private def box27501_0_gram1_run0 : Option (Grid 12) := box27501_0_gram1_run0Rows.map Grid.ofRows
private theorem box27501_0_gram1_run0_eq : (box27501_0_gram0_left.bind (run row27501Orientation.signs 7 0x652150212150321071b8b1655097)) = box27501_0_gram1_run0 := by decide +kernel

private theorem box27501_0_gram1_run : box27501_0_gram0_left.bind (run row27501Orientation.signs 7 0x652150212150321071b8b1655097) = box27501_0_gram1_run0 :=
  box27501_0_gram1_run0_eq

private def box27501_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_0_gram1_run0 0 0 1 7 (-136348123347254) false).map Grid.toRows)
private def box27501_0_gram1_left : Option (Grid 12) := box27501_0_gram1_leftRows.map Grid.ofRows
private theorem box27501_0_gram1_left_eq : splitChild? row27501Orientation.signs box27501_0_gram1_run0 0 0 1 7 (-136348123347254) false = box27501_0_gram1_left := by decide +kernel

private def box27501_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_0_gram1_run0 0 0 1 7 (-136348123347254) true).map Grid.toRows)
private def box27501_0_gram1_right : Option (Grid 12) := box27501_0_gram1_rightRows.map Grid.ofRows
private theorem box27501_0_gram1_right_eq : splitChild? row27501Orientation.signs box27501_0_gram1_run0 0 0 1 7 (-136348123347254) true = box27501_0_gram1_right := by decide +kernel

private def box27501_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_0_gram1_left.bind (run row27501Orientation.signs 32 0xa186a6b5a1b5b165b1748163867271627632613286a132616321321065bab486a6b5639563949653765386a1a6818621732163215321965043502130321065baa6b5a68186216521602150212130321021758672637263525471827132717621))).map Grid.toRows)
private def box27501_0_gram2_run0 : Option (Grid 12) := box27501_0_gram2_run0Rows.map Grid.ofRows
private theorem box27501_0_gram2_run0_eq : (box27501_0_gram1_left.bind (run row27501Orientation.signs 32 0xa186a6b5a1b5b165b1748163867271627632613286a132616321321065bab486a6b5639563949653765386a1a6818621732163215321965043502130321065baa6b5a68186216521602150212130321021758672637263525471827132717621)) = box27501_0_gram2_run0 := by decide +kernel

private def box27501_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_0_gram2_run0.bind (run row27501Orientation.signs 16 0xa186a6b5a1b5b165b1748163867271627632613286a132616321321065bab486))).map Grid.toRows)
private def box27501_0_gram2_run32 : Option (Grid 12) := box27501_0_gram2_run32Rows.map Grid.ofRows
private theorem box27501_0_gram2_run32_eq : (box27501_0_gram2_run0.bind (run row27501Orientation.signs 16 0xa186a6b5a1b5b165b1748163867271627632613286a132616321321065bab486)) = box27501_0_gram2_run32 := by decide +kernel

private theorem box27501_0_gram2_run : box27501_0_gram1_left.bind (run row27501Orientation.signs 48 0xa186a6b5a1b5b165b1748163867271627632613286a132616321321065bab486a6b5639563949653765386a1a6818621732163215321965043502130321065baa6b5a68186216521602150212130321021758672637263525471827132717621) = box27501_0_gram2_run32 :=
  run_from_eq row27501Orientation.signs 32 16 0xa186a6b5a1b5b165b1748163867271627632613286a132616321321065bab486a6b5639563949653765386a1a6818621732163215321965043502130321065baa6b5a68186216521602150212130321021758672637263525471827132717621 box27501_0_gram2_run0_eq (box27501_0_gram2_run32_eq)

def box27501_0_gram2 : Tree 12 := .close 48 0xa186a6b5a1b5b165b1748163867271627632613286a132616321321065bab486a6b5639563949653765386a1a6818621732163215321965043502130321065baa6b5a68186216521602150212130321021758672637263525471827132717621
private theorem box27501_0_gram2_checked : box27501_0_gram2.checkToFrom row27501Orientation.signs (fun _ => false) box27501_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27501_0_gram2_run (by decide +kernel)

private def box27501_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_0_gram1_right.bind (run row27501Orientation.signs 6 0x6094a7b19671b17591759174))).map Grid.toRows)
private def box27501_0_gram3_run0 : Option (Grid 12) := box27501_0_gram3_run0Rows.map Grid.ofRows
private theorem box27501_0_gram3_run0_eq : (box27501_0_gram1_right.bind (run row27501Orientation.signs 6 0x6094a7b19671b17591759174)) = box27501_0_gram3_run0 := by decide +kernel

private theorem box27501_0_gram3_run : box27501_0_gram1_right.bind (run row27501Orientation.signs 6 0x6094a7b19671b17591759174) = box27501_0_gram3_run0 :=
  box27501_0_gram3_run0_eq

private def box27501_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_0_gram3_run0 0 0 0 7 (56876221840089) false).map Grid.toRows)
private def box27501_0_gram3_left : Option (Grid 12) := box27501_0_gram3_leftRows.map Grid.ofRows
private theorem box27501_0_gram3_left_eq : splitChild? row27501Orientation.signs box27501_0_gram3_run0 0 0 0 7 (56876221840089) false = box27501_0_gram3_left := by decide +kernel

private def box27501_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_0_gram3_run0 0 0 0 7 (56876221840089) true).map Grid.toRows)
private def box27501_0_gram3_right : Option (Grid 12) := box27501_0_gram3_rightRows.map Grid.ofRows
private theorem box27501_0_gram3_right_eq : splitChild? row27501Orientation.signs box27501_0_gram3_run0 0 0 0 7 (56876221840089) true = box27501_0_gram3_right := by decide +kernel

private def box27501_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_0_gram3_left.bind (run row27501Orientation.signs 32 0xa186a6b5a1b561b5b16565738163b1627632613286a13261862153212130321073b8b397b287639563949653867282a1a281a261652163215321b3704370965021306320321073b8a287a6b565216021b37082702130b31080b7b0976352b97032709740))).map Grid.toRows)
private def box27501_0_gram4_run0 : Option (Grid 12) := box27501_0_gram4_run0Rows.map Grid.ofRows
private theorem box27501_0_gram4_run0_eq : (box27501_0_gram3_left.bind (run row27501Orientation.signs 32 0xa186a6b5a1b561b5b16565738163b1627632613286a13261862153212130321073b8b397b287639563949653867282a1a281a261652163215321b3704370965021306320321073b8a287a6b565216021b37082702130b31080b7b0976352b97032709740)) = box27501_0_gram4_run0 := by decide +kernel

private def box27501_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_0_gram4_run0.bind (run row27501Orientation.signs 18 0xa186a6b5a1b561b5b16565738163b1627632613286a13261862153212130321073b8b397))).map Grid.toRows)
private def box27501_0_gram4_run32 : Option (Grid 12) := box27501_0_gram4_run32Rows.map Grid.ofRows
private theorem box27501_0_gram4_run32_eq : (box27501_0_gram4_run0.bind (run row27501Orientation.signs 18 0xa186a6b5a1b561b5b16565738163b1627632613286a13261862153212130321073b8b397)) = box27501_0_gram4_run32 := by decide +kernel

private theorem box27501_0_gram4_run : box27501_0_gram3_left.bind (run row27501Orientation.signs 50 0xa186a6b5a1b561b5b16565738163b1627632613286a13261862153212130321073b8b397b287639563949653867282a1a281a261652163215321b3704370965021306320321073b8a287a6b565216021b37082702130b31080b7b0976352b97032709740) = box27501_0_gram4_run32 :=
  run_from_eq row27501Orientation.signs 32 18 0xa186a6b5a1b561b5b16565738163b1627632613286a13261862153212130321073b8b397b287639563949653867282a1a281a261652163215321b3704370965021306320321073b8a287a6b565216021b37082702130b31080b7b0976352b97032709740 box27501_0_gram4_run0_eq (box27501_0_gram4_run32_eq)

def box27501_0_gram4 : Tree 12 := .close 50 0xa186a6b5a1b561b5b16565738163b1627632613286a13261862153212130321073b8b397b287639563949653867282a1a281a261652163215321b3704370965021306320321073b8a287a6b565216021b37082702130b31080b7b0976352b97032709740
private theorem box27501_0_gram4_checked : box27501_0_gram4.checkToFrom row27501Orientation.signs (fun _ => false) box27501_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box27501_0_gram4_run (by decide +kernel)

private def box27501_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_0_gram3_right.bind (run row27501Orientation.signs 20 0x60949064607276909670762060946072706296707640762060949670764076206094965060727640))).map Grid.toRows)
private def box27501_0_gram5_run0 : Option (Grid 12) := box27501_0_gram5_run0Rows.map Grid.ofRows
private theorem box27501_0_gram5_run0_eq : (box27501_0_gram3_right.bind (run row27501Orientation.signs 20 0x60949064607276909670762060946072706296707640762060949670764076206094965060727640)) = box27501_0_gram5_run0 := by decide +kernel

private theorem box27501_0_gram5_run : box27501_0_gram3_right.bind (run row27501Orientation.signs 20 0x60949064607276909670762060946072706296707640762060949670764076206094965060727640) = box27501_0_gram5_run0 :=
  box27501_0_gram5_run0_eq

def box27501_0_gram5 : Tree 12 := .close 20 0x60949064607276909670762060946072706296707640762060949670764076206094965060727640
private theorem box27501_0_gram5_checked : box27501_0_gram5.checkToFrom row27501Orientation.signs (fun _ => false) box27501_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27501_0_gram5_run (by decide +kernel)

def box27501_0_gram3 : Tree 12 := .split 6 0x6094a7b19671b17591759174 0 7 (56876221840089) box27501_0_gram4 box27501_0_gram5
private theorem box27501_0_gram3_checked : box27501_0_gram3.checkToFrom row27501Orientation.signs (fun _ => false) box27501_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27501_0_gram3_run box27501_0_gram3_left_eq box27501_0_gram3_right_eq box27501_0_gram4_checked box27501_0_gram5_checked

def box27501_0_gram1 : Tree 12 := .split 7 0x652150212150321071b8b1655097 1 7 (-136348123347254) box27501_0_gram2 box27501_0_gram3
private theorem box27501_0_gram1_checked : box27501_0_gram1.checkToFrom row27501Orientation.signs (fun _ => false) box27501_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27501_0_gram1_run box27501_0_gram1_left_eq box27501_0_gram1_right_eq box27501_0_gram2_checked box27501_0_gram3_checked

private def box27501_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_0_gram0_right.bind (run row27501Orientation.signs 5 0x96509640607270627640))).map Grid.toRows)
private def box27501_0_gram6_run0 : Option (Grid 12) := box27501_0_gram6_run0Rows.map Grid.ofRows
private theorem box27501_0_gram6_run0_eq : (box27501_0_gram0_right.bind (run row27501Orientation.signs 5 0x96509640607270627640)) = box27501_0_gram6_run0 := by decide +kernel

private theorem box27501_0_gram6_run : box27501_0_gram0_right.bind (run row27501Orientation.signs 5 0x96509640607270627640) = box27501_0_gram6_run0 :=
  box27501_0_gram6_run0_eq

def box27501_0_gram6 : Tree 12 := .close 5 0x96509640607270627640
private theorem box27501_0_gram6_checked : box27501_0_gram6.checkToFrom row27501Orientation.signs (fun _ => false) box27501_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box27501_0_gram6_run (by decide +kernel)

def box27501_0_gram0 : Tree 12 := .split 9 0x6095652150212150b0615021a2b57395b375 0 7 (100142565606269) box27501_0_gram1 box27501_0_gram6
private theorem box27501_0_gram0_checked : box27501_0_gram0.checkToFrom row27501Orientation.signs (fun _ => false) box27501_0_start = true :=
  Tree.checkToFrom_split_eq box27501_0_gram0_run box27501_0_gram0_left_eq box27501_0_gram0_right_eq box27501_0_gram1_checked box27501_0_gram6_checked

def box27501_0 : CoherenceTree 12 := .box box27501_0_gram0

theorem box27501_0_checked : box27501_0.withAngles row27501Pattern row27501Orientation.signs row27501Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27501Pattern) (s := row27501Orientation.signs) (cuts := row27501Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27501_0_gram0)
    box27501_0_start_eq box27501_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
