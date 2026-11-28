module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30376_5_start : Option (Grid 12) := box30376_5_startRows.map Grid.ofRows
private theorem box30376_5_start_eq : (some (angleStart row30376Pattern row30376Cuts (206373934487043, 206743370393976))) = box30376_5_start := by decide +kernel

private def box30376_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_5_start.bind (run row30376Orientation.signs 11 0x60823286a276806360826387728663a872a895b7a083))).map Grid.toRows)
private def box30376_5_gram0_run0 : Option (Grid 12) := box30376_5_gram0_run0Rows.map Grid.ofRows
private theorem box30376_5_gram0_run0_eq : (box30376_5_start.bind (run row30376Orientation.signs 11 0x60823286a276806360826387728663a872a895b7a083)) = box30376_5_gram0_run0 := by decide +kernel

private theorem box30376_5_gram0_run : box30376_5_start.bind (run row30376Orientation.signs 11 0x60823286a276806360826387728663a872a895b7a083) = box30376_5_gram0_run0 :=
  box30376_5_gram0_run0_eq

private def box30376_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_5_gram0_run0 0 0 5 6 (88795187861733) false).map Grid.toRows)
private def box30376_5_gram0_left : Option (Grid 12) := box30376_5_gram0_leftRows.map Grid.ofRows
private theorem box30376_5_gram0_left_eq : splitChild? row30376Orientation.signs box30376_5_gram0_run0 0 0 5 6 (88795187861733) false = box30376_5_gram0_left := by decide +kernel

private def box30376_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_5_gram0_run0 0 0 5 6 (88795187861733) true).map Grid.toRows)
private def box30376_5_gram0_right : Option (Grid 12) := box30376_5_gram0_rightRows.map Grid.ofRows
private theorem box30376_5_gram0_right_eq : splitChild? row30376Orientation.signs box30376_5_gram0_run0 0 0 5 6 (88795187861733) true = box30376_5_gram0_right := by decide +kernel

private def box30376_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_5_gram0_left.bind (run row30376Orientation.signs 6 0x95b775a8a586a56350635386))).map Grid.toRows)
private def box30376_5_gram1_run0 : Option (Grid 12) := box30376_5_gram1_run0Rows.map Grid.ofRows
private theorem box30376_5_gram1_run0_eq : (box30376_5_gram0_left.bind (run row30376Orientation.signs 6 0x95b775a8a586a56350635386)) = box30376_5_gram1_run0 := by decide +kernel

private theorem box30376_5_gram1_run : box30376_5_gram0_left.bind (run row30376Orientation.signs 6 0x95b775a8a586a56350635386) = box30376_5_gram1_run0 :=
  box30376_5_gram1_run0_eq

private def box30376_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_5_gram1_run0 0 0 5 6 (54970894667256) false).map Grid.toRows)
private def box30376_5_gram1_left : Option (Grid 12) := box30376_5_gram1_leftRows.map Grid.ofRows
private theorem box30376_5_gram1_left_eq : splitChild? row30376Orientation.signs box30376_5_gram1_run0 0 0 5 6 (54970894667256) false = box30376_5_gram1_left := by decide +kernel

private def box30376_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_5_gram1_run0 0 0 5 6 (54970894667256) true).map Grid.toRows)
private def box30376_5_gram1_right : Option (Grid 12) := box30376_5_gram1_rightRows.map Grid.ofRows
private theorem box30376_5_gram1_right_eq : splitChild? row30376Orientation.signs box30376_5_gram1_run0 0 0 5 6 (54970894667256) true = box30376_5_gram1_right := by decide +kernel

private def box30376_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_5_gram1_left.bind (run row30376Orientation.signs 1 0xb652))).map Grid.toRows)
private def box30376_5_gram2_run0 : Option (Grid 12) := box30376_5_gram2_run0Rows.map Grid.ofRows
private theorem box30376_5_gram2_run0_eq : (box30376_5_gram1_left.bind (run row30376Orientation.signs 1 0xb652)) = box30376_5_gram2_run0 := by decide +kernel

private theorem box30376_5_gram2_run : box30376_5_gram1_left.bind (run row30376Orientation.signs 1 0xb652) = box30376_5_gram2_run0 :=
  box30376_5_gram2_run0_eq

def box30376_5_gram2 : Tree 12 := .close 1 0xb652
private theorem box30376_5_gram2_checked : box30376_5_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30376_5_gram2_run (by decide +kernel)

private def box30376_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_5_gram1_right.bind (run row30376Orientation.signs 25 0x60536082504140ba54b7b49782b5ba85b865a0638063506397536082b862b05275a850a895b7a58675865386b26582659753))).map Grid.toRows)
private def box30376_5_gram3_run0 : Option (Grid 12) := box30376_5_gram3_run0Rows.map Grid.ofRows
private theorem box30376_5_gram3_run0_eq : (box30376_5_gram1_right.bind (run row30376Orientation.signs 25 0x60536082504140ba54b7b49782b5ba85b865a0638063506397536082b862b05275a850a895b7a58675865386b26582659753)) = box30376_5_gram3_run0 := by decide +kernel

private theorem box30376_5_gram3_run : box30376_5_gram1_right.bind (run row30376Orientation.signs 25 0x60536082504140ba54b7b49782b5ba85b865a0638063506397536082b862b05275a850a895b7a58675865386b26582659753) = box30376_5_gram3_run0 :=
  box30376_5_gram3_run0_eq

def box30376_5_gram3 : Tree 12 := .close 25 0x60536082504140ba54b7b49782b5ba85b865a0638063506397536082b862b05275a850a895b7a58675865386b26582659753
private theorem box30376_5_gram3_checked : box30376_5_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30376_5_gram3_run (by decide +kernel)

def box30376_5_gram1 : Tree 12 := .split 6 0x95b775a8a586a56350635386 5 6 (54970894667256) box30376_5_gram2 box30376_5_gram3
private theorem box30376_5_gram1_checked : box30376_5_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30376_5_gram1_run box30376_5_gram1_left_eq box30376_5_gram1_right_eq box30376_5_gram2_checked box30376_5_gram3_checked

private def box30376_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_5_gram0_right.bind (run row30376Orientation.signs 5 0x21506583536250626583))).map Grid.toRows)
private def box30376_5_gram4_run0 : Option (Grid 12) := box30376_5_gram4_run0Rows.map Grid.ofRows
private theorem box30376_5_gram4_run0_eq : (box30376_5_gram0_right.bind (run row30376Orientation.signs 5 0x21506583536250626583)) = box30376_5_gram4_run0 := by decide +kernel

private theorem box30376_5_gram4_run : box30376_5_gram0_right.bind (run row30376Orientation.signs 5 0x21506583536250626583) = box30376_5_gram4_run0 :=
  box30376_5_gram4_run0_eq

private def box30376_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_5_gram4_run0 0 0 5 6 (119917413001020) false).map Grid.toRows)
private def box30376_5_gram4_left : Option (Grid 12) := box30376_5_gram4_leftRows.map Grid.ofRows
private theorem box30376_5_gram4_left_eq : splitChild? row30376Orientation.signs box30376_5_gram4_run0 0 0 5 6 (119917413001020) false = box30376_5_gram4_left := by decide +kernel

private def box30376_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_5_gram4_run0 0 0 5 6 (119917413001020) true).map Grid.toRows)
private def box30376_5_gram4_right : Option (Grid 12) := box30376_5_gram4_rightRows.map Grid.ofRows
private theorem box30376_5_gram4_right_eq : splitChild? row30376Orientation.signs box30376_5_gram4_run0 0 0 5 6 (119917413001020) true = box30376_5_gram4_right := by decide +kernel

private def box30376_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_5_gram4_left.bind (run row30376Orientation.signs 32 0xa24343a24251215043b95497b4755471712071b995b791a470a3a9535062a1522150a120712075a895b742b7b497a586a276b3755073a563a063706397536082b36295b742a77586538672863286b2658265))).map Grid.toRows)
private def box30376_5_gram5_run0 : Option (Grid 12) := box30376_5_gram5_run0Rows.map Grid.ofRows
private theorem box30376_5_gram5_run0_eq : (box30376_5_gram4_left.bind (run row30376Orientation.signs 32 0xa24343a24251215043b95497b4755471712071b995b791a470a3a9535062a1522150a120712075a895b742b7b497a586a276b3755073a563a063706397536082b36295b742a77586538672863286b2658265)) = box30376_5_gram5_run0 := by decide +kernel

private def box30376_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_5_gram5_run0.bind (run row30376Orientation.signs 9 0xa24343a24251215043b95497b47554717120))).map Grid.toRows)
private def box30376_5_gram5_run32 : Option (Grid 12) := box30376_5_gram5_run32Rows.map Grid.ofRows
private theorem box30376_5_gram5_run32_eq : (box30376_5_gram5_run0.bind (run row30376Orientation.signs 9 0xa24343a24251215043b95497b47554717120)) = box30376_5_gram5_run32 := by decide +kernel

private theorem box30376_5_gram5_run : box30376_5_gram4_left.bind (run row30376Orientation.signs 41 0xa24343a24251215043b95497b4755471712071b995b791a470a3a9535062a1522150a120712075a895b742b7b497a586a276b3755073a563a063706397536082b36295b742a77586538672863286b2658265) = box30376_5_gram5_run32 :=
  run_from_eq row30376Orientation.signs 32 9 0xa24343a24251215043b95497b4755471712071b995b791a470a3a9535062a1522150a120712075a895b742b7b497a586a276b3755073a563a063706397536082b36295b742a77586538672863286b2658265 box30376_5_gram5_run0_eq (box30376_5_gram5_run32_eq)

def box30376_5_gram5 : Tree 12 := .close 41 0xa24343a24251215043b95497b4755471712071b995b791a470a3a9535062a1522150a120712075a895b742b7b497a586a276b3755073a563a063706397536082b36295b742a77586538672863286b2658265
private theorem box30376_5_gram5_checked : box30376_5_gram5.checkToFrom row30376Orientation.signs (fun _ => false) box30376_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30376_5_gram5_run (by decide +kernel)

private def box30376_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_5_gram4_right.bind (run row30376Orientation.signs 32 0x319696b53185816591a4a19495746583a1636152a93254715361923095b792b791b771863186217692b56185b265816571656583816371636153756253626152))).map Grid.toRows)
private def box30376_5_gram6_run0 : Option (Grid 12) := box30376_5_gram6_run0Rows.map Grid.ofRows
private theorem box30376_5_gram6_run0_eq : (box30376_5_gram4_right.bind (run row30376Orientation.signs 32 0x319696b53185816591a4a19495746583a1636152a93254715361923095b792b791b771863186217692b56185b265816571656583816371636153756253626152)) = box30376_5_gram6_run0 := by decide +kernel

private theorem box30376_5_gram6_run : box30376_5_gram4_right.bind (run row30376Orientation.signs 32 0x319696b53185816591a4a19495746583a1636152a93254715361923095b792b791b771863186217692b56185b265816571656583816371636153756253626152) = box30376_5_gram6_run0 :=
  box30376_5_gram6_run0_eq

def box30376_5_gram6 : Tree 12 := .close 32 0x319696b53185816591a4a19495746583a1636152a93254715361923095b792b791b771863186217692b56185b265816571656583816371636153756253626152
private theorem box30376_5_gram6_checked : box30376_5_gram6.checkToFrom row30376Orientation.signs (fun _ => false) box30376_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box30376_5_gram6_run (by decide +kernel)

def box30376_5_gram4 : Tree 12 := .split 5 0x21506583536250626583 5 6 (119917413001020) box30376_5_gram5 box30376_5_gram6
private theorem box30376_5_gram4_checked : box30376_5_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_5_gram4_run box30376_5_gram4_left_eq box30376_5_gram4_right_eq box30376_5_gram5_checked box30376_5_gram6_checked

def box30376_5_gram0 : Tree 12 := .split 11 0x60823286a276806360826387728663a872a895b7a083 5 6 (88795187861733) box30376_5_gram1 box30376_5_gram4
private theorem box30376_5_gram0_checked : box30376_5_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_5_start = true :=
  Tree.checkToFrom_split_eq box30376_5_gram0_run box30376_5_gram0_left_eq box30376_5_gram0_right_eq box30376_5_gram1_checked box30376_5_gram4_checked

def box30376_5 : CoherenceTree 12 := .box box30376_5_gram0

theorem box30376_5_checked : box30376_5.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30376_5_gram0)
    box30376_5_start_eq box30376_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
