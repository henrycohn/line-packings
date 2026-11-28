module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

/-! # Gram checks for row 19941 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_7_gram60_run : box19941_7_gram18_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram18_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram18_right

private def box19941_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram18_right 0 0 1 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram60_left : Option (Grid 12) := box19941_7_gram60_leftRows.map Grid.ofRows
private theorem box19941_7_gram60_left_eq : splitChild? row19941Orientation.signs box19941_7_gram18_right 0 0 1 11 (40853768433245) false = box19941_7_gram60_left := by decide +kernel

private def box19941_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram18_right 0 0 1 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram60_right : Option (Grid 12) := box19941_7_gram60_rightRows.map Grid.ofRows
private theorem box19941_7_gram60_right_eq : splitChild? row19941Orientation.signs box19941_7_gram18_right 0 0 1 11 (40853768433245) true = box19941_7_gram60_right := by decide +kernel

private def box19941_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram60_left.bind (run row19941Orientation.signs 4 0x74baa1b4b251b731))).map Grid.toRows)
private def box19941_7_gram61_run0 : Option (Grid 12) := box19941_7_gram61_run0Rows.map Grid.ofRows
private theorem box19941_7_gram61_run0_eq : (box19941_7_gram60_left.bind (run row19941Orientation.signs 4 0x74baa1b4b251b731)) = box19941_7_gram61_run0 := by decide +kernel

private theorem box19941_7_gram61_run : box19941_7_gram60_left.bind (run row19941Orientation.signs 4 0x74baa1b4b251b731) = box19941_7_gram61_run0 :=
  box19941_7_gram61_run0_eq

private def box19941_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram61_run0 0 0 3 11 (-134803401766389) false).map Grid.toRows)
private def box19941_7_gram61_left : Option (Grid 12) := box19941_7_gram61_leftRows.map Grid.ofRows
private theorem box19941_7_gram61_left_eq : splitChild? row19941Orientation.signs box19941_7_gram61_run0 0 0 3 11 (-134803401766389) false = box19941_7_gram61_left := by decide +kernel

private def box19941_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram61_run0 0 0 3 11 (-134803401766389) true).map Grid.toRows)
private def box19941_7_gram61_right : Option (Grid 12) := box19941_7_gram61_rightRows.map Grid.ofRows
private theorem box19941_7_gram61_right_eq : splitChild? row19941Orientation.signs box19941_7_gram61_run0 0 0 3 11 (-134803401766389) true = box19941_7_gram61_right := by decide +kernel

private def box19941_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram61_left.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731))).map Grid.toRows)
private def box19941_7_gram62_run0 : Option (Grid 12) := box19941_7_gram62_run0Rows.map Grid.ofRows
private theorem box19941_7_gram62_run0_eq : (box19941_7_gram61_left.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731)) = box19941_7_gram62_run0 := by decide +kernel

private theorem box19941_7_gram62_run : box19941_7_gram61_left.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731) = box19941_7_gram62_run0 :=
  box19941_7_gram62_run0_eq

def box19941_7_gram62 : Tree 12 := .close 6 0xb7a1b74174bab7a474b1b731
private theorem box19941_7_gram62_checked : box19941_7_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram61_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram62_run (by decide +kernel)

private theorem box19941_7_gram63_run : box19941_7_gram61_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram61_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram61_right

private def box19941_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram61_right 0 0 4 11 (87828585099816) false).map Grid.toRows)
private def box19941_7_gram63_left : Option (Grid 12) := box19941_7_gram63_leftRows.map Grid.ofRows
private theorem box19941_7_gram63_left_eq : splitChild? row19941Orientation.signs box19941_7_gram61_right 0 0 4 11 (87828585099816) false = box19941_7_gram63_left := by decide +kernel

private def box19941_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram61_right 0 0 4 11 (87828585099816) true).map Grid.toRows)
private def box19941_7_gram63_right : Option (Grid 12) := box19941_7_gram63_rightRows.map Grid.ofRows
private theorem box19941_7_gram63_right_eq : splitChild? row19941Orientation.signs box19941_7_gram61_right 0 0 4 11 (87828585099816) true = box19941_7_gram63_right := by decide +kernel

private def box19941_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram63_left.bind (run row19941Orientation.signs 18 0xb210b052b210b07370b1b073b052653270b1b7a1657143b771b3b073a5b174b1b7a1a1b4))).map Grid.toRows)
private def box19941_7_gram64_run0 : Option (Grid 12) := box19941_7_gram64_run0Rows.map Grid.ofRows
private theorem box19941_7_gram64_run0_eq : (box19941_7_gram63_left.bind (run row19941Orientation.signs 18 0xb210b052b210b07370b1b073b052653270b1b7a1657143b771b3b073a5b174b1b7a1a1b4)) = box19941_7_gram64_run0 := by decide +kernel

private theorem box19941_7_gram64_run : box19941_7_gram63_left.bind (run row19941Orientation.signs 18 0xb210b052b210b07370b1b073b052653270b1b7a1657143b771b3b073a5b174b1b7a1a1b4) = box19941_7_gram64_run0 :=
  box19941_7_gram64_run0_eq

private def box19941_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram64_run0 0 0 3 11 (-123059697599746) false).map Grid.toRows)
private def box19941_7_gram64_left : Option (Grid 12) := box19941_7_gram64_leftRows.map Grid.ofRows
private theorem box19941_7_gram64_left_eq : splitChild? row19941Orientation.signs box19941_7_gram64_run0 0 0 3 11 (-123059697599746) false = box19941_7_gram64_left := by decide +kernel

private def box19941_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram64_run0 0 0 3 11 (-123059697599746) true).map Grid.toRows)
private def box19941_7_gram64_right : Option (Grid 12) := box19941_7_gram64_rightRows.map Grid.ofRows
private theorem box19941_7_gram64_right_eq : splitChild? row19941Orientation.signs box19941_7_gram64_run0 0 0 3 11 (-123059697599746) true = box19941_7_gram64_right := by decide +kernel

private def box19941_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram64_left.bind (run row19941Orientation.signs 32 0x643242b121b043606340b24032406498849642768675869487b384b3b173b0736043b05260526532643243b172b142b140b1b7a15071b731703121b0b21075ba649885b784b7a1b7a587427686756375a1b487b384b371b3b173b073b052653274b143b172b1b7a170316430b2106375a1b471b3b173b073653240b1b7a1a8b785b7637575ba74ba87b371b343b1b731))).map Grid.toRows)
private def box19941_7_gram65_run0 : Option (Grid 12) := box19941_7_gram65_run0Rows.map Grid.ofRows
private theorem box19941_7_gram65_run0_eq : (box19941_7_gram64_left.bind (run row19941Orientation.signs 32 0x643242b121b043606340b24032406498849642768675869487b384b3b173b0736043b05260526532643243b172b142b140b1b7a15071b731703121b0b21075ba649885b784b7a1b7a587427686756375a1b487b384b371b3b173b073b052653274b143b172b1b7a170316430b2106375a1b471b3b173b073653240b1b7a1a8b785b7637575ba74ba87b371b343b1b731)) = box19941_7_gram65_run0 := by decide +kernel

private def box19941_7_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram65_run0.bind (run row19941Orientation.signs 32 0x643242b121b043606340b24032406498849642768675869487b384b3b173b0736043b05260526532643243b172b142b140b1b7a15071b731703121b0b21075ba649885b784b7a1b7a587427686756375))).map Grid.toRows)
private def box19941_7_gram65_run32 : Option (Grid 12) := box19941_7_gram65_run32Rows.map Grid.ofRows
private theorem box19941_7_gram65_run32_eq : (box19941_7_gram65_run0.bind (run row19941Orientation.signs 32 0x643242b121b043606340b24032406498849642768675869487b384b3b173b0736043b05260526532643243b172b142b140b1b7a15071b731703121b0b21075ba649885b784b7a1b7a587427686756375)) = box19941_7_gram65_run32 := by decide +kernel

private def box19941_7_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram65_run32.bind (run row19941Orientation.signs 8 0x643242b121b043606340b24032406498))).map Grid.toRows)
private def box19941_7_gram65_run64 : Option (Grid 12) := box19941_7_gram65_run64Rows.map Grid.ofRows
private theorem box19941_7_gram65_run64_eq : (box19941_7_gram65_run32.bind (run row19941Orientation.signs 8 0x643242b121b043606340b24032406498)) = box19941_7_gram65_run64 := by decide +kernel

private theorem box19941_7_gram65_run : box19941_7_gram64_left.bind (run row19941Orientation.signs 72 0x643242b121b043606340b24032406498849642768675869487b384b3b173b0736043b05260526532643243b172b142b140b1b7a15071b731703121b0b21075ba649885b784b7a1b7a587427686756375a1b487b384b371b3b173b073b052653274b143b172b1b7a170316430b2106375a1b471b3b173b073653240b1b7a1a8b785b7637575ba74ba87b371b343b1b731) = box19941_7_gram65_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x643242b121b043606340b24032406498849642768675869487b384b3b173b0736043b05260526532643243b172b142b140b1b7a15071b731703121b0b21075ba649885b784b7a1b7a587427686756375a1b487b384b371b3b173b073b052653274b143b172b1b7a170316430b2106375a1b471b3b173b073653240b1b7a1a8b785b7637575ba74ba87b371b343b1b731 box19941_7_gram65_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x643242b121b043606340b24032406498849642768675869487b384b3b173b0736043b05260526532643243b172b142b140b1b7a15071b731703121b0b21075ba649885b784b7a1b7a587427686756375 box19941_7_gram65_run32_eq (box19941_7_gram65_run64_eq))

def box19941_7_gram65 : Tree 12 := .close 72 0x643242b121b043606340b24032406498849642768675869487b384b3b173b0736043b05260526532643243b172b142b140b1b7a15071b731703121b0b21075ba649885b784b7a1b7a587427686756375a1b487b384b371b3b173b073b052653274b143b172b1b7a170316430b2106375a1b471b3b173b073653240b1b7a1a8b785b7637575ba74ba87b371b343b1b731
private theorem box19941_7_gram65_checked : box19941_7_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram65_run (by decide +kernel)

private def box19941_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram64_right.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362321021b0b073b05270b1b7a171b3b253))).map Grid.toRows)
private def box19941_7_gram66_run0 : Option (Grid 12) := box19941_7_gram66_run0Rows.map Grid.ofRows
private theorem box19941_7_gram66_run0_eq : (box19941_7_gram64_right.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362321021b0b073b05270b1b7a171b3b253)) = box19941_7_gram66_run0 := by decide +kernel

private theorem box19941_7_gram66_run : box19941_7_gram64_right.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362321021b0b073b05270b1b7a171b3b253) = box19941_7_gram66_run0 :=
  box19941_7_gram66_run0_eq

def box19941_7_gram66 : Tree 12 := .close 14 0x52b3b2535362321021535362321021b0b073b05270b1b7a171b3b253
private theorem box19941_7_gram66_checked : box19941_7_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram66_run (by decide +kernel)

def box19941_7_gram64 : Tree 12 := .split 18 0xb210b052b210b07370b1b073b052653270b1b7a1657143b771b3b073a5b174b1b7a1a1b4 3 11 (-123059697599746) box19941_7_gram65 box19941_7_gram66
private theorem box19941_7_gram64_checked : box19941_7_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram64_run box19941_7_gram64_left_eq box19941_7_gram64_right_eq box19941_7_gram65_checked box19941_7_gram66_checked

private def box19941_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram63_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073b052653270b1b2106375b073653270b16375653263756532637575b4b0526532b7a1a571657185b743b775b487b371b37532a5b174b172b1b7a174baa1b454b1))).map Grid.toRows)
private def box19941_7_gram67_run0 : Option (Grid 12) := box19941_7_gram67_run0Rows.map Grid.ofRows
private theorem box19941_7_gram67_run0_eq : (box19941_7_gram63_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073b052653270b1b2106375b073653270b16375653263756532637575b4b0526532b7a1a571657185b743b775b487b371b37532a5b174b172b1b7a174baa1b454b1)) = box19941_7_gram67_run0 := by decide +kernel

private def box19941_7_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram67_run0.bind (run row19941Orientation.signs 6 0x6375b0526532b2106375b073))).map Grid.toRows)
private def box19941_7_gram67_run32 : Option (Grid 12) := box19941_7_gram67_run32Rows.map Grid.ofRows
private theorem box19941_7_gram67_run32_eq : (box19941_7_gram67_run0.bind (run row19941Orientation.signs 6 0x6375b0526532b2106375b073)) = box19941_7_gram67_run32 := by decide +kernel

private theorem box19941_7_gram67_run : box19941_7_gram63_right.bind (run row19941Orientation.signs 38 0x6375b0526532b2106375b073b052653270b1b2106375b073653270b16375653263756532637575b4b0526532b7a1a571657185b743b775b487b371b37532a5b174b172b1b7a174baa1b454b1) = box19941_7_gram67_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x6375b0526532b2106375b073b052653270b1b2106375b073653270b16375653263756532637575b4b0526532b7a1a571657185b743b775b487b371b37532a5b174b172b1b7a174baa1b454b1 box19941_7_gram67_run0_eq (box19941_7_gram67_run32_eq)

private def box19941_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram67_run32 0 0 3 11 (-123059697599746) false).map Grid.toRows)
private def box19941_7_gram67_left : Option (Grid 12) := box19941_7_gram67_leftRows.map Grid.ofRows
private theorem box19941_7_gram67_left_eq : splitChild? row19941Orientation.signs box19941_7_gram67_run32 0 0 3 11 (-123059697599746) false = box19941_7_gram67_left := by decide +kernel

private def box19941_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram67_run32 0 0 3 11 (-123059697599746) true).map Grid.toRows)
private def box19941_7_gram67_right : Option (Grid 12) := box19941_7_gram67_rightRows.map Grid.ofRows
private theorem box19941_7_gram67_right_eq : splitChild? row19941Orientation.signs box19941_7_gram67_run32 0 0 3 11 (-123059697599746) true = box19941_7_gram67_right := by decide +kernel

private def box19941_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram67_left.bind (run row19941Orientation.signs 6 0x754175ba74ba54b774b3b731))).map Grid.toRows)
private def box19941_7_gram68_run0 : Option (Grid 12) := box19941_7_gram68_run0Rows.map Grid.ofRows
private theorem box19941_7_gram68_run0_eq : (box19941_7_gram67_left.bind (run row19941Orientation.signs 6 0x754175ba74ba54b774b3b731)) = box19941_7_gram68_run0 := by decide +kernel

private theorem box19941_7_gram68_run : box19941_7_gram67_left.bind (run row19941Orientation.signs 6 0x754175ba74ba54b774b3b731) = box19941_7_gram68_run0 :=
  box19941_7_gram68_run0_eq

def box19941_7_gram68 : Tree 12 := .close 6 0x754175ba74ba54b774b3b731
private theorem box19941_7_gram68_checked : box19941_7_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram67_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram68_run (by decide +kernel)

private def box19941_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram67_right.bind (run row19941Orientation.signs 32 0x643242b043606340324064988496867575b4869487b374b3b0734263b05260526532643274b170b1b7a1502142b021b0649885b742b58675637575b4869487b384b374b354b371b3b0736453b253653243b170b140b1b031))).map Grid.toRows)
private def box19941_7_gram69_run0 : Option (Grid 12) := box19941_7_gram69_run0Rows.map Grid.ofRows
private theorem box19941_7_gram69_run0_eq : (box19941_7_gram67_right.bind (run row19941Orientation.signs 32 0x643242b043606340324064988496867575b4869487b374b3b0734263b05260526532643274b170b1b7a1502142b021b0649885b742b58675637575b4869487b384b374b354b371b3b0736453b253653243b170b140b1b031)) = box19941_7_gram69_run0 := by decide +kernel

private def box19941_7_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram69_run0.bind (run row19941Orientation.signs 12 0x643242b043606340324064988496867575b4869487b374b3))).map Grid.toRows)
private def box19941_7_gram69_run32 : Option (Grid 12) := box19941_7_gram69_run32Rows.map Grid.ofRows
private theorem box19941_7_gram69_run32_eq : (box19941_7_gram69_run0.bind (run row19941Orientation.signs 12 0x643242b043606340324064988496867575b4869487b374b3)) = box19941_7_gram69_run32 := by decide +kernel

private theorem box19941_7_gram69_run : box19941_7_gram67_right.bind (run row19941Orientation.signs 44 0x643242b043606340324064988496867575b4869487b374b3b0734263b05260526532643274b170b1b7a1502142b021b0649885b742b58675637575b4869487b384b374b354b371b3b0736453b253653243b170b140b1b031) = box19941_7_gram69_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x643242b043606340324064988496867575b4869487b374b3b0734263b05260526532643274b170b1b7a1502142b021b0649885b742b58675637575b4869487b384b374b354b371b3b0736453b253653243b170b140b1b031 box19941_7_gram69_run0_eq (box19941_7_gram69_run32_eq)

def box19941_7_gram69 : Tree 12 := .close 44 0x643242b043606340324064988496867575b4869487b374b3b0734263b05260526532643274b170b1b7a1502142b021b0649885b742b58675637575b4869487b384b374b354b371b3b0736453b253653243b170b140b1b031
private theorem box19941_7_gram69_checked : box19941_7_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram67_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram69_run (by decide +kernel)

def box19941_7_gram67 : Tree 12 := .split 38 0x6375b0526532b2106375b073b052653270b1b2106375b073653270b16375653263756532637575b4b0526532b7a1a571657185b743b775b487b371b37532a5b174b172b1b7a174baa1b454b1 3 11 (-123059697599746) box19941_7_gram68 box19941_7_gram69
private theorem box19941_7_gram67_checked : box19941_7_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram63_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram67_run box19941_7_gram67_left_eq box19941_7_gram67_right_eq box19941_7_gram68_checked box19941_7_gram69_checked

def box19941_7_gram63 : Tree 12 := .split 0 0x0 4 11 (87828585099816) box19941_7_gram64 box19941_7_gram67
private theorem box19941_7_gram63_checked : box19941_7_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram61_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram63_run box19941_7_gram63_left_eq box19941_7_gram63_right_eq box19941_7_gram64_checked box19941_7_gram67_checked

def box19941_7_gram61 : Tree 12 := .split 4 0x74baa1b4b251b731 3 11 (-134803401766389) box19941_7_gram62 box19941_7_gram63
private theorem box19941_7_gram61_checked : box19941_7_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram61_run box19941_7_gram61_left_eq box19941_7_gram61_right_eq box19941_7_gram62_checked box19941_7_gram63_checked

private def box19941_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram60_right.bind (run row19941Orientation.signs 23 0xb74174ba71ba71b575b1b7a1b75175b471b475a474b1b7a1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731))).map Grid.toRows)
private def box19941_7_gram70_run0 : Option (Grid 12) := box19941_7_gram70_run0Rows.map Grid.ofRows
private theorem box19941_7_gram70_run0_eq : (box19941_7_gram60_right.bind (run row19941Orientation.signs 23 0xb74174ba71ba71b575b1b7a1b75175b471b475a474b1b7a1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731)) = box19941_7_gram70_run0 := by decide +kernel

private theorem box19941_7_gram70_run : box19941_7_gram60_right.bind (run row19941Orientation.signs 23 0xb74174ba71ba71b575b1b7a1b75175b471b475a474b1b7a1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731) = box19941_7_gram70_run0 :=
  box19941_7_gram70_run0_eq

def box19941_7_gram70 : Tree 12 := .close 23 0xb74174ba71ba71b575b1b7a1b75175b471b475a474b1b7a1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731
private theorem box19941_7_gram70_checked : box19941_7_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram70_run (by decide +kernel)

def box19941_7_gram60 : Tree 12 := .split 0 0x0 1 11 (40853768433245) box19941_7_gram61 box19941_7_gram70
theorem box19941_7_gram60_checked : box19941_7_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram60_run box19941_7_gram60_left_eq box19941_7_gram60_right_eq box19941_7_gram61_checked box19941_7_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
