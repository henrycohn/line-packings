module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28252 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28252_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28252Pattern row28252Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box28252_4_start : Option (Grid 12) := box28252_4_startRows.map Grid.ofRows
private theorem box28252_4_start_eq : (some (angleStart row28252Pattern row28252Cuts (207482242207841, 207851678114774))) = box28252_4_start := by decide +kernel

private def box28252_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_4_start.bind (run row28252Orientation.signs 31 0xba904280a384b763756376538290a4802180b098a09895b6a6b5b0659784718486b365b361936093b783b483b183814390438043a0919531903182302130))).map Grid.toRows)
private def box28252_4_gram0_run0 : Option (Grid 12) := box28252_4_gram0_run0Rows.map Grid.ofRows
private theorem box28252_4_gram0_run0_eq : (box28252_4_start.bind (run row28252Orientation.signs 31 0xba904280a384b763756376538290a4802180b098a09895b6a6b5b0659784718486b365b361936093b783b483b183814390438043a0919531903182302130)) = box28252_4_gram0_run0 := by decide +kernel

private theorem box28252_4_gram0_run : box28252_4_start.bind (run row28252Orientation.signs 31 0xba904280a384b763756376538290a4802180b098a09895b6a6b5b0659784718486b365b361936093b783b483b183814390438043a0919531903182302130) = box28252_4_gram0_run0 :=
  box28252_4_gram0_run0_eq

private def box28252_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_4_gram0_run0 0 0 6 10 (274488992956) false).map Grid.toRows)
private def box28252_4_gram0_left : Option (Grid 12) := box28252_4_gram0_leftRows.map Grid.ofRows
private theorem box28252_4_gram0_left_eq : splitChild? row28252Orientation.signs box28252_4_gram0_run0 0 0 6 10 (274488992956) false = box28252_4_gram0_left := by decide +kernel

private def box28252_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_4_gram0_run0 0 0 6 10 (274488992956) true).map Grid.toRows)
private def box28252_4_gram0_right : Option (Grid 12) := box28252_4_gram0_rightRows.map Grid.ofRows
private theorem box28252_4_gram0_right_eq : splitChild? row28252Orientation.signs box28252_4_gram0_run0 0 0 6 10 (274488992956) true = box28252_4_gram0_right := by decide +kernel

private def box28252_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_4_gram0_left.bind (run row28252Orientation.signs 5 0x649152616198b46361a9))).map Grid.toRows)
private def box28252_4_gram1_run0 : Option (Grid 12) := box28252_4_gram1_run0Rows.map Grid.ofRows
private theorem box28252_4_gram1_run0_eq : (box28252_4_gram0_left.bind (run row28252Orientation.signs 5 0x649152616198b46361a9)) = box28252_4_gram1_run0 := by decide +kernel

private theorem box28252_4_gram1_run : box28252_4_gram0_left.bind (run row28252Orientation.signs 5 0x649152616198b46361a9) = box28252_4_gram1_run0 :=
  box28252_4_gram1_run0_eq

private def box28252_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_4_gram1_run0 0 0 2 5 (-49316104543483) false).map Grid.toRows)
private def box28252_4_gram1_left : Option (Grid 12) := box28252_4_gram1_leftRows.map Grid.ofRows
private theorem box28252_4_gram1_left_eq : splitChild? row28252Orientation.signs box28252_4_gram1_run0 0 0 2 5 (-49316104543483) false = box28252_4_gram1_left := by decide +kernel

private def box28252_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_4_gram1_run0 0 0 2 5 (-49316104543483) true).map Grid.toRows)
private def box28252_4_gram1_right : Option (Grid 12) := box28252_4_gram1_rightRows.map Grid.ofRows
private theorem box28252_4_gram1_right_eq : splitChild? row28252Orientation.signs box28252_4_gram1_run0 0 0 2 5 (-49316104543483) true = box28252_4_gram1_right := by decide +kernel

private def box28252_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_4_gram1_left.bind (run row28252Orientation.signs 2 0x60535021))).map Grid.toRows)
private def box28252_4_gram2_run0 : Option (Grid 12) := box28252_4_gram2_run0Rows.map Grid.ofRows
private theorem box28252_4_gram2_run0_eq : (box28252_4_gram1_left.bind (run row28252Orientation.signs 2 0x60535021)) = box28252_4_gram2_run0 := by decide +kernel

private theorem box28252_4_gram2_run : box28252_4_gram1_left.bind (run row28252Orientation.signs 2 0x60535021) = box28252_4_gram2_run0 :=
  box28252_4_gram2_run0_eq

private def box28252_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_4_gram2_run0 0 0 7 11 (-41659368901791) false).map Grid.toRows)
private def box28252_4_gram2_left : Option (Grid 12) := box28252_4_gram2_leftRows.map Grid.ofRows
private theorem box28252_4_gram2_left_eq : splitChild? row28252Orientation.signs box28252_4_gram2_run0 0 0 7 11 (-41659368901791) false = box28252_4_gram2_left := by decide +kernel

private def box28252_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_4_gram2_run0 0 0 7 11 (-41659368901791) true).map Grid.toRows)
private def box28252_4_gram2_right : Option (Grid 12) := box28252_4_gram2_rightRows.map Grid.ofRows
private theorem box28252_4_gram2_right_eq : splitChild? row28252Orientation.signs box28252_4_gram2_run0 0 0 7 11 (-41659368901791) true = box28252_4_gram2_right := by decide +kernel

private def box28252_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_4_gram2_left.bind (run row28252Orientation.signs 21 0xb740b4a7b7a5ba85ba7470628541a480b450b0a854a7a095609576b375b3b7535091954154a7b7a575b3))).map Grid.toRows)
private def box28252_4_gram3_run0 : Option (Grid 12) := box28252_4_gram3_run0Rows.map Grid.ofRows
private theorem box28252_4_gram3_run0_eq : (box28252_4_gram2_left.bind (run row28252Orientation.signs 21 0xb740b4a7b7a5ba85ba7470628541a480b450b0a854a7a095609576b375b3b7535091954154a7b7a575b3)) = box28252_4_gram3_run0 := by decide +kernel

private theorem box28252_4_gram3_run : box28252_4_gram2_left.bind (run row28252Orientation.signs 21 0xb740b4a7b7a5ba85ba7470628541a480b450b0a854a7a095609576b375b3b7535091954154a7b7a575b3) = box28252_4_gram3_run0 :=
  box28252_4_gram3_run0_eq

def box28252_4_gram3 : Tree 12 := .close 21 0xb740b4a7b7a5ba85ba7470628541a480b450b0a854a7a095609576b375b3b7535091954154a7b7a575b3
private theorem box28252_4_gram3_checked : box28252_4_gram3.checkToFrom row28252Orientation.signs (fun _ => false) box28252_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box28252_4_gram3_run (by decide +kernel)

private def box28252_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_4_gram2_right.bind (run row28252Orientation.signs 10 0x9074706297b06094647260727062b09876b3b973))).map Grid.toRows)
private def box28252_4_gram4_run0 : Option (Grid 12) := box28252_4_gram4_run0Rows.map Grid.ofRows
private theorem box28252_4_gram4_run0_eq : (box28252_4_gram2_right.bind (run row28252Orientation.signs 10 0x9074706297b06094647260727062b09876b3b973)) = box28252_4_gram4_run0 := by decide +kernel

private theorem box28252_4_gram4_run : box28252_4_gram2_right.bind (run row28252Orientation.signs 10 0x9074706297b06094647260727062b09876b3b973) = box28252_4_gram4_run0 :=
  box28252_4_gram4_run0_eq

def box28252_4_gram4 : Tree 12 := .close 10 0x9074706297b06094647260727062b09876b3b973
private theorem box28252_4_gram4_checked : box28252_4_gram4.checkToFrom row28252Orientation.signs (fun _ => false) box28252_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box28252_4_gram4_run (by decide +kernel)

def box28252_4_gram2 : Tree 12 := .split 2 0x60535021 7 11 (-41659368901791) box28252_4_gram3 box28252_4_gram4
private theorem box28252_4_gram2_checked : box28252_4_gram2.checkToFrom row28252Orientation.signs (fun _ => false) box28252_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box28252_4_gram2_run box28252_4_gram2_left_eq box28252_4_gram2_right_eq box28252_4_gram3_checked box28252_4_gram4_checked

private def box28252_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_4_gram1_right.bind (run row28252Orientation.signs 20 0xa9529561926152619521219061989265a27461528691526186219521928042802180823032656152))).map Grid.toRows)
private def box28252_4_gram5_run0 : Option (Grid 12) := box28252_4_gram5_run0Rows.map Grid.ofRows
private theorem box28252_4_gram5_run0_eq : (box28252_4_gram1_right.bind (run row28252Orientation.signs 20 0xa9529561926152619521219061989265a27461528691526186219521928042802180823032656152)) = box28252_4_gram5_run0 := by decide +kernel

private theorem box28252_4_gram5_run : box28252_4_gram1_right.bind (run row28252Orientation.signs 20 0xa9529561926152619521219061989265a27461528691526186219521928042802180823032656152) = box28252_4_gram5_run0 :=
  box28252_4_gram5_run0_eq

def box28252_4_gram5 : Tree 12 := .close 20 0xa9529561926152619521219061989265a27461528691526186219521928042802180823032656152
private theorem box28252_4_gram5_checked : box28252_4_gram5.checkToFrom row28252Orientation.signs (fun _ => false) box28252_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box28252_4_gram5_run (by decide +kernel)

def box28252_4_gram1 : Tree 12 := .split 5 0x649152616198b46361a9 2 5 (-49316104543483) box28252_4_gram2 box28252_4_gram5
private theorem box28252_4_gram1_checked : box28252_4_gram1.checkToFrom row28252Orientation.signs (fun _ => false) box28252_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box28252_4_gram1_run box28252_4_gram1_left_eq box28252_4_gram1_right_eq box28252_4_gram2_checked box28252_4_gram5_checked

private def box28252_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_4_gram0_right.bind (run row28252Orientation.signs 32 0x87a171808720a1b5709497847184ba6397a187a1a391a981a651874161a9b198a1b571a4ba63b980a480a380b0a8b198a1b5ba63a081b980b0a8a1b5a365ba63))).map Grid.toRows)
private def box28252_4_gram6_run0 : Option (Grid 12) := box28252_4_gram6_run0Rows.map Grid.ofRows
private theorem box28252_4_gram6_run0_eq : (box28252_4_gram0_right.bind (run row28252Orientation.signs 32 0x87a171808720a1b5709497847184ba6397a187a1a391a981a651874161a9b198a1b571a4ba63b980a480a380b0a8b198a1b5ba63a081b980b0a8a1b5a365ba63)) = box28252_4_gram6_run0 := by decide +kernel

private theorem box28252_4_gram6_run : box28252_4_gram0_right.bind (run row28252Orientation.signs 32 0x87a171808720a1b5709497847184ba6397a187a1a391a981a651874161a9b198a1b571a4ba63b980a480a380b0a8b198a1b5ba63a081b980b0a8a1b5a365ba63) = box28252_4_gram6_run0 :=
  box28252_4_gram6_run0_eq

def box28252_4_gram6 : Tree 12 := .close 32 0x87a171808720a1b5709497847184ba6397a187a1a391a981a651874161a9b198a1b571a4ba63b980a480a380b0a8b198a1b5ba63a081b980b0a8a1b5a365ba63
private theorem box28252_4_gram6_checked : box28252_4_gram6.checkToFrom row28252Orientation.signs (fun _ => false) box28252_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box28252_4_gram6_run (by decide +kernel)

def box28252_4_gram0 : Tree 12 := .split 31 0xba904280a384b763756376538290a4802180b098a09895b6a6b5b0659784718486b365b361936093b783b483b183814390438043a0919531903182302130 6 10 (274488992956) box28252_4_gram1 box28252_4_gram6
private theorem box28252_4_gram0_checked : box28252_4_gram0.checkToFrom row28252Orientation.signs (fun _ => false) box28252_4_start = true :=
  Tree.checkToFrom_split_eq box28252_4_gram0_run box28252_4_gram0_left_eq box28252_4_gram0_right_eq box28252_4_gram1_checked box28252_4_gram6_checked

def box28252_4 : CoherenceTree 12 := .box box28252_4_gram0

theorem box28252_4_checked : box28252_4.withAngles row28252Pattern row28252Orientation.signs row28252Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28252Pattern) (s := row28252Orientation.signs) (cuts := row28252Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box28252_4_gram0)
    box28252_4_start_eq box28252_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
