module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7179 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7179_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7179Pattern row7179Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box7179_0_start : Option (Grid 12) := box7179_0_startRows.map Grid.ofRows
private theorem box7179_0_start_eq : (some (angleStart row7179Pattern row7179Cuts (203787883138514, 204157319045446))) = box7179_0_start := by decide +kernel

private def box7179_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_0_start.bind (run row7179Orientation.signs 12 0x5361652151a4a1835163321053a8a875a073326140312170))).map Grid.toRows)
private def box7179_0_gram0_run0 : Option (Grid 12) := box7179_0_gram0_run0Rows.map Grid.ofRows
private theorem box7179_0_gram0_run0_eq : (box7179_0_start.bind (run row7179Orientation.signs 12 0x5361652151a4a1835163321053a8a875a073326140312170)) = box7179_0_gram0_run0 := by decide +kernel

private theorem box7179_0_gram0_run : box7179_0_start.bind (run row7179Orientation.signs 12 0x5361652151a4a1835163321053a8a875a073326140312170) = box7179_0_gram0_run0 :=
  box7179_0_gram0_run0_eq

private def box7179_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_0_gram0_run0 0 0 3 5 (-105068468805448) false).map Grid.toRows)
private def box7179_0_gram0_left : Option (Grid 12) := box7179_0_gram0_leftRows.map Grid.ofRows
private theorem box7179_0_gram0_left_eq : splitChild? row7179Orientation.signs box7179_0_gram0_run0 0 0 3 5 (-105068468805448) false = box7179_0_gram0_left := by decide +kernel

private def box7179_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_0_gram0_run0 0 0 3 5 (-105068468805448) true).map Grid.toRows)
private def box7179_0_gram0_right : Option (Grid 12) := box7179_0_gram0_rightRows.map Grid.ofRows
private theorem box7179_0_gram0_right_eq : splitChild? row7179Orientation.signs box7179_0_gram0_run0 0 0 3 5 (-105068468805448) true = box7179_0_gram0_right := by decide +kernel

private def box7179_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_0_gram0_left.bind (run row7179Orientation.signs 20 0x75a15186a15471838673875354a153617621652121705186a1758175a15471835183867351638753))).map Grid.toRows)
private def box7179_0_gram1_run0 : Option (Grid 12) := box7179_0_gram1_run0Rows.map Grid.ofRows
private theorem box7179_0_gram1_run0_eq : (box7179_0_gram0_left.bind (run row7179Orientation.signs 20 0x75a15186a15471838673875354a153617621652121705186a1758175a15471835183867351638753)) = box7179_0_gram1_run0 := by decide +kernel

private theorem box7179_0_gram1_run : box7179_0_gram0_left.bind (run row7179Orientation.signs 20 0x75a15186a15471838673875354a153617621652121705186a1758175a15471835183867351638753) = box7179_0_gram1_run0 :=
  box7179_0_gram1_run0_eq

def box7179_0_gram1 : Tree 12 := .close 20 0x75a15186a15471838673875354a153617621652121705186a1758175a15471835183867351638753
private theorem box7179_0_gram1_checked : box7179_0_gram1.checkToFrom row7179Orientation.signs (fun _ => false) box7179_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box7179_0_gram1_run (by decide +kernel)

private def box7179_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_0_gram0_right.bind (run row7179Orientation.signs 21 0xb2658163518686a36521a680a6b7518686a3ba538753a680a6b7a086b365a083ba53a6b7b385b375ba53))).map Grid.toRows)
private def box7179_0_gram2_run0 : Option (Grid 12) := box7179_0_gram2_run0Rows.map Grid.ofRows
private theorem box7179_0_gram2_run0_eq : (box7179_0_gram0_right.bind (run row7179Orientation.signs 21 0xb2658163518686a36521a680a6b7518686a3ba538753a680a6b7a086b365a083ba53a6b7b385b375ba53)) = box7179_0_gram2_run0 := by decide +kernel

private theorem box7179_0_gram2_run : box7179_0_gram0_right.bind (run row7179Orientation.signs 21 0xb2658163518686a36521a680a6b7518686a3ba538753a680a6b7a086b365a083ba53a6b7b385b375ba53) = box7179_0_gram2_run0 :=
  box7179_0_gram2_run0_eq

private def box7179_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_0_gram2_run0 0 0 2 3 (75983673727882) false).map Grid.toRows)
private def box7179_0_gram2_left : Option (Grid 12) := box7179_0_gram2_leftRows.map Grid.ofRows
private theorem box7179_0_gram2_left_eq : splitChild? row7179Orientation.signs box7179_0_gram2_run0 0 0 2 3 (75983673727882) false = box7179_0_gram2_left := by decide +kernel

private def box7179_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_0_gram2_run0 0 0 2 3 (75983673727882) true).map Grid.toRows)
private def box7179_0_gram2_right : Option (Grid 12) := box7179_0_gram2_rightRows.map Grid.ofRows
private theorem box7179_0_gram2_right_eq : splitChild? row7179Orientation.signs box7179_0_gram2_run0 0 0 2 3 (75983673727882) true = box7179_0_gram2_right := by decide +kernel

private def box7179_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_0_gram2_left.bind (run row7179Orientation.signs 32 0x51a4a154a18354b151b7b4a75186a875a375b165b1a4a15486a38163ba53652174212130a6b753b751b7b4a754a7a186518642a5a2857285b375a375b3658265b16586a38163ba538753a65332618231762165217421613021304210a6b753b751b7518642a5a2857285b375b3658265b16586a38753a653536251326032326182317621652161302130a6b751b772858265b165b15261325132603232618231762165212130))).map Grid.toRows)
private def box7179_0_gram3_run0 : Option (Grid 12) := box7179_0_gram3_run0Rows.map Grid.ofRows
private theorem box7179_0_gram3_run0_eq : (box7179_0_gram2_left.bind (run row7179Orientation.signs 32 0x51a4a154a18354b151b7b4a75186a875a375b165b1a4a15486a38163ba53652174212130a6b753b751b7b4a754a7a186518642a5a2857285b375a375b3658265b16586a38163ba538753a65332618231762165217421613021304210a6b753b751b7518642a5a2857285b375b3658265b16586a38753a653536251326032326182317621652161302130a6b751b772858265b165b15261325132603232618231762165212130)) = box7179_0_gram3_run0 := by decide +kernel

private def box7179_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_0_gram3_run0.bind (run row7179Orientation.signs 32 0x51a4a154a18354b151b7b4a75186a875a375b165b1a4a15486a38163ba53652174212130a6b753b751b7b4a754a7a186518642a5a2857285b375a375b3658265b16586a38163ba538753a65332618231762165217421613021304210a6b753b751b7518642a5))).map Grid.toRows)
private def box7179_0_gram3_run32 : Option (Grid 12) := box7179_0_gram3_run32Rows.map Grid.ofRows
private theorem box7179_0_gram3_run32_eq : (box7179_0_gram3_run0.bind (run row7179Orientation.signs 32 0x51a4a154a18354b151b7b4a75186a875a375b165b1a4a15486a38163ba53652174212130a6b753b751b7b4a754a7a186518642a5a2857285b375a375b3658265b16586a38163ba538753a65332618231762165217421613021304210a6b753b751b7518642a5)) = box7179_0_gram3_run32 := by decide +kernel

private def box7179_0_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_0_gram3_run32.bind (run row7179Orientation.signs 19 0x51a4a154a18354b151b7b4a75186a875a375b165b1a4a15486a38163ba53652174212130a6b7))).map Grid.toRows)
private def box7179_0_gram3_run64 : Option (Grid 12) := box7179_0_gram3_run64Rows.map Grid.ofRows
private theorem box7179_0_gram3_run64_eq : (box7179_0_gram3_run32.bind (run row7179Orientation.signs 19 0x51a4a154a18354b151b7b4a75186a875a375b165b1a4a15486a38163ba53652174212130a6b7)) = box7179_0_gram3_run64 := by decide +kernel

private theorem box7179_0_gram3_run : box7179_0_gram2_left.bind (run row7179Orientation.signs 83 0x51a4a154a18354b151b7b4a75186a875a375b165b1a4a15486a38163ba53652174212130a6b753b751b7b4a754a7a186518642a5a2857285b375a375b3658265b16586a38163ba538753a65332618231762165217421613021304210a6b753b751b7518642a5a2857285b375b3658265b16586a38753a653536251326032326182317621652161302130a6b751b772858265b165b15261325132603232618231762165212130) = box7179_0_gram3_run64 :=
  run_from_eq row7179Orientation.signs 32 51 0x51a4a154a18354b151b7b4a75186a875a375b165b1a4a15486a38163ba53652174212130a6b753b751b7b4a754a7a186518642a5a2857285b375a375b3658265b16586a38163ba538753a65332618231762165217421613021304210a6b753b751b7518642a5a2857285b375b3658265b16586a38753a653536251326032326182317621652161302130a6b751b772858265b165b15261325132603232618231762165212130 box7179_0_gram3_run0_eq (run_from_eq row7179Orientation.signs 32 19 0x51a4a154a18354b151b7b4a75186a875a375b165b1a4a15486a38163ba53652174212130a6b753b751b7b4a754a7a186518642a5a2857285b375a375b3658265b16586a38163ba538753a65332618231762165217421613021304210a6b753b751b7518642a5 box7179_0_gram3_run32_eq (box7179_0_gram3_run64_eq))

def box7179_0_gram3 : Tree 12 := .close 83 0x51a4a154a18354b151b7b4a75186a875a375b165b1a4a15486a38163ba53652174212130a6b753b751b7b4a754a7a186518642a5a2857285b375a375b3658265b16586a38163ba538753a65332618231762165217421613021304210a6b753b751b7518642a5a2857285b375b3658265b16586a38753a653536251326032326182317621652161302130a6b751b772858265b165b15261325132603232618231762165212130
private theorem box7179_0_gram3_checked : box7179_0_gram3.checkToFrom row7179Orientation.signs (fun _ => false) box7179_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box7179_0_gram3_run (by decide +kernel)

private def box7179_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_0_gram2_right.bind (run row7179Orientation.signs 26 0xb1a4a154ba53513253b7b4a754a7b365b165ba536521742121304210321051b7518642a5a285b3658265b165b152713265212130))).map Grid.toRows)
private def box7179_0_gram4_run0 : Option (Grid 12) := box7179_0_gram4_run0Rows.map Grid.ofRows
private theorem box7179_0_gram4_run0_eq : (box7179_0_gram2_right.bind (run row7179Orientation.signs 26 0xb1a4a154ba53513253b7b4a754a7b365b165ba536521742121304210321051b7518642a5a285b3658265b165b152713265212130)) = box7179_0_gram4_run0 := by decide +kernel

private theorem box7179_0_gram4_run : box7179_0_gram2_right.bind (run row7179Orientation.signs 26 0xb1a4a154ba53513253b7b4a754a7b365b165ba536521742121304210321051b7518642a5a285b3658265b165b152713265212130) = box7179_0_gram4_run0 :=
  box7179_0_gram4_run0_eq

def box7179_0_gram4 : Tree 12 := .close 26 0xb1a4a154ba53513253b7b4a754a7b365b165ba536521742121304210321051b7518642a5a285b3658265b165b152713265212130
private theorem box7179_0_gram4_checked : box7179_0_gram4.checkToFrom row7179Orientation.signs (fun _ => false) box7179_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box7179_0_gram4_run (by decide +kernel)

def box7179_0_gram2 : Tree 12 := .split 21 0xb2658163518686a36521a680a6b7518686a3ba538753a680a6b7a086b365a083ba53a6b7b385b375ba53 2 3 (75983673727882) box7179_0_gram3 box7179_0_gram4
private theorem box7179_0_gram2_checked : box7179_0_gram2.checkToFrom row7179Orientation.signs (fun _ => false) box7179_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box7179_0_gram2_run box7179_0_gram2_left_eq box7179_0_gram2_right_eq box7179_0_gram3_checked box7179_0_gram4_checked

def box7179_0_gram0 : Tree 12 := .split 12 0x5361652151a4a1835163321053a8a875a073326140312170 3 5 (-105068468805448) box7179_0_gram1 box7179_0_gram2
private theorem box7179_0_gram0_checked : box7179_0_gram0.checkToFrom row7179Orientation.signs (fun _ => false) box7179_0_start = true :=
  Tree.checkToFrom_split_eq box7179_0_gram0_run box7179_0_gram0_left_eq box7179_0_gram0_right_eq box7179_0_gram1_checked box7179_0_gram2_checked

def box7179_0 : CoherenceTree 12 := .box box7179_0_gram0

theorem box7179_0_checked : box7179_0.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7179Pattern) (s := row7179Orientation.signs) (cuts := row7179Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box7179_0_gram0)
    box7179_0_start_eq box7179_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
