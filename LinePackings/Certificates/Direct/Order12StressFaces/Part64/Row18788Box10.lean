module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18788_10_start : Option (Grid 12) := box18788_10_startRows.map Grid.ofRows
private theorem box18788_10_start_eq : (some (angleStart row18788Pattern row18788Cuts (207482242207841, 207851678114774))) = box18788_10_start := by decide +kernel

private def box18788_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_start.bind (run row18788Orientation.signs 10 0x215321303210215321303210215354a121303210))).map Grid.toRows)
private def box18788_10_gram0_run0 : Option (Grid 12) := box18788_10_gram0_run0Rows.map Grid.ofRows
private theorem box18788_10_gram0_run0_eq : (box18788_10_start.bind (run row18788Orientation.signs 10 0x215321303210215321303210215354a121303210)) = box18788_10_gram0_run0 := by decide +kernel

private theorem box18788_10_gram0_run : box18788_10_start.bind (run row18788Orientation.signs 10 0x215321303210215321303210215354a121303210) = box18788_10_gram0_run0 :=
  box18788_10_gram0_run0_eq

private def box18788_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram0_run0 0 0 4 5 (117061413710058) false).map Grid.toRows)
private def box18788_10_gram0_left : Option (Grid 12) := box18788_10_gram0_leftRows.map Grid.ofRows
private theorem box18788_10_gram0_left_eq : splitChild? row18788Orientation.signs box18788_10_gram0_run0 0 0 4 5 (117061413710058) false = box18788_10_gram0_left := by decide +kernel

private def box18788_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram0_run0 0 0 4 5 (117061413710058) true).map Grid.toRows)
private def box18788_10_gram0_right : Option (Grid 12) := box18788_10_gram0_rightRows.map Grid.ofRows
private theorem box18788_10_gram0_right_eq : splitChild? row18788Orientation.signs box18788_10_gram0_run0 0 0 4 5 (117061413710058) true = box18788_10_gram0_right := by decide +kernel

private def box18788_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram0_left.bind (run row18788Orientation.signs 24 0x932121303210215365322130321021532130321021532130321021536032934121303210819491542153435121303210))).map Grid.toRows)
private def box18788_10_gram1_run0 : Option (Grid 12) := box18788_10_gram1_run0Rows.map Grid.ofRows
private theorem box18788_10_gram1_run0_eq : (box18788_10_gram0_left.bind (run row18788Orientation.signs 24 0x932121303210215365322130321021532130321021532130321021536032934121303210819491542153435121303210)) = box18788_10_gram1_run0 := by decide +kernel

private theorem box18788_10_gram1_run : box18788_10_gram0_left.bind (run row18788Orientation.signs 24 0x932121303210215365322130321021532130321021532130321021536032934121303210819491542153435121303210) = box18788_10_gram1_run0 :=
  box18788_10_gram1_run0_eq

private def box18788_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram1_run0 0 0 3 4 (143765798784773) false).map Grid.toRows)
private def box18788_10_gram1_left : Option (Grid 12) := box18788_10_gram1_leftRows.map Grid.ofRows
private theorem box18788_10_gram1_left_eq : splitChild? row18788Orientation.signs box18788_10_gram1_run0 0 0 3 4 (143765798784773) false = box18788_10_gram1_left := by decide +kernel

private def box18788_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram1_run0 0 0 3 4 (143765798784773) true).map Grid.toRows)
private def box18788_10_gram1_right : Option (Grid 12) := box18788_10_gram1_rightRows.map Grid.ofRows
private theorem box18788_10_gram1_right_eq : splitChild? row18788Orientation.signs box18788_10_gram1_run0 0 0 3 4 (143765798784773) true = box18788_10_gram1_right := by decide +kernel

private def box18788_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram1_left.bind (run row18788Orientation.signs 32 0x6354546365323261643163212130321043656184536463545463216364536532613221303210216361322130321061842163612032108194618460849154645321538143534154314031))).map Grid.toRows)
private def box18788_10_gram2_run0 : Option (Grid 12) := box18788_10_gram2_run0Rows.map Grid.ofRows
private theorem box18788_10_gram2_run0_eq : (box18788_10_gram1_left.bind (run row18788Orientation.signs 32 0x6354546365323261643163212130321043656184536463545463216364536532613221303210216361322130321061842163612032108194618460849154645321538143534154314031)) = box18788_10_gram2_run0 := by decide +kernel

private def box18788_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram2_run0.bind (run row18788Orientation.signs 5 0x63545463653232616431))).map Grid.toRows)
private def box18788_10_gram2_run32 : Option (Grid 12) := box18788_10_gram2_run32Rows.map Grid.ofRows
private theorem box18788_10_gram2_run32_eq : (box18788_10_gram2_run0.bind (run row18788Orientation.signs 5 0x63545463653232616431)) = box18788_10_gram2_run32 := by decide +kernel

private theorem box18788_10_gram2_run : box18788_10_gram1_left.bind (run row18788Orientation.signs 37 0x6354546365323261643163212130321043656184536463545463216364536532613221303210216361322130321061842163612032108194618460849154645321538143534154314031) = box18788_10_gram2_run32 :=
  run_from_eq row18788Orientation.signs 32 5 0x6354546365323261643163212130321043656184536463545463216364536532613221303210216361322130321061842163612032108194618460849154645321538143534154314031 box18788_10_gram2_run0_eq (box18788_10_gram2_run32_eq)

def box18788_10_gram2 : Tree 12 := .close 37 0x6354546365323261643163212130321043656184536463545463216364536532613221303210216361322130321061842163612032108194618460849154645321538143534154314031
private theorem box18788_10_gram2_checked : box18788_10_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_10_gram2_run (by decide +kernel)

private def box18788_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram1_right.bind (run row18788Orientation.signs 2 0x81404031))).map Grid.toRows)
private def box18788_10_gram3_run0 : Option (Grid 12) := box18788_10_gram3_run0Rows.map Grid.ofRows
private theorem box18788_10_gram3_run0_eq : (box18788_10_gram1_right.bind (run row18788Orientation.signs 2 0x81404031)) = box18788_10_gram3_run0 := by decide +kernel

private theorem box18788_10_gram3_run : box18788_10_gram1_right.bind (run row18788Orientation.signs 2 0x81404031) = box18788_10_gram3_run0 :=
  box18788_10_gram3_run0_eq

private def box18788_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram3_run0 0 0 4 5 (72829797055200) false).map Grid.toRows)
private def box18788_10_gram3_left : Option (Grid 12) := box18788_10_gram3_leftRows.map Grid.ofRows
private theorem box18788_10_gram3_left_eq : splitChild? row18788Orientation.signs box18788_10_gram3_run0 0 0 4 5 (72829797055200) false = box18788_10_gram3_left := by decide +kernel

private def box18788_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram3_run0 0 0 4 5 (72829797055200) true).map Grid.toRows)
private def box18788_10_gram3_right : Option (Grid 12) := box18788_10_gram3_rightRows.map Grid.ofRows
private theorem box18788_10_gram3_right_eq : splitChild? row18788Orientation.signs box18788_10_gram3_run0 0 0 4 5 (72829797055200) true = box18788_10_gram3_right := by decide +kernel

private def box18788_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram3_left.bind (run row18788Orientation.signs 32 0x312021542163613254914231213032104286219461849154829364539253653254919341423132909840814061204286819460849154829380939253549190519341984091549054645390515041))).map Grid.toRows)
private def box18788_10_gram4_run0 : Option (Grid 12) := box18788_10_gram4_run0Rows.map Grid.ofRows
private theorem box18788_10_gram4_run0_eq : (box18788_10_gram3_left.bind (run row18788Orientation.signs 32 0x312021542163613254914231213032104286219461849154829364539253653254919341423132909840814061204286819460849154829380939253549190519341984091549054645390515041)) = box18788_10_gram4_run0 := by decide +kernel

private def box18788_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram4_run0.bind (run row18788Orientation.signs 7 0x3120215421636132549142312130))).map Grid.toRows)
private def box18788_10_gram4_run32 : Option (Grid 12) := box18788_10_gram4_run32Rows.map Grid.ofRows
private theorem box18788_10_gram4_run32_eq : (box18788_10_gram4_run0.bind (run row18788Orientation.signs 7 0x3120215421636132549142312130)) = box18788_10_gram4_run32 := by decide +kernel

private theorem box18788_10_gram4_run : box18788_10_gram3_left.bind (run row18788Orientation.signs 39 0x312021542163613254914231213032104286219461849154829364539253653254919341423132909840814061204286819460849154829380939253549190519341984091549054645390515041) = box18788_10_gram4_run32 :=
  run_from_eq row18788Orientation.signs 32 7 0x312021542163613254914231213032104286219461849154829364539253653254919341423132909840814061204286819460849154829380939253549190519341984091549054645390515041 box18788_10_gram4_run0_eq (box18788_10_gram4_run32_eq)

def box18788_10_gram4 : Tree 12 := .close 39 0x312021542163613254914231213032104286219461849154829364539253653254919341423132909840814061204286819460849154829380939253549190519341984091549054645390515041
private theorem box18788_10_gram4_checked : box18788_10_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box18788_10_gram4_run (by decide +kernel)

private def box18788_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram3_right.bind (run row18788Orientation.signs 12 0x613221306120321061842130321060849154645321535341))).map Grid.toRows)
private def box18788_10_gram5_run0 : Option (Grid 12) := box18788_10_gram5_run0Rows.map Grid.ofRows
private theorem box18788_10_gram5_run0_eq : (box18788_10_gram3_right.bind (run row18788Orientation.signs 12 0x613221306120321061842130321060849154645321535341)) = box18788_10_gram5_run0 := by decide +kernel

private theorem box18788_10_gram5_run : box18788_10_gram3_right.bind (run row18788Orientation.signs 12 0x613221306120321061842130321060849154645321535341) = box18788_10_gram5_run0 :=
  box18788_10_gram5_run0_eq

private def box18788_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram5_run0 0 0 3 4 (175808738449773) false).map Grid.toRows)
private def box18788_10_gram5_left : Option (Grid 12) := box18788_10_gram5_leftRows.map Grid.ofRows
private theorem box18788_10_gram5_left_eq : splitChild? row18788Orientation.signs box18788_10_gram5_run0 0 0 3 4 (175808738449773) false = box18788_10_gram5_left := by decide +kernel

private def box18788_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram5_run0 0 0 3 4 (175808738449773) true).map Grid.toRows)
private def box18788_10_gram5_right : Option (Grid 12) := box18788_10_gram5_rightRows.map Grid.ofRows
private theorem box18788_10_gram5_right_eq : splitChild? row18788Orientation.signs box18788_10_gram5_run0 0 0 3 4 (175808738449773) true = box18788_10_gram5_right := by decide +kernel

private def box18788_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram5_left.bind (run row18788Orientation.signs 24 0x432121303210428682932163925393426431423198402130321042866184425321538143905193415341504140315021))).map Grid.toRows)
private def box18788_10_gram6_run0 : Option (Grid 12) := box18788_10_gram6_run0Rows.map Grid.ofRows
private theorem box18788_10_gram6_run0_eq : (box18788_10_gram5_left.bind (run row18788Orientation.signs 24 0x432121303210428682932163925393426431423198402130321042866184425321538143905193415341504140315021)) = box18788_10_gram6_run0 := by decide +kernel

private theorem box18788_10_gram6_run : box18788_10_gram5_left.bind (run row18788Orientation.signs 24 0x432121303210428682932163925393426431423198402130321042866184425321538143905193415341504140315021) = box18788_10_gram6_run0 :=
  box18788_10_gram6_run0_eq

def box18788_10_gram6 : Tree 12 := .close 24 0x432121303210428682932163925393426431423198402130321042866184425321538143905193415341504140315021
private theorem box18788_10_gram6_checked : box18788_10_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_10_gram6_run (by decide +kernel)

private def box18788_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram5_right.bind (run row18788Orientation.signs 23 0x21402130321042868293925393424051423193215021215098402130321042862153905153415041643140315021))).map Grid.toRows)
private def box18788_10_gram7_run0 : Option (Grid 12) := box18788_10_gram7_run0Rows.map Grid.ofRows
private theorem box18788_10_gram7_run0_eq : (box18788_10_gram5_right.bind (run row18788Orientation.signs 23 0x21402130321042868293925393424051423193215021215098402130321042862153905153415041643140315021)) = box18788_10_gram7_run0 := by decide +kernel

private theorem box18788_10_gram7_run : box18788_10_gram5_right.bind (run row18788Orientation.signs 23 0x21402130321042868293925393424051423193215021215098402130321042862153905153415041643140315021) = box18788_10_gram7_run0 :=
  box18788_10_gram7_run0_eq

def box18788_10_gram7 : Tree 12 := .close 23 0x21402130321042868293925393424051423193215021215098402130321042862153905153415041643140315021
private theorem box18788_10_gram7_checked : box18788_10_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_10_gram7_run (by decide +kernel)

def box18788_10_gram5 : Tree 12 := .split 12 0x613221306120321061842130321060849154645321535341 3 4 (175808738449773) box18788_10_gram6 box18788_10_gram7
private theorem box18788_10_gram5_checked : box18788_10_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box18788_10_gram5_run box18788_10_gram5_left_eq box18788_10_gram5_right_eq box18788_10_gram6_checked box18788_10_gram7_checked

def box18788_10_gram3 : Tree 12 := .split 2 0x81404031 4 5 (72829797055200) box18788_10_gram4 box18788_10_gram5
private theorem box18788_10_gram3_checked : box18788_10_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_10_gram3_run box18788_10_gram3_left_eq box18788_10_gram3_right_eq box18788_10_gram4_checked box18788_10_gram5_checked

def box18788_10_gram1 : Tree 12 := .split 24 0x932121303210215365322130321021532130321021532130321021536032934121303210819491542153435121303210 3 4 (143765798784773) box18788_10_gram2 box18788_10_gram3
private theorem box18788_10_gram1_checked : box18788_10_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_10_gram1_run box18788_10_gram1_left_eq box18788_10_gram1_right_eq box18788_10_gram2_checked box18788_10_gram3_checked

private def box18788_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram0_right.bind (run row18788Orientation.signs 15 0x321021532130321042532153213032102130321043852153213042103210))).map Grid.toRows)
private def box18788_10_gram8_run0 : Option (Grid 12) := box18788_10_gram8_run0Rows.map Grid.ofRows
private theorem box18788_10_gram8_run0_eq : (box18788_10_gram0_right.bind (run row18788Orientation.signs 15 0x321021532130321042532153213032102130321043852153213042103210)) = box18788_10_gram8_run0 := by decide +kernel

private theorem box18788_10_gram8_run : box18788_10_gram0_right.bind (run row18788Orientation.signs 15 0x321021532130321042532153213032102130321043852153213042103210) = box18788_10_gram8_run0 :=
  box18788_10_gram8_run0_eq

private def box18788_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram8_run0 0 0 3 4 (146705200383614) false).map Grid.toRows)
private def box18788_10_gram8_left : Option (Grid 12) := box18788_10_gram8_leftRows.map Grid.ofRows
private theorem box18788_10_gram8_left_eq : splitChild? row18788Orientation.signs box18788_10_gram8_run0 0 0 3 4 (146705200383614) false = box18788_10_gram8_left := by decide +kernel

private def box18788_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram8_run0 0 0 3 4 (146705200383614) true).map Grid.toRows)
private def box18788_10_gram8_right : Option (Grid 12) := box18788_10_gram8_rightRows.map Grid.ofRows
private theorem box18788_10_gram8_right_eq : splitChild? row18788Orientation.signs box18788_10_gram8_run0 0 0 3 4 (146705200383614) true = box18788_10_gram8_right := by decide +kernel

private def box18788_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram8_left.bind (run row18788Orientation.signs 10 0x6453615265323210215353415483985381439341))).map Grid.toRows)
private def box18788_10_gram9_run0 : Option (Grid 12) := box18788_10_gram9_run0Rows.map Grid.ofRows
private theorem box18788_10_gram9_run0_eq : (box18788_10_gram8_left.bind (run row18788Orientation.signs 10 0x6453615265323210215353415483985381439341)) = box18788_10_gram9_run0 := by decide +kernel

private theorem box18788_10_gram9_run : box18788_10_gram8_left.bind (run row18788Orientation.signs 10 0x6453615265323210215353415483985381439341) = box18788_10_gram9_run0 :=
  box18788_10_gram9_run0_eq

private def box18788_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram9_run0 0 0 4 5 (152767171936571) false).map Grid.toRows)
private def box18788_10_gram9_left : Option (Grid 12) := box18788_10_gram9_leftRows.map Grid.ofRows
private theorem box18788_10_gram9_left_eq : splitChild? row18788Orientation.signs box18788_10_gram9_run0 0 0 4 5 (152767171936571) false = box18788_10_gram9_left := by decide +kernel

private def box18788_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram9_run0 0 0 4 5 (152767171936571) true).map Grid.toRows)
private def box18788_10_gram9_right : Option (Grid 12) := box18788_10_gram9_rightRows.map Grid.ofRows
private theorem box18788_10_gram9_right_eq : splitChild? row18788Orientation.signs box18788_10_gram9_run0 0 0 4 5 (152767171936571) true = box18788_10_gram9_right := by decide +kernel

private def box18788_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram9_left.bind (run row18788Orientation.signs 23 0x61846431819561846132643142319840213032109085618421536132905185402130321091542153405150212130))).map Grid.toRows)
private def box18788_10_gram10_run0 : Option (Grid 12) := box18788_10_gram10_run0Rows.map Grid.ofRows
private theorem box18788_10_gram10_run0_eq : (box18788_10_gram9_left.bind (run row18788Orientation.signs 23 0x61846431819561846132643142319840213032109085618421536132905185402130321091542153405150212130)) = box18788_10_gram10_run0 := by decide +kernel

private theorem box18788_10_gram10_run : box18788_10_gram9_left.bind (run row18788Orientation.signs 23 0x61846431819561846132643142319840213032109085618421536132905185402130321091542153405150212130) = box18788_10_gram10_run0 :=
  box18788_10_gram10_run0_eq

private def box18788_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram10_run0 0 0 3 4 (116131961518034) false).map Grid.toRows)
private def box18788_10_gram10_left : Option (Grid 12) := box18788_10_gram10_leftRows.map Grid.ofRows
private theorem box18788_10_gram10_left_eq : splitChild? row18788Orientation.signs box18788_10_gram10_run0 0 0 3 4 (116131961518034) false = box18788_10_gram10_left := by decide +kernel

private def box18788_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_10_gram10_run0 0 0 3 4 (116131961518034) true).map Grid.toRows)
private def box18788_10_gram10_right : Option (Grid 12) := box18788_10_gram10_rightRows.map Grid.ofRows
private theorem box18788_10_gram10_right_eq : splitChild? row18788Orientation.signs box18788_10_gram10_run0 0 0 3 4 (116131961518034) true = box18788_10_gram10_right := by decide +kernel

private def box18788_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram10_left.bind (run row18788Orientation.signs 32 0xa162a63232616321a640a2402130321061842163a04264326032a671a240324021304286819563859184618460848293645382538143a04365328541934153414231803140319840324021303210a3768195938543859185908591844263645342532153a64385438143a3415341a0414031))).map Grid.toRows)
private def box18788_10_gram11_run0 : Option (Grid 12) := box18788_10_gram11_run0Rows.map Grid.ofRows
private theorem box18788_10_gram11_run0_eq : (box18788_10_gram10_left.bind (run row18788Orientation.signs 32 0xa162a63232616321a640a2402130321061842163a04264326032a671a240324021304286819563859184618460848293645382538143a04365328541934153414231803140319840324021303210a3768195938543859185908591844263645342532153a64385438143a3415341a0414031)) = box18788_10_gram11_run0 := by decide +kernel

private def box18788_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram11_run0.bind (run row18788Orientation.signs 25 0xa162a63232616321a640a2402130321061842163a04264326032a671a2403240213042868195638591846184608482936453))).map Grid.toRows)
private def box18788_10_gram11_run32 : Option (Grid 12) := box18788_10_gram11_run32Rows.map Grid.ofRows
private theorem box18788_10_gram11_run32_eq : (box18788_10_gram11_run0.bind (run row18788Orientation.signs 25 0xa162a63232616321a640a2402130321061842163a04264326032a671a2403240213042868195638591846184608482936453)) = box18788_10_gram11_run32 := by decide +kernel

private theorem box18788_10_gram11_run : box18788_10_gram10_left.bind (run row18788Orientation.signs 57 0xa162a63232616321a640a2402130321061842163a04264326032a671a240324021304286819563859184618460848293645382538143a04365328541934153414231803140319840324021303210a3768195938543859185908591844263645342532153a64385438143a3415341a0414031) = box18788_10_gram11_run32 :=
  run_from_eq row18788Orientation.signs 32 25 0xa162a63232616321a640a2402130321061842163a04264326032a671a240324021304286819563859184618460848293645382538143a04365328541934153414231803140319840324021303210a3768195938543859185908591844263645342532153a64385438143a3415341a0414031 box18788_10_gram11_run0_eq (box18788_10_gram11_run32_eq)

def box18788_10_gram11 : Tree 12 := .close 57 0xa162a63232616321a640a2402130321061842163a04264326032a671a240324021304286819563859184618460848293645382538143a04365328541934153414231803140319840324021303210a3768195938543859185908591844263645342532153a64385438143a3415341a0414031
private theorem box18788_10_gram11_checked : box18788_10_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box18788_10_gram11_run (by decide +kernel)

private def box18788_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram10_right.bind (run row18788Orientation.signs 9 0x632121303210618421538143325153416431))).map Grid.toRows)
private def box18788_10_gram12_run0 : Option (Grid 12) := box18788_10_gram12_run0Rows.map Grid.ofRows
private theorem box18788_10_gram12_run0_eq : (box18788_10_gram10_right.bind (run row18788Orientation.signs 9 0x632121303210618421538143325153416431)) = box18788_10_gram12_run0 := by decide +kernel

private theorem box18788_10_gram12_run : box18788_10_gram10_right.bind (run row18788Orientation.signs 9 0x632121303210618421538143325153416431) = box18788_10_gram12_run0 :=
  box18788_10_gram12_run0_eq

def box18788_10_gram12 : Tree 12 := .close 9 0x632121303210618421538143325153416431
private theorem box18788_10_gram12_checked : box18788_10_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box18788_10_gram12_run (by decide +kernel)

def box18788_10_gram10 : Tree 12 := .split 23 0x61846431819561846132643142319840213032109085618421536132905185402130321091542153405150212130 3 4 (116131961518034) box18788_10_gram11 box18788_10_gram12
private theorem box18788_10_gram10_checked : box18788_10_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box18788_10_gram10_run box18788_10_gram10_left_eq box18788_10_gram10_right_eq box18788_10_gram11_checked box18788_10_gram12_checked

private def box18788_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram9_right.bind (run row18788Orientation.signs 7 0x43212130321042a5438521535341))).map Grid.toRows)
private def box18788_10_gram13_run0 : Option (Grid 12) := box18788_10_gram13_run0Rows.map Grid.ofRows
private theorem box18788_10_gram13_run0_eq : (box18788_10_gram9_right.bind (run row18788Orientation.signs 7 0x43212130321042a5438521535341)) = box18788_10_gram13_run0 := by decide +kernel

private theorem box18788_10_gram13_run : box18788_10_gram9_right.bind (run row18788Orientation.signs 7 0x43212130321042a5438521535341) = box18788_10_gram13_run0 :=
  box18788_10_gram13_run0_eq

def box18788_10_gram13 : Tree 12 := .close 7 0x43212130321042a5438521535341
private theorem box18788_10_gram13_checked : box18788_10_gram13.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box18788_10_gram13_run (by decide +kernel)

def box18788_10_gram9 : Tree 12 := .split 10 0x6453615265323210215353415483985381439341 4 5 (152767171936571) box18788_10_gram10 box18788_10_gram13
private theorem box18788_10_gram9_checked : box18788_10_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box18788_10_gram9_run box18788_10_gram9_left_eq box18788_10_gram9_right_eq box18788_10_gram10_checked box18788_10_gram13_checked

private def box18788_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_10_gram8_right.bind (run row18788Orientation.signs 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031))).map Grid.toRows)
private def box18788_10_gram14_run0 : Option (Grid 12) := box18788_10_gram14_run0Rows.map Grid.ofRows
private theorem box18788_10_gram14_run0_eq : (box18788_10_gram8_right.bind (run row18788Orientation.signs 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031)) = box18788_10_gram14_run0 := by decide +kernel

private theorem box18788_10_gram14_run : box18788_10_gram8_right.bind (run row18788Orientation.signs 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031) = box18788_10_gram14_run0 :=
  box18788_10_gram14_run0_eq

def box18788_10_gram14 : Tree 12 := .close 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031
private theorem box18788_10_gram14_checked : box18788_10_gram14.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box18788_10_gram14_run (by decide +kernel)

def box18788_10_gram8 : Tree 12 := .split 15 0x321021532130321042532153213032102130321043852153213042103210 3 4 (146705200383614) box18788_10_gram9 box18788_10_gram14
private theorem box18788_10_gram8_checked : box18788_10_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_10_gram8_run box18788_10_gram8_left_eq box18788_10_gram8_right_eq box18788_10_gram9_checked box18788_10_gram14_checked

def box18788_10_gram0 : Tree 12 := .split 10 0x215321303210215321303210215354a121303210 4 5 (117061413710058) box18788_10_gram1 box18788_10_gram8
private theorem box18788_10_gram0_checked : box18788_10_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_10_start = true :=
  Tree.checkToFrom_split_eq box18788_10_gram0_run box18788_10_gram0_left_eq box18788_10_gram0_right_eq box18788_10_gram1_checked box18788_10_gram8_checked

def box18788_10 : CoherenceTree 12 := .box box18788_10_gram0

theorem box18788_10_checked : box18788_10.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18788_10_gram0)
    box18788_10_start_eq box18788_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
