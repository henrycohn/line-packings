module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21109 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21109_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21109Pattern row21109Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21109_5_start : Option (Grid 12) := box21109_5_startRows.map Grid.ofRows
private theorem box21109_5_start_eq : (some (angleStart row21109Pattern row21109Cuts (206743370393976, 207112806300908))) = box21109_5_start := by decide +kernel

private def box21109_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_start.bind (run row21109Orientation.signs 32 0x8043502121303210b3a57054b583845374532153548150212130321084532153541054324231502121303210b375b573213032107485738584752153904332606340213063103210))).map Grid.toRows)
private def box21109_5_gram0_run0 : Option (Grid 12) := box21109_5_gram0_run0Rows.map Grid.ofRows
private theorem box21109_5_gram0_run0_eq : (box21109_5_start.bind (run row21109Orientation.signs 32 0x8043502121303210b3a57054b583845374532153548150212130321084532153541054324231502121303210b375b573213032107485738584752153904332606340213063103210)) = box21109_5_gram0_run0 := by decide +kernel

private def box21109_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram0_run0.bind (run row21109Orientation.signs 4 0x8043502121303210))).map Grid.toRows)
private def box21109_5_gram0_run32 : Option (Grid 12) := box21109_5_gram0_run32Rows.map Grid.ofRows
private theorem box21109_5_gram0_run32_eq : (box21109_5_gram0_run0.bind (run row21109Orientation.signs 4 0x8043502121303210)) = box21109_5_gram0_run32 := by decide +kernel

private theorem box21109_5_gram0_run : box21109_5_start.bind (run row21109Orientation.signs 36 0x8043502121303210b3a57054b583845374532153548150212130321084532153541054324231502121303210b375b573213032107485738584752153904332606340213063103210) = box21109_5_gram0_run32 :=
  run_from_eq row21109Orientation.signs 32 4 0x8043502121303210b3a57054b583845374532153548150212130321084532153541054324231502121303210b375b573213032107485738584752153904332606340213063103210 box21109_5_gram0_run0_eq (box21109_5_gram0_run32_eq)

private def box21109_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram0_run32 0 0 0 7 (143424388553496) false).map Grid.toRows)
private def box21109_5_gram0_left : Option (Grid 12) := box21109_5_gram0_leftRows.map Grid.ofRows
private theorem box21109_5_gram0_left_eq : splitChild? row21109Orientation.signs box21109_5_gram0_run32 0 0 0 7 (143424388553496) false = box21109_5_gram0_left := by decide +kernel

private def box21109_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram0_run32 0 0 0 7 (143424388553496) true).map Grid.toRows)
private def box21109_5_gram0_right : Option (Grid 12) := box21109_5_gram0_rightRows.map Grid.ofRows
private theorem box21109_5_gram0_right_eq : splitChild? row21109Orientation.signs box21109_5_gram0_run32 0 0 0 7 (143424388553496) true = box21109_5_gram0_right := by decide +kernel

private def box21109_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram0_left.bind (run row21109Orientation.signs 15 0xb73070b9b097b096b093b08390419640913090b79087b3757054b0837540))).map Grid.toRows)
private def box21109_5_gram1_run0 : Option (Grid 12) := box21109_5_gram1_run0Rows.map Grid.ofRows
private theorem box21109_5_gram1_run0_eq : (box21109_5_gram0_left.bind (run row21109Orientation.signs 15 0xb73070b9b097b096b093b08390419640913090b79087b3757054b0837540)) = box21109_5_gram1_run0 := by decide +kernel

private theorem box21109_5_gram1_run : box21109_5_gram0_left.bind (run row21109Orientation.signs 15 0xb73070b9b097b096b093b08390419640913090b79087b3757054b0837540) = box21109_5_gram1_run0 :=
  box21109_5_gram1_run0_eq

def box21109_5_gram1 : Tree 12 := .close 15 0xb73070b9b097b096b093b08390419640913090b79087b3757054b0837540
private theorem box21109_5_gram1_checked : box21109_5_gram1.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box21109_5_gram1_run (by decide +kernel)

private theorem box21109_5_gram2_run : box21109_5_gram0_right.bind (run row21109Orientation.signs 0 0x0) = box21109_5_gram0_right :=
  run_from_zero row21109Orientation.signs 0 box21109_5_gram0_right

private def box21109_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram0_right 0 0 1 2 (82735117233001) false).map Grid.toRows)
private def box21109_5_gram2_left : Option (Grid 12) := box21109_5_gram2_leftRows.map Grid.ofRows
private theorem box21109_5_gram2_left_eq : splitChild? row21109Orientation.signs box21109_5_gram0_right 0 0 1 2 (82735117233001) false = box21109_5_gram2_left := by decide +kernel

private def box21109_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram0_right 0 0 1 2 (82735117233001) true).map Grid.toRows)
private def box21109_5_gram2_right : Option (Grid 12) := box21109_5_gram2_rightRows.map Grid.ofRows
private theorem box21109_5_gram2_right_eq : splitChild? row21109Orientation.signs box21109_5_gram0_right 0 0 1 2 (82735117233001) true = box21109_5_gram2_right := by decide +kernel

private def box21109_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram2_left.bind (run row21109Orientation.signs 32 0x54103210b3a5a054b583845342532153654380436052a432a132423153215021634054103210b3a5a253215365436052532150216340321021536543605254103210b583845321536543532121533251543153215021))).map Grid.toRows)
private def box21109_5_gram3_run0 : Option (Grid 12) := box21109_5_gram3_run0Rows.map Grid.ofRows
private theorem box21109_5_gram3_run0_eq : (box21109_5_gram2_left.bind (run row21109Orientation.signs 32 0x54103210b3a5a054b583845342532153654380436052a432a132423153215021634054103210b3a5a253215365436052532150216340321021536543605254103210b583845321536543532121533251543153215021)) = box21109_5_gram3_run0 := by decide +kernel

private def box21109_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram3_run0.bind (run row21109Orientation.signs 11 0x54103210b3a5a054b583845342532153654380436052))).map Grid.toRows)
private def box21109_5_gram3_run32 : Option (Grid 12) := box21109_5_gram3_run32Rows.map Grid.ofRows
private theorem box21109_5_gram3_run32_eq : (box21109_5_gram3_run0.bind (run row21109Orientation.signs 11 0x54103210b3a5a054b583845342532153654380436052)) = box21109_5_gram3_run32 := by decide +kernel

private theorem box21109_5_gram3_run : box21109_5_gram2_left.bind (run row21109Orientation.signs 43 0x54103210b3a5a054b583845342532153654380436052a432a132423153215021634054103210b3a5a253215365436052532150216340321021536543605254103210b583845321536543532121533251543153215021) = box21109_5_gram3_run32 :=
  run_from_eq row21109Orientation.signs 32 11 0x54103210b3a5a054b583845342532153654380436052a432a132423153215021634054103210b3a5a253215365436052532150216340321021536543605254103210b583845321536543532121533251543153215021 box21109_5_gram3_run0_eq (box21109_5_gram3_run32_eq)

private def box21109_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram3_run32 0 0 0 7 (175268597427202) false).map Grid.toRows)
private def box21109_5_gram3_left : Option (Grid 12) := box21109_5_gram3_leftRows.map Grid.ofRows
private theorem box21109_5_gram3_left_eq : splitChild? row21109Orientation.signs box21109_5_gram3_run32 0 0 0 7 (175268597427202) false = box21109_5_gram3_left := by decide +kernel

private def box21109_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram3_run32 0 0 0 7 (175268597427202) true).map Grid.toRows)
private def box21109_5_gram3_right : Option (Grid 12) := box21109_5_gram3_rightRows.map Grid.ofRows
private theorem box21109_5_gram3_right_eq : splitChild? row21109Orientation.signs box21109_5_gram3_run32 0 0 0 7 (175268597427202) true = box21109_5_gram3_right := by decide +kernel

private def box21109_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram3_left.bind (run row21109Orientation.signs 31 0xa8b6a6909640864086baa6b890b7b096a054b0836052a690a49086baa6b890b7b396a054b0836543a690a49096408640634090b79087b3a5b583b0836052))).map Grid.toRows)
private def box21109_5_gram4_run0 : Option (Grid 12) := box21109_5_gram4_run0Rows.map Grid.ofRows
private theorem box21109_5_gram4_run0_eq : (box21109_5_gram3_left.bind (run row21109Orientation.signs 31 0xa8b6a6909640864086baa6b890b7b096a054b0836052a690a49086baa6b890b7b396a054b0836543a690a49096408640634090b79087b3a5b583b0836052)) = box21109_5_gram4_run0 := by decide +kernel

private theorem box21109_5_gram4_run : box21109_5_gram3_left.bind (run row21109Orientation.signs 31 0xa8b6a6909640864086baa6b890b7b096a054b0836052a690a49086baa6b890b7b396a054b0836543a690a49096408640634090b79087b3a5b583b0836052) = box21109_5_gram4_run0 :=
  box21109_5_gram4_run0_eq

def box21109_5_gram4 : Tree 12 := .close 31 0xa8b6a6909640864086baa6b890b7b096a054b0836052a690a49086baa6b890b7b396a054b0836543a690a49096408640634090b79087b3a5b583b0836052
private theorem box21109_5_gram4_checked : box21109_5_gram4.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box21109_5_gram4_run (by decide +kernel)

private def box21109_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram3_right.bind (run row21109Orientation.signs 27 0x60526140654360526340654360526340654360526340654360526340654360526340b3a5b583654360526340b3a5b583654360526340))).map Grid.toRows)
private def box21109_5_gram5_run0 : Option (Grid 12) := box21109_5_gram5_run0Rows.map Grid.ofRows
private theorem box21109_5_gram5_run0_eq : (box21109_5_gram3_right.bind (run row21109Orientation.signs 27 0x60526140654360526340654360526340654360526340654360526340654360526340b3a5b583654360526340b3a5b583654360526340)) = box21109_5_gram5_run0 := by decide +kernel

private theorem box21109_5_gram5_run : box21109_5_gram3_right.bind (run row21109Orientation.signs 27 0x60526140654360526340654360526340654360526340654360526340654360526340b3a5b583654360526340b3a5b583654360526340) = box21109_5_gram5_run0 :=
  box21109_5_gram5_run0_eq

private def box21109_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram5_run0 0 0 0 7 (191190701864055) false).map Grid.toRows)
private def box21109_5_gram5_left : Option (Grid 12) := box21109_5_gram5_leftRows.map Grid.ofRows
private theorem box21109_5_gram5_left_eq : splitChild? row21109Orientation.signs box21109_5_gram5_run0 0 0 0 7 (191190701864055) false = box21109_5_gram5_left := by decide +kernel

private def box21109_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram5_run0 0 0 0 7 (191190701864055) true).map Grid.toRows)
private def box21109_5_gram5_right : Option (Grid 12) := box21109_5_gram5_rightRows.map Grid.ofRows
private theorem box21109_5_gram5_right_eq : splitChild? row21109Orientation.signs box21109_5_gram5_run0 0 0 0 7 (191190701864055) true = box21109_5_gram5_right := by decide +kernel

private theorem box21109_5_gram6_run : box21109_5_gram5_left.bind (run row21109Orientation.signs 0 0x0) = box21109_5_gram5_left :=
  run_from_zero row21109Orientation.signs 0 box21109_5_gram5_left

private def box21109_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram5_left 0 0 1 2 (67419924236921) false).map Grid.toRows)
private def box21109_5_gram6_left : Option (Grid 12) := box21109_5_gram6_leftRows.map Grid.ofRows
private theorem box21109_5_gram6_left_eq : splitChild? row21109Orientation.signs box21109_5_gram5_left 0 0 1 2 (67419924236921) false = box21109_5_gram6_left := by decide +kernel

private def box21109_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram5_left 0 0 1 2 (67419924236921) true).map Grid.toRows)
private def box21109_5_gram6_right : Option (Grid 12) := box21109_5_gram6_rightRows.map Grid.ofRows
private theorem box21109_5_gram6_right_eq : splitChild? row21109Orientation.signs box21109_5_gram5_left 0 0 1 2 (67419924236921) true = box21109_5_gram6_right := by decide +kernel

private def box21109_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram6_left.bind (run row21109Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21109_5_gram7_run0 : Option (Grid 12) := box21109_5_gram7_run0Rows.map Grid.ofRows
private theorem box21109_5_gram7_run0_eq : (box21109_5_gram6_left.bind (run row21109Orientation.signs 2 0x31203251)) = box21109_5_gram7_run0 := by decide +kernel

private theorem box21109_5_gram7_run : box21109_5_gram6_left.bind (run row21109Orientation.signs 2 0x31203251) = box21109_5_gram7_run0 :=
  box21109_5_gram7_run0_eq

def box21109_5_gram7 : Tree 12 := .close 2 0x31203251
private theorem box21109_5_gram7_checked : box21109_5_gram7.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box21109_5_gram7_run (by decide +kernel)

private def box21109_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram6_right.bind (run row21109Orientation.signs 32 0x60a9a6b8907690a496a3a0436072768186717621a46096406340614086baa6b89076a0546052813276b186718271a6217621a4609640614086baa6b890b7b1a5a054b583b083654380436052a132813286b186718271a621762163406140541086baa6b8b3a5b1a5b5838453a25365436052a432a1328132867182714231762165215321502171203210))).map Grid.toRows)
private def box21109_5_gram8_run0 : Option (Grid 12) := box21109_5_gram8_run0Rows.map Grid.ofRows
private theorem box21109_5_gram8_run0_eq : (box21109_5_gram6_right.bind (run row21109Orientation.signs 32 0x60a9a6b8907690a496a3a0436072768186717621a46096406340614086baa6b89076a0546052813276b186718271a6217621a4609640614086baa6b890b7b1a5a054b583b083654380436052a132813286b186718271a621762163406140541086baa6b8b3a5b1a5b5838453a25365436052a432a1328132867182714231762165215321502171203210)) = box21109_5_gram8_run0 := by decide +kernel

private def box21109_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram8_run0.bind (run row21109Orientation.signs 32 0x60a9a6b8907690a496a3a0436072768186717621a46096406340614086baa6b89076a0546052813276b186718271a6217621a4609640614086baa6b890b7b1a5a054b583b08365438043))).map Grid.toRows)
private def box21109_5_gram8_run32 : Option (Grid 12) := box21109_5_gram8_run32Rows.map Grid.ofRows
private theorem box21109_5_gram8_run32_eq : (box21109_5_gram8_run0.bind (run row21109Orientation.signs 32 0x60a9a6b8907690a496a3a0436072768186717621a46096406340614086baa6b89076a0546052813276b186718271a6217621a4609640614086baa6b890b7b1a5a054b583b08365438043)) = box21109_5_gram8_run32 := by decide +kernel

private def box21109_5_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram8_run32.bind (run row21109Orientation.signs 5 0x60a9a6b8907690a496a3))).map Grid.toRows)
private def box21109_5_gram8_run64 : Option (Grid 12) := box21109_5_gram8_run64Rows.map Grid.ofRows
private theorem box21109_5_gram8_run64_eq : (box21109_5_gram8_run32.bind (run row21109Orientation.signs 5 0x60a9a6b8907690a496a3)) = box21109_5_gram8_run64 := by decide +kernel

private theorem box21109_5_gram8_run : box21109_5_gram6_right.bind (run row21109Orientation.signs 69 0x60a9a6b8907690a496a3a0436072768186717621a46096406340614086baa6b89076a0546052813276b186718271a6217621a4609640614086baa6b890b7b1a5a054b583b083654380436052a132813286b186718271a621762163406140541086baa6b8b3a5b1a5b5838453a25365436052a432a1328132867182714231762165215321502171203210) = box21109_5_gram8_run64 :=
  run_from_eq row21109Orientation.signs 32 37 0x60a9a6b8907690a496a3a0436072768186717621a46096406340614086baa6b89076a0546052813276b186718271a6217621a4609640614086baa6b890b7b1a5a054b583b083654380436052a132813286b186718271a621762163406140541086baa6b8b3a5b1a5b5838453a25365436052a432a1328132867182714231762165215321502171203210 box21109_5_gram8_run0_eq (run_from_eq row21109Orientation.signs 32 5 0x60a9a6b8907690a496a3a0436072768186717621a46096406340614086baa6b89076a0546052813276b186718271a6217621a4609640614086baa6b890b7b1a5a054b583b08365438043 box21109_5_gram8_run32_eq (box21109_5_gram8_run64_eq))

def box21109_5_gram8 : Tree 12 := .close 69 0x60a9a6b8907690a496a3a0436072768186717621a46096406340614086baa6b89076a0546052813276b186718271a6217621a4609640614086baa6b890b7b1a5a054b583b083654380436052a132813286b186718271a621762163406140541086baa6b8b3a5b1a5b5838453a25365436052a432a1328132867182714231762165215321502171203210
private theorem box21109_5_gram8_checked : box21109_5_gram8.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box21109_5_gram8_run (by decide +kernel)

def box21109_5_gram6 : Tree 12 := .split 0 0x0 1 2 (67419924236921) box21109_5_gram7 box21109_5_gram8
private theorem box21109_5_gram6_checked : box21109_5_gram6.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box21109_5_gram6_run box21109_5_gram6_left_eq box21109_5_gram6_right_eq box21109_5_gram7_checked box21109_5_gram8_checked

private def box21109_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram5_right.bind (run row21109Orientation.signs 32 0x60b96097908790b6b096b07480749064985495a37453b043b3a276b1b26196b0b4609640734074b9a3b890b7b1a590b4b094b5849364b043b3a2b26196b0b490b460b34085ba90b7b476b076b1a5b584b07476b1b06185ba74b9b476b1a5b58476b185ba74b9b476b1a5b462a16276b1b571b271b261a6b8b176b1a5867186baa6b8b576b584813286718271b46086baa6b8b486b0837453813286718271762173207120))).map Grid.toRows)
private def box21109_5_gram9_run0 : Option (Grid 12) := box21109_5_gram9_run0Rows.map Grid.ofRows
private theorem box21109_5_gram9_run0_eq : (box21109_5_gram5_right.bind (run row21109Orientation.signs 32 0x60b96097908790b6b096b07480749064985495a37453b043b3a276b1b26196b0b4609640734074b9a3b890b7b1a590b4b094b5849364b043b3a2b26196b0b490b460b34085ba90b7b476b076b1a5b584b07476b1b06185ba74b9b476b1a5b58476b185ba74b9b476b1a5b462a16276b1b571b271b261a6b8b176b1a5867186baa6b8b576b584813286718271b46086baa6b8b486b0837453813286718271762173207120)) = box21109_5_gram9_run0 := by decide +kernel

private def box21109_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram9_run0.bind (run row21109Orientation.signs 32 0x60b96097908790b6b096b07480749064985495a37453b043b3a276b1b26196b0b4609640734074b9a3b890b7b1a590b4b094b5849364b043b3a2b26196b0b490b460b34085ba90b7b476b076b1a5b584b07476b1b06185ba74b9b476b1a5b58476b185ba))).map Grid.toRows)
private def box21109_5_gram9_run32 : Option (Grid 12) := box21109_5_gram9_run32Rows.map Grid.ofRows
private theorem box21109_5_gram9_run32_eq : (box21109_5_gram9_run0.bind (run row21109Orientation.signs 32 0x60b96097908790b6b096b07480749064985495a37453b043b3a276b1b26196b0b4609640734074b9a3b890b7b1a590b4b094b5849364b043b3a2b26196b0b490b460b34085ba90b7b476b076b1a5b584b07476b1b06185ba74b9b476b1a5b58476b185ba)) = box21109_5_gram9_run32 := by decide +kernel

private def box21109_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram9_run32.bind (run row21109Orientation.signs 18 0x60b96097908790b6b096b07480749064985495a37453b043b3a276b1b26196b0b4609640))).map Grid.toRows)
private def box21109_5_gram9_run64 : Option (Grid 12) := box21109_5_gram9_run64Rows.map Grid.ofRows
private theorem box21109_5_gram9_run64_eq : (box21109_5_gram9_run32.bind (run row21109Orientation.signs 18 0x60b96097908790b6b096b07480749064985495a37453b043b3a276b1b26196b0b4609640)) = box21109_5_gram9_run64 := by decide +kernel

private theorem box21109_5_gram9_run : box21109_5_gram5_right.bind (run row21109Orientation.signs 82 0x60b96097908790b6b096b07480749064985495a37453b043b3a276b1b26196b0b4609640734074b9a3b890b7b1a590b4b094b5849364b043b3a2b26196b0b490b460b34085ba90b7b476b076b1a5b584b07476b1b06185ba74b9b476b1a5b58476b185ba74b9b476b1a5b462a16276b1b571b271b261a6b8b176b1a5867186baa6b8b576b584813286718271b46086baa6b8b486b0837453813286718271762173207120) = box21109_5_gram9_run64 :=
  run_from_eq row21109Orientation.signs 32 50 0x60b96097908790b6b096b07480749064985495a37453b043b3a276b1b26196b0b4609640734074b9a3b890b7b1a590b4b094b5849364b043b3a2b26196b0b490b460b34085ba90b7b476b076b1a5b584b07476b1b06185ba74b9b476b1a5b58476b185ba74b9b476b1a5b462a16276b1b571b271b261a6b8b176b1a5867186baa6b8b576b584813286718271b46086baa6b8b486b0837453813286718271762173207120 box21109_5_gram9_run0_eq (run_from_eq row21109Orientation.signs 32 18 0x60b96097908790b6b096b07480749064985495a37453b043b3a276b1b26196b0b4609640734074b9a3b890b7b1a590b4b094b5849364b043b3a2b26196b0b490b460b34085ba90b7b476b076b1a5b584b07476b1b06185ba74b9b476b1a5b58476b185ba box21109_5_gram9_run32_eq (box21109_5_gram9_run64_eq))

def box21109_5_gram9 : Tree 12 := .close 82 0x60b96097908790b6b096b07480749064985495a37453b043b3a276b1b26196b0b4609640734074b9a3b890b7b1a590b4b094b5849364b043b3a2b26196b0b490b460b34085ba90b7b476b076b1a5b584b07476b1b06185ba74b9b476b1a5b58476b185ba74b9b476b1a5b462a16276b1b571b271b261a6b8b176b1a5867186baa6b8b576b584813286718271b46086baa6b8b486b0837453813286718271762173207120
private theorem box21109_5_gram9_checked : box21109_5_gram9.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box21109_5_gram9_run (by decide +kernel)

def box21109_5_gram5 : Tree 12 := .split 27 0x60526140654360526340654360526340654360526340654360526340654360526340b3a5b583654360526340b3a5b583654360526340 0 7 (191190701864055) box21109_5_gram6 box21109_5_gram9
private theorem box21109_5_gram5_checked : box21109_5_gram5.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box21109_5_gram5_run box21109_5_gram5_left_eq box21109_5_gram5_right_eq box21109_5_gram6_checked box21109_5_gram9_checked

def box21109_5_gram3 : Tree 12 := .split 43 0x54103210b3a5a054b583845342532153654380436052a432a132423153215021634054103210b3a5a253215365436052532150216340321021536543605254103210b583845321536543532121533251543153215021 0 7 (175268597427202) box21109_5_gram4 box21109_5_gram5
private theorem box21109_5_gram3_checked : box21109_5_gram3.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box21109_5_gram3_run box21109_5_gram3_left_eq box21109_5_gram3_right_eq box21109_5_gram4_checked box21109_5_gram5_checked

private def box21109_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram2_right.bind (run row21109Orientation.signs 21 0x6052a132652153215021614021304210321092a36543213054103210a253532150212130321021303210))).map Grid.toRows)
private def box21109_5_gram10_run0 : Option (Grid 12) := box21109_5_gram10_run0Rows.map Grid.ofRows
private theorem box21109_5_gram10_run0_eq : (box21109_5_gram2_right.bind (run row21109Orientation.signs 21 0x6052a132652153215021614021304210321092a36543213054103210a253532150212130321021303210)) = box21109_5_gram10_run0 := by decide +kernel

private theorem box21109_5_gram10_run : box21109_5_gram2_right.bind (run row21109Orientation.signs 21 0x6052a132652153215021614021304210321092a36543213054103210a253532150212130321021303210) = box21109_5_gram10_run0 :=
  box21109_5_gram10_run0_eq

private def box21109_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram10_run0 0 0 0 7 (175268597427202) false).map Grid.toRows)
private def box21109_5_gram10_left : Option (Grid 12) := box21109_5_gram10_leftRows.map Grid.ofRows
private theorem box21109_5_gram10_left_eq : splitChild? row21109Orientation.signs box21109_5_gram10_run0 0 0 0 7 (175268597427202) false = box21109_5_gram10_left := by decide +kernel

private def box21109_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram10_run0 0 0 0 7 (175268597427202) true).map Grid.toRows)
private def box21109_5_gram10_right : Option (Grid 12) := box21109_5_gram10_rightRows.map Grid.ofRows
private theorem box21109_5_gram10_right_eq : splitChild? row21109Orientation.signs box21109_5_gram10_run0 0 0 0 7 (175268597427202) true = box21109_5_gram10_right := by decide +kernel

private def box21109_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram10_left.bind (run row21109Orientation.signs 32 0xa793a78373b2a392b7a892b7b296b26492a3a253b462a73253719640b7a8b497b297b2839273a25390726052a73271328271904165217420b7a873a891b7b1a5a793927374536543a7327321634061407120))).map Grid.toRows)
private def box21109_5_gram11_run0 : Option (Grid 12) := box21109_5_gram11_run0Rows.map Grid.ofRows
private theorem box21109_5_gram11_run0_eq : (box21109_5_gram10_left.bind (run row21109Orientation.signs 32 0xa793a78373b2a392b7a892b7b296b26492a3a253b462a73253719640b7a8b497b297b2839273a25390726052a73271328271904165217420b7a873a891b7b1a5a793927374536543a7327321634061407120)) = box21109_5_gram11_run0 := by decide +kernel

private def box21109_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram11_run0.bind (run row21109Orientation.signs 9 0xa793a78373b2a392b7a892b7b296b26492a3))).map Grid.toRows)
private def box21109_5_gram11_run32 : Option (Grid 12) := box21109_5_gram11_run32Rows.map Grid.ofRows
private theorem box21109_5_gram11_run32_eq : (box21109_5_gram11_run0.bind (run row21109Orientation.signs 9 0xa793a78373b2a392b7a892b7b296b26492a3)) = box21109_5_gram11_run32 := by decide +kernel

private theorem box21109_5_gram11_run : box21109_5_gram10_left.bind (run row21109Orientation.signs 41 0xa793a78373b2a392b7a892b7b296b26492a3a253b462a73253719640b7a8b497b297b2839273a25390726052a73271328271904165217420b7a873a891b7b1a5a793927374536543a7327321634061407120) = box21109_5_gram11_run32 :=
  run_from_eq row21109Orientation.signs 32 9 0xa793a78373b2a392b7a892b7b296b26492a3a253b462a73253719640b7a8b497b297b2839273a25390726052a73271328271904165217420b7a873a891b7b1a5a793927374536543a7327321634061407120 box21109_5_gram11_run0_eq (box21109_5_gram11_run32_eq)

def box21109_5_gram11 : Tree 12 := .close 41 0xa793a78373b2a392b7a892b7b296b26492a3a253b462a73253719640b7a8b497b297b2839273a25390726052a73271328271904165217420b7a873a891b7b1a5a793927374536543a7327321634061407120
private theorem box21109_5_gram11_checked : box21109_5_gram11.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box21109_5_gram11_run (by decide +kernel)

private def box21109_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram10_right.bind (run row21109Orientation.signs 21 0xb3a5b5836140b3a5b5836052b3a5b5836543652163406140b3a5b5836052b3a5b58365436340b3a5b583))).map Grid.toRows)
private def box21109_5_gram12_run0 : Option (Grid 12) := box21109_5_gram12_run0Rows.map Grid.ofRows
private theorem box21109_5_gram12_run0_eq : (box21109_5_gram10_right.bind (run row21109Orientation.signs 21 0xb3a5b5836140b3a5b5836052b3a5b5836543652163406140b3a5b5836052b3a5b58365436340b3a5b583)) = box21109_5_gram12_run0 := by decide +kernel

private theorem box21109_5_gram12_run : box21109_5_gram10_right.bind (run row21109Orientation.signs 21 0xb3a5b5836140b3a5b5836052b3a5b5836543652163406140b3a5b5836052b3a5b58365436340b3a5b583) = box21109_5_gram12_run0 :=
  box21109_5_gram12_run0_eq

private def box21109_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram12_run0 0 0 0 7 (191190701864055) false).map Grid.toRows)
private def box21109_5_gram12_left : Option (Grid 12) := box21109_5_gram12_leftRows.map Grid.ofRows
private theorem box21109_5_gram12_left_eq : splitChild? row21109Orientation.signs box21109_5_gram12_run0 0 0 0 7 (191190701864055) false = box21109_5_gram12_left := by decide +kernel

private def box21109_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram12_run0 0 0 0 7 (191190701864055) true).map Grid.toRows)
private def box21109_5_gram12_right : Option (Grid 12) := box21109_5_gram12_rightRows.map Grid.ofRows
private theorem box21109_5_gram12_right_eq : splitChild? row21109Orientation.signs box21109_5_gram12_run0 0 0 0 7 (191190701864055) true = box21109_5_gram12_right := by decide +kernel

private def box21109_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram12_left.bind (run row21109Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21109_5_gram13_run0 : Option (Grid 12) := box21109_5_gram13_run0Rows.map Grid.ofRows
private theorem box21109_5_gram13_run0_eq : (box21109_5_gram12_left.bind (run row21109Orientation.signs 1 0x7320)) = box21109_5_gram13_run0 := by decide +kernel

private theorem box21109_5_gram13_run : box21109_5_gram12_left.bind (run row21109Orientation.signs 1 0x7320) = box21109_5_gram13_run0 :=
  box21109_5_gram13_run0_eq

private def box21109_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram13_run0 0 0 1 2 (92887774232686) false).map Grid.toRows)
private def box21109_5_gram13_left : Option (Grid 12) := box21109_5_gram13_leftRows.map Grid.ofRows
private theorem box21109_5_gram13_left_eq : splitChild? row21109Orientation.signs box21109_5_gram13_run0 0 0 1 2 (92887774232686) false = box21109_5_gram13_left := by decide +kernel

private def box21109_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram13_run0 0 0 1 2 (92887774232686) true).map Grid.toRows)
private def box21109_5_gram13_right : Option (Grid 12) := box21109_5_gram13_rightRows.map Grid.ofRows
private theorem box21109_5_gram13_right_eq : splitChild? row21109Orientation.signs box21109_5_gram13_run0 0 0 1 2 (92887774232686) true = box21109_5_gram13_right := by decide +kernel

private def box21109_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram13_left.bind (run row21109Orientation.signs 32 0xb462b271b261b490b14090b7b497b096b1769076b1a5b584b084b0647621b4609640614074205410b7a8b4979087b4869854905495a3a793b08395738453745360526542a7327532a132803286718271543142317621652173215321502171203210))).map Grid.toRows)
private def box21109_5_gram14_run0 : Option (Grid 12) := box21109_5_gram14_run0Rows.map Grid.ofRows
private theorem box21109_5_gram14_run0_eq : (box21109_5_gram13_left.bind (run row21109Orientation.signs 32 0xb462b271b261b490b14090b7b497b096b1769076b1a5b584b084b0647621b4609640614074205410b7a8b4979087b4869854905495a3a793b08395738453745360526542a7327532a132803286718271543142317621652173215321502171203210)) = box21109_5_gram14_run0 := by decide +kernel

private def box21109_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram14_run0.bind (run row21109Orientation.signs 17 0xb462b271b261b490b14090b7b497b096b1769076b1a5b584b084b0647621b4609640))).map Grid.toRows)
private def box21109_5_gram14_run32 : Option (Grid 12) := box21109_5_gram14_run32Rows.map Grid.ofRows
private theorem box21109_5_gram14_run32_eq : (box21109_5_gram14_run0.bind (run row21109Orientation.signs 17 0xb462b271b261b490b14090b7b497b096b1769076b1a5b584b084b0647621b4609640)) = box21109_5_gram14_run32 := by decide +kernel

private theorem box21109_5_gram14_run : box21109_5_gram13_left.bind (run row21109Orientation.signs 49 0xb462b271b261b490b14090b7b497b096b1769076b1a5b584b084b0647621b4609640614074205410b7a8b4979087b4869854905495a3a793b08395738453745360526542a7327532a132803286718271543142317621652173215321502171203210) = box21109_5_gram14_run32 :=
  run_from_eq row21109Orientation.signs 32 17 0xb462b271b261b490b14090b7b497b096b1769076b1a5b584b084b0647621b4609640614074205410b7a8b4979087b4869854905495a3a793b08395738453745360526542a7327532a132803286718271543142317621652173215321502171203210 box21109_5_gram14_run0_eq (box21109_5_gram14_run32_eq)

def box21109_5_gram14 : Tree 12 := .close 49 0xb462b271b261b490b14090b7b497b096b1769076b1a5b584b084b0647621b4609640614074205410b7a8b4979087b4869854905495a3a793b08395738453745360526542a7327532a132803286718271543142317621652173215321502171203210
private theorem box21109_5_gram14_checked : box21109_5_gram14.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box21109_5_gram14_run (by decide +kernel)

private def box21109_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram13_right.bind (run row21109Orientation.signs 32 0xb764b462746276b1b271b261764061404210b7a8b4a8a4977495b17595a3a793b2839573b173a7538453b1a26052654275327621652173215321502121307420712042103210))).map Grid.toRows)
private def box21109_5_gram15_run0 : Option (Grid 12) := box21109_5_gram15_run0Rows.map Grid.ofRows
private theorem box21109_5_gram15_run0_eq : (box21109_5_gram13_right.bind (run row21109Orientation.signs 32 0xb764b462746276b1b271b261764061404210b7a8b4a8a4977495b17595a3a793b2839573b173a7538453b1a26052654275327621652173215321502121307420712042103210)) = box21109_5_gram15_run0 := by decide +kernel

private def box21109_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram15_run0.bind (run row21109Orientation.signs 3 0xb764b4627462))).map Grid.toRows)
private def box21109_5_gram15_run32 : Option (Grid 12) := box21109_5_gram15_run32Rows.map Grid.ofRows
private theorem box21109_5_gram15_run32_eq : (box21109_5_gram15_run0.bind (run row21109Orientation.signs 3 0xb764b4627462)) = box21109_5_gram15_run32 := by decide +kernel

private theorem box21109_5_gram15_run : box21109_5_gram13_right.bind (run row21109Orientation.signs 35 0xb764b462746276b1b271b261764061404210b7a8b4a8a4977495b17595a3a793b2839573b173a7538453b1a26052654275327621652173215321502121307420712042103210) = box21109_5_gram15_run32 :=
  run_from_eq row21109Orientation.signs 32 3 0xb764b462746276b1b271b261764061404210b7a8b4a8a4977495b17595a3a793b2839573b173a7538453b1a26052654275327621652173215321502121307420712042103210 box21109_5_gram15_run0_eq (box21109_5_gram15_run32_eq)

def box21109_5_gram15 : Tree 12 := .close 35 0xb764b462746276b1b271b261764061404210b7a8b4a8a4977495b17595a3a793b2839573b173a7538453b1a26052654275327621652173215321502121307420712042103210
private theorem box21109_5_gram15_checked : box21109_5_gram15.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box21109_5_gram15_run (by decide +kernel)

def box21109_5_gram13 : Tree 12 := .split 1 0x7320 1 2 (92887774232686) box21109_5_gram14 box21109_5_gram15
private theorem box21109_5_gram13_checked : box21109_5_gram13.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box21109_5_gram13_run box21109_5_gram13_left_eq box21109_5_gram13_right_eq box21109_5_gram14_checked box21109_5_gram15_checked

private def box21109_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram12_right.bind (run row21109Orientation.signs 5 0xb2a87532827173207120))).map Grid.toRows)
private def box21109_5_gram16_run0 : Option (Grid 12) := box21109_5_gram16_run0Rows.map Grid.ofRows
private theorem box21109_5_gram16_run0_eq : (box21109_5_gram12_right.bind (run row21109Orientation.signs 5 0xb2a87532827173207120)) = box21109_5_gram16_run0 := by decide +kernel

private theorem box21109_5_gram16_run : box21109_5_gram12_right.bind (run row21109Orientation.signs 5 0xb2a87532827173207120) = box21109_5_gram16_run0 :=
  box21109_5_gram16_run0_eq

private def box21109_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram16_run0 0 0 1 2 (92887774232686) false).map Grid.toRows)
private def box21109_5_gram16_left : Option (Grid 12) := box21109_5_gram16_leftRows.map Grid.ofRows
private theorem box21109_5_gram16_left_eq : splitChild? row21109Orientation.signs box21109_5_gram16_run0 0 0 1 2 (92887774232686) false = box21109_5_gram16_left := by decide +kernel

private def box21109_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_5_gram16_run0 0 0 1 2 (92887774232686) true).map Grid.toRows)
private def box21109_5_gram16_right : Option (Grid 12) := box21109_5_gram16_rightRows.map Grid.ofRows
private theorem box21109_5_gram16_right_eq : splitChild? row21109Orientation.signs box21109_5_gram16_run0 0 0 1 2 (92887774232686) true = box21109_5_gram16_right := by decide +kernel

private def box21109_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram16_left.bind (run row21109Orientation.signs 32 0x74a9a7b8a4b8b4978453b462b271b761b261a7517621614074205410b7a8b176b1a5b583b173b1a260526542a73285327532a1328271a751423176216521732153215021712042103210))).map Grid.toRows)
private def box21109_5_gram17_run0 : Option (Grid 12) := box21109_5_gram17_run0Rows.map Grid.ofRows
private theorem box21109_5_gram17_run0_eq : (box21109_5_gram16_left.bind (run row21109Orientation.signs 32 0x74a9a7b8a4b8b4978453b462b271b761b261a7517621614074205410b7a8b176b1a5b583b173b1a260526542a73285327532a1328271a751423176216521732153215021712042103210)) = box21109_5_gram17_run0 := by decide +kernel

private def box21109_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram17_run0.bind (run row21109Orientation.signs 5 0x74a9a7b8a4b8b4978453))).map Grid.toRows)
private def box21109_5_gram17_run32 : Option (Grid 12) := box21109_5_gram17_run32Rows.map Grid.ofRows
private theorem box21109_5_gram17_run32_eq : (box21109_5_gram17_run0.bind (run row21109Orientation.signs 5 0x74a9a7b8a4b8b4978453)) = box21109_5_gram17_run32 := by decide +kernel

private theorem box21109_5_gram17_run : box21109_5_gram16_left.bind (run row21109Orientation.signs 37 0x74a9a7b8a4b8b4978453b462b271b761b261a7517621614074205410b7a8b176b1a5b583b173b1a260526542a73285327532a1328271a751423176216521732153215021712042103210) = box21109_5_gram17_run32 :=
  run_from_eq row21109Orientation.signs 32 5 0x74a9a7b8a4b8b4978453b462b271b761b261a7517621614074205410b7a8b176b1a5b583b173b1a260526542a73285327532a1328271a751423176216521732153215021712042103210 box21109_5_gram17_run0_eq (box21109_5_gram17_run32_eq)

def box21109_5_gram17 : Tree 12 := .close 37 0x74a9a7b8a4b8b4978453b462b271b761b261a7517621614074205410b7a8b176b1a5b583b173b1a260526542a73285327532a1328271a751423176216521732153215021712042103210
private theorem box21109_5_gram17_checked : box21109_5_gram17.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box21109_5_gram17_run (by decide +kernel)

private def box21109_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram16_right.bind (run row21109Orientation.signs 32 0xb096b0769076b084b064905495a3605276216521b460964061402130712054103210b7a8b49790879854935495a3a793b0838453b46260526542a7328032827154314231652173215321502121307420712042103210))).map Grid.toRows)
private def box21109_5_gram18_run0 : Option (Grid 12) := box21109_5_gram18_run0Rows.map Grid.ofRows
private theorem box21109_5_gram18_run0_eq : (box21109_5_gram16_right.bind (run row21109Orientation.signs 32 0xb096b0769076b084b064905495a3605276216521b460964061402130712054103210b7a8b49790879854935495a3a793b0838453b46260526542a7328032827154314231652173215321502121307420712042103210)) = box21109_5_gram18_run0 := by decide +kernel

private def box21109_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_5_gram18_run0.bind (run row21109Orientation.signs 11 0xb096b0769076b084b064905495a3605276216521b460))).map Grid.toRows)
private def box21109_5_gram18_run32 : Option (Grid 12) := box21109_5_gram18_run32Rows.map Grid.ofRows
private theorem box21109_5_gram18_run32_eq : (box21109_5_gram18_run0.bind (run row21109Orientation.signs 11 0xb096b0769076b084b064905495a3605276216521b460)) = box21109_5_gram18_run32 := by decide +kernel

private theorem box21109_5_gram18_run : box21109_5_gram16_right.bind (run row21109Orientation.signs 43 0xb096b0769076b084b064905495a3605276216521b460964061402130712054103210b7a8b49790879854935495a3a793b0838453b46260526542a7328032827154314231652173215321502121307420712042103210) = box21109_5_gram18_run32 :=
  run_from_eq row21109Orientation.signs 32 11 0xb096b0769076b084b064905495a3605276216521b460964061402130712054103210b7a8b49790879854935495a3a793b0838453b46260526542a7328032827154314231652173215321502121307420712042103210 box21109_5_gram18_run0_eq (box21109_5_gram18_run32_eq)

def box21109_5_gram18 : Tree 12 := .close 43 0xb096b0769076b084b064905495a3605276216521b460964061402130712054103210b7a8b49790879854935495a3a793b0838453b46260526542a7328032827154314231652173215321502121307420712042103210
private theorem box21109_5_gram18_checked : box21109_5_gram18.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box21109_5_gram18_run (by decide +kernel)

def box21109_5_gram16 : Tree 12 := .split 5 0xb2a87532827173207120 1 2 (92887774232686) box21109_5_gram17 box21109_5_gram18
private theorem box21109_5_gram16_checked : box21109_5_gram16.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box21109_5_gram16_run box21109_5_gram16_left_eq box21109_5_gram16_right_eq box21109_5_gram17_checked box21109_5_gram18_checked

def box21109_5_gram12 : Tree 12 := .split 21 0xb3a5b5836140b3a5b5836052b3a5b5836543652163406140b3a5b5836052b3a5b58365436340b3a5b583 0 7 (191190701864055) box21109_5_gram13 box21109_5_gram16
private theorem box21109_5_gram12_checked : box21109_5_gram12.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box21109_5_gram12_run box21109_5_gram12_left_eq box21109_5_gram12_right_eq box21109_5_gram13_checked box21109_5_gram16_checked

def box21109_5_gram10 : Tree 12 := .split 21 0x6052a132652153215021614021304210321092a36543213054103210a253532150212130321021303210 0 7 (175268597427202) box21109_5_gram11 box21109_5_gram12
private theorem box21109_5_gram10_checked : box21109_5_gram10.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box21109_5_gram10_run box21109_5_gram10_left_eq box21109_5_gram10_right_eq box21109_5_gram11_checked box21109_5_gram12_checked

def box21109_5_gram2 : Tree 12 := .split 0 0x0 1 2 (82735117233001) box21109_5_gram3 box21109_5_gram10
private theorem box21109_5_gram2_checked : box21109_5_gram2.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21109_5_gram2_run box21109_5_gram2_left_eq box21109_5_gram2_right_eq box21109_5_gram3_checked box21109_5_gram10_checked

def box21109_5_gram0 : Tree 12 := .split 36 0x8043502121303210b3a57054b583845374532153548150212130321084532153541054324231502121303210b375b573213032107485738584752153904332606340213063103210 0 7 (143424388553496) box21109_5_gram1 box21109_5_gram2
private theorem box21109_5_gram0_checked : box21109_5_gram0.checkToFrom row21109Orientation.signs (fun _ => false) box21109_5_start = true :=
  Tree.checkToFrom_split_eq box21109_5_gram0_run box21109_5_gram0_left_eq box21109_5_gram0_right_eq box21109_5_gram1_checked box21109_5_gram2_checked

def box21109_5 : CoherenceTree 12 := .box box21109_5_gram0

theorem box21109_5_checked : box21109_5.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21109Pattern) (s := row21109Orientation.signs) (cuts := row21109Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21109_5_gram0)
    box21109_5_start_eq box21109_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
