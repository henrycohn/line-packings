module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29286 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29286_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29286Pattern row29286Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box29286_4_start : Option (Grid 12) := box29286_4_startRows.map Grid.ofRows
private theorem box29286_4_start_eq : (some (angleStart row29286Pattern row29286Cuts (208221114021707, 208590549928640))) = box29286_4_start := by decide +kernel

private def box29286_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_4_start.bind (run row29286Orientation.signs 32 0xb1a3ba934091328121303210b3a9a586a18698a391a3ba938163a8537091328121303210b3a9b3a8a586a1866185719491a3ba938163a853328121303210b3a9a586a1866185ba938163a853b3a9b3a8a5865386638532856185ba93856352638163a85386535031719021303210b3a9b3a8a5865386638532856185ba94a583856352638163a8538653a4902130))).map Grid.toRows)
private def box29286_4_gram0_run0 : Option (Grid 12) := box29286_4_gram0_run0Rows.map Grid.ofRows
private theorem box29286_4_gram0_run0_eq : (box29286_4_start.bind (run row29286Orientation.signs 32 0xb1a3ba934091328121303210b3a9a586a18698a391a3ba938163a8537091328121303210b3a9b3a8a586a1866185719491a3ba938163a853328121303210b3a9a586a1866185ba938163a853b3a9b3a8a5865386638532856185ba93856352638163a85386535031719021303210b3a9b3a8a5865386638532856185ba94a583856352638163a8538653a4902130)) = box29286_4_gram0_run0 := by decide +kernel

private def box29286_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_4_gram0_run0.bind (run row29286Orientation.signs 32 0xb1a3ba934091328121303210b3a9a586a18698a391a3ba938163a8537091328121303210b3a9b3a8a586a1866185719491a3ba938163a853328121303210b3a9a586a1866185ba938163a853b3a9))).map Grid.toRows)
private def box29286_4_gram0_run32 : Option (Grid 12) := box29286_4_gram0_run32Rows.map Grid.ofRows
private theorem box29286_4_gram0_run32_eq : (box29286_4_gram0_run0.bind (run row29286Orientation.signs 32 0xb1a3ba934091328121303210b3a9a586a18698a391a3ba938163a8537091328121303210b3a9b3a8a586a1866185719491a3ba938163a853328121303210b3a9a586a1866185ba938163a853b3a9)) = box29286_4_gram0_run32 := by decide +kernel

private def box29286_4_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_4_gram0_run32.bind (run row29286Orientation.signs 7 0xb1a3ba934091328121303210b3a9))).map Grid.toRows)
private def box29286_4_gram0_run64 : Option (Grid 12) := box29286_4_gram0_run64Rows.map Grid.ofRows
private theorem box29286_4_gram0_run64_eq : (box29286_4_gram0_run32.bind (run row29286Orientation.signs 7 0xb1a3ba934091328121303210b3a9)) = box29286_4_gram0_run64 := by decide +kernel

private theorem box29286_4_gram0_run : box29286_4_start.bind (run row29286Orientation.signs 71 0xb1a3ba934091328121303210b3a9a586a18698a391a3ba938163a8537091328121303210b3a9b3a8a586a1866185719491a3ba938163a853328121303210b3a9a586a1866185ba938163a853b3a9b3a8a5865386638532856185ba93856352638163a85386535031719021303210b3a9b3a8a5865386638532856185ba94a583856352638163a8538653a4902130) = box29286_4_gram0_run64 :=
  run_from_eq row29286Orientation.signs 32 39 0xb1a3ba934091328121303210b3a9a586a18698a391a3ba938163a8537091328121303210b3a9b3a8a586a1866185719491a3ba938163a853328121303210b3a9a586a1866185ba938163a853b3a9b3a8a5865386638532856185ba93856352638163a85386535031719021303210b3a9b3a8a5865386638532856185ba94a583856352638163a8538653a4902130 box29286_4_gram0_run0_eq (run_from_eq row29286Orientation.signs 32 7 0xb1a3ba934091328121303210b3a9a586a18698a391a3ba938163a8537091328121303210b3a9b3a8a586a1866185719491a3ba938163a853328121303210b3a9a586a1866185ba938163a853b3a9 box29286_4_gram0_run32_eq (box29286_4_gram0_run64_eq))

private def box29286_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_4_gram0_run64 0 0 1 11 (100252084277779) false).map Grid.toRows)
private def box29286_4_gram0_left : Option (Grid 12) := box29286_4_gram0_leftRows.map Grid.ofRows
private theorem box29286_4_gram0_left_eq : splitChild? row29286Orientation.signs box29286_4_gram0_run64 0 0 1 11 (100252084277779) false = box29286_4_gram0_left := by decide +kernel

private def box29286_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_4_gram0_run64 0 0 1 11 (100252084277779) true).map Grid.toRows)
private def box29286_4_gram0_right : Option (Grid 12) := box29286_4_gram0_rightRows.map Grid.ofRows
private theorem box29286_4_gram0_right_eq : splitChild? row29286Orientation.signs box29286_4_gram0_run64 0 0 1 11 (100252084277779) true = box29286_4_gram0_right := by decide +kernel

private def box29286_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_4_gram0_left.bind (run row29286Orientation.signs 24 0x972171902130921032102197719491a3a1837092928132817190219094709740a18585a3a893908398b1928121303210))).map Grid.toRows)
private def box29286_4_gram1_run0 : Option (Grid 12) := box29286_4_gram1_run0Rows.map Grid.ofRows
private theorem box29286_4_gram1_run0_eq : (box29286_4_gram0_left.bind (run row29286Orientation.signs 24 0x972171902130921032102197719491a3a1837092928132817190219094709740a18585a3a893908398b1928121303210)) = box29286_4_gram1_run0 := by decide +kernel

private theorem box29286_4_gram1_run : box29286_4_gram0_left.bind (run row29286Orientation.signs 24 0x972171902130921032102197719491a3a1837092928132817190219094709740a18585a3a893908398b1928121303210) = box29286_4_gram1_run0 :=
  box29286_4_gram1_run0_eq

def box29286_4_gram1 : Tree 12 := .close 24 0x972171902130921032102197719491a3a1837092928132817190219094709740a18585a3a893908398b1928121303210
private theorem box29286_4_gram1_checked : box29286_4_gram1.checkToFrom row29286Orientation.signs (fun _ => false) box29286_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box29286_4_gram1_run (by decide +kernel)

private def box29286_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_4_gram0_right.bind (run row29286Orientation.signs 6 0x7190a4704091719491a3a1b5))).map Grid.toRows)
private def box29286_4_gram2_run0 : Option (Grid 12) := box29286_4_gram2_run0Rows.map Grid.ofRows
private theorem box29286_4_gram2_run0_eq : (box29286_4_gram0_right.bind (run row29286Orientation.signs 6 0x7190a4704091719491a3a1b5)) = box29286_4_gram2_run0 := by decide +kernel

private theorem box29286_4_gram2_run : box29286_4_gram0_right.bind (run row29286Orientation.signs 6 0x7190a4704091719491a3a1b5) = box29286_4_gram2_run0 :=
  box29286_4_gram2_run0_eq

private def box29286_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_4_gram2_run0 0 0 3 11 (-93306799358945) false).map Grid.toRows)
private def box29286_4_gram2_left : Option (Grid 12) := box29286_4_gram2_leftRows.map Grid.ofRows
private theorem box29286_4_gram2_left_eq : splitChild? row29286Orientation.signs box29286_4_gram2_run0 0 0 3 11 (-93306799358945) false = box29286_4_gram2_left := by decide +kernel

private def box29286_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_4_gram2_run0 0 0 3 11 (-93306799358945) true).map Grid.toRows)
private def box29286_4_gram2_right : Option (Grid 12) := box29286_4_gram2_rightRows.map Grid.ofRows
private theorem box29286_4_gram2_right_eq : splitChild? row29286Orientation.signs box29286_4_gram2_run0 0 0 3 11 (-93306799358945) true = box29286_4_gram2_right := by decide +kernel

private def box29286_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_4_gram2_left.bind (run row29286Orientation.signs 12 0xb0a7b0a4b0a3ba93b051b741a031b3a950a8a1b5b1a3ba93))).map Grid.toRows)
private def box29286_4_gram3_run0 : Option (Grid 12) := box29286_4_gram3_run0Rows.map Grid.ofRows
private theorem box29286_4_gram3_run0_eq : (box29286_4_gram2_left.bind (run row29286Orientation.signs 12 0xb0a7b0a4b0a3ba93b051b741a031b3a950a8a1b5b1a3ba93)) = box29286_4_gram3_run0 := by decide +kernel

private theorem box29286_4_gram3_run : box29286_4_gram2_left.bind (run row29286Orientation.signs 12 0xb0a7b0a4b0a3ba93b051b741a031b3a950a8a1b5b1a3ba93) = box29286_4_gram3_run0 :=
  box29286_4_gram3_run0_eq

def box29286_4_gram3 : Tree 12 := .close 12 0xb0a7b0a4b0a3ba93b051b741a031b3a950a8a1b5b1a3ba93
private theorem box29286_4_gram3_checked : box29286_4_gram3.checkToFrom row29286Orientation.signs (fun _ => false) box29286_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box29286_4_gram3_run (by decide +kernel)

private def box29286_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_4_gram2_right.bind (run row29286Orientation.signs 32 0x90b4b0a4b074ba937092409290727091409192819271a031b7a094a0a4907190a47021303210b3a842a72197b097a1b57194b17491a3a89370924091a28192813281b051a031b7a094a0a49071902190a470b740974050bab0a8a1b598b3b1a391a3ba93709240919281b0512190b3a850a8a586a1b5b1a391a3a8939281a031a1b598b3ba93))).map Grid.toRows)
private def box29286_4_gram4_run0 : Option (Grid 12) := box29286_4_gram4_run0Rows.map Grid.ofRows
private theorem box29286_4_gram4_run0_eq : (box29286_4_gram2_right.bind (run row29286Orientation.signs 32 0x90b4b0a4b074ba937092409290727091409192819271a031b7a094a0a4907190a47021303210b3a842a72197b097a1b57194b17491a3a89370924091a28192813281b051a031b7a094a0a49071902190a470b740974050bab0a8a1b598b3b1a391a3ba93709240919281b0512190b3a850a8a586a1b5b1a391a3a8939281a031a1b598b3ba93)) = box29286_4_gram4_run0 := by decide +kernel

private def box29286_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_4_gram4_run0.bind (run row29286Orientation.signs 32 0x90b4b0a4b074ba937092409290727091409192819271a031b7a094a0a4907190a47021303210b3a842a72197b097a1b57194b17491a3a89370924091a28192813281b051a031))).map Grid.toRows)
private def box29286_4_gram4_run32 : Option (Grid 12) := box29286_4_gram4_run32Rows.map Grid.ofRows
private theorem box29286_4_gram4_run32_eq : (box29286_4_gram4_run0.bind (run row29286Orientation.signs 32 0x90b4b0a4b074ba937092409290727091409192819271a031b7a094a0a4907190a47021303210b3a842a72197b097a1b57194b17491a3a89370924091a28192813281b051a031)) = box29286_4_gram4_run32 := by decide +kernel

private def box29286_4_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_4_gram4_run32.bind (run row29286Orientation.signs 3 0x90b4b0a4b074))).map Grid.toRows)
private def box29286_4_gram4_run64 : Option (Grid 12) := box29286_4_gram4_run64Rows.map Grid.ofRows
private theorem box29286_4_gram4_run64_eq : (box29286_4_gram4_run32.bind (run row29286Orientation.signs 3 0x90b4b0a4b074)) = box29286_4_gram4_run64 := by decide +kernel

private theorem box29286_4_gram4_run : box29286_4_gram2_right.bind (run row29286Orientation.signs 67 0x90b4b0a4b074ba937092409290727091409192819271a031b7a094a0a4907190a47021303210b3a842a72197b097a1b57194b17491a3a89370924091a28192813281b051a031b7a094a0a49071902190a470b740974050bab0a8a1b598b3b1a391a3ba93709240919281b0512190b3a850a8a586a1b5b1a391a3a8939281a031a1b598b3ba93) = box29286_4_gram4_run64 :=
  run_from_eq row29286Orientation.signs 32 35 0x90b4b0a4b074ba937092409290727091409192819271a031b7a094a0a4907190a47021303210b3a842a72197b097a1b57194b17491a3a89370924091a28192813281b051a031b7a094a0a49071902190a470b740974050bab0a8a1b598b3b1a391a3ba93709240919281b0512190b3a850a8a586a1b5b1a391a3a8939281a031a1b598b3ba93 box29286_4_gram4_run0_eq (run_from_eq row29286Orientation.signs 32 3 0x90b4b0a4b074ba937092409290727091409192819271a031b7a094a0a4907190a47021303210b3a842a72197b097a1b57194b17491a3a89370924091a28192813281b051a031 box29286_4_gram4_run32_eq (box29286_4_gram4_run64_eq))

def box29286_4_gram4 : Tree 12 := .close 67 0x90b4b0a4b074ba937092409290727091409192819271a031b7a094a0a4907190a47021303210b3a842a72197b097a1b57194b17491a3a89370924091a28192813281b051a031b7a094a0a49071902190a470b740974050bab0a8a1b598b3b1a391a3ba93709240919281b0512190b3a850a8a586a1b5b1a391a3a8939281a031a1b598b3ba93
private theorem box29286_4_gram4_checked : box29286_4_gram4.checkToFrom row29286Orientation.signs (fun _ => false) box29286_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box29286_4_gram4_run (by decide +kernel)

def box29286_4_gram2 : Tree 12 := .split 6 0x7190a4704091719491a3a1b5 3 11 (-93306799358945) box29286_4_gram3 box29286_4_gram4
private theorem box29286_4_gram2_checked : box29286_4_gram2.checkToFrom row29286Orientation.signs (fun _ => false) box29286_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box29286_4_gram2_run box29286_4_gram2_left_eq box29286_4_gram2_right_eq box29286_4_gram3_checked box29286_4_gram4_checked

def box29286_4_gram0 : Tree 12 := .split 71 0xb1a3ba934091328121303210b3a9a586a18698a391a3ba938163a8537091328121303210b3a9b3a8a586a1866185719491a3ba938163a853328121303210b3a9a586a1866185ba938163a853b3a9b3a8a5865386638532856185ba93856352638163a85386535031719021303210b3a9b3a8a5865386638532856185ba94a583856352638163a8538653a4902130 1 11 (100252084277779) box29286_4_gram1 box29286_4_gram2
private theorem box29286_4_gram0_checked : box29286_4_gram0.checkToFrom row29286Orientation.signs (fun _ => false) box29286_4_start = true :=
  Tree.checkToFrom_split_eq box29286_4_gram0_run box29286_4_gram0_left_eq box29286_4_gram0_right_eq box29286_4_gram1_checked box29286_4_gram2_checked

def box29286_4 : CoherenceTree 12 := .box box29286_4_gram0

theorem box29286_4_checked : box29286_4.withAngles row29286Pattern row29286Orientation.signs row29286Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29286Pattern) (s := row29286Orientation.signs) (cuts := row29286Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box29286_4_gram0)
    box29286_4_start_eq box29286_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
