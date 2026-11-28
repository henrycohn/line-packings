module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box02.Bounds

/-! # Gram checks for row 27758 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_2_gram1_run : box27758_2_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram0_left

private def box27758_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram0_left 0 0 1 9 (125560671960009) false).map Grid.toRows)
private def box27758_2_gram1_left : Option (Grid 12) := box27758_2_gram1_leftRows.map Grid.ofRows
private theorem box27758_2_gram1_left_eq : splitChild? row27758Orientation.signs box27758_2_gram0_left 0 0 1 9 (125560671960009) false = box27758_2_gram1_left := by decide +kernel

private def box27758_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram0_left 0 0 1 9 (125560671960009) true).map Grid.toRows)
private def box27758_2_gram1_right : Option (Grid 12) := box27758_2_gram1_rightRows.map Grid.ofRows
private theorem box27758_2_gram1_right_eq : splitChild? row27758Orientation.signs box27758_2_gram0_left 0 0 1 9 (125560671960009) true = box27758_2_gram1_right := by decide +kernel

private def box27758_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram1_left.bind (run row27758Orientation.signs 15 0x607270547062759060949053706295406094905395407694905350919741))).map Grid.toRows)
private def box27758_2_gram2_run0 : Option (Grid 12) := box27758_2_gram2_run0Rows.map Grid.ofRows
private theorem box27758_2_gram2_run0_eq : (box27758_2_gram1_left.bind (run row27758Orientation.signs 15 0x607270547062759060949053706295406094905395407694905350919741)) = box27758_2_gram2_run0 := by decide +kernel

private theorem box27758_2_gram2_run : box27758_2_gram1_left.bind (run row27758Orientation.signs 15 0x607270547062759060949053706295406094905395407694905350919741) = box27758_2_gram2_run0 :=
  box27758_2_gram2_run0_eq

private def box27758_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram2_run0 0 0 4 6 (-158793572483719) false).map Grid.toRows)
private def box27758_2_gram2_left : Option (Grid 12) := box27758_2_gram2_leftRows.map Grid.ofRows
private theorem box27758_2_gram2_left_eq : splitChild? row27758Orientation.signs box27758_2_gram2_run0 0 0 4 6 (-158793572483719) false = box27758_2_gram2_left := by decide +kernel

private def box27758_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram2_run0 0 0 4 6 (-158793572483719) true).map Grid.toRows)
private def box27758_2_gram2_right : Option (Grid 12) := box27758_2_gram2_rightRows.map Grid.ofRows
private theorem box27758_2_gram2_right_eq : splitChild? row27758Orientation.signs box27758_2_gram2_run0 0 0 4 6 (-158793572483719) true = box27758_2_gram2_right := by decide +kernel

private def box27758_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram2_left.bind (run row27758Orientation.signs 5 0x70627620609576946594))).map Grid.toRows)
private def box27758_2_gram3_run0 : Option (Grid 12) := box27758_2_gram3_run0Rows.map Grid.ofRows
private theorem box27758_2_gram3_run0_eq : (box27758_2_gram2_left.bind (run row27758Orientation.signs 5 0x70627620609576946594)) = box27758_2_gram3_run0 := by decide +kernel

private theorem box27758_2_gram3_run : box27758_2_gram2_left.bind (run row27758Orientation.signs 5 0x70627620609576946594) = box27758_2_gram3_run0 :=
  box27758_2_gram3_run0_eq

def box27758_2_gram3 : Tree 12 := .close 5 0x70627620609576946594
private theorem box27758_2_gram3_checked : box27758_2_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram3_run (by decide +kernel)

private def box27758_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram2_right.bind (run row27758Orientation.signs 11 0x97109174715470547062759097407694609497647620))).map Grid.toRows)
private def box27758_2_gram4_run0 : Option (Grid 12) := box27758_2_gram4_run0Rows.map Grid.ofRows
private theorem box27758_2_gram4_run0_eq : (box27758_2_gram2_right.bind (run row27758Orientation.signs 11 0x97109174715470547062759097407694609497647620)) = box27758_2_gram4_run0 := by decide +kernel

private theorem box27758_2_gram4_run : box27758_2_gram2_right.bind (run row27758Orientation.signs 11 0x97109174715470547062759097407694609497647620) = box27758_2_gram4_run0 :=
  box27758_2_gram4_run0_eq

def box27758_2_gram4 : Tree 12 := .close 11 0x97109174715470547062759097407694609497647620
private theorem box27758_2_gram4_checked : box27758_2_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram4_run (by decide +kernel)

def box27758_2_gram2 : Tree 12 := .split 15 0x607270547062759060949053706295406094905395407694905350919741 4 6 (-158793572483719) box27758_2_gram3 box27758_2_gram4
private theorem box27758_2_gram2_checked : box27758_2_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram2_run box27758_2_gram2_left_eq box27758_2_gram2_right_eq box27758_2_gram3_checked box27758_2_gram4_checked

private theorem box27758_2_gram5_run : box27758_2_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram1_right

private def box27758_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram1_right 0 0 4 6 (-158793572483719) false).map Grid.toRows)
private def box27758_2_gram5_left : Option (Grid 12) := box27758_2_gram5_leftRows.map Grid.ofRows
private theorem box27758_2_gram5_left_eq : splitChild? row27758Orientation.signs box27758_2_gram1_right 0 0 4 6 (-158793572483719) false = box27758_2_gram5_left := by decide +kernel

private def box27758_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram1_right 0 0 4 6 (-158793572483719) true).map Grid.toRows)
private def box27758_2_gram5_right : Option (Grid 12) := box27758_2_gram5_rightRows.map Grid.ofRows
private theorem box27758_2_gram5_right_eq : splitChild? row27758Orientation.signs box27758_2_gram1_right 0 0 4 6 (-158793572483719) true = box27758_2_gram5_right := by decide +kernel

private def box27758_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram5_left.bind (run row27758Orientation.signs 5 0xb1a5a165769465946194))).map Grid.toRows)
private def box27758_2_gram6_run0 : Option (Grid 12) := box27758_2_gram6_run0Rows.map Grid.ofRows
private theorem box27758_2_gram6_run0_eq : (box27758_2_gram5_left.bind (run row27758Orientation.signs 5 0xb1a5a165769465946194)) = box27758_2_gram6_run0 := by decide +kernel

private theorem box27758_2_gram6_run : box27758_2_gram5_left.bind (run row27758Orientation.signs 5 0xb1a5a165769465946194) = box27758_2_gram6_run0 :=
  box27758_2_gram6_run0_eq

private def box27758_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram6_run0 0 0 1 9 (165228431409660) false).map Grid.toRows)
private def box27758_2_gram6_left : Option (Grid 12) := box27758_2_gram6_leftRows.map Grid.ofRows
private theorem box27758_2_gram6_left_eq : splitChild? row27758Orientation.signs box27758_2_gram6_run0 0 0 1 9 (165228431409660) false = box27758_2_gram6_left := by decide +kernel

private def box27758_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram6_run0 0 0 1 9 (165228431409660) true).map Grid.toRows)
private def box27758_2_gram6_right : Option (Grid 12) := box27758_2_gram6_rightRows.map Grid.ofRows
private theorem box27758_2_gram6_right_eq : splitChild? row27758Orientation.signs box27758_2_gram6_run0 0 0 1 9 (165228431409660) true = box27758_2_gram6_right := by decide +kernel

private def box27758_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram6_left.bind (run row27758Orientation.signs 13 0x85bab563b6715361a84185416395a46565946194b18481939541))).map Grid.toRows)
private def box27758_2_gram7_run0 : Option (Grid 12) := box27758_2_gram7_run0Rows.map Grid.ofRows
private theorem box27758_2_gram7_run0_eq : (box27758_2_gram6_left.bind (run row27758Orientation.signs 13 0x85bab563b6715361a84185416395a46565946194b18481939541)) = box27758_2_gram7_run0 := by decide +kernel

private theorem box27758_2_gram7_run : box27758_2_gram6_left.bind (run row27758Orientation.signs 13 0x85bab563b6715361a84185416395a46565946194b18481939541) = box27758_2_gram7_run0 :=
  box27758_2_gram7_run0_eq

def box27758_2_gram7 : Tree 12 := .close 13 0x85bab563b6715361a84185416395a46565946194b18481939541
private theorem box27758_2_gram7_checked : box27758_2_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram7_run (by decide +kernel)

private def box27758_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram6_right.bind (run row27758Orientation.signs 25 0x85bab563b6715361854184906120b1a5b1a46094a1844081a84180318490a465a16565946194819380938043439195419031))).map Grid.toRows)
private def box27758_2_gram8_run0 : Option (Grid 12) := box27758_2_gram8_run0Rows.map Grid.ofRows
private theorem box27758_2_gram8_run0_eq : (box27758_2_gram6_right.bind (run row27758Orientation.signs 25 0x85bab563b6715361854184906120b1a5b1a46094a1844081a84180318490a465a16565946194819380938043439195419031)) = box27758_2_gram8_run0 := by decide +kernel

private theorem box27758_2_gram8_run : box27758_2_gram6_right.bind (run row27758Orientation.signs 25 0x85bab563b6715361854184906120b1a5b1a46094a1844081a84180318490a465a16565946194819380938043439195419031) = box27758_2_gram8_run0 :=
  box27758_2_gram8_run0_eq

def box27758_2_gram8 : Tree 12 := .close 25 0x85bab563b6715361854184906120b1a5b1a46094a1844081a84180318490a465a16565946194819380938043439195419031
private theorem box27758_2_gram8_checked : box27758_2_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram8_run (by decide +kernel)

def box27758_2_gram6 : Tree 12 := .split 5 0xb1a5a165769465946194 1 9 (165228431409660) box27758_2_gram7 box27758_2_gram8
private theorem box27758_2_gram6_checked : box27758_2_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram6_run box27758_2_gram6_left_eq box27758_2_gram6_right_eq box27758_2_gram7_checked box27758_2_gram8_checked

private theorem box27758_2_gram9_run : box27758_2_gram5_right.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram5_right :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram5_right

private def box27758_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram5_right 0 0 1 9 (165228431409660) false).map Grid.toRows)
private def box27758_2_gram9_left : Option (Grid 12) := box27758_2_gram9_leftRows.map Grid.ofRows
private theorem box27758_2_gram9_left_eq : splitChild? row27758Orientation.signs box27758_2_gram5_right 0 0 1 9 (165228431409660) false = box27758_2_gram9_left := by decide +kernel

private def box27758_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram5_right 0 0 1 9 (165228431409660) true).map Grid.toRows)
private def box27758_2_gram9_right : Option (Grid 12) := box27758_2_gram9_rightRows.map Grid.ofRows
private theorem box27758_2_gram9_right_eq : splitChild? row27758Orientation.signs box27758_2_gram5_right 0 0 1 9 (165228431409660) true = box27758_2_gram9_right := by decide +kernel

private def box27758_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram9_left.bind (run row27758Orientation.signs 11 0x40314381708187416194609481938043439180919031))).map Grid.toRows)
private def box27758_2_gram10_run0 : Option (Grid 12) := box27758_2_gram10_run0Rows.map Grid.ofRows
private theorem box27758_2_gram10_run0_eq : (box27758_2_gram9_left.bind (run row27758Orientation.signs 11 0x40314381708187416194609481938043439180919031)) = box27758_2_gram10_run0 := by decide +kernel

private theorem box27758_2_gram10_run : box27758_2_gram9_left.bind (run row27758Orientation.signs 11 0x40314381708187416194609481938043439180919031) = box27758_2_gram10_run0 :=
  box27758_2_gram10_run0_eq

private def box27758_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram10_run0 0 0 4 6 (-135742263295923) false).map Grid.toRows)
private def box27758_2_gram10_left : Option (Grid 12) := box27758_2_gram10_leftRows.map Grid.ofRows
private theorem box27758_2_gram10_left_eq : splitChild? row27758Orientation.signs box27758_2_gram10_run0 0 0 4 6 (-135742263295923) false = box27758_2_gram10_left := by decide +kernel

private def box27758_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram10_run0 0 0 4 6 (-135742263295923) true).map Grid.toRows)
private def box27758_2_gram10_right : Option (Grid 12) := box27758_2_gram10_rightRows.map Grid.ofRows
private theorem box27758_2_gram10_right_eq : splitChild? row27758Orientation.signs box27758_2_gram10_run0 0 0 4 6 (-135742263295923) true = box27758_2_gram10_right := by decide +kernel

private def box27758_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram10_left.bind (run row27758Orientation.signs 15 0x976161707160761060727062764197407620619460949764607270627641))).map Grid.toRows)
private def box27758_2_gram11_run0 : Option (Grid 12) := box27758_2_gram11_run0Rows.map Grid.ofRows
private theorem box27758_2_gram11_run0_eq : (box27758_2_gram10_left.bind (run row27758Orientation.signs 15 0x976161707160761060727062764197407620619460949764607270627641)) = box27758_2_gram11_run0 := by decide +kernel

private theorem box27758_2_gram11_run : box27758_2_gram10_left.bind (run row27758Orientation.signs 15 0x976161707160761060727062764197407620619460949764607270627641) = box27758_2_gram11_run0 :=
  box27758_2_gram11_run0_eq

def box27758_2_gram11 : Tree 12 := .close 15 0x976161707160761060727062764197407620619460949764607270627641
private theorem box27758_2_gram11_checked : box27758_2_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram11_run (by decide +kernel)

private theorem box27758_2_gram12_run : box27758_2_gram10_right.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram10_right :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram10_right

private def box27758_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram10_right 0 0 1 9 (145394551684834) false).map Grid.toRows)
private def box27758_2_gram12_left : Option (Grid 12) := box27758_2_gram12_leftRows.map Grid.ofRows
private theorem box27758_2_gram12_left_eq : splitChild? row27758Orientation.signs box27758_2_gram10_right 0 0 1 9 (145394551684834) false = box27758_2_gram12_left := by decide +kernel

private def box27758_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram10_right 0 0 1 9 (145394551684834) true).map Grid.toRows)
private def box27758_2_gram12_right : Option (Grid 12) := box27758_2_gram12_rightRows.map Grid.ofRows
private theorem box27758_2_gram12_right_eq : splitChild? row27758Orientation.signs box27758_2_gram10_right 0 0 1 9 (145394551684834) true = box27758_2_gram12_right := by decide +kernel

private def box27758_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram12_left.bind (run row27758Orientation.signs 10 0x4096609460727081764161948193804343919031))).map Grid.toRows)
private def box27758_2_gram13_run0 : Option (Grid 12) := box27758_2_gram13_run0Rows.map Grid.ofRows
private theorem box27758_2_gram13_run0_eq : (box27758_2_gram12_left.bind (run row27758Orientation.signs 10 0x4096609460727081764161948193804343919031)) = box27758_2_gram13_run0 := by decide +kernel

private theorem box27758_2_gram13_run : box27758_2_gram12_left.bind (run row27758Orientation.signs 10 0x4096609460727081764161948193804343919031) = box27758_2_gram13_run0 :=
  box27758_2_gram13_run0_eq

def box27758_2_gram13 : Tree 12 := .close 10 0x4096609460727081764161948193804343919031
private theorem box27758_2_gram13_checked : box27758_2_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram13_run (by decide +kernel)

private def box27758_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram12_right.bind (run row27758Orientation.signs 32 0xb182b152b53252813281b27182718261526132615341b180218085bab398b287b0955274b593b193b18342815081827187618261b980823021307620321085bab398a895b984b5847584326185418490b48021606094b083864365435043b072706243817081408187415341803184906194609481938043439195419031))).map Grid.toRows)
private def box27758_2_gram14_run0 : Option (Grid 12) := box27758_2_gram14_run0Rows.map Grid.ofRows
private theorem box27758_2_gram14_run0_eq : (box27758_2_gram12_right.bind (run row27758Orientation.signs 32 0xb182b152b53252813281b27182718261526132615341b180218085bab398b287b0955274b593b193b18342815081827187618261b980823021307620321085bab398a895b984b5847584326185418490b48021606094b083864365435043b072706243817081408187415341803184906194609481938043439195419031)) = box27758_2_gram14_run0 := by decide +kernel

private def box27758_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram14_run0.bind (run row27758Orientation.signs 31 0xb182b152b53252813281b27182718261526132615341b180218085bab398b287b0955274b593b193b18342815081827187618261b9808230213076203210))).map Grid.toRows)
private def box27758_2_gram14_run32 : Option (Grid 12) := box27758_2_gram14_run32Rows.map Grid.ofRows
private theorem box27758_2_gram14_run32_eq : (box27758_2_gram14_run0.bind (run row27758Orientation.signs 31 0xb182b152b53252813281b27182718261526132615341b180218085bab398b287b0955274b593b193b18342815081827187618261b9808230213076203210)) = box27758_2_gram14_run32 := by decide +kernel

private theorem box27758_2_gram14_run : box27758_2_gram12_right.bind (run row27758Orientation.signs 63 0xb182b152b53252813281b27182718261526132615341b180218085bab398b287b0955274b593b193b18342815081827187618261b980823021307620321085bab398a895b984b5847584326185418490b48021606094b083864365435043b072706243817081408187415341803184906194609481938043439195419031) = box27758_2_gram14_run32 :=
  run_from_eq row27758Orientation.signs 32 31 0xb182b152b53252813281b27182718261526132615341b180218085bab398b287b0955274b593b193b18342815081827187618261b980823021307620321085bab398a895b984b5847584326185418490b48021606094b083864365435043b072706243817081408187415341803184906194609481938043439195419031 box27758_2_gram14_run0_eq (box27758_2_gram14_run32_eq)

def box27758_2_gram14 : Tree 12 := .close 63 0xb182b152b53252813281b27182718261526132615341b180218085bab398b287b0955274b593b193b18342815081827187618261b980823021307620321085bab398a895b984b5847584326185418490b48021606094b083864365435043b072706243817081408187415341803184906194609481938043439195419031
private theorem box27758_2_gram14_checked : box27758_2_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram14_run (by decide +kernel)

def box27758_2_gram12 : Tree 12 := .split 0 0x0 1 9 (145394551684834) box27758_2_gram13 box27758_2_gram14
private theorem box27758_2_gram12_checked : box27758_2_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram12_run box27758_2_gram12_left_eq box27758_2_gram12_right_eq box27758_2_gram13_checked box27758_2_gram14_checked

def box27758_2_gram10 : Tree 12 := .split 11 0x40314381708187416194609481938043439180919031 4 6 (-135742263295923) box27758_2_gram11 box27758_2_gram12
private theorem box27758_2_gram10_checked : box27758_2_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram10_run box27758_2_gram10_left_eq box27758_2_gram10_right_eq box27758_2_gram11_checked box27758_2_gram12_checked

private def box27758_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram9_right.bind (run row27758Orientation.signs 15 0xb072854170418490408184907380b0838643874180318193439180919031))).map Grid.toRows)
private def box27758_2_gram15_run0 : Option (Grid 12) := box27758_2_gram15_run0Rows.map Grid.ofRows
private theorem box27758_2_gram15_run0_eq : (box27758_2_gram9_right.bind (run row27758Orientation.signs 15 0xb072854170418490408184907380b0838643874180318193439180919031)) = box27758_2_gram15_run0 := by decide +kernel

private theorem box27758_2_gram15_run : box27758_2_gram9_right.bind (run row27758Orientation.signs 15 0xb072854170418490408184907380b0838643874180318193439180919031) = box27758_2_gram15_run0 :=
  box27758_2_gram15_run0_eq

private def box27758_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram15_run0 0 0 4 6 (-135742263295923) false).map Grid.toRows)
private def box27758_2_gram15_left : Option (Grid 12) := box27758_2_gram15_leftRows.map Grid.ofRows
private theorem box27758_2_gram15_left_eq : splitChild? row27758Orientation.signs box27758_2_gram15_run0 0 0 4 6 (-135742263295923) false = box27758_2_gram15_left := by decide +kernel

private def box27758_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram15_run0 0 0 4 6 (-135742263295923) true).map Grid.toRows)
private def box27758_2_gram15_right : Option (Grid 12) := box27758_2_gram15_rightRows.map Grid.ofRows
private theorem box27758_2_gram15_right_eq : splitChild? row27758Orientation.signs box27758_2_gram15_run0 0 0 4 6 (-135742263295923) true = box27758_2_gram15_right := by decide +kernel

private def box27758_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram15_left.bind (run row27758Orientation.signs 32 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085bab3986597b287b9845274617497647164b532428153615261326165418231a8217621b48021303210b398b287a165b98452746174b073428182717361a261826132617621b48021303210758432618270874021303210a16570623261654121606120769461946094))).map Grid.toRows)
private def box27758_2_gram16_run0 : Option (Grid 12) := box27758_2_gram16_run0Rows.map Grid.ofRows
private theorem box27758_2_gram16_run0_eq : (box27758_2_gram15_left.bind (run row27758Orientation.signs 32 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085bab3986597b287b9845274617497647164b532428153615261326165418231a8217621b48021303210b398b287a165b98452746174b073428182717361a261826132617621b48021303210758432618270874021303210a16570623261654121606120769461946094)) = box27758_2_gram16_run0 := by decide +kernel

private def box27758_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram16_run0.bind (run row27758Orientation.signs 32 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085bab3986597b287b9845274617497647164b532428153615261326165418231a8217621b48021303210))).map Grid.toRows)
private def box27758_2_gram16_run32 : Option (Grid 12) := box27758_2_gram16_run32Rows.map Grid.ofRows
private theorem box27758_2_gram16_run32_eq : (box27758_2_gram16_run0.bind (run row27758Orientation.signs 32 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085bab3986597b287b9845274617497647164b532428153615261326165418231a8217621b48021303210)) = box27758_2_gram16_run32 := by decide +kernel

private def box27758_2_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram16_run32.bind (run row27758Orientation.signs 6 0x32b7b2855274b352b5324281))).map Grid.toRows)
private def box27758_2_gram16_run64 : Option (Grid 12) := box27758_2_gram16_run64Rows.map Grid.ofRows
private theorem box27758_2_gram16_run64_eq : (box27758_2_gram16_run32.bind (run row27758Orientation.signs 6 0x32b7b2855274b352b5324281)) = box27758_2_gram16_run64 := by decide +kernel

private theorem box27758_2_gram16_run : box27758_2_gram15_left.bind (run row27758Orientation.signs 70 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085bab3986597b287b9845274617497647164b532428153615261326165418231a8217621b48021303210b398b287a165b98452746174b073428182717361a261826132617621b48021303210758432618270874021303210a16570623261654121606120769461946094) = box27758_2_gram16_run64 :=
  run_from_eq row27758Orientation.signs 32 38 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085bab3986597b287b9845274617497647164b532428153615261326165418231a8217621b48021303210b398b287a165b98452746174b073428182717361a261826132617621b48021303210758432618270874021303210a16570623261654121606120769461946094 box27758_2_gram16_run0_eq (run_from_eq row27758Orientation.signs 32 6 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085bab3986597b287b9845274617497647164b532428153615261326165418231a8217621b48021303210 box27758_2_gram16_run32_eq (box27758_2_gram16_run64_eq))

def box27758_2_gram16 : Tree 12 := .close 70 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085bab3986597b287b9845274617497647164b532428153615261326165418231a8217621b48021303210b398b287a165b98452746174b073428182717361a261826132617621b48021303210758432618270874021303210a16570623261654121606120769461946094
private theorem box27758_2_gram16_checked : box27758_2_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram16_run (by decide +kernel)

private def box27758_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram15_right.bind (run row27758Orientation.signs 6 0xb0837062b3986094b984b480))).map Grid.toRows)
private def box27758_2_gram17_run0 : Option (Grid 12) := box27758_2_gram17_run0Rows.map Grid.ofRows
private theorem box27758_2_gram17_run0_eq : (box27758_2_gram15_right.bind (run row27758Orientation.signs 6 0xb0837062b3986094b984b480)) = box27758_2_gram17_run0 := by decide +kernel

private theorem box27758_2_gram17_run : box27758_2_gram15_right.bind (run row27758Orientation.signs 6 0xb0837062b3986094b984b480) = box27758_2_gram17_run0 :=
  box27758_2_gram17_run0_eq

private def box27758_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram17_run0 0 0 1 9 (185062311134486) false).map Grid.toRows)
private def box27758_2_gram17_left : Option (Grid 12) := box27758_2_gram17_leftRows.map Grid.ofRows
private theorem box27758_2_gram17_left_eq : splitChild? row27758Orientation.signs box27758_2_gram17_run0 0 0 1 9 (185062311134486) false = box27758_2_gram17_left := by decide +kernel

private def box27758_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram17_run0 0 0 1 9 (185062311134486) true).map Grid.toRows)
private def box27758_2_gram17_right : Option (Grid 12) := box27758_2_gram17_rightRows.map Grid.ofRows
private theorem box27758_2_gram17_right_eq : splitChild? row27758Orientation.signs box27758_2_gram17_run0 0 0 1 9 (185062311134486) true = box27758_2_gram17_right := by decide +kernel

private def box27758_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram17_left.bind (run row27758Orientation.signs 32 0xb18661b5b6a5b1a5a1656174b593b983b6536543b582b182a182b352b6718671b2718271a261826152613261534176212180321085bab398a165b184b2745274b154b59365434381428182718761826153418490b980b4808230213076203210b398a89575946094b9849764b0838643b072438170814081326187418541803176218490b48021607620619460948193809395419031))).map Grid.toRows)
private def box27758_2_gram18_run0 : Option (Grid 12) := box27758_2_gram18_run0Rows.map Grid.ofRows
private theorem box27758_2_gram18_run0_eq : (box27758_2_gram17_left.bind (run row27758Orientation.signs 32 0xb18661b5b6a5b1a5a1656174b593b983b6536543b582b182a182b352b6718671b2718271a261826152613261534176212180321085bab398a165b184b2745274b154b59365434381428182718761826153418490b980b4808230213076203210b398a89575946094b9849764b0838643b072438170814081326187418541803176218490b48021607620619460948193809395419031)) = box27758_2_gram18_run0 := by decide +kernel

private def box27758_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram18_run0.bind (run row27758Orientation.signs 32 0xb18661b5b6a5b1a5a1656174b593b983b6536543b582b182a182b352b6718671b2718271a261826152613261534176212180321085bab398a165b184b2745274b154b59365434381428182718761826153418490b980))).map Grid.toRows)
private def box27758_2_gram18_run32 : Option (Grid 12) := box27758_2_gram18_run32Rows.map Grid.ofRows
private theorem box27758_2_gram18_run32_eq : (box27758_2_gram18_run0.bind (run row27758Orientation.signs 32 0xb18661b5b6a5b1a5a1656174b593b983b6536543b582b182a182b352b6718671b2718271a261826152613261534176212180321085bab398a165b184b2745274b154b59365434381428182718761826153418490b980)) = box27758_2_gram18_run32 := by decide +kernel

private def box27758_2_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram18_run32.bind (run row27758Orientation.signs 11 0xb18661b5b6a5b1a5a1656174b593b983b6536543b582))).map Grid.toRows)
private def box27758_2_gram18_run64 : Option (Grid 12) := box27758_2_gram18_run64Rows.map Grid.ofRows
private theorem box27758_2_gram18_run64_eq : (box27758_2_gram18_run32.bind (run row27758Orientation.signs 11 0xb18661b5b6a5b1a5a1656174b593b983b6536543b582)) = box27758_2_gram18_run64 := by decide +kernel

private theorem box27758_2_gram18_run : box27758_2_gram17_left.bind (run row27758Orientation.signs 75 0xb18661b5b6a5b1a5a1656174b593b983b6536543b582b182a182b352b6718671b2718271a261826152613261534176212180321085bab398a165b184b2745274b154b59365434381428182718761826153418490b980b4808230213076203210b398a89575946094b9849764b0838643b072438170814081326187418541803176218490b48021607620619460948193809395419031) = box27758_2_gram18_run64 :=
  run_from_eq row27758Orientation.signs 32 43 0xb18661b5b6a5b1a5a1656174b593b983b6536543b582b182a182b352b6718671b2718271a261826152613261534176212180321085bab398a165b184b2745274b154b59365434381428182718761826153418490b980b4808230213076203210b398a89575946094b9849764b0838643b072438170814081326187418541803176218490b48021607620619460948193809395419031 box27758_2_gram18_run0_eq (run_from_eq row27758Orientation.signs 32 11 0xb18661b5b6a5b1a5a1656174b593b983b6536543b582b182a182b352b6718671b2718271a261826152613261534176212180321085bab398a165b184b2745274b154b59365434381428182718761826153418490b980 box27758_2_gram18_run32_eq (box27758_2_gram18_run64_eq))

def box27758_2_gram18 : Tree 12 := .close 75 0xb18661b5b6a5b1a5a1656174b593b983b6536543b582b182a182b352b6718671b2718271a261826152613261534176212180321085bab398a165b184b2745274b154b59365434381428182718761826153418490b980b4808230213076203210b398a89575946094b9849764b0838643b072438170814081326187418541803176218490b48021607620619460948193809395419031
private theorem box27758_2_gram18_checked : box27758_2_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram18_run (by decide +kernel)

private def box27758_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram17_right.bind (run row27758Orientation.signs 21 0x85bab59385415341b980b398b984b0834381a84180318490b480a465a165659461948193809395419031))).map Grid.toRows)
private def box27758_2_gram19_run0 : Option (Grid 12) := box27758_2_gram19_run0Rows.map Grid.ofRows
private theorem box27758_2_gram19_run0_eq : (box27758_2_gram17_right.bind (run row27758Orientation.signs 21 0x85bab59385415341b980b398b984b0834381a84180318490b480a465a165659461948193809395419031)) = box27758_2_gram19_run0 := by decide +kernel

private theorem box27758_2_gram19_run : box27758_2_gram17_right.bind (run row27758Orientation.signs 21 0x85bab59385415341b980b398b984b0834381a84180318490b480a465a165659461948193809395419031) = box27758_2_gram19_run0 :=
  box27758_2_gram19_run0_eq

def box27758_2_gram19 : Tree 12 := .close 21 0x85bab59385415341b980b398b984b0834381a84180318490b480a465a165659461948193809395419031
private theorem box27758_2_gram19_checked : box27758_2_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram19_run (by decide +kernel)

def box27758_2_gram17 : Tree 12 := .split 6 0xb0837062b3986094b984b480 1 9 (185062311134486) box27758_2_gram18 box27758_2_gram19
private theorem box27758_2_gram17_checked : box27758_2_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram17_run box27758_2_gram17_left_eq box27758_2_gram17_right_eq box27758_2_gram18_checked box27758_2_gram19_checked

def box27758_2_gram15 : Tree 12 := .split 15 0xb072854170418490408184907380b0838643874180318193439180919031 4 6 (-135742263295923) box27758_2_gram16 box27758_2_gram17
private theorem box27758_2_gram15_checked : box27758_2_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram15_run box27758_2_gram15_left_eq box27758_2_gram15_right_eq box27758_2_gram16_checked box27758_2_gram17_checked

def box27758_2_gram9 : Tree 12 := .split 0 0x0 1 9 (165228431409660) box27758_2_gram10 box27758_2_gram15
private theorem box27758_2_gram9_checked : box27758_2_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram9_run box27758_2_gram9_left_eq box27758_2_gram9_right_eq box27758_2_gram10_checked box27758_2_gram15_checked

def box27758_2_gram5 : Tree 12 := .split 0 0x0 4 6 (-158793572483719) box27758_2_gram6 box27758_2_gram9
private theorem box27758_2_gram5_checked : box27758_2_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram5_run box27758_2_gram5_left_eq box27758_2_gram5_right_eq box27758_2_gram6_checked box27758_2_gram9_checked

def box27758_2_gram1 : Tree 12 := .split 0 0x0 1 9 (125560671960009) box27758_2_gram2 box27758_2_gram5
theorem box27758_2_gram1_checked : box27758_2_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram1_run box27758_2_gram1_left_eq box27758_2_gram1_right_eq box27758_2_gram2_checked box27758_2_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
