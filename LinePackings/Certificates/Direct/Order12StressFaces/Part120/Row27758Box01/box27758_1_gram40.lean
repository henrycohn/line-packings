module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01.Bounds

/-! # Gram checks for row 27758 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_1_gram40_run : box27758_1_gram18_right.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram18_right :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram18_right

private def box27758_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram18_right 0 0 4 6 (-65744366799136) false).map Grid.toRows)
private def box27758_1_gram40_left : Option (Grid 12) := box27758_1_gram40_leftRows.map Grid.ofRows
private theorem box27758_1_gram40_left_eq : splitChild? row27758Orientation.signs box27758_1_gram18_right 0 0 4 6 (-65744366799136) false = box27758_1_gram40_left := by decide +kernel

private def box27758_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram18_right 0 0 4 6 (-65744366799136) true).map Grid.toRows)
private def box27758_1_gram40_right : Option (Grid 12) := box27758_1_gram40_rightRows.map Grid.ofRows
private theorem box27758_1_gram40_right_eq : splitChild? row27758Orientation.signs box27758_1_gram18_right 0 0 4 6 (-65744366799136) true = box27758_1_gram40_right := by decide +kernel

private theorem box27758_1_gram41_run : box27758_1_gram40_left.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram40_left :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram40_left

private def box27758_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram40_left 0 0 1 9 (164728064296339) false).map Grid.toRows)
private def box27758_1_gram41_left : Option (Grid 12) := box27758_1_gram41_leftRows.map Grid.ofRows
private theorem box27758_1_gram41_left_eq : splitChild? row27758Orientation.signs box27758_1_gram40_left 0 0 1 9 (164728064296339) false = box27758_1_gram41_left := by decide +kernel

private def box27758_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram40_left 0 0 1 9 (164728064296339) true).map Grid.toRows)
private def box27758_1_gram41_right : Option (Grid 12) := box27758_1_gram41_rightRows.map Grid.ofRows
private theorem box27758_1_gram41_right_eq : splitChild? row27758Orientation.signs box27758_1_gram40_left 0 0 1 9 (164728064296339) true = box27758_1_gram41_right := by decide +kernel

private def box27758_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram41_left.bind (run row27758Orientation.signs 4 0x4031438181934391))).map Grid.toRows)
private def box27758_1_gram42_run0 : Option (Grid 12) := box27758_1_gram42_run0Rows.map Grid.ofRows
private theorem box27758_1_gram42_run0_eq : (box27758_1_gram41_left.bind (run row27758Orientation.signs 4 0x4031438181934391)) = box27758_1_gram42_run0 := by decide +kernel

private theorem box27758_1_gram42_run : box27758_1_gram41_left.bind (run row27758Orientation.signs 4 0x4031438181934391) = box27758_1_gram42_run0 :=
  box27758_1_gram42_run0_eq

private def box27758_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram42_run0 0 0 4 6 (-88874764824677) false).map Grid.toRows)
private def box27758_1_gram42_left : Option (Grid 12) := box27758_1_gram42_leftRows.map Grid.ofRows
private theorem box27758_1_gram42_left_eq : splitChild? row27758Orientation.signs box27758_1_gram42_run0 0 0 4 6 (-88874764824677) false = box27758_1_gram42_left := by decide +kernel

private def box27758_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram42_run0 0 0 4 6 (-88874764824677) true).map Grid.toRows)
private def box27758_1_gram42_right : Option (Grid 12) := box27758_1_gram42_rightRows.map Grid.ofRows
private theorem box27758_1_gram42_right_eq : splitChild? row27758Orientation.signs box27758_1_gram42_run0 0 0 4 6 (-88874764824677) true = box27758_1_gram42_right := by decide +kernel

private theorem box27758_1_gram43_run : box27758_1_gram42_left.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram42_left :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram42_left

private def box27758_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram42_left 0 0 1 9 (144828718968319) false).map Grid.toRows)
private def box27758_1_gram43_left : Option (Grid 12) := box27758_1_gram43_leftRows.map Grid.ofRows
private theorem box27758_1_gram43_left_eq : splitChild? row27758Orientation.signs box27758_1_gram42_left 0 0 1 9 (144828718968319) false = box27758_1_gram43_left := by decide +kernel

private def box27758_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram42_left 0 0 1 9 (144828718968319) true).map Grid.toRows)
private def box27758_1_gram43_right : Option (Grid 12) := box27758_1_gram43_rightRows.map Grid.ofRows
private theorem box27758_1_gram43_right_eq : splitChild? row27758Orientation.signs box27758_1_gram42_left 0 0 1 9 (144828718968319) true = box27758_1_gram43_right := by decide +kernel

private def box27758_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram43_left.bind (run row27758Orientation.signs 32 0x719482618296925352749764762184904260216032107594719460949764526153414031762121607620609486438043438170818741803140316594619481934391809195419031))).map Grid.toRows)
private def box27758_1_gram44_run0 : Option (Grid 12) := box27758_1_gram44_run0Rows.map Grid.ofRows
private theorem box27758_1_gram44_run0_eq : (box27758_1_gram43_left.bind (run row27758Orientation.signs 32 0x719482618296925352749764762184904260216032107594719460949764526153414031762121607620609486438043438170818741803140316594619481934391809195419031)) = box27758_1_gram44_run0 := by decide +kernel

private def box27758_1_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram44_run0.bind (run row27758Orientation.signs 4 0x7194826182969253))).map Grid.toRows)
private def box27758_1_gram44_run32 : Option (Grid 12) := box27758_1_gram44_run32Rows.map Grid.ofRows
private theorem box27758_1_gram44_run32_eq : (box27758_1_gram44_run0.bind (run row27758Orientation.signs 4 0x7194826182969253)) = box27758_1_gram44_run32 := by decide +kernel

private theorem box27758_1_gram44_run : box27758_1_gram43_left.bind (run row27758Orientation.signs 36 0x719482618296925352749764762184904260216032107594719460949764526153414031762121607620609486438043438170818741803140316594619481934391809195419031) = box27758_1_gram44_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x719482618296925352749764762184904260216032107594719460949764526153414031762121607620609486438043438170818741803140316594619481934391809195419031 box27758_1_gram44_run0_eq (box27758_1_gram44_run32_eq)

private def box27758_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram44_run32 0 0 4 6 (-100439963837447) false).map Grid.toRows)
private def box27758_1_gram44_left : Option (Grid 12) := box27758_1_gram44_leftRows.map Grid.ofRows
private theorem box27758_1_gram44_left_eq : splitChild? row27758Orientation.signs box27758_1_gram44_run32 0 0 4 6 (-100439963837447) false = box27758_1_gram44_left := by decide +kernel

private def box27758_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram44_run32 0 0 4 6 (-100439963837447) true).map Grid.toRows)
private def box27758_1_gram44_right : Option (Grid 12) := box27758_1_gram44_rightRows.map Grid.ofRows
private theorem box27758_1_gram44_right_eq : splitChild? row27758Orientation.signs box27758_1_gram44_run32 0 0 4 6 (-100439963837447) true = box27758_1_gram44_right := by decide +kernel

private def box27758_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram44_left.bind (run row27758Orientation.signs 10 0x7062708180717641871061946094876470627641))).map Grid.toRows)
private def box27758_1_gram45_run0 : Option (Grid 12) := box27758_1_gram45_run0Rows.map Grid.ofRows
private theorem box27758_1_gram45_run0_eq : (box27758_1_gram44_left.bind (run row27758Orientation.signs 10 0x7062708180717641871061946094876470627641)) = box27758_1_gram45_run0 := by decide +kernel

private theorem box27758_1_gram45_run : box27758_1_gram44_left.bind (run row27758Orientation.signs 10 0x7062708180717641871061946094876470627641) = box27758_1_gram45_run0 :=
  box27758_1_gram45_run0_eq

def box27758_1_gram45 : Tree 12 := .close 10 0x7062708180717641871061946094876470627641
private theorem box27758_1_gram45_checked : box27758_1_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram45_run (by decide +kernel)

private def box27758_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram44_right.bind (run row27758Orientation.signs 25 0xa064a062a481a281a451a1656574a1828271a26182618741864176212160a165719461946094657497648791974176212180))).map Grid.toRows)
private def box27758_1_gram46_run0 : Option (Grid 12) := box27758_1_gram46_run0Rows.map Grid.ofRows
private theorem box27758_1_gram46_run0_eq : (box27758_1_gram44_right.bind (run row27758Orientation.signs 25 0xa064a062a481a281a451a1656574a1828271a26182618741864176212160a165719461946094657497648791974176212180)) = box27758_1_gram46_run0 := by decide +kernel

private theorem box27758_1_gram46_run : box27758_1_gram44_right.bind (run row27758Orientation.signs 25 0xa064a062a481a281a451a1656574a1828271a26182618741864176212160a165719461946094657497648791974176212180) = box27758_1_gram46_run0 :=
  box27758_1_gram46_run0_eq

def box27758_1_gram46 : Tree 12 := .close 25 0xa064a062a481a281a451a1656574a1828271a26182618741864176212160a165719461946094657497648791974176212180
private theorem box27758_1_gram46_checked : box27758_1_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram46_run (by decide +kernel)

def box27758_1_gram44 : Tree 12 := .split 36 0x719482618296925352749764762184904260216032107594719460949764526153414031762121607620609486438043438170818741803140316594619481934391809195419031 4 6 (-100439963837447) box27758_1_gram45 box27758_1_gram46
private theorem box27758_1_gram44_checked : box27758_1_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram43_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram44_run box27758_1_gram44_left_eq box27758_1_gram44_right_eq box27758_1_gram45_checked box27758_1_gram46_checked

private def box27758_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram43_right.bind (run row27758Orientation.signs 32 0xb182b152b53252813281b2718271826153415280b180218085bab398b287b095528452748764b593b193b183428150818271826150417621b98085bab39882b7a895b984b5847584876485418490b4802160864076206094b083b07270814081874180318490619481938043439195419031))).map Grid.toRows)
private def box27758_1_gram47_run0 : Option (Grid 12) := box27758_1_gram47_run0Rows.map Grid.ofRows
private theorem box27758_1_gram47_run0_eq : (box27758_1_gram43_right.bind (run row27758Orientation.signs 32 0xb182b152b53252813281b2718271826153415280b180218085bab398b287b095528452748764b593b193b183428150818271826150417621b98085bab39882b7a895b984b5847584876485418490b4802160864076206094b083b07270814081874180318490619481938043439195419031)) = box27758_1_gram47_run0 := by decide +kernel

private def box27758_1_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram47_run0.bind (run row27758Orientation.signs 25 0xb182b152b53252813281b2718271826153415280b180218085bab398b287b095528452748764b593b193b183428150818271))).map Grid.toRows)
private def box27758_1_gram47_run32 : Option (Grid 12) := box27758_1_gram47_run32Rows.map Grid.ofRows
private theorem box27758_1_gram47_run32_eq : (box27758_1_gram47_run0.bind (run row27758Orientation.signs 25 0xb182b152b53252813281b2718271826153415280b180218085bab398b287b095528452748764b593b193b183428150818271)) = box27758_1_gram47_run32 := by decide +kernel

private theorem box27758_1_gram47_run : box27758_1_gram43_right.bind (run row27758Orientation.signs 57 0xb182b152b53252813281b2718271826153415280b180218085bab398b287b095528452748764b593b193b183428150818271826150417621b98085bab39882b7a895b984b5847584876485418490b4802160864076206094b083b07270814081874180318490619481938043439195419031) = box27758_1_gram47_run32 :=
  run_from_eq row27758Orientation.signs 32 25 0xb182b152b53252813281b2718271826153415280b180218085bab398b287b095528452748764b593b193b183428150818271826150417621b98085bab39882b7a895b984b5847584876485418490b4802160864076206094b083b07270814081874180318490619481938043439195419031 box27758_1_gram47_run0_eq (box27758_1_gram47_run32_eq)

def box27758_1_gram47 : Tree 12 := .close 57 0xb182b152b53252813281b2718271826153415280b180218085bab398b287b095528452748764b593b193b183428150818271826150417621b98085bab39882b7a895b984b5847584876485418490b4802160864076206094b083b07270814081874180318490619481938043439195419031
private theorem box27758_1_gram47_checked : box27758_1_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram47_run (by decide +kernel)

def box27758_1_gram43 : Tree 12 := .split 0 0x0 1 9 (144828718968319) box27758_1_gram44 box27758_1_gram47
private theorem box27758_1_gram43_checked : box27758_1_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram42_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram43_run box27758_1_gram43_left_eq box27758_1_gram43_right_eq box27758_1_gram44_checked box27758_1_gram47_checked

private theorem box27758_1_gram48_run : box27758_1_gram42_right.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram42_right :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram42_right

private def box27758_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram42_right 0 0 1 9 (144828718968319) false).map Grid.toRows)
private def box27758_1_gram48_left : Option (Grid 12) := box27758_1_gram48_leftRows.map Grid.ofRows
private theorem box27758_1_gram48_left_eq : splitChild? row27758Orientation.signs box27758_1_gram42_right 0 0 1 9 (144828718968319) false = box27758_1_gram48_left := by decide +kernel

private def box27758_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram42_right 0 0 1 9 (144828718968319) true).map Grid.toRows)
private def box27758_1_gram48_right : Option (Grid 12) := box27758_1_gram48_rightRows.map Grid.ofRows
private theorem box27758_1_gram48_right_eq : splitChild? row27758Orientation.signs box27758_1_gram42_right 0 0 1 9 (144828718968319) true = box27758_1_gram48_right := by decide +kernel

private def box27758_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram48_left.bind (run row27758Orientation.signs 23 0x854153414031849076206094b5848593659370624381708187415341803140316194609481938043439195419031))).map Grid.toRows)
private def box27758_1_gram49_run0 : Option (Grid 12) := box27758_1_gram49_run0Rows.map Grid.ofRows
private theorem box27758_1_gram49_run0_eq : (box27758_1_gram48_left.bind (run row27758Orientation.signs 23 0x854153414031849076206094b5848593659370624381708187415341803140316194609481938043439195419031)) = box27758_1_gram49_run0 := by decide +kernel

private theorem box27758_1_gram49_run : box27758_1_gram48_left.bind (run row27758Orientation.signs 23 0x854153414031849076206094b5848593659370624381708187415341803140316194609481938043439195419031) = box27758_1_gram49_run0 :=
  box27758_1_gram49_run0_eq

private def box27758_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram49_run0 0 0 4 6 (-77309565811907) false).map Grid.toRows)
private def box27758_1_gram49_left : Option (Grid 12) := box27758_1_gram49_leftRows.map Grid.ofRows
private theorem box27758_1_gram49_left_eq : splitChild? row27758Orientation.signs box27758_1_gram49_run0 0 0 4 6 (-77309565811907) false = box27758_1_gram49_left := by decide +kernel

private def box27758_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram49_run0 0 0 4 6 (-77309565811907) true).map Grid.toRows)
private def box27758_1_gram49_right : Option (Grid 12) := box27758_1_gram49_rightRows.map Grid.ofRows
private theorem box27758_1_gram49_right_eq : splitChild? row27758Orientation.signs box27758_1_gram49_run0 0 0 4 6 (-77309565811907) true = box27758_1_gram49_right := by decide +kernel

private def box27758_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram49_left.bind (run row27758Orientation.signs 30 0xa06460a2a062a281a261a061a451a1656574a1828271a26182617621a165759471946574976487647621216082967594619460949764926486434260))).map Grid.toRows)
private def box27758_1_gram50_run0 : Option (Grid 12) := box27758_1_gram50_run0Rows.map Grid.ofRows
private theorem box27758_1_gram50_run0_eq : (box27758_1_gram49_left.bind (run row27758Orientation.signs 30 0xa06460a2a062a281a261a061a451a1656574a1828271a26182617621a165759471946574976487647621216082967594619460949764926486434260)) = box27758_1_gram50_run0 := by decide +kernel

private theorem box27758_1_gram50_run : box27758_1_gram49_left.bind (run row27758Orientation.signs 30 0xa06460a2a062a281a261a061a451a1656574a1828271a26182617621a165759471946574976487647621216082967594619460949764926486434260) = box27758_1_gram50_run0 :=
  box27758_1_gram50_run0_eq

def box27758_1_gram50 : Tree 12 := .close 30 0xa06460a2a062a281a261a061a451a1656574a1828271a26182617621a165759471946574976487647621216082967594619460949764926486434260
private theorem box27758_1_gram50_checked : box27758_1_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram50_run (by decide +kernel)

private def box27758_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram49_right.bind (run row27758Orientation.signs 21 0x85baa861a821a16565938271a26182618641654121608296a16563946194609461849264654386414260))).map Grid.toRows)
private def box27758_1_gram51_run0 : Option (Grid 12) := box27758_1_gram51_run0Rows.map Grid.ofRows
private theorem box27758_1_gram51_run0_eq : (box27758_1_gram49_right.bind (run row27758Orientation.signs 21 0x85baa861a821a16565938271a26182618641654121608296a16563946194609461849264654386414260)) = box27758_1_gram51_run0 := by decide +kernel

private theorem box27758_1_gram51_run : box27758_1_gram49_right.bind (run row27758Orientation.signs 21 0x85baa861a821a16565938271a26182618641654121608296a16563946194609461849264654386414260) = box27758_1_gram51_run0 :=
  box27758_1_gram51_run0_eq

def box27758_1_gram51 : Tree 12 := .close 21 0x85baa861a821a16565938271a26182618641654121608296a16563946194609461849264654386414260
private theorem box27758_1_gram51_checked : box27758_1_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram51_run (by decide +kernel)

def box27758_1_gram49 : Tree 12 := .split 23 0x854153414031849076206094b5848593659370624381708187415341803140316194609481938043439195419031 4 6 (-77309565811907) box27758_1_gram50 box27758_1_gram51
private theorem box27758_1_gram49_checked : box27758_1_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram49_run box27758_1_gram49_left_eq box27758_1_gram49_right_eq box27758_1_gram50_checked box27758_1_gram51_checked

private def box27758_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram48_right.bind (run row27758Orientation.signs 28 0x85a6659365434381a8718541534184908640a895a16563946094659365434381408187418541534180318490619481938043439195419031))).map Grid.toRows)
private def box27758_1_gram52_run0 : Option (Grid 12) := box27758_1_gram52_run0Rows.map Grid.ofRows
private theorem box27758_1_gram52_run0_eq : (box27758_1_gram48_right.bind (run row27758Orientation.signs 28 0x85a6659365434381a8718541534184908640a895a16563946094659365434381408187418541534180318490619481938043439195419031)) = box27758_1_gram52_run0 := by decide +kernel

private theorem box27758_1_gram52_run : box27758_1_gram48_right.bind (run row27758Orientation.signs 28 0x85a6659365434381a8718541534184908640a895a16563946094659365434381408187418541534180318490619481938043439195419031) = box27758_1_gram52_run0 :=
  box27758_1_gram52_run0_eq

def box27758_1_gram52 : Tree 12 := .close 28 0x85a6659365434381a8718541534184908640a895a16563946094659365434381408187418541534180318490619481938043439195419031
private theorem box27758_1_gram52_checked : box27758_1_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram52_run (by decide +kernel)

def box27758_1_gram48 : Tree 12 := .split 0 0x0 1 9 (144828718968319) box27758_1_gram49 box27758_1_gram52
private theorem box27758_1_gram48_checked : box27758_1_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram48_run box27758_1_gram48_left_eq box27758_1_gram48_right_eq box27758_1_gram49_checked box27758_1_gram52_checked

def box27758_1_gram42 : Tree 12 := .split 4 0x4031438181934391 4 6 (-88874764824677) box27758_1_gram43 box27758_1_gram48
private theorem box27758_1_gram42_checked : box27758_1_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram42_run box27758_1_gram42_left_eq box27758_1_gram42_right_eq box27758_1_gram43_checked box27758_1_gram48_checked

private def box27758_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram41_right.bind (run row27758Orientation.signs 17 0xb0724381408170418490823060944081803184906194819380938043439195419031))).map Grid.toRows)
private def box27758_1_gram53_run0 : Option (Grid 12) := box27758_1_gram53_run0Rows.map Grid.ofRows
private theorem box27758_1_gram53_run0_eq : (box27758_1_gram41_right.bind (run row27758Orientation.signs 17 0xb0724381408170418490823060944081803184906194819380938043439195419031)) = box27758_1_gram53_run0 := by decide +kernel

private theorem box27758_1_gram53_run : box27758_1_gram41_right.bind (run row27758Orientation.signs 17 0xb0724381408170418490823060944081803184906194819380938043439195419031) = box27758_1_gram53_run0 :=
  box27758_1_gram53_run0_eq

private def box27758_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram53_run0 0 0 4 6 (-88874764824677) false).map Grid.toRows)
private def box27758_1_gram53_left : Option (Grid 12) := box27758_1_gram53_leftRows.map Grid.ofRows
private theorem box27758_1_gram53_left_eq : splitChild? row27758Orientation.signs box27758_1_gram53_run0 0 0 4 6 (-88874764824677) false = box27758_1_gram53_left := by decide +kernel

private def box27758_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram53_run0 0 0 4 6 (-88874764824677) true).map Grid.toRows)
private def box27758_1_gram53_right : Option (Grid 12) := box27758_1_gram53_rightRows.map Grid.ofRows
private theorem box27758_1_gram53_right_eq : splitChild? row27758Orientation.signs box27758_1_gram53_run0 0 0 4 6 (-88874764824677) true = box27758_1_gram53_right := by decide +kernel

private def box27758_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram53_left.bind (run row27758Orientation.signs 4 0xb083534143966194))).map Grid.toRows)
private def box27758_1_gram54_run0 : Option (Grid 12) := box27758_1_gram54_run0Rows.map Grid.ofRows
private theorem box27758_1_gram54_run0_eq : (box27758_1_gram53_left.bind (run row27758Orientation.signs 4 0xb083534143966194)) = box27758_1_gram54_run0 := by decide +kernel

private theorem box27758_1_gram54_run : box27758_1_gram53_left.bind (run row27758Orientation.signs 4 0xb083534143966194) = box27758_1_gram54_run0 :=
  box27758_1_gram54_run0_eq

private def box27758_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram54_run0 0 0 1 9 (184627409624359) false).map Grid.toRows)
private def box27758_1_gram54_left : Option (Grid 12) := box27758_1_gram54_leftRows.map Grid.ofRows
private theorem box27758_1_gram54_left_eq : splitChild? row27758Orientation.signs box27758_1_gram54_run0 0 0 1 9 (184627409624359) false = box27758_1_gram54_left := by decide +kernel

private def box27758_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram54_run0 0 0 1 9 (184627409624359) true).map Grid.toRows)
private def box27758_1_gram54_right : Option (Grid 12) := box27758_1_gram54_rightRows.map Grid.ofRows
private theorem box27758_1_gram54_right_eq : splitChild? row27758Orientation.signs box27758_1_gram54_run0 0 0 1 9 (184627409624359) true = box27758_1_gram54_right := by decide +kernel

private def box27758_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram54_left.bind (run row27758Orientation.signs 32 0x82b182a1a281b2718271a261b1802180b130b398b1a5b095a165b5936593b0836543504343818261534150418490b980823021303210b398a186a895b984b083b072438170814081326187418641854180318490b4802160618460848193809395419031))).map Grid.toRows)
private def box27758_1_gram55_run0 : Option (Grid 12) := box27758_1_gram55_run0Rows.map Grid.ofRows
private theorem box27758_1_gram55_run0_eq : (box27758_1_gram54_left.bind (run row27758Orientation.signs 32 0x82b182a1a281b2718271a261b1802180b130b398b1a5b095a165b5936593b0836543504343818261534150418490b980823021303210b398a186a895b984b083b072438170814081326187418641854180318490b4802160618460848193809395419031)) = box27758_1_gram55_run0 := by decide +kernel

private def box27758_1_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram55_run0.bind (run row27758Orientation.signs 18 0x82b182a1a281b2718271a261b1802180b130b398b1a5b095a165b5936593b08365435043))).map Grid.toRows)
private def box27758_1_gram55_run32 : Option (Grid 12) := box27758_1_gram55_run32Rows.map Grid.ofRows
private theorem box27758_1_gram55_run32_eq : (box27758_1_gram55_run0.bind (run row27758Orientation.signs 18 0x82b182a1a281b2718271a261b1802180b130b398b1a5b095a165b5936593b08365435043)) = box27758_1_gram55_run32 := by decide +kernel

private theorem box27758_1_gram55_run : box27758_1_gram54_left.bind (run row27758Orientation.signs 50 0x82b182a1a281b2718271a261b1802180b130b398b1a5b095a165b5936593b0836543504343818261534150418490b980823021303210b398a186a895b984b083b072438170814081326187418641854180318490b4802160618460848193809395419031) = box27758_1_gram55_run32 :=
  run_from_eq row27758Orientation.signs 32 18 0x82b182a1a281b2718271a261b1802180b130b398b1a5b095a165b5936593b0836543504343818261534150418490b980823021303210b398a186a895b984b083b072438170814081326187418641854180318490b4802160618460848193809395419031 box27758_1_gram55_run0_eq (box27758_1_gram55_run32_eq)

def box27758_1_gram55 : Tree 12 := .close 50 0x82b182a1a281b2718271a261b1802180b130b398b1a5b095a165b5936593b0836543504343818261534150418490b980823021303210b398a186a895b984b083b072438170814081326187418641854180318490b4802160618460848193809395419031
private theorem box27758_1_gram55_checked : box27758_1_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram54_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram55_run (by decide +kernel)

private def box27758_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram54_right.bind (run row27758Orientation.signs 19 0x85a686a56593a861a841854153418640a465a165659461946094618465938193439195419031))).map Grid.toRows)
private def box27758_1_gram56_run0 : Option (Grid 12) := box27758_1_gram56_run0Rows.map Grid.ofRows
private theorem box27758_1_gram56_run0_eq : (box27758_1_gram54_right.bind (run row27758Orientation.signs 19 0x85a686a56593a861a841854153418640a465a165659461946094618465938193439195419031)) = box27758_1_gram56_run0 := by decide +kernel

private theorem box27758_1_gram56_run : box27758_1_gram54_right.bind (run row27758Orientation.signs 19 0x85a686a56593a861a841854153418640a465a165659461946094618465938193439195419031) = box27758_1_gram56_run0 :=
  box27758_1_gram56_run0_eq

def box27758_1_gram56 : Tree 12 := .close 19 0x85a686a56593a861a841854153418640a465a165659461946094618465938193439195419031
private theorem box27758_1_gram56_checked : box27758_1_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram56_run (by decide +kernel)

def box27758_1_gram54 : Tree 12 := .split 4 0xb083534143966194 1 9 (184627409624359) box27758_1_gram55 box27758_1_gram56
private theorem box27758_1_gram54_checked : box27758_1_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram53_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram54_run box27758_1_gram54_left_eq box27758_1_gram54_right_eq box27758_1_gram55_checked box27758_1_gram56_checked

private def box27758_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram53_right.bind (run row27758Orientation.signs 28 0x806286a182a1a861a261a8212180a16561846593819391434361a261826165415341216086404396a1656394619460946184608465438640))).map Grid.toRows)
private def box27758_1_gram57_run0 : Option (Grid 12) := box27758_1_gram57_run0Rows.map Grid.ofRows
private theorem box27758_1_gram57_run0_eq : (box27758_1_gram53_right.bind (run row27758Orientation.signs 28 0x806286a182a1a861a261a8212180a16561846593819391434361a261826165415341216086404396a1656394619460946184608465438640)) = box27758_1_gram57_run0 := by decide +kernel

private theorem box27758_1_gram57_run : box27758_1_gram53_right.bind (run row27758Orientation.signs 28 0x806286a182a1a861a261a8212180a16561846593819391434361a261826165415341216086404396a1656394619460946184608465438640) = box27758_1_gram57_run0 :=
  box27758_1_gram57_run0_eq

def box27758_1_gram57 : Tree 12 := .close 28 0x806286a182a1a861a261a8212180a16561846593819391434361a261826165415341216086404396a1656394619460946184608465438640
private theorem box27758_1_gram57_checked : box27758_1_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram53_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram57_run (by decide +kernel)

def box27758_1_gram53 : Tree 12 := .split 17 0xb0724381408170418490823060944081803184906194819380938043439195419031 4 6 (-88874764824677) box27758_1_gram54 box27758_1_gram57
private theorem box27758_1_gram53_checked : box27758_1_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram41_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram53_run box27758_1_gram53_left_eq box27758_1_gram53_right_eq box27758_1_gram54_checked box27758_1_gram57_checked

def box27758_1_gram41 : Tree 12 := .split 0 0x0 1 9 (164728064296339) box27758_1_gram42 box27758_1_gram53
private theorem box27758_1_gram41_checked : box27758_1_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram41_run box27758_1_gram41_left_eq box27758_1_gram41_right_eq box27758_1_gram42_checked box27758_1_gram53_checked

private def box27758_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram40_right.bind (run row27758Orientation.signs 4 0x9163618443966194))).map Grid.toRows)
private def box27758_1_gram58_run0 : Option (Grid 12) := box27758_1_gram58_run0Rows.map Grid.ofRows
private theorem box27758_1_gram58_run0_eq : (box27758_1_gram40_right.bind (run row27758Orientation.signs 4 0x9163618443966194)) = box27758_1_gram58_run0 := by decide +kernel

private theorem box27758_1_gram58_run : box27758_1_gram40_right.bind (run row27758Orientation.signs 4 0x9163618443966194) = box27758_1_gram58_run0 :=
  box27758_1_gram58_run0_eq

private def box27758_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram58_run0 0 0 1 9 (164089739830484) false).map Grid.toRows)
private def box27758_1_gram58_left : Option (Grid 12) := box27758_1_gram58_leftRows.map Grid.ofRows
private theorem box27758_1_gram58_left_eq : splitChild? row27758Orientation.signs box27758_1_gram58_run0 0 0 1 9 (164089739830484) false = box27758_1_gram58_left := by decide +kernel

private def box27758_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram58_run0 0 0 1 9 (164089739830484) true).map Grid.toRows)
private def box27758_1_gram58_right : Option (Grid 12) := box27758_1_gram58_rightRows.map Grid.ofRows
private theorem box27758_1_gram58_right_eq : splitChild? row27758Orientation.signs box27758_1_gram58_run0 0 0 1 9 (164089739830484) true = box27758_1_gram58_right := by decide +kernel

private def box27758_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram58_left.bind (run row27758Orientation.signs 2 0x81934391))).map Grid.toRows)
private def box27758_1_gram59_run0 : Option (Grid 12) := box27758_1_gram59_run0Rows.map Grid.ofRows
private theorem box27758_1_gram59_run0_eq : (box27758_1_gram58_left.bind (run row27758Orientation.signs 2 0x81934391)) = box27758_1_gram59_run0 := by decide +kernel

private theorem box27758_1_gram59_run : box27758_1_gram58_left.bind (run row27758Orientation.signs 2 0x81934391) = box27758_1_gram59_run0 :=
  box27758_1_gram59_run0_eq

private def box27758_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram59_run0 0 0 4 6 (-42613968773596) false).map Grid.toRows)
private def box27758_1_gram59_left : Option (Grid 12) := box27758_1_gram59_leftRows.map Grid.ofRows
private theorem box27758_1_gram59_left_eq : splitChild? row27758Orientation.signs box27758_1_gram59_run0 0 0 4 6 (-42613968773596) false = box27758_1_gram59_left := by decide +kernel

private def box27758_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram59_run0 0 0 4 6 (-42613968773596) true).map Grid.toRows)
private def box27758_1_gram59_right : Option (Grid 12) := box27758_1_gram59_rightRows.map Grid.ofRows
private theorem box27758_1_gram59_right_eq : splitChild? row27758Orientation.signs box27758_1_gram59_run0 0 0 4 6 (-42613968773596) true = box27758_1_gram59_right := by decide +kernel

private def box27758_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram59_left.bind (run row27758Orientation.signs 15 0xa061a165a062654160316094618465938493534140314396869463946194))).map Grid.toRows)
private def box27758_1_gram60_run0 : Option (Grid 12) := box27758_1_gram60_run0Rows.map Grid.ofRows
private theorem box27758_1_gram60_run0_eq : (box27758_1_gram59_left.bind (run row27758Orientation.signs 15 0xa061a165a062654160316094618465938493534140314396869463946194)) = box27758_1_gram60_run0 := by decide +kernel

private theorem box27758_1_gram60_run : box27758_1_gram59_left.bind (run row27758Orientation.signs 15 0xa061a165a062654160316094618465938493534140314396869463946194) = box27758_1_gram60_run0 :=
  box27758_1_gram60_run0_eq

private def box27758_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram60_run0 0 0 1 9 (144509556735392) false).map Grid.toRows)
private def box27758_1_gram60_left : Option (Grid 12) := box27758_1_gram60_leftRows.map Grid.ofRows
private theorem box27758_1_gram60_left_eq : splitChild? row27758Orientation.signs box27758_1_gram60_run0 0 0 1 9 (144509556735392) false = box27758_1_gram60_left := by decide +kernel

private def box27758_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram60_run0 0 0 1 9 (144509556735392) true).map Grid.toRows)
private def box27758_1_gram60_right : Option (Grid 12) := box27758_1_gram60_rightRows.map Grid.ofRows
private theorem box27758_1_gram60_right_eq : splitChild? row27758Orientation.signs box27758_1_gram60_run0 0 0 1 9 (144509556735392) true = box27758_1_gram60_right := by decide +kernel

private def box27758_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram60_left.bind (run row27758Orientation.signs 32 0xa854a453a4818451a841a3418490a450a398539885a6a896a986a495a16586948593659384936543a062a871a061a3518741534180314031a950a8404396a16563946184849381936543804360434391509195419031))).map Grid.toRows)
private def box27758_1_gram61_run0 : Option (Grid 12) := box27758_1_gram61_run0Rows.map Grid.ofRows
private theorem box27758_1_gram61_run0_eq : (box27758_1_gram60_left.bind (run row27758Orientation.signs 32 0xa854a453a4818451a841a3418490a450a398539885a6a896a986a495a16586948593659384936543a062a871a061a3518741534180314031a950a8404396a16563946184849381936543804360434391509195419031)) = box27758_1_gram61_run0 := by decide +kernel

private def box27758_1_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram61_run0.bind (run row27758Orientation.signs 11 0xa854a453a4818451a841a3418490a450a398539885a6))).map Grid.toRows)
private def box27758_1_gram61_run32 : Option (Grid 12) := box27758_1_gram61_run32Rows.map Grid.ofRows
private theorem box27758_1_gram61_run32_eq : (box27758_1_gram61_run0.bind (run row27758Orientation.signs 11 0xa854a453a4818451a841a3418490a450a398539885a6)) = box27758_1_gram61_run32 := by decide +kernel

private theorem box27758_1_gram61_run : box27758_1_gram60_left.bind (run row27758Orientation.signs 43 0xa854a453a4818451a841a3418490a450a398539885a6a896a986a495a16586948593659384936543a062a871a061a3518741534180314031a950a8404396a16563946184849381936543804360434391509195419031) = box27758_1_gram61_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0xa854a453a4818451a841a3418490a450a398539885a6a896a986a495a16586948593659384936543a062a871a061a3518741534180314031a950a8404396a16563946184849381936543804360434391509195419031 box27758_1_gram61_run0_eq (box27758_1_gram61_run32_eq)

def box27758_1_gram61 : Tree 12 := .close 43 0xa854a453a4818451a841a3418490a450a398539885a6a896a986a495a16586948593659384936543a062a871a061a3518741534180314031a950a8404396a16563946184849381936543804360434391509195419031
private theorem box27758_1_gram61_checked : box27758_1_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram60_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram61_run (by decide +kernel)

private def box27758_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram60_right.bind (run row27758Orientation.signs 15 0x50315398509885a6a8968694859365938493654380435043439195419031))).map Grid.toRows)
private def box27758_1_gram62_run0 : Option (Grid 12) := box27758_1_gram62_run0Rows.map Grid.ofRows
private theorem box27758_1_gram62_run0_eq : (box27758_1_gram60_right.bind (run row27758Orientation.signs 15 0x50315398509885a6a8968694859365938493654380435043439195419031)) = box27758_1_gram62_run0 := by decide +kernel

private theorem box27758_1_gram62_run : box27758_1_gram60_right.bind (run row27758Orientation.signs 15 0x50315398509885a6a8968694859365938493654380435043439195419031) = box27758_1_gram62_run0 :=
  box27758_1_gram62_run0_eq

def box27758_1_gram62 : Tree 12 := .close 15 0x50315398509885a6a8968694859365938493654380435043439195419031
private theorem box27758_1_gram62_checked : box27758_1_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram60_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram62_run (by decide +kernel)

def box27758_1_gram60 : Tree 12 := .split 15 0xa061a165a062654160316094618465938493534140314396869463946194 1 9 (144509556735392) box27758_1_gram61 box27758_1_gram62
private theorem box27758_1_gram60_checked : box27758_1_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram59_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram60_run box27758_1_gram60_left_eq box27758_1_gram60_right_eq box27758_1_gram61_checked box27758_1_gram62_checked

private def box27758_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram59_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_1_gram63_run0 : Option (Grid 12) := box27758_1_gram63_run0Rows.map Grid.ofRows
private theorem box27758_1_gram63_run0_eq : (box27758_1_gram59_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_1_gram63_run0 := by decide +kernel

private theorem box27758_1_gram63_run : box27758_1_gram59_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_1_gram63_run0 :=
  box27758_1_gram63_run0_eq

def box27758_1_gram63 : Tree 12 := .close 2 0x94314396
private theorem box27758_1_gram63_checked : box27758_1_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram59_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram63_run (by decide +kernel)

def box27758_1_gram59 : Tree 12 := .split 2 0x81934391 4 6 (-42613968773596) box27758_1_gram60 box27758_1_gram63
private theorem box27758_1_gram59_checked : box27758_1_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram59_run box27758_1_gram59_left_eq box27758_1_gram59_right_eq box27758_1_gram60_checked box27758_1_gram63_checked

private def box27758_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram58_right.bind (run row27758Orientation.signs 2 0x91434391))).map Grid.toRows)
private def box27758_1_gram64_run0 : Option (Grid 12) := box27758_1_gram64_run0Rows.map Grid.ofRows
private theorem box27758_1_gram64_run0_eq : (box27758_1_gram58_right.bind (run row27758Orientation.signs 2 0x91434391)) = box27758_1_gram64_run0 := by decide +kernel

private theorem box27758_1_gram64_run : box27758_1_gram58_right.bind (run row27758Orientation.signs 2 0x91434391) = box27758_1_gram64_run0 :=
  box27758_1_gram64_run0_eq

def box27758_1_gram64 : Tree 12 := .close 2 0x91434391
private theorem box27758_1_gram64_checked : box27758_1_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram64_run (by decide +kernel)

def box27758_1_gram58 : Tree 12 := .split 4 0x9163618443966194 1 9 (164089739830484) box27758_1_gram59 box27758_1_gram64
private theorem box27758_1_gram58_checked : box27758_1_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram58_run box27758_1_gram58_left_eq box27758_1_gram58_right_eq box27758_1_gram59_checked box27758_1_gram64_checked

def box27758_1_gram40 : Tree 12 := .split 0 0x0 4 6 (-65744366799136) box27758_1_gram41 box27758_1_gram58
theorem box27758_1_gram40_checked : box27758_1_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram40_run box27758_1_gram40_left_eq box27758_1_gram40_right_eq box27758_1_gram41_checked box27758_1_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
