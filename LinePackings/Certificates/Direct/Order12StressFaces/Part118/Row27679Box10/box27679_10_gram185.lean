module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram169_right.bind (run row27679Orientation.signs 2 0x91437341))).map Grid.toRows)
private def box27679_10_gram185_run0 : Option (Grid 12) := box27679_10_gram185_run0Rows.map Grid.ofRows
private theorem box27679_10_gram185_run0_eq : (box27679_10_gram169_right.bind (run row27679Orientation.signs 2 0x91437341)) = box27679_10_gram185_run0 := by decide +kernel

private theorem box27679_10_gram185_run : box27679_10_gram169_right.bind (run row27679Orientation.signs 2 0x91437341) = box27679_10_gram185_run0 :=
  box27679_10_gram185_run0_eq

private def box27679_10_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram185_run0 0 0 1 7 (-89356806931703) false).map Grid.toRows)
private def box27679_10_gram185_left : Option (Grid 12) := box27679_10_gram185_leftRows.map Grid.ofRows
private theorem box27679_10_gram185_left_eq : splitChild? row27679Orientation.signs box27679_10_gram185_run0 0 0 1 7 (-89356806931703) false = box27679_10_gram185_left := by decide +kernel

private def box27679_10_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram185_run0 0 0 1 7 (-89356806931703) true).map Grid.toRows)
private def box27679_10_gram185_right : Option (Grid 12) := box27679_10_gram185_rightRows.map Grid.ofRows
private theorem box27679_10_gram185_right_eq : splitChild? row27679Orientation.signs box27679_10_gram185_run0 0 0 1 7 (-89356806931703) true = box27679_10_gram185_right := by decide +kernel

private def box27679_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram185_left.bind (run row27679Orientation.signs 2 0xa8979741))).map Grid.toRows)
private def box27679_10_gram186_run0 : Option (Grid 12) := box27679_10_gram186_run0Rows.map Grid.ofRows
private theorem box27679_10_gram186_run0_eq : (box27679_10_gram185_left.bind (run row27679Orientation.signs 2 0xa8979741)) = box27679_10_gram186_run0 := by decide +kernel

private theorem box27679_10_gram186_run : box27679_10_gram185_left.bind (run row27679Orientation.signs 2 0xa8979741) = box27679_10_gram186_run0 :=
  box27679_10_gram186_run0_eq

private def box27679_10_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram186_run0 0 0 3 4 (161306133084101) false).map Grid.toRows)
private def box27679_10_gram186_left : Option (Grid 12) := box27679_10_gram186_leftRows.map Grid.ofRows
private theorem box27679_10_gram186_left_eq : splitChild? row27679Orientation.signs box27679_10_gram186_run0 0 0 3 4 (161306133084101) false = box27679_10_gram186_left := by decide +kernel

private def box27679_10_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram186_run0 0 0 3 4 (161306133084101) true).map Grid.toRows)
private def box27679_10_gram186_right : Option (Grid 12) := box27679_10_gram186_rightRows.map Grid.ofRows
private theorem box27679_10_gram186_right_eq : splitChild? row27679Orientation.signs box27679_10_gram186_run0 0 0 3 4 (161306133084101) true = box27679_10_gram186_right := by decide +kernel

private def box27679_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram186_left.bind (run row27679Orientation.signs 19 0xb084a387a897a39797419831b4903270a0878193b08384739843914390438043734170414031))).map Grid.toRows)
private def box27679_10_gram187_run0 : Option (Grid 12) := box27679_10_gram187_run0Rows.map Grid.ofRows
private theorem box27679_10_gram187_run0_eq : (box27679_10_gram186_left.bind (run row27679Orientation.signs 19 0xb084a387a897a39797419831b4903270a0878193b08384739843914390438043734170414031)) = box27679_10_gram187_run0 := by decide +kernel

private theorem box27679_10_gram187_run : box27679_10_gram186_left.bind (run row27679Orientation.signs 19 0xb084a387a897a39797419831b4903270a0878193b08384739843914390438043734170414031) = box27679_10_gram187_run0 :=
  box27679_10_gram187_run0_eq

private def box27679_10_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram187_run0 0 0 1 7 (-93996170365092) false).map Grid.toRows)
private def box27679_10_gram187_left : Option (Grid 12) := box27679_10_gram187_leftRows.map Grid.ofRows
private theorem box27679_10_gram187_left_eq : splitChild? row27679Orientation.signs box27679_10_gram187_run0 0 0 1 7 (-93996170365092) false = box27679_10_gram187_left := by decide +kernel

private def box27679_10_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram187_run0 0 0 1 7 (-93996170365092) true).map Grid.toRows)
private def box27679_10_gram187_right : Option (Grid 12) := box27679_10_gram187_rightRows.map Grid.ofRows
private theorem box27679_10_gram187_right_eq : splitChild? row27679Orientation.signs box27679_10_gram187_run0 0 0 1 7 (-93996170365092) true = box27679_10_gram187_right := by decide +kernel

private def box27679_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram187_left.bind (run row27679Orientation.signs 32 0xb1a4b174a174b1a2a152b7a1a471b261b490b190a190a970a470a0b9b1a75296b6a561a5a965a165b584b084a673a2735273a173a0737632b781957185715471a371b790b49063976197a3877596b296a365a165b184b08475a3a973a6737632a132b6919571847192703270a897a39763976197a38775a381732173807376329871974173417041b490))).map Grid.toRows)
private def box27679_10_gram188_run0 : Option (Grid 12) := box27679_10_gram188_run0Rows.map Grid.ofRows
private theorem box27679_10_gram188_run0_eq : (box27679_10_gram187_left.bind (run row27679Orientation.signs 32 0xb1a4b174a174b1a2a152b7a1a471b261b490b190a190a970a470a0b9b1a75296b6a561a5a965a165b584b084a673a2735273a173a0737632b781957185715471a371b790b49063976197a3877596b296a365a165b184b08475a3a973a6737632a132b6919571847192703270a897a39763976197a38775a381732173807376329871974173417041b490)) = box27679_10_gram188_run0 := by decide +kernel

private def box27679_10_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram188_run0.bind (run row27679Orientation.signs 32 0xb1a4b174a174b1a2a152b7a1a471b261b490b190a190a970a470a0b9b1a75296b6a561a5a965a165b584b084a673a2735273a173a0737632b781957185715471a371b790b49063976197))).map Grid.toRows)
private def box27679_10_gram188_run32 : Option (Grid 12) := box27679_10_gram188_run32Rows.map Grid.ofRows
private theorem box27679_10_gram188_run32_eq : (box27679_10_gram188_run0.bind (run row27679Orientation.signs 32 0xb1a4b174a174b1a2a152b7a1a471b261b490b190a190a970a470a0b9b1a75296b6a561a5a965a165b584b084a673a2735273a173a0737632b781957185715471a371b790b49063976197)) = box27679_10_gram188_run32 := by decide +kernel

private def box27679_10_gram188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram188_run32.bind (run row27679Orientation.signs 5 0xb1a4b174a174b1a2a152))).map Grid.toRows)
private def box27679_10_gram188_run64 : Option (Grid 12) := box27679_10_gram188_run64Rows.map Grid.ofRows
private theorem box27679_10_gram188_run64_eq : (box27679_10_gram188_run32.bind (run row27679Orientation.signs 5 0xb1a4b174a174b1a2a152)) = box27679_10_gram188_run64 := by decide +kernel

private theorem box27679_10_gram188_run : box27679_10_gram187_left.bind (run row27679Orientation.signs 69 0xb1a4b174a174b1a2a152b7a1a471b261b490b190a190a970a470a0b9b1a75296b6a561a5a965a165b584b084a673a2735273a173a0737632b781957185715471a371b790b49063976197a3877596b296a365a165b184b08475a3a973a6737632a132b6919571847192703270a897a39763976197a38775a381732173807376329871974173417041b490) = box27679_10_gram188_run64 :=
  run_from_eq row27679Orientation.signs 32 37 0xb1a4b174a174b1a2a152b7a1a471b261b490b190a190a970a470a0b9b1a75296b6a561a5a965a165b584b084a673a2735273a173a0737632b781957185715471a371b790b49063976197a3877596b296a365a165b184b08475a3a973a6737632a132b6919571847192703270a897a39763976197a38775a381732173807376329871974173417041b490 box27679_10_gram188_run0_eq (run_from_eq row27679Orientation.signs 32 5 0xb1a4b174a174b1a2a152b7a1a471b261b490b190a190a970a470a0b9b1a75296b6a561a5a965a165b584b084a673a2735273a173a0737632b781957185715471a371b790b49063976197 box27679_10_gram188_run32_eq (box27679_10_gram188_run64_eq))

def box27679_10_gram188 : Tree 12 := .close 69 0xb1a4b174a174b1a2a152b7a1a471b261b490b190a190a970a470a0b9b1a75296b6a561a5a965a165b584b084a673a2735273a173a0737632b781957185715471a371b790b49063976197a3877596b296a365a165b184b08475a3a973a6737632a132b6919571847192703270a897a39763976197a38775a381732173807376329871974173417041b490
private theorem box27679_10_gram188_checked : box27679_10_gram188.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram187_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram188_run (by decide +kernel)

private def box27679_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram187_right.bind (run row27679Orientation.signs 32 0xa9b1b190a190a970a910a0b9b1a7a187a965a165b084a673a073b781a8719571a371a821a9b0b790b4906197a387a165b184b08475a3a973a6738273a173a0737632a1328471b4903270a897a3976197a097a387b084847381732173807376329871974173417041b490))).map Grid.toRows)
private def box27679_10_gram189_run0 : Option (Grid 12) := box27679_10_gram189_run0Rows.map Grid.ofRows
private theorem box27679_10_gram189_run0_eq : (box27679_10_gram187_right.bind (run row27679Orientation.signs 32 0xa9b1b190a190a970a910a0b9b1a7a187a965a165b084a673a073b781a8719571a371a821a9b0b790b4906197a387a165b184b08475a3a973a6738273a173a0737632a1328471b4903270a897a3976197a097a387b084847381732173807376329871974173417041b490)) = box27679_10_gram189_run0 := by decide +kernel

private def box27679_10_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram189_run0.bind (run row27679Orientation.signs 21 0xa9b1b190a190a970a910a0b9b1a7a187a965a165b084a673a073b781a8719571a371a821a9b0b790b490))).map Grid.toRows)
private def box27679_10_gram189_run32 : Option (Grid 12) := box27679_10_gram189_run32Rows.map Grid.ofRows
private theorem box27679_10_gram189_run32_eq : (box27679_10_gram189_run0.bind (run row27679Orientation.signs 21 0xa9b1b190a190a970a910a0b9b1a7a187a965a165b084a673a073b781a8719571a371a821a9b0b790b490)) = box27679_10_gram189_run32 := by decide +kernel

private theorem box27679_10_gram189_run : box27679_10_gram187_right.bind (run row27679Orientation.signs 53 0xa9b1b190a190a970a910a0b9b1a7a187a965a165b084a673a073b781a8719571a371a821a9b0b790b4906197a387a165b184b08475a3a973a6738273a173a0737632a1328471b4903270a897a3976197a097a387b084847381732173807376329871974173417041b490) = box27679_10_gram189_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0xa9b1b190a190a970a910a0b9b1a7a187a965a165b084a673a073b781a8719571a371a821a9b0b790b4906197a387a165b184b08475a3a973a6738273a173a0737632a1328471b4903270a897a3976197a097a387b084847381732173807376329871974173417041b490 box27679_10_gram189_run0_eq (box27679_10_gram189_run32_eq)

def box27679_10_gram189 : Tree 12 := .close 53 0xa9b1b190a190a970a910a0b9b1a7a187a965a165b084a673a073b781a8719571a371a821a9b0b790b4906197a387a165b184b08475a3a973a6738273a173a0737632a1328471b4903270a897a3976197a097a387b084847381732173807376329871974173417041b490
private theorem box27679_10_gram189_checked : box27679_10_gram189.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram187_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram189_run (by decide +kernel)

def box27679_10_gram187 : Tree 12 := .split 19 0xb084a387a897a39797419831b4903270a0878193b08384739843914390438043734170414031 1 7 (-93996170365092) box27679_10_gram188 box27679_10_gram189
private theorem box27679_10_gram187_checked : box27679_10_gram187.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram186_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram187_run box27679_10_gram187_left_eq box27679_10_gram187_right_eq box27679_10_gram188_checked box27679_10_gram189_checked

private def box27679_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram186_right.bind (run row27679Orientation.signs 10 0x98313270b1938193984391439043804370414031))).map Grid.toRows)
private def box27679_10_gram190_run0 : Option (Grid 12) := box27679_10_gram190_run0Rows.map Grid.ofRows
private theorem box27679_10_gram190_run0_eq : (box27679_10_gram186_right.bind (run row27679Orientation.signs 10 0x98313270b1938193984391439043804370414031)) = box27679_10_gram190_run0 := by decide +kernel

private theorem box27679_10_gram190_run : box27679_10_gram186_right.bind (run row27679Orientation.signs 10 0x98313270b1938193984391439043804370414031) = box27679_10_gram190_run0 :=
  box27679_10_gram190_run0_eq

private def box27679_10_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram190_run0 0 0 1 7 (-93996170365092) false).map Grid.toRows)
private def box27679_10_gram190_left : Option (Grid 12) := box27679_10_gram190_leftRows.map Grid.ofRows
private theorem box27679_10_gram190_left_eq : splitChild? row27679Orientation.signs box27679_10_gram190_run0 0 0 1 7 (-93996170365092) false = box27679_10_gram190_left := by decide +kernel

private def box27679_10_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram190_run0 0 0 1 7 (-93996170365092) true).map Grid.toRows)
private def box27679_10_gram190_right : Option (Grid 12) := box27679_10_gram190_rightRows.map Grid.ofRows
private theorem box27679_10_gram190_right_eq : splitChild? row27679Orientation.signs box27679_10_gram190_run0 0 0 1 7 (-93996170365092) true = box27679_10_gram190_right := by decide +kernel

private def box27679_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram190_left.bind (run row27679Orientation.signs 31 0xa8b4a871a471b490a187a165b084a873a6737632a371a165a673a173a1b863976197a365a6737632b4903270a897a397a387b184b0848473974173417041))).map Grid.toRows)
private def box27679_10_gram191_run0 : Option (Grid 12) := box27679_10_gram191_run0Rows.map Grid.ofRows
private theorem box27679_10_gram191_run0_eq : (box27679_10_gram190_left.bind (run row27679Orientation.signs 31 0xa8b4a871a471b490a187a165b084a873a6737632a371a165a673a173a1b863976197a365a6737632b4903270a897a397a387b184b0848473974173417041)) = box27679_10_gram191_run0 := by decide +kernel

private theorem box27679_10_gram191_run : box27679_10_gram190_left.bind (run row27679Orientation.signs 31 0xa8b4a871a471b490a187a165b084a873a6737632a371a165a673a173a1b863976197a365a6737632b4903270a897a397a387b184b0848473974173417041) = box27679_10_gram191_run0 :=
  box27679_10_gram191_run0_eq

def box27679_10_gram191 : Tree 12 := .close 31 0xa8b4a871a471b490a187a165b084a873a6737632a371a165a673a173a1b863976197a365a6737632b4903270a897a397a387b184b0848473974173417041
private theorem box27679_10_gram191_checked : box27679_10_gram191.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram190_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram191_run (by decide +kernel)

private def box27679_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram190_right.bind (run row27679Orientation.signs 31 0xa8b4a871a471a821b490a165b084a673a371b4906197a387a187a165b084a673a173217376323270a1b8a897a3976197a387b18476328471974173417041))).map Grid.toRows)
private def box27679_10_gram192_run0 : Option (Grid 12) := box27679_10_gram192_run0Rows.map Grid.ofRows
private theorem box27679_10_gram192_run0_eq : (box27679_10_gram190_right.bind (run row27679Orientation.signs 31 0xa8b4a871a471a821b490a165b084a673a371b4906197a387a187a165b084a673a173217376323270a1b8a897a3976197a387b18476328471974173417041)) = box27679_10_gram192_run0 := by decide +kernel

private theorem box27679_10_gram192_run : box27679_10_gram190_right.bind (run row27679Orientation.signs 31 0xa8b4a871a471a821b490a165b084a673a371b4906197a387a187a165b084a673a173217376323270a1b8a897a3976197a387b18476328471974173417041) = box27679_10_gram192_run0 :=
  box27679_10_gram192_run0_eq

def box27679_10_gram192 : Tree 12 := .close 31 0xa8b4a871a471a821b490a165b084a673a371b4906197a387a187a165b084a673a173217376323270a1b8a897a3976197a387b18476328471974173417041
private theorem box27679_10_gram192_checked : box27679_10_gram192.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram190_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram192_run (by decide +kernel)

def box27679_10_gram190 : Tree 12 := .split 10 0x98313270b1938193984391439043804370414031 1 7 (-93996170365092) box27679_10_gram191 box27679_10_gram192
private theorem box27679_10_gram190_checked : box27679_10_gram190.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram186_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram190_run box27679_10_gram190_left_eq box27679_10_gram190_right_eq box27679_10_gram191_checked box27679_10_gram192_checked

def box27679_10_gram186 : Tree 12 := .split 2 0xa8979741 3 4 (161306133084101) box27679_10_gram187 box27679_10_gram190
private theorem box27679_10_gram186_checked : box27679_10_gram186.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram185_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram186_run box27679_10_gram186_left_eq box27679_10_gram186_right_eq box27679_10_gram187_checked box27679_10_gram190_checked

private def box27679_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram185_right.bind (run row27679Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27679_10_gram193_run0 : Option (Grid 12) := box27679_10_gram193_run0Rows.map Grid.ofRows
private theorem box27679_10_gram193_run0_eq : (box27679_10_gram185_right.bind (run row27679Orientation.signs 1 0x7031)) = box27679_10_gram193_run0 := by decide +kernel

private theorem box27679_10_gram193_run : box27679_10_gram185_right.bind (run row27679Orientation.signs 1 0x7031) = box27679_10_gram193_run0 :=
  box27679_10_gram193_run0_eq

private def box27679_10_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram193_run0 0 0 3 4 (161306133084101) false).map Grid.toRows)
private def box27679_10_gram193_left : Option (Grid 12) := box27679_10_gram193_leftRows.map Grid.ofRows
private theorem box27679_10_gram193_left_eq : splitChild? row27679Orientation.signs box27679_10_gram193_run0 0 0 3 4 (161306133084101) false = box27679_10_gram193_left := by decide +kernel

private def box27679_10_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram193_run0 0 0 3 4 (161306133084101) true).map Grid.toRows)
private def box27679_10_gram193_right : Option (Grid 12) := box27679_10_gram193_rightRows.map Grid.ofRows
private theorem box27679_10_gram193_right_eq : splitChild? row27679Orientation.signs box27679_10_gram193_run0 0 0 3 4 (161306133084101) true = box27679_10_gram193_right := by decide +kernel

private def box27679_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram193_left.bind (run row27679Orientation.signs 15 0xa132a387a897a39761972173763297419831327091439043734170414031))).map Grid.toRows)
private def box27679_10_gram194_run0 : Option (Grid 12) := box27679_10_gram194_run0Rows.map Grid.ofRows
private theorem box27679_10_gram194_run0_eq : (box27679_10_gram193_left.bind (run row27679Orientation.signs 15 0xa132a387a897a39761972173763297419831327091439043734170414031)) = box27679_10_gram194_run0 := by decide +kernel

private theorem box27679_10_gram194_run : box27679_10_gram193_left.bind (run row27679Orientation.signs 15 0xa132a387a897a39761972173763297419831327091439043734170414031) = box27679_10_gram194_run0 :=
  box27679_10_gram194_run0_eq

private def box27679_10_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram194_run0 0 0 1 7 (-84717443498314) false).map Grid.toRows)
private def box27679_10_gram194_left : Option (Grid 12) := box27679_10_gram194_leftRows.map Grid.ofRows
private theorem box27679_10_gram194_left_eq : splitChild? row27679Orientation.signs box27679_10_gram194_run0 0 0 1 7 (-84717443498314) false = box27679_10_gram194_left := by decide +kernel

private def box27679_10_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram194_run0 0 0 1 7 (-84717443498314) true).map Grid.toRows)
private def box27679_10_gram194_right : Option (Grid 12) := box27679_10_gram194_rightRows.map Grid.ofRows
private theorem box27679_10_gram194_right_eq : splitChild? row27679Orientation.signs box27679_10_gram194_run0 0 0 1 7 (-84717443498314) true = box27679_10_gram194_right := by decide +kernel

private def box27679_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram194_left.bind (run row27679Orientation.signs 20 0x10636372607276916391619761a5a673a1737632a3713270a387a165a673a1737632974173417041))).map Grid.toRows)
private def box27679_10_gram195_run0 : Option (Grid 12) := box27679_10_gram195_run0Rows.map Grid.ofRows
private theorem box27679_10_gram195_run0_eq : (box27679_10_gram194_left.bind (run row27679Orientation.signs 20 0x10636372607276916391619761a5a673a1737632a3713270a387a165a673a1737632974173417041)) = box27679_10_gram195_run0 := by decide +kernel

private theorem box27679_10_gram195_run : box27679_10_gram194_left.bind (run row27679Orientation.signs 20 0x10636372607276916391619761a5a673a1737632a3713270a387a165a673a1737632974173417041) = box27679_10_gram195_run0 :=
  box27679_10_gram195_run0_eq

def box27679_10_gram195 : Tree 12 := .close 20 0x10636372607276916391619761a5a673a1737632a3713270a387a165a673a1737632974173417041
private theorem box27679_10_gram195_checked : box27679_10_gram195.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram194_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram195_run (by decide +kernel)

private def box27679_10_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram194_right.bind (run row27679Orientation.signs 19 0x706276916091976161a5a673a1737632a3713270a387a165a673a17360737632974173417041))).map Grid.toRows)
private def box27679_10_gram196_run0 : Option (Grid 12) := box27679_10_gram196_run0Rows.map Grid.ofRows
private theorem box27679_10_gram196_run0_eq : (box27679_10_gram194_right.bind (run row27679Orientation.signs 19 0x706276916091976161a5a673a1737632a3713270a387a165a673a17360737632974173417041)) = box27679_10_gram196_run0 := by decide +kernel

private theorem box27679_10_gram196_run : box27679_10_gram194_right.bind (run row27679Orientation.signs 19 0x706276916091976161a5a673a1737632a3713270a387a165a673a17360737632974173417041) = box27679_10_gram196_run0 :=
  box27679_10_gram196_run0_eq

def box27679_10_gram196 : Tree 12 := .close 19 0x706276916091976161a5a673a1737632a3713270a387a165a673a17360737632974173417041
private theorem box27679_10_gram196_checked : box27679_10_gram196.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram194_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram196_run (by decide +kernel)

def box27679_10_gram194 : Tree 12 := .split 15 0xa132a387a897a39761972173763297419831327091439043734170414031 1 7 (-84717443498314) box27679_10_gram195 box27679_10_gram196
private theorem box27679_10_gram194_checked : box27679_10_gram194.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram193_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram194_run box27679_10_gram194_left_eq box27679_10_gram194_right_eq box27679_10_gram195_checked box27679_10_gram196_checked

private def box27679_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram193_right.bind (run row27679Orientation.signs 32 0xa165b084a673a371b490a165a673a371a165b084a673a371a165a673a371b490a165b084a673a371a187a165a673a1b8a897a39761977632974198313270a387b184b193819384739843914390438043734170414031))).map Grid.toRows)
private def box27679_10_gram197_run0 : Option (Grid 12) := box27679_10_gram197_run0Rows.map Grid.ofRows
private theorem box27679_10_gram197_run0_eq : (box27679_10_gram193_right.bind (run row27679Orientation.signs 32 0xa165b084a673a371b490a165a673a371a165b084a673a371a165a673a371b490a165b084a673a371a187a165a673a1b8a897a39761977632974198313270a387b184b193819384739843914390438043734170414031)) = box27679_10_gram197_run0 := by decide +kernel

private def box27679_10_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram197_run0.bind (run row27679Orientation.signs 11 0xa165b084a673a371b490a165a673a371a165b084a673))).map Grid.toRows)
private def box27679_10_gram197_run32 : Option (Grid 12) := box27679_10_gram197_run32Rows.map Grid.ofRows
private theorem box27679_10_gram197_run32_eq : (box27679_10_gram197_run0.bind (run row27679Orientation.signs 11 0xa165b084a673a371b490a165a673a371a165b084a673)) = box27679_10_gram197_run32 := by decide +kernel

private theorem box27679_10_gram197_run : box27679_10_gram193_right.bind (run row27679Orientation.signs 43 0xa165b084a673a371b490a165a673a371a165b084a673a371a165a673a371b490a165b084a673a371a187a165a673a1b8a897a39761977632974198313270a387b184b193819384739843914390438043734170414031) = box27679_10_gram197_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0xa165b084a673a371b490a165a673a371a165b084a673a371a165a673a371b490a165b084a673a371a187a165a673a1b8a897a39761977632974198313270a387b184b193819384739843914390438043734170414031 box27679_10_gram197_run0_eq (box27679_10_gram197_run32_eq)

private def box27679_10_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram197_run32 0 0 1 7 (-84717443498314) false).map Grid.toRows)
private def box27679_10_gram197_left : Option (Grid 12) := box27679_10_gram197_leftRows.map Grid.ofRows
private theorem box27679_10_gram197_left_eq : splitChild? row27679Orientation.signs box27679_10_gram197_run32 0 0 1 7 (-84717443498314) false = box27679_10_gram197_left := by decide +kernel

private def box27679_10_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram197_run32 0 0 1 7 (-84717443498314) true).map Grid.toRows)
private def box27679_10_gram197_right : Option (Grid 12) := box27679_10_gram197_rightRows.map Grid.ofRows
private theorem box27679_10_gram197_right_eq : splitChild? row27679Orientation.signs box27679_10_gram197_run32 0 0 1 7 (-84717443498314) true = box27679_10_gram197_right := by decide +kernel

private def box27679_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram197_left.bind (run row27679Orientation.signs 32 0xb0a4b074a0646493a073637260727062b7a176916391a0916091a47164719761a651b490b190a4b8a3b8b1a761976097a18761a5a165b084a6737632b781a871a371b790b49032706197a387a187a165b084a873a67384737632a371974173417041b490))).map Grid.toRows)
private def box27679_10_gram198_run0 : Option (Grid 12) := box27679_10_gram198_run0Rows.map Grid.ofRows
private theorem box27679_10_gram198_run0_eq : (box27679_10_gram197_left.bind (run row27679Orientation.signs 32 0xb0a4b074a0646493a073637260727062b7a176916391a0916091a47164719761a651b490b190a4b8a3b8b1a761976097a18761a5a165b084a6737632b781a871a371b790b49032706197a387a187a165b084a873a67384737632a371974173417041b490)) = box27679_10_gram198_run0 := by decide +kernel

private def box27679_10_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram198_run0.bind (run row27679Orientation.signs 18 0xb0a4b074a0646493a073637260727062b7a176916391a0916091a47164719761a651b490))).map Grid.toRows)
private def box27679_10_gram198_run32 : Option (Grid 12) := box27679_10_gram198_run32Rows.map Grid.ofRows
private theorem box27679_10_gram198_run32_eq : (box27679_10_gram198_run0.bind (run row27679Orientation.signs 18 0xb0a4b074a0646493a073637260727062b7a176916391a0916091a47164719761a651b490)) = box27679_10_gram198_run32 := by decide +kernel

private theorem box27679_10_gram198_run : box27679_10_gram197_left.bind (run row27679Orientation.signs 50 0xb0a4b074a0646493a073637260727062b7a176916391a0916091a47164719761a651b490b190a4b8a3b8b1a761976097a18761a5a165b084a6737632b781a871a371b790b49032706197a387a187a165b084a873a67384737632a371974173417041b490) = box27679_10_gram198_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0xb0a4b074a0646493a073637260727062b7a176916391a0916091a47164719761a651b490b190a4b8a3b8b1a761976097a18761a5a165b084a6737632b781a871a371b790b49032706197a387a187a165b084a873a67384737632a371974173417041b490 box27679_10_gram198_run0_eq (box27679_10_gram198_run32_eq)

def box27679_10_gram198 : Tree 12 := .close 50 0xb0a4b074a0646493a073637260727062b7a176916391a0916091a47164719761a651b490b190a4b8a3b8b1a761976097a18761a5a165b084a6737632b781a871a371b790b49032706197a387a187a165b084a873a67384737632a371974173417041b490
private theorem box27679_10_gram198_checked : box27679_10_gram198.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram197_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram198_run (by decide +kernel)

private def box27679_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram197_right.bind (run row27679Orientation.signs 14 0x7062769160916197609761a5a67376323270a387a187974173417041))).map Grid.toRows)
private def box27679_10_gram199_run0 : Option (Grid 12) := box27679_10_gram199_run0Rows.map Grid.ofRows
private theorem box27679_10_gram199_run0_eq : (box27679_10_gram197_right.bind (run row27679Orientation.signs 14 0x7062769160916197609761a5a67376323270a387a187974173417041)) = box27679_10_gram199_run0 := by decide +kernel

private theorem box27679_10_gram199_run : box27679_10_gram197_right.bind (run row27679Orientation.signs 14 0x7062769160916197609761a5a67376323270a387a187974173417041) = box27679_10_gram199_run0 :=
  box27679_10_gram199_run0_eq

def box27679_10_gram199 : Tree 12 := .close 14 0x7062769160916197609761a5a67376323270a387a187974173417041
private theorem box27679_10_gram199_checked : box27679_10_gram199.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram197_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram199_run (by decide +kernel)

def box27679_10_gram197 : Tree 12 := .split 43 0xa165b084a673a371b490a165a673a371a165b084a673a371a165a673a371b490a165b084a673a371a187a165a673a1b8a897a39761977632974198313270a387b184b193819384739843914390438043734170414031 1 7 (-84717443498314) box27679_10_gram198 box27679_10_gram199
private theorem box27679_10_gram197_checked : box27679_10_gram197.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram193_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram197_run box27679_10_gram197_left_eq box27679_10_gram197_right_eq box27679_10_gram198_checked box27679_10_gram199_checked

def box27679_10_gram193 : Tree 12 := .split 1 0x7031 3 4 (161306133084101) box27679_10_gram194 box27679_10_gram197
private theorem box27679_10_gram193_checked : box27679_10_gram193.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram185_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram193_run box27679_10_gram193_left_eq box27679_10_gram193_right_eq box27679_10_gram194_checked box27679_10_gram197_checked

def box27679_10_gram185 : Tree 12 := .split 2 0x91437341 1 7 (-89356806931703) box27679_10_gram186 box27679_10_gram193
theorem box27679_10_gram185_checked : box27679_10_gram185.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram169_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram185_run box27679_10_gram185_left_eq box27679_10_gram185_right_eq box27679_10_gram186_checked box27679_10_gram193_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
