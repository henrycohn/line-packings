module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram157_right.bind (run row27679Orientation.signs 3 0xb38491437341))).map Grid.toRows)
private def box27679_9_gram167_run0 : Option (Grid 12) := box27679_9_gram167_run0Rows.map Grid.ofRows
private theorem box27679_9_gram167_run0_eq : (box27679_9_gram157_right.bind (run row27679Orientation.signs 3 0xb38491437341)) = box27679_9_gram167_run0 := by decide +kernel

private theorem box27679_9_gram167_run : box27679_9_gram157_right.bind (run row27679Orientation.signs 3 0xb38491437341) = box27679_9_gram167_run0 :=
  box27679_9_gram167_run0_eq

private def box27679_9_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram167_run0 0 0 1 7 (-89631642698218) false).map Grid.toRows)
private def box27679_9_gram167_left : Option (Grid 12) := box27679_9_gram167_leftRows.map Grid.ofRows
private theorem box27679_9_gram167_left_eq : splitChild? row27679Orientation.signs box27679_9_gram167_run0 0 0 1 7 (-89631642698218) false = box27679_9_gram167_left := by decide +kernel

private def box27679_9_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram167_run0 0 0 1 7 (-89631642698218) true).map Grid.toRows)
private def box27679_9_gram167_right : Option (Grid 12) := box27679_9_gram167_rightRows.map Grid.ofRows
private theorem box27679_9_gram167_right_eq : splitChild? row27679Orientation.signs box27679_9_gram167_run0 0 0 1 7 (-89631642698218) true = box27679_9_gram167_right := by decide +kernel

private theorem box27679_9_gram168_run : box27679_9_gram167_left.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram167_left :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram167_left

private def box27679_9_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram167_left 0 0 3 4 (161739636158124) false).map Grid.toRows)
private def box27679_9_gram168_left : Option (Grid 12) := box27679_9_gram168_leftRows.map Grid.ofRows
private theorem box27679_9_gram168_left_eq : splitChild? row27679Orientation.signs box27679_9_gram167_left 0 0 3 4 (161739636158124) false = box27679_9_gram168_left := by decide +kernel

private def box27679_9_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram167_left 0 0 3 4 (161739636158124) true).map Grid.toRows)
private def box27679_9_gram168_right : Option (Grid 12) := box27679_9_gram168_rightRows.map Grid.ofRows
private theorem box27679_9_gram168_right_eq : splitChild? row27679Orientation.signs box27679_9_gram167_left 0 0 3 4 (161739636158124) true = box27679_9_gram168_right := by decide +kernel

private def box27679_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram168_left.bind (run row27679Orientation.signs 21 0xb084b49075a3a3879270a897a3978471974198313270a0878193b0839843914390438043734170414031))).map Grid.toRows)
private def box27679_9_gram169_run0 : Option (Grid 12) := box27679_9_gram169_run0Rows.map Grid.ofRows
private theorem box27679_9_gram169_run0_eq : (box27679_9_gram168_left.bind (run row27679Orientation.signs 21 0xb084b49075a3a3879270a897a3978471974198313270a0878193b0839843914390438043734170414031)) = box27679_9_gram169_run0 := by decide +kernel

private theorem box27679_9_gram169_run : box27679_9_gram168_left.bind (run row27679Orientation.signs 21 0xb084b49075a3a3879270a897a3978471974198313270a0878193b0839843914390438043734170414031) = box27679_9_gram169_run0 :=
  box27679_9_gram169_run0_eq

private def box27679_9_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram169_run0 0 0 1 7 (-94368373829383) false).map Grid.toRows)
private def box27679_9_gram169_left : Option (Grid 12) := box27679_9_gram169_leftRows.map Grid.ofRows
private theorem box27679_9_gram169_left_eq : splitChild? row27679Orientation.signs box27679_9_gram169_run0 0 0 1 7 (-94368373829383) false = box27679_9_gram169_left := by decide +kernel

private def box27679_9_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram169_run0 0 0 1 7 (-94368373829383) true).map Grid.toRows)
private def box27679_9_gram169_right : Option (Grid 12) := box27679_9_gram169_rightRows.map Grid.ofRows
private theorem box27679_9_gram169_right_eq : splitChild? row27679Orientation.signs box27679_9_gram169_run0 0 0 1 7 (-94368373829383) true = box27679_9_gram169_right := by decide +kernel

private def box27679_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram169_left.bind (run row27679Orientation.signs 32 0x327575a3a371537175bab5a753a7a38775965296a895a175a365b58475a3a6737632753298719571857184715471a9b0b790b4909270327085a7a897a3976397a097a38775965296b08475a3a973847381738073763298719571974173417041b490))).map Grid.toRows)
private def box27679_9_gram170_run0 : Option (Grid 12) := box27679_9_gram170_run0Rows.map Grid.ofRows
private theorem box27679_9_gram170_run0_eq : (box27679_9_gram169_left.bind (run row27679Orientation.signs 32 0x327575a3a371537175bab5a753a7a38775965296a895a175a365b58475a3a6737632753298719571857184715471a9b0b790b4909270327085a7a897a3976397a097a38775965296b08475a3a973847381738073763298719571974173417041b490)) = box27679_9_gram170_run0 := by decide +kernel

private def box27679_9_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram170_run0.bind (run row27679Orientation.signs 17 0x327575a3a371537175bab5a753a7a38775965296a895a175a365b58475a3a6737632))).map Grid.toRows)
private def box27679_9_gram170_run32 : Option (Grid 12) := box27679_9_gram170_run32Rows.map Grid.ofRows
private theorem box27679_9_gram170_run32_eq : (box27679_9_gram170_run0.bind (run row27679Orientation.signs 17 0x327575a3a371537175bab5a753a7a38775965296a895a175a365b58475a3a6737632)) = box27679_9_gram170_run32 := by decide +kernel

private theorem box27679_9_gram170_run : box27679_9_gram169_left.bind (run row27679Orientation.signs 49 0x327575a3a371537175bab5a753a7a38775965296a895a175a365b58475a3a6737632753298719571857184715471a9b0b790b4909270327085a7a897a3976397a097a38775965296b08475a3a973847381738073763298719571974173417041b490) = box27679_9_gram170_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0x327575a3a371537175bab5a753a7a38775965296a895a175a365b58475a3a6737632753298719571857184715471a9b0b790b4909270327085a7a897a3976397a097a38775965296b08475a3a973847381738073763298719571974173417041b490 box27679_9_gram170_run0_eq (box27679_9_gram170_run32_eq)

def box27679_9_gram170 : Tree 12 := .close 49 0x327575a3a371537175bab5a753a7a38775965296a895a175a365b58475a3a6737632753298719571857184715471a9b0b790b4909270327085a7a897a3976397a097a38775965296b08475a3a973847381738073763298719571974173417041b490
private theorem box27679_9_gram170_checked : box27679_9_gram170.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram169_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram170_run (by decide +kernel)

private def box27679_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram169_right.bind (run row27679Orientation.signs 32 0x716575a3a3527632537153a763976197a38775965296a895a36575a3a6737632957185719270327085a7a897a397a3877596a9735273817376329571974173417041))).map Grid.toRows)
private def box27679_9_gram171_run0 : Option (Grid 12) := box27679_9_gram171_run0Rows.map Grid.ofRows
private theorem box27679_9_gram171_run0_eq : (box27679_9_gram169_right.bind (run row27679Orientation.signs 32 0x716575a3a3527632537153a763976197a38775965296a895a36575a3a6737632957185719270327085a7a897a397a3877596a9735273817376329571974173417041)) = box27679_9_gram171_run0 := by decide +kernel

private def box27679_9_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram171_run0.bind (run row27679Orientation.signs 1 0x7165))).map Grid.toRows)
private def box27679_9_gram171_run32 : Option (Grid 12) := box27679_9_gram171_run32Rows.map Grid.ofRows
private theorem box27679_9_gram171_run32_eq : (box27679_9_gram171_run0.bind (run row27679Orientation.signs 1 0x7165)) = box27679_9_gram171_run32 := by decide +kernel

private theorem box27679_9_gram171_run : box27679_9_gram169_right.bind (run row27679Orientation.signs 33 0x716575a3a3527632537153a763976197a38775965296a895a36575a3a6737632957185719270327085a7a897a397a3877596a9735273817376329571974173417041) = box27679_9_gram171_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x716575a3a3527632537153a763976197a38775965296a895a36575a3a6737632957185719270327085a7a897a397a3877596a9735273817376329571974173417041 box27679_9_gram171_run0_eq (box27679_9_gram171_run32_eq)

def box27679_9_gram171 : Tree 12 := .close 33 0x716575a3a3527632537153a763976197a38775965296a895a36575a3a6737632957185719270327085a7a897a397a3877596a9735273817376329571974173417041
private theorem box27679_9_gram171_checked : box27679_9_gram171.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram169_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram171_run (by decide +kernel)

def box27679_9_gram169 : Tree 12 := .split 21 0xb084b49075a3a3879270a897a3978471974198313270a0878193b0839843914390438043734170414031 1 7 (-94368373829383) box27679_9_gram170 box27679_9_gram171
private theorem box27679_9_gram169_checked : box27679_9_gram169.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram168_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram169_run box27679_9_gram169_left_eq box27679_9_gram169_right_eq box27679_9_gram170_checked box27679_9_gram171_checked

private def box27679_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram168_right.bind (run row27679Orientation.signs 8 0x32709840914390438043734170414031))).map Grid.toRows)
private def box27679_9_gram172_run0 : Option (Grid 12) := box27679_9_gram172_run0Rows.map Grid.ofRows
private theorem box27679_9_gram172_run0_eq : (box27679_9_gram168_right.bind (run row27679Orientation.signs 8 0x32709840914390438043734170414031)) = box27679_9_gram172_run0 := by decide +kernel

private theorem box27679_9_gram172_run : box27679_9_gram168_right.bind (run row27679Orientation.signs 8 0x32709840914390438043734170414031) = box27679_9_gram172_run0 :=
  box27679_9_gram172_run0_eq

private def box27679_9_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram172_run0 0 0 1 7 (-94368373829383) false).map Grid.toRows)
private def box27679_9_gram172_left : Option (Grid 12) := box27679_9_gram172_leftRows.map Grid.ofRows
private theorem box27679_9_gram172_left_eq : splitChild? row27679Orientation.signs box27679_9_gram172_run0 0 0 1 7 (-94368373829383) false = box27679_9_gram172_left := by decide +kernel

private def box27679_9_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram172_run0 0 0 1 7 (-94368373829383) true).map Grid.toRows)
private def box27679_9_gram172_right : Option (Grid 12) := box27679_9_gram172_rightRows.map Grid.ofRows
private theorem box27679_9_gram172_right_eq : splitChild? row27679Orientation.signs box27679_9_gram172_run0 0 0 1 7 (-94368373829383) true = box27679_9_gram172_right := by decide +kernel

private def box27679_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram172_left.bind (run row27679Orientation.signs 31 0x71baa165a673a371b790b190b1a763976197a387a365a165b084a6737632a132b790b4903270a897a39763976197a387b084847321737632974173417041))).map Grid.toRows)
private def box27679_9_gram173_run0 : Option (Grid 12) := box27679_9_gram173_run0Rows.map Grid.ofRows
private theorem box27679_9_gram173_run0_eq : (box27679_9_gram172_left.bind (run row27679Orientation.signs 31 0x71baa165a673a371b790b190b1a763976197a387a365a165b084a6737632a132b790b4903270a897a39763976197a387b084847321737632974173417041)) = box27679_9_gram173_run0 := by decide +kernel

private theorem box27679_9_gram173_run : box27679_9_gram172_left.bind (run row27679Orientation.signs 31 0x71baa165a673a371b790b190b1a763976197a387a365a165b084a6737632a132b790b4903270a897a39763976197a387b084847321737632974173417041) = box27679_9_gram173_run0 :=
  box27679_9_gram173_run0_eq

def box27679_9_gram173 : Tree 12 := .close 31 0x71baa165a673a371b790b190b1a763976197a387a365a165b084a6737632a132b790b4903270a897a39763976197a387b084847321737632974173417041
private theorem box27679_9_gram173_checked : box27679_9_gram173.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram172_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram173_run (by decide +kernel)

private def box27679_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram172_right.bind (run row27679Orientation.signs 31 0x71baa1b8a165a673a371a821a321b790b190b1a76197a387a165b084a673827321737632b790b4903270a897a3976197a387b08484737632974173417041))).map Grid.toRows)
private def box27679_9_gram174_run0 : Option (Grid 12) := box27679_9_gram174_run0Rows.map Grid.ofRows
private theorem box27679_9_gram174_run0_eq : (box27679_9_gram172_right.bind (run row27679Orientation.signs 31 0x71baa1b8a165a673a371a821a321b790b190b1a76197a387a165b084a673827321737632b790b4903270a897a3976197a387b08484737632974173417041)) = box27679_9_gram174_run0 := by decide +kernel

private theorem box27679_9_gram174_run : box27679_9_gram172_right.bind (run row27679Orientation.signs 31 0x71baa1b8a165a673a371a821a321b790b190b1a76197a387a165b084a673827321737632b790b4903270a897a3976197a387b08484737632974173417041) = box27679_9_gram174_run0 :=
  box27679_9_gram174_run0_eq

def box27679_9_gram174 : Tree 12 := .close 31 0x71baa1b8a165a673a371a821a321b790b190b1a76197a387a165b084a673827321737632b790b4903270a897a3976197a387b08484737632974173417041
private theorem box27679_9_gram174_checked : box27679_9_gram174.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram172_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram174_run (by decide +kernel)

def box27679_9_gram172 : Tree 12 := .split 8 0x32709840914390438043734170414031 1 7 (-94368373829383) box27679_9_gram173 box27679_9_gram174
private theorem box27679_9_gram172_checked : box27679_9_gram172.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram168_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram172_run box27679_9_gram172_left_eq box27679_9_gram172_right_eq box27679_9_gram173_checked box27679_9_gram174_checked

def box27679_9_gram168 : Tree 12 := .split 0 0x0 3 4 (161739636158124) box27679_9_gram169 box27679_9_gram172
private theorem box27679_9_gram168_checked : box27679_9_gram168.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram167_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram168_run box27679_9_gram168_left_eq box27679_9_gram168_right_eq box27679_9_gram169_checked box27679_9_gram172_checked

private def box27679_9_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram167_right.bind (run row27679Orientation.signs 3 0xa89797417031))).map Grid.toRows)
private def box27679_9_gram175_run0 : Option (Grid 12) := box27679_9_gram175_run0Rows.map Grid.ofRows
private theorem box27679_9_gram175_run0_eq : (box27679_9_gram167_right.bind (run row27679Orientation.signs 3 0xa89797417031)) = box27679_9_gram175_run0 := by decide +kernel

private theorem box27679_9_gram175_run : box27679_9_gram167_right.bind (run row27679Orientation.signs 3 0xa89797417031) = box27679_9_gram175_run0 :=
  box27679_9_gram175_run0_eq

private def box27679_9_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram175_run0 0 0 3 4 (161739636158124) false).map Grid.toRows)
private def box27679_9_gram175_left : Option (Grid 12) := box27679_9_gram175_leftRows.map Grid.ofRows
private theorem box27679_9_gram175_left_eq : splitChild? row27679Orientation.signs box27679_9_gram175_run0 0 0 3 4 (161739636158124) false = box27679_9_gram175_left := by decide +kernel

private def box27679_9_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram175_run0 0 0 3 4 (161739636158124) true).map Grid.toRows)
private def box27679_9_gram175_right : Option (Grid 12) := box27679_9_gram175_rightRows.map Grid.ofRows
private theorem box27679_9_gram175_right_eq : splitChild? row27679Orientation.signs box27679_9_gram175_run0 0 0 3 4 (161739636158124) true = box27679_9_gram175_right := by decide +kernel

private def box27679_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram175_left.bind (run row27679Orientation.signs 32 0x706276916091976161a56094a673a3716431a3b8a18761a5a165a673a871a821a387a187a165a673a371a821a165a673a371a173a132a387a365a165a673a897a3976197827321737632974198313270a38791439043734170414031))).map Grid.toRows)
private def box27679_9_gram176_run0 : Option (Grid 12) := box27679_9_gram176_run0Rows.map Grid.ofRows
private theorem box27679_9_gram176_run0_eq : (box27679_9_gram175_left.bind (run row27679Orientation.signs 32 0x706276916091976161a56094a673a3716431a3b8a18761a5a165a673a871a821a387a187a165a673a371a821a165a673a371a173a132a387a365a165a673a897a3976197827321737632974198313270a38791439043734170414031)) = box27679_9_gram176_run0 := by decide +kernel

private def box27679_9_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram176_run0.bind (run row27679Orientation.signs 14 0x706276916091976161a56094a673a3716431a3b8a18761a5a165a673))).map Grid.toRows)
private def box27679_9_gram176_run32 : Option (Grid 12) := box27679_9_gram176_run32Rows.map Grid.ofRows
private theorem box27679_9_gram176_run32_eq : (box27679_9_gram176_run0.bind (run row27679Orientation.signs 14 0x706276916091976161a56094a673a3716431a3b8a18761a5a165a673)) = box27679_9_gram176_run32 := by decide +kernel

private theorem box27679_9_gram176_run : box27679_9_gram175_left.bind (run row27679Orientation.signs 46 0x706276916091976161a56094a673a3716431a3b8a18761a5a165a673a871a821a387a187a165a673a371a821a165a673a371a173a132a387a365a165a673a897a3976197827321737632974198313270a38791439043734170414031) = box27679_9_gram176_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x706276916091976161a56094a673a3716431a3b8a18761a5a165a673a871a821a387a187a165a673a371a821a165a673a371a173a132a387a365a165a673a897a3976197827321737632974198313270a38791439043734170414031 box27679_9_gram176_run0_eq (box27679_9_gram176_run32_eq)

def box27679_9_gram176 : Tree 12 := .close 46 0x706276916091976161a56094a673a3716431a3b8a18761a5a165a673a871a821a387a187a165a673a371a821a165a673a371a173a132a387a365a165a673a897a3976197827321737632974198313270a38791439043734170414031
private theorem box27679_9_gram176_checked : box27679_9_gram176.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram175_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram176_run (by decide +kernel)

private def box27679_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram175_right.bind (run row27679Orientation.signs 32 0x706276916091603161a5a673a3b8a187a871a840a187a471a840a165a673a073a471a371a165a673a371a187a087a165a673a173a1b8a897a397619776329741983132708430a387b184b19381939843914390438043734170414031))).map Grid.toRows)
private def box27679_9_gram177_run0 : Option (Grid 12) := box27679_9_gram177_run0Rows.map Grid.ofRows
private theorem box27679_9_gram177_run0_eq : (box27679_9_gram175_right.bind (run row27679Orientation.signs 32 0x706276916091603161a5a673a3b8a187a871a840a187a471a840a165a673a073a471a371a165a673a371a187a087a165a673a173a1b8a897a397619776329741983132708430a387b184b19381939843914390438043734170414031)) = box27679_9_gram177_run0 := by decide +kernel

private def box27679_9_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram177_run0.bind (run row27679Orientation.signs 14 0x706276916091603161a5a673a3b8a187a871a840a187a471a840a165))).map Grid.toRows)
private def box27679_9_gram177_run32 : Option (Grid 12) := box27679_9_gram177_run32Rows.map Grid.ofRows
private theorem box27679_9_gram177_run32_eq : (box27679_9_gram177_run0.bind (run row27679Orientation.signs 14 0x706276916091603161a5a673a3b8a187a871a840a187a471a840a165)) = box27679_9_gram177_run32 := by decide +kernel

private theorem box27679_9_gram177_run : box27679_9_gram175_right.bind (run row27679Orientation.signs 46 0x706276916091603161a5a673a3b8a187a871a840a187a471a840a165a673a073a471a371a165a673a371a187a087a165a673a173a1b8a897a397619776329741983132708430a387b184b19381939843914390438043734170414031) = box27679_9_gram177_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x706276916091603161a5a673a3b8a187a871a840a187a471a840a165a673a073a471a371a165a673a371a187a087a165a673a173a1b8a897a397619776329741983132708430a387b184b19381939843914390438043734170414031 box27679_9_gram177_run0_eq (box27679_9_gram177_run32_eq)

def box27679_9_gram177 : Tree 12 := .close 46 0x706276916091603161a5a673a3b8a187a871a840a187a471a840a165a673a073a471a371a165a673a371a187a087a165a673a173a1b8a897a397619776329741983132708430a387b184b19381939843914390438043734170414031
private theorem box27679_9_gram177_checked : box27679_9_gram177.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram175_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram177_run (by decide +kernel)

def box27679_9_gram175 : Tree 12 := .split 3 0xa89797417031 3 4 (161739636158124) box27679_9_gram176 box27679_9_gram177
private theorem box27679_9_gram175_checked : box27679_9_gram175.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram167_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram175_run box27679_9_gram175_left_eq box27679_9_gram175_right_eq box27679_9_gram176_checked box27679_9_gram177_checked

def box27679_9_gram167 : Tree 12 := .split 3 0xb38491437341 1 7 (-89631642698218) box27679_9_gram168 box27679_9_gram175
theorem box27679_9_gram167_checked : box27679_9_gram167.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram157_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram167_run box27679_9_gram167_left_eq box27679_9_gram167_right_eq box27679_9_gram168_checked box27679_9_gram175_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
