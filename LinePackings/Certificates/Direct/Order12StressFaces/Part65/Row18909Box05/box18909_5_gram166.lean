module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram165_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_5_gram166_run0 : Option (Grid 12) := box18909_5_gram166_run0Rows.map Grid.ofRows
private theorem box18909_5_gram166_run0_eq : (box18909_5_gram165_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_5_gram166_run0 := by decide +kernel

private theorem box18909_5_gram166_run : box18909_5_gram165_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_5_gram166_run0 :=
  box18909_5_gram166_run0_eq

private def box18909_5_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram166_run0 0 0 5 9 (92181634401681) false).map Grid.toRows)
private def box18909_5_gram166_left : Option (Grid 12) := box18909_5_gram166_leftRows.map Grid.ofRows
private theorem box18909_5_gram166_left_eq : splitChild? row18909Orientation.signs box18909_5_gram166_run0 0 0 5 9 (92181634401681) false = box18909_5_gram166_left := by decide +kernel

private def box18909_5_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram166_run0 0 0 5 9 (92181634401681) true).map Grid.toRows)
private def box18909_5_gram166_right : Option (Grid 12) := box18909_5_gram166_rightRows.map Grid.ofRows
private theorem box18909_5_gram166_right_eq : splitChild? row18909Orientation.signs box18909_5_gram166_run0 0 0 5 9 (92181634401681) true = box18909_5_gram166_right := by decide +kernel

private theorem box18909_5_gram167_run : box18909_5_gram166_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram166_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram166_left

private def box18909_5_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram166_left 0 0 1 9 (109966015884828) false).map Grid.toRows)
private def box18909_5_gram167_left : Option (Grid 12) := box18909_5_gram167_leftRows.map Grid.ofRows
private theorem box18909_5_gram167_left_eq : splitChild? row18909Orientation.signs box18909_5_gram166_left 0 0 1 9 (109966015884828) false = box18909_5_gram167_left := by decide +kernel

private def box18909_5_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram166_left 0 0 1 9 (109966015884828) true).map Grid.toRows)
private def box18909_5_gram167_right : Option (Grid 12) := box18909_5_gram167_rightRows.map Grid.ofRows
private theorem box18909_5_gram167_right_eq : splitChild? row18909Orientation.signs box18909_5_gram166_left 0 0 1 9 (109966015884828) true = box18909_5_gram167_right := by decide +kernel

private def box18909_5_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram167_left.bind (run row18909Orientation.signs 5 0x65936390619443919051))).map Grid.toRows)
private def box18909_5_gram168_run0 : Option (Grid 12) := box18909_5_gram168_run0Rows.map Grid.ofRows
private theorem box18909_5_gram168_run0_eq : (box18909_5_gram167_left.bind (run row18909Orientation.signs 5 0x65936390619443919051)) = box18909_5_gram168_run0 := by decide +kernel

private theorem box18909_5_gram168_run : box18909_5_gram167_left.bind (run row18909Orientation.signs 5 0x65936390619443919051) = box18909_5_gram168_run0 :=
  box18909_5_gram168_run0_eq

private def box18909_5_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram168_run0 0 0 3 9 (-89116408366095) false).map Grid.toRows)
private def box18909_5_gram168_left : Option (Grid 12) := box18909_5_gram168_leftRows.map Grid.ofRows
private theorem box18909_5_gram168_left_eq : splitChild? row18909Orientation.signs box18909_5_gram168_run0 0 0 3 9 (-89116408366095) false = box18909_5_gram168_left := by decide +kernel

private def box18909_5_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram168_run0 0 0 3 9 (-89116408366095) true).map Grid.toRows)
private def box18909_5_gram168_right : Option (Grid 12) := box18909_5_gram168_rightRows.map Grid.ofRows
private theorem box18909_5_gram168_right_eq : splitChild? row18909Orientation.signs box18909_5_gram168_run0 0 0 3 9 (-89116408366095) true = box18909_5_gram168_right := by decide +kernel

private def box18909_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram168_left.bind (run row18909Orientation.signs 17 0x92419231213032104296219661946453925342536152653254916391539143919531))).map Grid.toRows)
private def box18909_5_gram169_run0 : Option (Grid 12) := box18909_5_gram169_run0Rows.map Grid.ofRows
private theorem box18909_5_gram169_run0_eq : (box18909_5_gram168_left.bind (run row18909Orientation.signs 17 0x92419231213032104296219661946453925342536152653254916391539143919531)) = box18909_5_gram169_run0 := by decide +kernel

private theorem box18909_5_gram169_run : box18909_5_gram168_left.bind (run row18909Orientation.signs 17 0x92419231213032104296219661946453925342536152653254916391539143919531) = box18909_5_gram169_run0 :=
  box18909_5_gram169_run0_eq

def box18909_5_gram169 : Tree 12 := .close 17 0x92419231213032104296219661946453925342536152653254916391539143919531
private theorem box18909_5_gram169_checked : box18909_5_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram168_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram169_run (by decide +kernel)

private def box18909_5_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram168_right.bind (run row18909Orientation.signs 1 0x5391))).map Grid.toRows)
private def box18909_5_gram170_run0 : Option (Grid 12) := box18909_5_gram170_run0Rows.map Grid.ofRows
private theorem box18909_5_gram170_run0_eq : (box18909_5_gram168_right.bind (run row18909Orientation.signs 1 0x5391)) = box18909_5_gram170_run0 := by decide +kernel

private theorem box18909_5_gram170_run : box18909_5_gram168_right.bind (run row18909Orientation.signs 1 0x5391) = box18909_5_gram170_run0 :=
  box18909_5_gram170_run0_eq

private def box18909_5_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram170_run0 0 0 5 9 (73863735497860) false).map Grid.toRows)
private def box18909_5_gram170_left : Option (Grid 12) := box18909_5_gram170_leftRows.map Grid.ofRows
private theorem box18909_5_gram170_left_eq : splitChild? row18909Orientation.signs box18909_5_gram170_run0 0 0 5 9 (73863735497860) false = box18909_5_gram170_left := by decide +kernel

private def box18909_5_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram170_run0 0 0 5 9 (73863735497860) true).map Grid.toRows)
private def box18909_5_gram170_right : Option (Grid 12) := box18909_5_gram170_rightRows.map Grid.ofRows
private theorem box18909_5_gram170_right_eq : splitChild? row18909Orientation.signs box18909_5_gram170_run0 0 0 5 9 (73863735497860) true = box18909_5_gram170_right := by decide +kernel

private def box18909_5_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram170_left.bind (run row18909Orientation.signs 24 0x963263919261924142312130321042962196639561946453925361526532435163903210659321535491539190516390))).map Grid.toRows)
private def box18909_5_gram171_run0 : Option (Grid 12) := box18909_5_gram171_run0Rows.map Grid.ofRows
private theorem box18909_5_gram171_run0_eq : (box18909_5_gram170_left.bind (run row18909Orientation.signs 24 0x963263919261924142312130321042962196639561946453925361526532435163903210659321535491539190516390)) = box18909_5_gram171_run0 := by decide +kernel

private theorem box18909_5_gram171_run : box18909_5_gram170_left.bind (run row18909Orientation.signs 24 0x963263919261924142312130321042962196639561946453925361526532435163903210659321535491539190516390) = box18909_5_gram171_run0 :=
  box18909_5_gram171_run0_eq

def box18909_5_gram171 : Tree 12 := .close 24 0x963263919261924142312130321042962196639561946453925361526532435163903210659321535491539190516390
private theorem box18909_5_gram171_checked : box18909_5_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram170_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram171_run (by decide +kernel)

private def box18909_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram170_right.bind (run row18909Orientation.signs 17 0x91656194645361526532639163906194645360526532905163906593509354919051))).map Grid.toRows)
private def box18909_5_gram172_run0 : Option (Grid 12) := box18909_5_gram172_run0Rows.map Grid.ofRows
private theorem box18909_5_gram172_run0_eq : (box18909_5_gram170_right.bind (run row18909Orientation.signs 17 0x91656194645361526532639163906194645360526532905163906593509354919051)) = box18909_5_gram172_run0 := by decide +kernel

private theorem box18909_5_gram172_run : box18909_5_gram170_right.bind (run row18909Orientation.signs 17 0x91656194645361526532639163906194645360526532905163906593509354919051) = box18909_5_gram172_run0 :=
  box18909_5_gram172_run0_eq

def box18909_5_gram172 : Tree 12 := .close 17 0x91656194645361526532639163906194645360526532905163906593509354919051
private theorem box18909_5_gram172_checked : box18909_5_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram170_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram172_run (by decide +kernel)

def box18909_5_gram170 : Tree 12 := .split 1 0x5391 5 9 (73863735497860) box18909_5_gram171 box18909_5_gram172
private theorem box18909_5_gram170_checked : box18909_5_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram168_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram170_run box18909_5_gram170_left_eq box18909_5_gram170_right_eq box18909_5_gram171_checked box18909_5_gram172_checked

def box18909_5_gram168 : Tree 12 := .split 5 0x65936390619443919051 3 9 (-89116408366095) box18909_5_gram169 box18909_5_gram170
private theorem box18909_5_gram168_checked : box18909_5_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram167_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram168_run box18909_5_gram168_left_eq box18909_5_gram168_right_eq box18909_5_gram169_checked box18909_5_gram170_checked

private def box18909_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram167_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_5_gram173_run0 : Option (Grid 12) := box18909_5_gram173_run0Rows.map Grid.ofRows
private theorem box18909_5_gram173_run0_eq : (box18909_5_gram167_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_5_gram173_run0 := by decide +kernel

private theorem box18909_5_gram173_run : box18909_5_gram167_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_5_gram173_run0 :=
  box18909_5_gram173_run0_eq

def box18909_5_gram173 : Tree 12 := .close 1 0x9531
private theorem box18909_5_gram173_checked : box18909_5_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram167_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram173_run (by decide +kernel)

def box18909_5_gram167 : Tree 12 := .split 0 0x0 1 9 (109966015884828) box18909_5_gram168 box18909_5_gram173
private theorem box18909_5_gram167_checked : box18909_5_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram166_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram167_run box18909_5_gram167_left_eq box18909_5_gram167_right_eq box18909_5_gram168_checked box18909_5_gram173_checked

private theorem box18909_5_gram174_run : box18909_5_gram166_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram166_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram166_right

private def box18909_5_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram166_right 0 0 1 9 (110426758263171) false).map Grid.toRows)
private def box18909_5_gram174_left : Option (Grid 12) := box18909_5_gram174_leftRows.map Grid.ofRows
private theorem box18909_5_gram174_left_eq : splitChild? row18909Orientation.signs box18909_5_gram166_right 0 0 1 9 (110426758263171) false = box18909_5_gram174_left := by decide +kernel

private def box18909_5_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram166_right 0 0 1 9 (110426758263171) true).map Grid.toRows)
private def box18909_5_gram174_right : Option (Grid 12) := box18909_5_gram174_rightRows.map Grid.ofRows
private theorem box18909_5_gram174_right_eq : splitChild? row18909Orientation.signs box18909_5_gram166_right 0 0 1 9 (110426758263171) true = box18909_5_gram174_right := by decide +kernel

private def box18909_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram174_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051))).map Grid.toRows)
private def box18909_5_gram175_run0 : Option (Grid 12) := box18909_5_gram175_run0Rows.map Grid.ofRows
private theorem box18909_5_gram175_run0_eq : (box18909_5_gram174_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051)) = box18909_5_gram175_run0 := by decide +kernel

private theorem box18909_5_gram175_run : box18909_5_gram174_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051) = box18909_5_gram175_run0 :=
  box18909_5_gram175_run0_eq

private def box18909_5_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram175_run0 0 0 3 9 (-89116408366095) false).map Grid.toRows)
private def box18909_5_gram175_left : Option (Grid 12) := box18909_5_gram175_leftRows.map Grid.ofRows
private theorem box18909_5_gram175_left_eq : splitChild? row18909Orientation.signs box18909_5_gram175_run0 0 0 3 9 (-89116408366095) false = box18909_5_gram175_left := by decide +kernel

private def box18909_5_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram175_run0 0 0 3 9 (-89116408366095) true).map Grid.toRows)
private def box18909_5_gram175_right : Option (Grid 12) := box18909_5_gram175_rightRows.map Grid.ofRows
private theorem box18909_5_gram175_right_eq : splitChild? row18909Orientation.signs box18909_5_gram175_run0 0 0 3 9 (-89116408366095) true = box18909_5_gram175_right := by decide +kernel

private def box18909_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram175_left.bind (run row18909Orientation.signs 12 0x639021536052503153417290a39763977093925343919031))).map Grid.toRows)
private def box18909_5_gram176_run0 : Option (Grid 12) := box18909_5_gram176_run0Rows.map Grid.ofRows
private theorem box18909_5_gram176_run0_eq : (box18909_5_gram175_left.bind (run row18909Orientation.signs 12 0x639021536052503153417290a39763977093925343919031)) = box18909_5_gram176_run0 := by decide +kernel

private theorem box18909_5_gram176_run : box18909_5_gram175_left.bind (run row18909Orientation.signs 12 0x639021536052503153417290a39763977093925343919031) = box18909_5_gram176_run0 :=
  box18909_5_gram176_run0_eq

private def box18909_5_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram176_run0 0 0 5 9 (110499533305501) false).map Grid.toRows)
private def box18909_5_gram176_left : Option (Grid 12) := box18909_5_gram176_leftRows.map Grid.ofRows
private theorem box18909_5_gram176_left_eq : splitChild? row18909Orientation.signs box18909_5_gram176_run0 0 0 5 9 (110499533305501) false = box18909_5_gram176_left := by decide +kernel

private def box18909_5_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram176_run0 0 0 5 9 (110499533305501) true).map Grid.toRows)
private def box18909_5_gram176_right : Option (Grid 12) := box18909_5_gram176_rightRows.map Grid.ofRows
private theorem box18909_5_gram176_right_eq : splitChild? row18909Orientation.signs box18909_5_gram176_run0 0 0 5 9 (110499533305501) true = box18909_5_gram176_right := by decide +kernel

private def box18909_5_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram176_left.bind (run row18909Orientation.signs 23 0x53626352659163913210219661956194645392536152653263914351534163902130321061946453653254919051))).map Grid.toRows)
private def box18909_5_gram177_run0 : Option (Grid 12) := box18909_5_gram177_run0Rows.map Grid.ofRows
private theorem box18909_5_gram177_run0_eq : (box18909_5_gram176_left.bind (run row18909Orientation.signs 23 0x53626352659163913210219661956194645392536152653263914351534163902130321061946453653254919051)) = box18909_5_gram177_run0 := by decide +kernel

private theorem box18909_5_gram177_run : box18909_5_gram176_left.bind (run row18909Orientation.signs 23 0x53626352659163913210219661956194645392536152653263914351534163902130321061946453653254919051) = box18909_5_gram177_run0 :=
  box18909_5_gram177_run0_eq

def box18909_5_gram177 : Tree 12 := .close 23 0x53626352659163913210219661956194645392536152653263914351534163902130321061946453653254919051
private theorem box18909_5_gram177_checked : box18909_5_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram176_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram177_run (by decide +kernel)

private def box18909_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram176_right.bind (run row18909Orientation.signs 32 0x716071207610219692a572a576956194769375937093a9736453925361526052653275a170a160a1a6919051a031503163902170a3103210539772a5a195619475937093a97364532153a352a052605275a160a1a6916391a271a0519051a0315031539772a5a195a9756194a29364536152653275a16391a9716390a097a395a195a975619475937293645392536532905121303210))).map Grid.toRows)
private def box18909_5_gram178_run0 : Option (Grid 12) := box18909_5_gram178_run0Rows.map Grid.ofRows
private theorem box18909_5_gram178_run0_eq : (box18909_5_gram176_right.bind (run row18909Orientation.signs 32 0x716071207610219692a572a576956194769375937093a9736453925361526052653275a170a160a1a6919051a031503163902170a3103210539772a5a195619475937093a97364532153a352a052605275a160a1a6916391a271a0519051a0315031539772a5a195a9756194a29364536152653275a16391a9716390a097a395a195a975619475937293645392536532905121303210)) = box18909_5_gram178_run0 := by decide +kernel

private def box18909_5_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram178_run0.bind (run row18909Orientation.signs 32 0x716071207610219692a572a576956194769375937093a9736453925361526052653275a170a160a1a6919051a031503163902170a3103210539772a5a195619475937093a97364532153a352a052605275a160a1a691))).map Grid.toRows)
private def box18909_5_gram178_run32 : Option (Grid 12) := box18909_5_gram178_run32Rows.map Grid.ofRows
private theorem box18909_5_gram178_run32_eq : (box18909_5_gram178_run0.bind (run row18909Orientation.signs 32 0x716071207610219692a572a576956194769375937093a9736453925361526052653275a170a160a1a6919051a031503163902170a3103210539772a5a195619475937093a97364532153a352a052605275a160a1a691)) = box18909_5_gram178_run32 := by decide +kernel

private def box18909_5_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram178_run32.bind (run row18909Orientation.signs 11 0x716071207610219692a572a576956194769375937093))).map Grid.toRows)
private def box18909_5_gram178_run64 : Option (Grid 12) := box18909_5_gram178_run64Rows.map Grid.ofRows
private theorem box18909_5_gram178_run64_eq : (box18909_5_gram178_run32.bind (run row18909Orientation.signs 11 0x716071207610219692a572a576956194769375937093)) = box18909_5_gram178_run64 := by decide +kernel

private theorem box18909_5_gram178_run : box18909_5_gram176_right.bind (run row18909Orientation.signs 75 0x716071207610219692a572a576956194769375937093a9736453925361526052653275a170a160a1a6919051a031503163902170a3103210539772a5a195619475937093a97364532153a352a052605275a160a1a6916391a271a0519051a0315031539772a5a195a9756194a29364536152653275a16391a9716390a097a395a195a975619475937293645392536532905121303210) = box18909_5_gram178_run64 :=
  run_from_eq row18909Orientation.signs 32 43 0x716071207610219692a572a576956194769375937093a9736453925361526052653275a170a160a1a6919051a031503163902170a3103210539772a5a195619475937093a97364532153a352a052605275a160a1a6916391a271a0519051a0315031539772a5a195a9756194a29364536152653275a16391a9716390a097a395a195a975619475937293645392536532905121303210 box18909_5_gram178_run0_eq (run_from_eq row18909Orientation.signs 32 11 0x716071207610219692a572a576956194769375937093a9736453925361526052653275a170a160a1a6919051a031503163902170a3103210539772a5a195619475937093a97364532153a352a052605275a160a1a691 box18909_5_gram178_run32_eq (box18909_5_gram178_run64_eq))

def box18909_5_gram178 : Tree 12 := .close 75 0x716071207610219692a572a576956194769375937093a9736453925361526052653275a170a160a1a6919051a031503163902170a3103210539772a5a195619475937093a97364532153a352a052605275a160a1a6916391a271a0519051a0315031539772a5a195a9756194a29364536152653275a16391a9716390a097a395a195a975619475937293645392536532905121303210
private theorem box18909_5_gram178_checked : box18909_5_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram176_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram178_run (by decide +kernel)

def box18909_5_gram176 : Tree 12 := .split 12 0x639021536052503153417290a39763977093925343919031 5 9 (110499533305501) box18909_5_gram177 box18909_5_gram178
private theorem box18909_5_gram176_checked : box18909_5_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram175_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram176_run box18909_5_gram176_left_eq box18909_5_gram176_right_eq box18909_5_gram177_checked box18909_5_gram178_checked

private theorem box18909_5_gram179_run : box18909_5_gram175_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram175_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram175_right

private def box18909_5_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram175_right 0 0 5 9 (110499533305501) false).map Grid.toRows)
private def box18909_5_gram179_left : Option (Grid 12) := box18909_5_gram179_leftRows.map Grid.ofRows
private theorem box18909_5_gram179_left_eq : splitChild? row18909Orientation.signs box18909_5_gram175_right 0 0 5 9 (110499533305501) false = box18909_5_gram179_left := by decide +kernel

private def box18909_5_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram175_right 0 0 5 9 (110499533305501) true).map Grid.toRows)
private def box18909_5_gram179_right : Option (Grid 12) := box18909_5_gram179_rightRows.map Grid.ofRows
private theorem box18909_5_gram179_right_eq : splitChild? row18909Orientation.signs box18909_5_gram175_right 0 0 5 9 (110499533305501) true = box18909_5_gram179_right := by decide +kernel

private def box18909_5_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram179_left.bind (run row18909Orientation.signs 30 0x619464539162615265326591926121303210219663956195619464536152653263916194645365326391619464536532435163906395925354919051))).map Grid.toRows)
private def box18909_5_gram180_run0 : Option (Grid 12) := box18909_5_gram180_run0Rows.map Grid.ofRows
private theorem box18909_5_gram180_run0_eq : (box18909_5_gram179_left.bind (run row18909Orientation.signs 30 0x619464539162615265326591926121303210219663956195619464536152653263916194645365326391619464536532435163906395925354919051)) = box18909_5_gram180_run0 := by decide +kernel

private theorem box18909_5_gram180_run : box18909_5_gram179_left.bind (run row18909Orientation.signs 30 0x619464539162615265326591926121303210219663956195619464536152653263916194645365326391619464536532435163906395925354919051) = box18909_5_gram180_run0 :=
  box18909_5_gram180_run0_eq

def box18909_5_gram180 : Tree 12 := .close 30 0x619464539162615265326591926121303210219663956195619464536152653263916194645365326391619464536532435163906395925354919051
private theorem box18909_5_gram180_checked : box18909_5_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram179_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram180_run (by decide +kernel)

private def box18909_5_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram179_right.bind (run row18909Orientation.signs 32 0x215360525021213032105397215375a1213032105397a195215375a1a97190512130321053976395a19575a172532153a9715397a19575a1a971a195a97575a1a195a97575a1a195a9757593))).map Grid.toRows)
private def box18909_5_gram181_run0 : Option (Grid 12) := box18909_5_gram181_run0Rows.map Grid.ofRows
private theorem box18909_5_gram181_run0_eq : (box18909_5_gram179_right.bind (run row18909Orientation.signs 32 0x215360525021213032105397215375a1213032105397a195215375a1a97190512130321053976395a19575a172532153a9715397a19575a1a971a195a97575a1a195a97575a1a195a9757593)) = box18909_5_gram181_run0 := by decide +kernel

private def box18909_5_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram181_run0.bind (run row18909Orientation.signs 6 0x215360525021213032105397))).map Grid.toRows)
private def box18909_5_gram181_run32 : Option (Grid 12) := box18909_5_gram181_run32Rows.map Grid.ofRows
private theorem box18909_5_gram181_run32_eq : (box18909_5_gram181_run0.bind (run row18909Orientation.signs 6 0x215360525021213032105397)) = box18909_5_gram181_run32 := by decide +kernel

private theorem box18909_5_gram181_run : box18909_5_gram179_right.bind (run row18909Orientation.signs 38 0x215360525021213032105397215375a1213032105397a195215375a1a97190512130321053976395a19575a172532153a9715397a19575a1a971a195a97575a1a195a97575a1a195a9757593) = box18909_5_gram181_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x215360525021213032105397215375a1213032105397a195215375a1a97190512130321053976395a19575a172532153a9715397a19575a1a971a195a97575a1a195a97575a1a195a9757593 box18909_5_gram181_run0_eq (box18909_5_gram181_run32_eq)

private def box18909_5_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram181_run32 0 0 1 9 (95813112385910) false).map Grid.toRows)
private def box18909_5_gram181_left : Option (Grid 12) := box18909_5_gram181_leftRows.map Grid.ofRows
private theorem box18909_5_gram181_left_eq : splitChild? row18909Orientation.signs box18909_5_gram181_run32 0 0 1 9 (95813112385910) false = box18909_5_gram181_left := by decide +kernel

private def box18909_5_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram181_run32 0 0 1 9 (95813112385910) true).map Grid.toRows)
private def box18909_5_gram181_right : Option (Grid 12) := box18909_5_gram181_rightRows.map Grid.ofRows
private theorem box18909_5_gram181_right_eq : splitChild? row18909Orientation.signs box18909_5_gram181_run32 0 0 1 9 (95813112385910) true = box18909_5_gram181_right := by decide +kernel

private def box18909_5_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram181_left.bind (run row18909Orientation.signs 32 0x9241213032104296219692a5619464726152653272a1769174916391a971a271a951645142314296a195619472937193645392536152653254914391a971639021303210))).map Grid.toRows)
private def box18909_5_gram182_run0 : Option (Grid 12) := box18909_5_gram182_run0Rows.map Grid.ofRows
private theorem box18909_5_gram182_run0_eq : (box18909_5_gram181_left.bind (run row18909Orientation.signs 32 0x9241213032104296219692a5619464726152653272a1769174916391a971a271a951645142314296a195619472937193645392536152653254914391a971639021303210)) = box18909_5_gram182_run0 := by decide +kernel

private def box18909_5_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram182_run0.bind (run row18909Orientation.signs 2 0x92412130))).map Grid.toRows)
private def box18909_5_gram182_run32 : Option (Grid 12) := box18909_5_gram182_run32Rows.map Grid.ofRows
private theorem box18909_5_gram182_run32_eq : (box18909_5_gram182_run0.bind (run row18909Orientation.signs 2 0x92412130)) = box18909_5_gram182_run32 := by decide +kernel

private theorem box18909_5_gram182_run : box18909_5_gram181_left.bind (run row18909Orientation.signs 34 0x9241213032104296219692a5619464726152653272a1769174916391a971a271a951645142314296a195619472937193645392536152653254914391a971639021303210) = box18909_5_gram182_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x9241213032104296219692a5619464726152653272a1769174916391a971a271a951645142314296a195619472937193645392536152653254914391a971639021303210 box18909_5_gram182_run0_eq (box18909_5_gram182_run32_eq)

def box18909_5_gram182 : Tree 12 := .close 34 0x9241213032104296219692a5619464726152653272a1769174916391a971a271a951645142314296a195619472937193645392536152653254914391a971639021303210
private theorem box18909_5_gram182_checked : box18909_5_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram181_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram182_run (by decide +kernel)

private def box18909_5_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram181_right.bind (run row18909Orientation.signs 27 0x605265916051503161946453615265326391435153416390213032106194645321536052653254914391905190315021639021303210))).map Grid.toRows)
private def box18909_5_gram183_run0 : Option (Grid 12) := box18909_5_gram183_run0Rows.map Grid.ofRows
private theorem box18909_5_gram183_run0_eq : (box18909_5_gram181_right.bind (run row18909Orientation.signs 27 0x605265916051503161946453615265326391435153416390213032106194645321536052653254914391905190315021639021303210)) = box18909_5_gram183_run0 := by decide +kernel

private theorem box18909_5_gram183_run : box18909_5_gram181_right.bind (run row18909Orientation.signs 27 0x605265916051503161946453615265326391435153416390213032106194645321536052653254914391905190315021639021303210) = box18909_5_gram183_run0 :=
  box18909_5_gram183_run0_eq

def box18909_5_gram183 : Tree 12 := .close 27 0x605265916051503161946453615265326391435153416390213032106194645321536052653254914391905190315021639021303210
private theorem box18909_5_gram183_checked : box18909_5_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram181_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram183_run (by decide +kernel)

def box18909_5_gram181 : Tree 12 := .split 38 0x215360525021213032105397215375a1213032105397a195215375a1a97190512130321053976395a19575a172532153a9715397a19575a1a971a195a97575a1a195a97575a1a195a9757593 1 9 (95813112385910) box18909_5_gram182 box18909_5_gram183
private theorem box18909_5_gram181_checked : box18909_5_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram179_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram181_run box18909_5_gram181_left_eq box18909_5_gram181_right_eq box18909_5_gram182_checked box18909_5_gram183_checked

def box18909_5_gram179 : Tree 12 := .split 0 0x0 5 9 (110499533305501) box18909_5_gram180 box18909_5_gram181
private theorem box18909_5_gram179_checked : box18909_5_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram175_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram179_run box18909_5_gram179_left_eq box18909_5_gram179_right_eq box18909_5_gram180_checked box18909_5_gram181_checked

def box18909_5_gram175 : Tree 12 := .split 6 0x435175416594549143919051 3 9 (-89116408366095) box18909_5_gram176 box18909_5_gram179
private theorem box18909_5_gram175_checked : box18909_5_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram174_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram175_run box18909_5_gram175_left_eq box18909_5_gram175_right_eq box18909_5_gram176_checked box18909_5_gram179_checked

private def box18909_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram174_right.bind (run row18909Orientation.signs 32 0x6052659160515031619464536152653263915341639021303210619491746453215360526532749154916391439190519031503163906194917474919351905153419031659471949174749154914391))).map Grid.toRows)
private def box18909_5_gram184_run0 : Option (Grid 12) := box18909_5_gram184_run0Rows.map Grid.ofRows
private theorem box18909_5_gram184_run0_eq : (box18909_5_gram174_right.bind (run row18909Orientation.signs 32 0x6052659160515031619464536152653263915341639021303210619491746453215360526532749154916391439190519031503163906194917474919351905153419031659471949174749154914391)) = box18909_5_gram184_run0 := by decide +kernel

private def box18909_5_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram184_run0.bind (run row18909Orientation.signs 8 0x60526591605150316194645361526532))).map Grid.toRows)
private def box18909_5_gram184_run32 : Option (Grid 12) := box18909_5_gram184_run32Rows.map Grid.ofRows
private theorem box18909_5_gram184_run32_eq : (box18909_5_gram184_run0.bind (run row18909Orientation.signs 8 0x60526591605150316194645361526532)) = box18909_5_gram184_run32 := by decide +kernel

private theorem box18909_5_gram184_run : box18909_5_gram174_right.bind (run row18909Orientation.signs 40 0x6052659160515031619464536152653263915341639021303210619491746453215360526532749154916391439190519031503163906194917474919351905153419031659471949174749154914391) = box18909_5_gram184_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x6052659160515031619464536152653263915341639021303210619491746453215360526532749154916391439190519031503163906194917474919351905153419031659471949174749154914391 box18909_5_gram184_run0_eq (box18909_5_gram184_run32_eq)

def box18909_5_gram184 : Tree 12 := .close 40 0x6052659160515031619464536152653263915341639021303210619491746453215360526532749154916391439190519031503163906194917474919351905153419031659471949174749154914391
private theorem box18909_5_gram184_checked : box18909_5_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram174_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram184_run (by decide +kernel)

def box18909_5_gram174 : Tree 12 := .split 0 0x0 1 9 (110426758263171) box18909_5_gram175 box18909_5_gram184
private theorem box18909_5_gram174_checked : box18909_5_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram166_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram174_run box18909_5_gram174_left_eq box18909_5_gram174_right_eq box18909_5_gram175_checked box18909_5_gram184_checked

def box18909_5_gram166 : Tree 12 := .split 1 0x6397 5 9 (92181634401681) box18909_5_gram167 box18909_5_gram174
theorem box18909_5_gram166_checked : box18909_5_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram165_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram166_run box18909_5_gram166_left_eq box18909_5_gram166_right_eq box18909_5_gram167_checked box18909_5_gram174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
